/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.SendSpec
public import SecureMessaging.ErasureCode.Payload

/-!
# Opp-RKEM receive steps

## Definitions

* The table update `incorporateAck` records the peer's acknowledgements of the outgoing
  encapsulation key and ciphertext.
* The deterministic receive procedure `recvSpec` first applies `incorporateAck`. If the
  message's responder epoch is at least the local requester epoch, `recvSpec` also
  processes any relevant chunk and erases acknowledged payloads.

## Results

Assume deterministic decapsulation.

* The protocol's receive algorithm `recv` and `recvSpec` agree on every state and message,
  including failure when a key required for decapsulation is missing (`recv_eq_recvSpec`).
* A successful receive preserves the public parameter `par` (`recv_par_eq`).
-/

@[expose] public section

namespace oppRkemCKA

open RKEMScheme (Role)

universe u

variable {m : Type → Type u} [Monad m] {Par EK DK CT K Sym : Type}

/-! ## Acknowledgements -/

/-- The acknowledgement table `ack` updated with the peer's flags in message `msg`. -/
def incorporateAck (ack : Acknowledgements) (msg : Message Sym) : Acknowledgements :=
  { ctRec := if msg.ack.ctRec then insert msg.tReq ack.ctRec else ack.ctRec
    ekRec := if msg.ack.ekRec then insert (msg.tReq + 1) ack.ekRec else ack.ekRec }

/-- Adding ciphertext acknowledgements cannot decrease the sending horizon. -/
theorem Acknowledgements.sendingHorizon_mono
    (ack ack' : Acknowledgements) (hct : ack.ctRec ⊆ ack'.ctRec) :
    ack.sendingHorizon ≤ ack'.sendingHorizon := by
  unfold sendingHorizon
  apply Finset.sup_mono
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨hct ht.1, hct ht.2⟩

/-- Incorporating a message never removes a ciphertext acknowledgement. -/
theorem incorporateAck_ctRec_mono (ack : Acknowledgements) (msg : Message Sym) :
    ack.ctRec ⊆ (incorporateAck ack msg).ctRec := by
  simp only [incorporateAck]
  split <;> simp

/-- Incorporating a message never removes an encapsulation-key acknowledgement. -/
theorem incorporateAck_ekRec_mono (ack : Acknowledgements) (msg : Message Sym) :
    ack.ekRec ⊆ (incorporateAck ack msg).ekRec := by
  simp only [incorporateAck]
  split <;> simp

/-! ## Processing the payload -/

/-- The requester epoch advances by two if the peer's responder epoch is greater. -/
def recvReq (st : State Par EK DK CT Sym) (msg : Message Sym) : ℤ :=
  if st.req.reqEpoch < msg.tRes then st.req.reqEpoch + 2 else st.req.reqEpoch

/-- Add the incoming chunk and try to decode. An absent chunk leaves the buffer intact. -/
def insertChunkAndDecode {Payload : Type} [DecidableEq Sym]
    (ec : ErasureCodePayload Payload Sym) (chunks : Finset (ℕ × Sym))
    (ch : Option (ℕ × Sym)) : Finset (ℕ × Sym) × Option Payload :=
  match ch with
  | none => (chunks, none)
  | some ch =>
    let chunks := insert ch chunks
    (chunks, ec.decode chunks)

/-- The state after processing the payload at requester epoch `q` and erasing the
acknowledged outgoing ciphertext and encapsulation key. -/
def recvFinish (st : State Par EK DK CT Sym) (q : ℤ) (ekPeer : ℤ → Option EK)
    (dk : List (ℤ × DK)) (chunks : Finset (ℕ × Sym)) (ack : Acknowledgements) :
    State Par EK DK CT Sym :=
  let t := st.res.resEpoch
  { st with
    res := { st.res with ekPeer, ct := if t ∈ ack.ctRec then none else st.res.ct }
    req := { st.req with
      reqEpoch := q
      dk
      receivedChunks := chunks
      ek := if t + 1 ∈ ack.ekRec then none else st.req.ek }
    ack }

/-- Deterministic receive procedure for a local state `st` and an incoming message `ρ`.
It outputs a key only when it decodes and decapsulates a ciphertext. -/
def recvSpec (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) :=
  let ack := incorporateAck st.ack ρ
  if ρ.tRes < st.req.reqEpoch then
    some (none, ρ.sendingEpoch, { st with ack := ack })
  else
    let q := recvReq st ρ
    if (st.res.ekPeer (q + 1)).isNone = true ∧ ρ.bit = some 0 then
      let (chunks, ek?) := insertChunkAndDecode ecEk st.req.receivedChunks ρ.ch
      match ek? with
      | none =>
        some (none, ρ.sendingEpoch, recvFinish st q st.res.ekPeer st.req.dk chunks ack)
      | some ek =>
        some (none, ρ.sendingEpoch,
          recvFinish st q (Function.update st.res.ekPeer (q + 1) (some ek)) st.req.dk ∅
            { ack with ekRec := insert (q + 1) ack.ekRec })
    else if q ∉ ack.ctRec ∧ ρ.bit = some 1 then
      let (chunks, ct?) := insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch
      match ct? with
      | none =>
        some (none, ρ.sendingEpoch, recvFinish st q st.res.ekPeer st.req.dk chunks ack)
      | some ct => do
        let dk ← st.req.dk.lookup q
        let ek ← st.res.ekPeer (q + 1)
        let (k, ek') := role.decaps rkem hDet st.par dk ct ek
        some (some (q.toNat, k), ρ.sendingEpoch,
          recvFinish st q (Function.update st.res.ekPeer (q + 1) (some ek'))
            (st.req.dk.filter (fun p => p.1 != q)) ∅
            { ack with ctRec := insert q ack.ctRec })
    else
      some (none, ρ.sendingEpoch,
        recvFinish st q st.res.ekPeer st.req.dk st.req.receivedChunks ack)

/-- A conditional update of the table acts separately on the two sets of epochs. -/
private lemma ack_if (p : Prop) [Decidable p] (e c : Finset ℤ) (ack : Acknowledgements) :
    (if p then ⟨e, c⟩ else ack) =
      ⟨if p then e else ack.ekRec, if p then c else ack.ctRec⟩ := by
  split <;> rfl

/-- The receive algorithm and the decision tree agree on every state and message. -/
theorem recv_eq_recvSpec (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    [DecidableEq Sym] (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recv role rkem hDet ecEk ecCt st ρ = recvSpec role rkem hDet ecEk ecCt st ρ := by
  rcases st with ⟨⟨t, EKs, ct, i⟩, ⟨q, DKs, ek, L, UP⟩, ACK, par⟩
  rcases ρ with ⟨ch, s, r, ts, ack, b⟩
  simp -zetaHave only [recv, recvSpec, EpochTable.set_finset_true, EpochTable.getElem_fun,
    EpochTable.getElem_list, EpochTable.set_list_none, EpochTable.set_fun, Option.pure_def,
    ack_at, decide_eq_true_eq, incorporateAck]
  -- Group each conditional update before unfolding the continuation shared by its branches.
  lift_lets
  simp -zetaHave only [← apply_ite]
  simp only [ack_if, ite_self, recvReq, gt_iff_lt, recvFinish, Option.isNone_iff_eq_none]
  split
  · rfl
  cases ch with
  | none => simp [insertChunkAndDecode]
  | some ch =>
    simp only [insertChunkAndDecode, ne_eq, Option.toFinset_some, Option.some_ne_none,
      not_false_eq_true, and_true, Finset.union_singleton]
    congr 1
    · cases ecEk.decode (insert ch L) <;> rfl
    · congr 1
      cases ecCt.decode (insert ch L)
      · rfl
      · let q' := if q < s then q + 2 else q
        cases DKs.lookup q' <;> cases EKs (q' + 1) <;> rfl

/-- Receiving a message preserves the shared public parameter. -/
theorem recv_par_eq (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    [DecidableEq Sym] (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym)
    (out : Option (ℕ × K) × ℕ × State Par EK DK CT Sym)
    (hout : recv role rkem hDet ecEk ecCt st ρ = some out) : out.2.2.par = st.par := by
  rw [recv_eq_recvSpec] at hout
  unfold recvSpec at hout
  dsimp only at hout
  repeat' first
    | exact congrArg (fun z => z.2.2.par) (Option.some.inj hout).symm
    | split at hout
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hout
  obtain ⟨dk, _, ek, _, h⟩ := hout
  exact congrArg (fun z => z.2.2.par) (Option.some.inj h).symm

end oppRkemCKA
