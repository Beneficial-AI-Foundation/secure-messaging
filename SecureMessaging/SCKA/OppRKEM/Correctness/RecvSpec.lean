/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.SendSpec

/-!
# Opp-RKEM receive steps

`recvFrom` separates acknowledgement updates and chunk processing from decapsulation.
With the RKEM's deterministic decapsulation, the resulting procedure `recvSpec` agrees
with `recv` on every local state and message (`recv_eq_recvSpec`).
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

/-- Process `ρ` in state `st`, calling `decaps` at the requester epoch on a decoded ciphertext.
The receive fails if a required key is missing or `decaps` returns `none`. -/
def recvFrom [DecidableEq Sym] (decaps : ℤ → Par → DK → CT → EK → Option (K × EK))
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
        let (k, ek') ← decaps q st.par dk ct ek
        some (some (q.toNat, k), ρ.sendingEpoch,
          recvFinish st q (Function.update st.res.ekPeer (q + 1) (some ek'))
            (st.req.dk.filter (fun p => p.1 != q)) ∅
            { ack with ctRec := insert q ack.ctRec })
    else
      some (none, ρ.sendingEpoch,
        recvFinish st q st.res.ekPeer st.req.dk st.req.receivedChunks ack)

/-- Receive using the RKEM's deterministic decapsulation for party `role`. -/
def recvSpec (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) :=
  recvFrom (fun _ par dk ct ek => some (role.decaps rkem hDet par dk ct ek)) ecEk ecCt st ρ

/-- A conditional update of the table acts separately on the two sets of epochs. -/
private lemma ack_if (p : Prop) [Decidable p] (e c : Finset ℤ) (ack : Acknowledgements) :
    (if p then ⟨e, c⟩ else ack) =
      ⟨if p then e else ack.ekRec, if p then c else ack.ctRec⟩ := by
  split <;> rfl

/-- For deterministic decapsulation, `recv` and `recvSpec` agree on every state and message,
including rejection when a key required for decapsulation is missing. -/
theorem recv_eq_recvSpec (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    [DecidableEq Sym] (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recv role rkem hDet ecEk ecCt st ρ = recvSpec role rkem hDet ecEk ecCt st ρ := by
  rcases st with ⟨⟨t, EKs, ct, i⟩, ⟨q, DKs, ek, L, UP⟩, ACK, par⟩
  rcases ρ with ⟨ch, s, r, ts, ack, b⟩
  simp -zetaHave only [recv, recvSpec, recvFrom, EpochTable.set_finset_true, EpochTable.getElem_fun,
    EpochTable.getElem_list, EpochTable.set_list_none, EpochTable.set_fun, Option.pure_def,
    ack_at, decide_eq_true_eq, incorporateAck]
  -- Group each conditional update before unfolding the continuation shared by its branches.
  lift_lets
  simp -zetaHave only [← apply_ite]
  simp only [ack_if, ite_self, recvReq, gt_iff_lt, recvFinish, Option.isNone_iff_eq_none]
  split
  · rfl
  congr 1
  · cases insertChunkAndDecode ecEk L ch with
    | mk chunks ek => cases ek <;> rfl
  · congr 1
    cases insertChunkAndDecode ecCt L ch with
    | mk chunks ct =>
      cases ct
      · rfl
      · let q' := if q < s then q + 2 else q
        cases DKs.lookup q' <;> cases EKs (q' + 1) <;> rfl

/-- A successful receive preserves the shared public parameter. -/
theorem recv_par_eq (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    [DecidableEq Sym] (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym)
    (out : Option (ℕ × K) × ℕ × State Par EK DK CT Sym)
    (hout : recv role rkem hDet ecEk ecCt st ρ = some out) : out.2.2.par = st.par := by
  rw [recv_eq_recvSpec] at hout
  unfold recvSpec recvFrom at hout
  dsimp only at hout
  repeat' first
    | exact congrArg (fun z => z.2.2.par) (Option.some.inj hout).symm
    | split at hout
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hout
  obtain ⟨dk, _, ek, _, h⟩ := hout
  exact congrArg (fun z => z.2.2.par) (Option.some.inj h).symm

end oppRkemCKA
