/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.RecvStep

/-!
# Receiving with recorded decapsulation results

The procedure `recvRecorded` reads the receiver's key and the sender's updated encapsulation
key from a transcript of RKEM rounds. Assume deterministic decapsulation, a correct ciphertext
erasure code and both party invariants for a valid transcript with the receiver's parameter.

For every message in the sender's table, `recv_eq_recvRecorded` proves that `recvRecorded`
and `recv` return the same key output, epoch and state, even if the parties' keys disagree.
-/

@[expose] public section

open OracleComp ErasureCodePayload

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type} [DecidableEq Sym]

/-- Receive using the partial decapsulation function `decaps` at the requester epoch. -/
def recvFrom (decaps : ℤ → Par → DK → CT → EK → Option (K × EK))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) :=
  let ack := incorporateAck st.ack ρ
  if ρ.tRes < st.req.reqEpoch then
    some (none, ρ.sendingEpoch, { st with ack := ack })
  else
    let q := recvReq st ρ
    let pe := q + 1
    if (st.res.ekPeer pe).isNone = true ∧ ρ.bit = some 0 then
      match (insertChunkAndDecode ecEk st.req.receivedChunks ρ.ch).2 with
      | none =>
          some (none, ρ.sendingEpoch,
            recvFinish st q st.res.ekPeer st.req.dk
              (insertChunkAndDecode ecEk st.req.receivedChunks ρ.ch).1 ack)
      | some pk =>
          some (none, ρ.sendingEpoch,
            recvFinish st q (Function.update st.res.ekPeer pe (some pk)) st.req.dk ∅
              { ack with ekRec := insert pe ack.ekRec })
    else if q ∉ ack.ctRec ∧ ρ.bit = some 1 then
      match (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).2 with
      | none =>
          some (none, ρ.sendingEpoch,
            recvFinish st q st.res.ekPeer st.req.dk
              (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).1 ack)
      | some c => do
          let sk ← st.req.dk.lookup q
          let pk ← st.res.ekPeer pe
          let (k, pk') ← decaps q st.par sk c pk
          some (some (q.toNat, k), ρ.sendingEpoch,
            recvFinish st q (Function.update st.res.ekPeer pe (some pk'))
              (st.req.dk.filter (fun p => p.1 != q)) ∅
              { ack with ctRec := insert q ack.ctRec })
    else
      some (none, ρ.sendingEpoch,
        recvFinish st q st.res.ekPeer st.req.dk st.req.receivedChunks ack)

/-- With deterministic decapsulation, `recvFrom` computes `recv`. -/
private theorem recvFrom_pure (role : Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    recvFrom (fun _ par dk ct ek => some (role.decaps rkem hDet par dk ct ek))
      ecEk ecCt st ρ = recv role rkem hDet ecEk ecCt st ρ := by
  rw [recv_eq_recvSpec]
  unfold recvFrom recvSpec
  dsimp only
  split <;> rfl

/-- Read the decapsulation result recorded at the current requester epoch. -/
def recvRecorded (T : Transcript EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :=
  recvFrom (fun e _ _ _ _ => (T e).enc.map fun r => (r.receiverKey, r.updated.1))
    ecEk ecCt st ρ

/-- The result of `recvFrom` depends only on the decapsulation output for the decoded
ciphertext and the two keys present at the receiver. -/
theorem recvFrom_congr
    (left right : ℤ → Par → DK → CT → EK → Option (K × EK))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym)
    (h : ¬ρ.tRes < st.req.reqEpoch →
      recvReq st ρ ∉ (incorporateAck st.ack ρ).ctRec → ρ.bit = some 1 →
      ∀ ct dk ek, (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).2 = some ct →
        st.req.dk.lookup (recvReq st ρ) = some dk →
        st.res.ekPeer (recvReq st ρ + 1) = some ek →
        left (recvReq st ρ) st.par dk ct ek = right (recvReq st ρ) st.par dk ct ek) :
    recvFrom left ecEk ecCt st ρ = recvFrom right ecEk ecCt st ρ := by
  unfold recvFrom
  dsimp only
  split
  · rfl
  · rename_i hst
    split
    · rfl
    · split
      · rename_i hg
        cases hc : (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).2 with
        | none => rfl
        | some ct =>
          cases hd : st.req.dk.lookup (recvReq st ρ) with
          | none => rfl
          | some dk =>
            cases he : st.res.ekPeer (recvReq st ρ + 1) with
            | none => rfl
            | some ek =>
              simp only [Option.bind_eq_bind, Option.bind_some]
              rw [h hst hg.1 hg.2 ct dk ek hc hd he]
      · rfl

/-- Honest ciphertext decoding returns the ciphertext recorded at its responder epoch. -/
private theorem decoded_ciphertext_recorded
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)} {keys peerKeys : ℕ → Option K}
    {tcur peerTcur : ℕ}
    (hs : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hp : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    {n tsnd : ℕ} {ρ : Message Sym} (hmsg : peerMsgs n = some (ρ, tsnd))
    (hCt : ecCt.ec.Correct) (hst : ¬ρ.tRes < st.req.reqEpoch)
    (hnot : ρ.tRes ∉ st.ack.ctRec) (hbit : ρ.bit = some 1)
    {ct : CT} (hc : (insertChunkAndDecode ecCt st.req.receivedChunks ρ.ch).2 = some ct) :
    ∃ round, (T ρ.tRes).enc = some round ∧ ct = round.ciphertext := by
  cases hch : ρ.ch with
  | none => simp [insertChunkAndDecode, hch] at hc
  | some ch =>
    obtain ⟨round, i, I, henc, hchi, hbuf, hcard⟩ :=
      recv_buffer_ct hs hp hmsg hst hbit hnot ch hch
    subst ch
    rw [hbuf, hch] at hc
    simp only [insertChunkAndDecode] at hc
    rcases decode_insert_honest ecCt hCt round.ciphertext I i hcard with ⟨_, hdec⟩ | ⟨_, hdec⟩
    · rw [hdec] at hc
      contradiction
    · exact ⟨round, henc, Option.some.inj (hc.symm.trans hdec)⟩

/-- On delivery of a recorded message, the transcript lookup yields the same result as
decapsulation under the party invariants and a correct ciphertext erasure code. -/
theorem recv_eq_recvRecorded
    {role : Role} {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {hDet : rkem.DeterministicDecaps} {ik : InitKey Par EK DK}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)} {keys peerKeys : ℕ → Option K}
    {tcur peerTcur : ℕ}
    (hs : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hp : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    {n tsnd : ℕ} {ρ : Message Sym} (hmsg : peerMsgs n = some (ρ, tsnd))
    (hCt : ecCt.ec.Correct) (hvalid : T.Valid rkem hDet ik) (hpar : st.par = ik.1) :
    recv role rkem hDet ecEk ecCt st ρ = recvRecorded T ecEk ecCt st ρ := by
  rw [← recvFrom_pure]
  apply recvFrom_congr
  intro hst hnot hbit ct dk ek hc hd he
  have hreq := recvReq_eq_tRes hs hp hmsg hst
  rw [hreq] at hnot hd he ⊢
  have hnot' : ρ.tRes ∉ st.ack.ctRec := fun h => hnot (incorporateAck_ctRec_mono _ _ h)
  obtain ⟨round, hr, rfl⟩ := decoded_ciphertext_recorded hs hp hmsg hCt hst hnot' hbit hc
  have hparity := recv_tRes_parity hp hmsg
  rw [hs.dk_exact, ite_eq_left ⟨hparity, hnot'⟩] at hd
  have hdec := hvalid.decaps_eq role st.ack.ctRec hr hparity hnot' hd (hs.ekPeer_T _ ek he)
  simp only [hpar, hdec, hr, Option.map_some]

end oppRkemCKA
