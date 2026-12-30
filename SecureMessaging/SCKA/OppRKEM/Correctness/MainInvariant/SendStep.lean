/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendEncaps

/-!
# Preservation under supported sends

Every successful supported send extends the transcript and preserves both party invariants.
The emitted key is new for its sender, and transcript agreement implies agreement with any key
already retained by its peer.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Emission changes only a chunk counter in the state referenced by the peer invariant. -/
theorem PartyInv.peer_emit
    {role : Role} {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer peer' : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (key? key?' : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (hout : emitSend ecEk ecCt key? peer = some (key?', msg, epoch, peer')) :
    PartyInv role ecEk ecCt T st peer' msgs keys tcur := by
  obtain ⟨_, hs, _⟩ := emitSend_fields ecEk ecCt peer peer' key? key?' msg epoch hout
  rw [hs]
  exact { h with }

/-- A supported successful send extends the transcript and satisfies every send-side
correctness assertion. -/
theorem partyInv_send_step
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st st' peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    {key? : Option (ℕ × K)} {msg : Message Sym} {epoch : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (n : ℕ)
    (hout : some (key?, msg, epoch, st') ∈ support (send role rkem ecEk ecCt st)) :
    ∃ T', T'.Valid rkem hDet ik ∧ (T'.Agrees → T.Agrees) ∧ st'.par = ik.1 ∧
      tcur ≤ epoch ∧ SCKAScheme.knownPrefix (recordKey keys key?) epoch = true ∧
      (∀ e key, key? = some (e, key) → keys e = none ∧
        (T'.Agrees → peerKeys e = none ∨ peerKeys e = some key)) ∧
      PartyInv role ecEk ecCt T' st' peer (Function.update msgs n (some (msg, epoch)))
        (recordKey keys key?) epoch ∧
      PartyInv role.peer ecEk ecCt T' peer st' peerMsgs peerKeys peerTcur := by
  obtain ⟨fresh, ready, emittedKey, hfresh, henc, hemit⟩ :=
    send_support_steps role rkem ecEk ecCt st st' key? msg epoch hout
  obtain ⟨TF, hVF, hF, hpF, hEF, hparF⟩ :=
    freshStep_preserves hvalid h hpeer hpar hfresh
  obtain ⟨TE, hVE, hE, hpE, hback, hparE, hnew⟩ :=
    encapsStep_preserves hVF hF hpF hparF henc
  obtain ⟨hkey, hs, _, _, _, hepoch⟩ := emitSend_fields ecEk ecCt ready st'
    emittedKey key? msg epoch hemit
  subst key?
  have hown := partyInv_emit hE emittedKey emittedKey msg epoch n hemit
  have hpeerOut := hpE.peer_emit emittedKey emittedKey msg epoch hemit
  have hparOut : st'.par = ready.par := by rw [hs]
  have hack : ready.ack = st.ack := by cases henc <;> cases hfresh <;> rfl
  refine ⟨TE, hVE, ?_, hparOut.trans hparE, ?_, ?_, ?_, hown, hpeerOut⟩
  · intro hagree e round hr
    apply hback hagree e round
    rw [hEF]
    exact hr
  · rw [hepoch, hack]
    exact h.tcur_le
  · exact knownPrefix_of_partyInv hown hpeerOut epoch hown.tcur_le
  · intro e key he
    refine ⟨(hnew e key he).2, ?_⟩
    intro hagree
    apply keys_compatible hown hpeerOut hagree e key
    simp [recordKey, he]

end oppRkemCKA
