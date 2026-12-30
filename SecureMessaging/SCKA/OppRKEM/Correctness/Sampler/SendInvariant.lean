/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Send
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Facts
public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Coherence
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendStep
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendTotal

/-!
# The protocol invariant for indexed sends

Supported sampler requests extend exactly the transcript represented by the sampler state.
Each send consumes at most one remaining encapsulation round.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- The indexed finishing stage performs at most one supported round and preserves both party
invariants before the outgoing message is recorded. -/
theorem sampledFinish_steps
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s s' : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0)
    (out : Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym))
    (hout : (out, s') ∈ support
      ((simulateQ (samplerImpl rkem) (sampledFinish ecEk ecCt st)).run s)) :
    s'.Coherent ∧ s'.par = s.par ∧ s'.initial = s.initial ∧
      s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
      s'.transcript.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt s'.transcript ready peer msgs (recordKey keys key?) tcur ∧
      PartyInv role.peer ecEk ecCt s'.transcript peer ready peerMsgs peerKeys peerTcur ∧
      (s'.transcript.Agrees → s.transcript.Agrees) ∧ ready.par = ik.1 ∧
      ready.ack = st.ack ∧
      (∀ e key, key? = some (e, key) → keys e = none) ∧
      out = emitSend ecEk ecCt key? ready := by
  by_cases hc : canEncaps st = true
  · obtain ⟨hrole, fresh, hcurrent, hek, hdk⟩ :=
      h.canEncaps_sampler_inputs hcoh hvalid hc
    have he := h.canEncaps_epoch hc
    have heNat : st.res.resEpoch.toNat = s.history.length + 1 := by omega
    simp only [sampledFinish, hc, ite_true, hek, hdk, simulateQ_bind,
      simulateQ_pure, StateT.run_bind, StateT.run_pure] at hout
    rw [heNat, requestEncaps_run_current rkem s fresh hrem hcurrent] at hout
    simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hout
    obtain ⟨round, hr, hout, rfl⟩ := hout
    have hr' : round ∈ support (roundWithFresh rkem role.chainRole ik.1 s.peer fresh) := by
      simpa only [hrole, hspar] using hr
    obtain ⟨hrfresh, hrenc, hrdec⟩ := roundWithFresh_support rkem hDet role ik.1
      s.peer fresh round hr'
    obtain ⟨hpos, hempty, hnot, actualFresh, actualPeer, hf, hp, hek', hdk'⟩ :=
      canEncaps_facts hvalid h hc
    have hpair : actualPeer = s.peer := by
      rw [he] at hp
      exact Option.some.inj (hp.symm.trans hcoh.peer)
    subst actualPeer
    have hactualFresh : actualFresh = fresh := by
      have ht : (s.transcript (st.res.resEpoch + 1)).keypair = some fresh := by
        simp [SamplerState.transcript, he, hcurrent,
          show (s.history.length : ℤ) + 1 + 1 = (s.history.length : ℤ) + 2 by omega,
          show (s.history.length : ℤ) + 2 ≠ 1 by omega]
      exact Option.some.inj (hf.symm.trans ht)
    subst actualFresh
    have hcurrent' : s.current = some round.fresh := by rw [hrfresh]; exact hcurrent
    have htrans : (s.advance round).transcript = s.transcript.setEnc st.res.resEpoch round := by
      rw [s.transcript_advance round hcurrent', he]
    have hV : (s.transcript.setEnc st.res.resEpoch round).Valid rkem hDet ik := by
      apply hvalid.setEnc _ round hpos hempty
        (by simpa only [hrfresh] using hf) s.peer hp
      · have hres := h.res_parity
        cases role <;> simp only [Role.resParity] at hres <;> simpa [hres, hrfresh] using hrenc
      · have hres := h.res_parity
        cases role <;> simp only [Role.resParity] at hres <;>
          simpa [hres, Role.peer, hrfresh] using hrdec
    refine ⟨hcoh.advance round hcurrent', rfl, rfl, le_rfl,
      installEncaps st round.ciphertext round.updated.2,
      some (st.res.resEpoch.toNat, round.senderKey), ?_, ?_, ?_, ?_, hpar, rfl, ?_, ?_⟩
    · simpa only [htrans] using hV
    · simpa only [htrans] using h.encaps round hc hpos hempty hnot
    · simpa only [htrans] using hpeer.peer_encaps round _ rfl hpos
        (by simpa using h.res_parity) hempty
    · intro hagree e r hr
      rw [htrans] at hagree
      exact hagree e r (s.transcript.setEnc_preserves _ round hempty e r hr)
    · intro e key heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      rw [h.key_res _ hpos h.res_parity, EpochTranscript.key, hempty]
      rfl
    · simpa only [Option.bind_some, emitEncapsulation] using hout
  · simp only [sampledFinish, hc, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨hcoh, rfl, rfl, Nat.sub_le _ _, st, none, hvalid, h, hpeer, id,
      hpar, rfl, by simp, rfl⟩

/-- Installing a supported fresh pair preserves validity and both protocol states at the
explicitly extended transcript. -/
theorem fresh_supported
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {T : Transcript EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hvalid : T.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt T st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt T peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hc : canAdvance st = true)
    (fresh : EK × DK) (hsample : fresh ∈ support (role.keygen rkem st.par)) :
    let T' := T.setKeypair (st.res.resEpoch + 2 + 1) fresh
    T'.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt T' (installFresh st fresh) peer msgs keys tcur ∧
      PartyInv role.peer ecEk ecCt T' peer (installFresh st fresh) peerMsgs peerKeys peerTcur := by
  have hr := h.res_parity
  have hl := h.res_lower
  have hepos : 1 < st.res.resEpoch + 2 + 1 := by omega
  have hepar : (st.res.resEpoch + 2 + 1) % 2 = role.reqParity := by
    cases role <;> simp only [Role.reqParity, Role.resParity] at hr ⊢ <;> omega
  have hempty := h.keypair_future _ hepar (by omega)
  have hnotack : st.res.resEpoch + 2 + 1 ∉ st.ack.ctRec := by
    intro hm
    obtain ⟨round, hround⟩ := Option.isSome_iff_exists.mp
      (h.ctRec_req_enc _ hm (by omega) hepar)
    have hk := hvalid.enc_keypair_current hround
    simp [hempty] at hk
  have hsupport : fresh ∈ support
      ((if (st.res.resEpoch + 2 + 1) % 2 = 0 then Role.A else Role.B).keygen rkem ik.1) := by
    rw [hpar] at hsample
    cases role <;> simp only [Role.reqParity] at hepar <;> simpa [hepar] using hsample
  exact ⟨hvalid.setKeypair _ fresh hepos hempty hsupport, h.fresh hpeer fresh hc hnotack,
    hpeer.peer_installFresh fresh _ rfl hepos (by simpa using hepar) hempty⟩

/-- An indexed send preserves both protocol states before recording its outgoing message and
consumes at most one remaining round. -/
theorem sampledSend_steps
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s s' : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0)
    (out : Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym))
    (hout : (out, s') ∈ support
      ((simulateQ (samplerImpl rkem) (sampledSend ecEk ecCt st)).run s)) :
    s'.Coherent ∧ s'.par = s.par ∧ s'.initial = s.initial ∧
      s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
      s'.transcript.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt s'.transcript ready peer msgs (recordKey keys key?) tcur ∧
      PartyInv role.peer ecEk ecCt s'.transcript peer ready peerMsgs peerKeys peerTcur ∧
      (s'.transcript.Agrees → s.transcript.Agrees) ∧ ready.par = ik.1 ∧
      ready.ack = st.ack ∧
      (∀ e key, key? = some (e, key) → keys e = none) ∧
      out = emitSend ecEk ecCt key? ready := by
  have finishFresh : ∀ (fresh : EK × DK) (u : SamplerState Par EK DK CT K),
      fresh ∈ support (role.keygen rkem st.par) → canAdvance st = true →
      u.Coherent → u.par = s.par → u.initial = s.initial → u.remaining = s.remaining →
      u.transcript = s.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh →
      (out, s') ∈ support ((simulateQ (samplerImpl rkem)
        (sampledFinish ecEk ecCt (installFresh st fresh))).run u) →
      s'.Coherent ∧ s'.par = s.par ∧ s'.initial = s.initial ∧
        s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
        s'.transcript.Valid rkem hDet ik ∧
        PartyInv role ecEk ecCt s'.transcript ready peer msgs (recordKey keys key?) tcur ∧
        PartyInv role.peer ecEk ecCt s'.transcript peer ready peerMsgs peerKeys peerTcur ∧
        (s'.transcript.Agrees → s.transcript.Agrees) ∧ ready.par = ik.1 ∧
        ready.ack = st.ack ∧
        (∀ e key, key? = some (e, key) → keys e = none) ∧
        out = emitSend ecEk ecCt key? ready := by
    intro fresh u hsample hc hu hup hui hur hut hout'
    obtain ⟨hV, hF, hpF⟩ := fresh_supported hvalid h hpeer hpar hc fresh hsample
    rw [← hut] at hV hF hpF
    obtain ⟨hc', hp', hi', hr', ready, key?, hV', hF', hpF', hb', hpar', ha', hk', ho'⟩ :=
      sampledFinish_steps hu hV hF hpF hpar (hup.trans hspar)
        (by rw [hur]; exact hrem) out hout'
    refine ⟨hc', hp'.trans hup, hi'.trans hui, by simpa only [hur] using hr',
      ready, key?, hV', hF', hpF', ?_, hpar', ha', hk', ho'⟩
    intro hagree e r hr
    have hf := hb' hagree
    rw [hut] at hf
    exact hf e r (by simpa only [Transcript.setKeypair_enc] using hr)
  unfold sampledSend at hout
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, StateT.run_bind] at hout
    rcases h.canAdvance_sampler_route hcoh hpeer hc with
      ⟨he, hrole, hcurrent⟩ | ⟨he, hrole, hnext⟩
    · have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 1 := by omega
      rw [heNat, requestFresh_run_current] at hout
      simp only [hcurrent, pendingFresh, bind_assoc, pure_bind, mem_support_bind_iff] at hout
      obtain ⟨fresh, hsample, hout'⟩ := hout
      apply finishFresh fresh { s with current := some fresh } _ hc (hcoh.current fresh)
        rfl rfl rfl _ hout'
      · rw [role.keygen_eq_chainFresh rkem s.role hrole, hpar, ← hspar]
        exact hsample
      · rw [s.transcript_current fresh]
        congr 1
        omega
    · have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 2 := by omega
      rw [heNat, requestFresh_run_next rkem s hrem] at hout
      simp only [hnext, pendingFresh, bind_assoc, pure_bind, mem_support_bind_iff] at hout
      obtain ⟨fresh, hsample, hout'⟩ := hout
      apply finishFresh fresh { s with next := some fresh } _ hc (hcoh.next fresh)
        rfl rfl rfl _ hout'
      · rw [role.keygen_eq_chainFresh rkem s.role.other hrole, hpar, ← hspar]
        exact hsample
      · rw [s.transcript_next fresh]
        congr 1
        omega
  · simp only [hc, Bool.false_eq_true, ite_false] at hout
    exact sampledFinish_steps hcoh hvalid h hpeer hpar hspar hrem out hout

/-- Every indexed send with a remaining round succeeds, preserves the exact sampler transcript,
and establishes the ordinary correctness game's send assertions. -/
theorem sampledSend_preserves
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s s' : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0)
    (n : ℕ) (out : Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym))
    (hout : (out, s') ∈ support
      ((simulateQ (samplerImpl rkem) (sampledSend ecEk ecCt st)).run s)) :
    s'.Coherent ∧ s'.par = s.par ∧ s'.initial = s.initial ∧
      s.remaining - 1 ≤ s'.remaining ∧ ∃ key? msg epoch st',
      out = some (key?, msg, epoch, st') ∧
      s'.transcript.Valid rkem hDet ik ∧
      (s'.transcript.Agrees → s.transcript.Agrees) ∧ st'.par = ik.1 ∧ tcur ≤ epoch ∧
      SCKAScheme.knownPrefix (recordKey keys key?) epoch = true ∧
      (∀ e key, key? = some (e, key) → keys e = none ∧
        (s'.transcript.Agrees → peerKeys e = none ∨ peerKeys e = some key)) ∧
      PartyInv role ecEk ecCt s'.transcript st' peer
        (Function.update msgs n (some (msg, epoch))) (recordKey keys key?) epoch ∧
      PartyInv role.peer ecEk ecCt s'.transcript peer st' peerMsgs peerKeys peerTcur := by
  obtain ⟨hcoh', hspar', hi', hrem', ready, key?, hV, hR, hpR, hback, hp, ha, hk, ho⟩ :=
    sampledSend_steps hcoh hvalid h hpeer hpar hspar hrem out hout
  cases hemit : emitSend ecEk ecCt key? ready with
  | none => exact False.elim (hR.emitSend_ne_none key? hemit)
  | some result =>
    obtain ⟨keyOut, msg, epoch, st'⟩ := result
    obtain ⟨hkey, hs, _, _, _, hepoch⟩ :=
      emitSend_fields ecEk ecCt ready st' key? keyOut msg epoch hemit
    have hpout : st'.par = ready.par := by rw [hs]
    subst keyOut
    have hown := partyInv_emit hR key? key? msg epoch n hemit
    have hpeerOut := hpR.peer_emit key? key? msg epoch hemit
    refine ⟨hcoh', hspar', hi', hrem', key?, msg, epoch, st', ho.trans hemit,
      hV, hback, hpout.trans hp, ?_, ?_, ?_, hown, hpeerOut⟩
    · rw [hepoch, ha]
      exact h.tcur_le
    · exact knownPrefix_of_partyInv hown hpeerOut epoch hown.tcur_le
    · intro e key he
      refine ⟨hk e key he, ?_⟩
      intro hagree
      apply keys_compatible hown hpeerOut hagree e key
      simp [recordKey, he]

end oppRkemCKA
