/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler.Transcript

/-!
# Sends through the sampler

## Definitions

* The randomized send algorithm `send` calls the RKEM algorithms directly.
* The oracle procedure `sampledSend` queries the RKEM sampler for fresh key pairs and
  encapsulations by epoch.

## Results

Assume deterministic decapsulation and a coherent sampler with at least one round left.
Let both parties satisfy `PartyInv` for the sampler's valid transcript, and let the sender
and sampler use the initial public parameter.

* Each call to `sampledSend` succeeds and completes at most one round. It preserves sampler
  coherence, transcript validity and both party invariants (`sampledSend_preserves`).
* After discarding the sampler state, `sampledSend` has the same distribution as `send`
  (`sampledSend_marginal`).
* The ordinary send `send` never returns `none` (`send_ne_none`).
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Oracle procedure that requests an encapsulation if needed and emits the message. -/
def sampledFinish (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) : OracleComp (samplerSpec EK DK CT K)
      (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  if canEncaps st then
    let some _ := st.res.ekPeer st.res.resEpoch | return none
    let some _ := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let enc ← requestEncaps st.res.resEpoch.toNat
    return enc.bind (emitEncapsulation ecEk ecCt st)
  else
    return emitSend ecEk ecCt none st

/-- Oracle procedure for sending from party state `st` using the RKEM sampler. -/
def sampledSend (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    OracleComp (samplerSpec EK DK CT K)
      (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  if canAdvance st then
    let fresh ← requestFresh (st.res.resEpoch + 2).toNat
    match fresh with
    | none => pure none
    | some keys => sampledFinish ecEk ecCt (installFresh st keys)
  else sampledFinish ecEk ecCt st

/-- If the encapsulation request has the primitive's output distribution, so does the complete
encapsulation and emission stage after forgetting sampler state. -/
theorem sampledFinish_marginal {S : Type} (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (impl : QueryImpl (samplerSpec EK DK CT K) (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S)
    (henc : ∀ ek dk, canEncaps st = true → st.res.ekPeer st.res.resEpoch = some ek →
      st.req.dk.lookup (st.res.resEpoch + 1) = some dk →
      Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
        some <$> role.encaps rkem st.par ek dk) :
    Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st)).run s =ᵈ
      ordinaryFinish role rkem ecEk ecCt st := by
  unfold sampledFinish ordinaryFinish
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true]
    cases hek : st.res.ekPeer st.res.resEpoch with
    | none => simp [simulateQ_pure, StateT.run_pure]
    | some ek =>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
      | none => simp [simulateQ_pure, StateT.run_pure]
      | some dk =>
        have h := henc ek dk hc hek hdk
        simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          map_bind, map_pure]
        have heq : (do
            let x ← (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s
            pure (x.1.bind (emitEncapsulation ecEk ecCt st))) =
            (fun x => x.bind (emitEncapsulation ecEk ecCt st)) <$>
              (Prod.fst <$> (simulateQ impl (requestEncaps st.res.resEpoch.toNat)).run s) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rw [heq]
        refine (h.map _).trans ?_
        simp [map_eq_bind_pure_comp, bind_assoc]
  · simp [hc, simulateQ_pure, StateT.run_pure]

/-- Exact fresh-request sampling and matching continuation distributions imply the ordinary
send distribution after forgetting the sampler state. -/
theorem sampledSend_marginal_of_callbacks {S : Type} (role : Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (impl : QueryImpl (samplerSpec EK DK CT K) (StateT S ProbComp))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : S) (freshState : EK × DK → S)
    (hgen : canAdvance st = true →
      (simulateQ impl (requestFresh (st.res.resEpoch + 2).toNat)).run s = (do
        let fresh ← role.keygen rkem st.par
        pure (some fresh, freshState fresh)))
    (hfinishFresh : canAdvance st = true → ∀ fresh ∈ support (role.keygen rkem st.par),
      Prod.fst <$> (simulateQ impl
        (sampledFinish ecEk ecCt (installFresh st fresh))).run (freshState fresh) =ᵈ
        ordinaryFinish role rkem ecEk ecCt (installFresh st fresh))
    (hfinishOld : canAdvance st = false →
      Prod.fst <$> (simulateQ impl (sampledFinish ecEk ecCt st)).run s =ᵈ
        ordinaryFinish role rkem ecEk ecCt st) :
    Prod.fst <$> (simulateQ impl (sampledSend ecEk ecCt st)).run s =ᵈ
      send role rkem ecEk ecCt st := by
  unfold sampledSend
  rw [send_staged]
  by_cases hc : canAdvance st = true
  · simp only [hc, ite_true, simulateQ_bind, StateT.run_bind]
    rw [hgen hc]
    simp only [bind_assoc, pure_bind, map_bind]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ (hfinishFresh hc)
  · have hf : canAdvance st = false := Bool.eq_false_iff.mpr hc
    simpa only [hf, Bool.false_eq_true, ite_false] using hfinishOld hf

/-! ## The protocol invariant -/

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
    s'.Coherent ∧ s'.par = s.par ∧ s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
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
    have hr' : round ∈ support (roundWithFresh rkem role ik.1 s.peer fresh) := by
      rw [hrole, ← hspar]
      exact hr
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
      · rw [(responder_eq_iff _ _).mpr h.res_parity, hrfresh]
        exact hrenc
      · rw [(responder_eq_iff _ _).mpr h.res_parity, hrfresh]
        exact hrdec
    refine ⟨hcoh.advance round hcurrent', rfl, le_rfl,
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
    exact ⟨hcoh, rfl, Nat.sub_le _ _, st, none, hvalid, h, hpeer, id,
      hpar, rfl, by simp, rfl⟩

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
    s'.Coherent ∧ s'.par = s.par ∧ s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
      s'.transcript.Valid rkem hDet ik ∧
      PartyInv role ecEk ecCt s'.transcript ready peer msgs (recordKey keys key?) tcur ∧
      PartyInv role.peer ecEk ecCt s'.transcript peer ready peerMsgs peerKeys peerTcur ∧
      (s'.transcript.Agrees → s.transcript.Agrees) ∧ ready.par = ik.1 ∧
      ready.ack = st.ack ∧
      (∀ e key, key? = some (e, key) → keys e = none) ∧
      out = emitSend ecEk ecCt key? ready := by
  have finishFresh : ∀ (fresh : EK × DK) (u : SamplerState Par EK DK CT K),
      fresh ∈ support (role.keygen rkem st.par) → canAdvance st = true →
      u.Coherent → u.par = s.par → u.remaining = s.remaining →
      u.transcript = s.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh →
      (out, s') ∈ support ((simulateQ (samplerImpl rkem)
        (sampledFinish ecEk ecCt (installFresh st fresh))).run u) →
      s'.Coherent ∧ s'.par = s.par ∧ s.remaining - 1 ≤ s'.remaining ∧ ∃ ready key?,
        s'.transcript.Valid rkem hDet ik ∧
        PartyInv role ecEk ecCt s'.transcript ready peer msgs (recordKey keys key?) tcur ∧
        PartyInv role.peer ecEk ecCt s'.transcript peer ready peerMsgs peerKeys peerTcur ∧
        (s'.transcript.Agrees → s.transcript.Agrees) ∧ ready.par = ik.1 ∧
        ready.ack = st.ack ∧
        (∀ e key, key? = some (e, key) → keys e = none) ∧
        out = emitSend ecEk ecCt key? ready := by
    intro fresh u hsample hc hu hup hur hut hout'
    obtain ⟨hV, hF, hpF⟩ := fresh_supported hvalid h hpeer hpar hc fresh hsample
    rw [← hut] at hV hF hpF
    obtain ⟨hc', hp', hr', ready, key?, hV', hF', hpF', hb', hpar', ha', hk', ho'⟩ :=
      sampledFinish_steps hu hV hF hpF hpar (hup.trans hspar)
        (by rw [hur]; exact hrem) out hout'
    refine ⟨hc', hp'.trans hup, by simpa only [hur] using hr',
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
        rfl rfl _ hout'
      · rw [hrole, hpar, ← hspar]
        exact hsample
      · rw [s.transcript_current fresh]
        congr 1
        omega
    · have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 2 := by omega
      rw [heNat, requestFresh_run_next rkem s hrem] at hout
      simp only [hnext, pendingFresh, bind_assoc, pure_bind, mem_support_bind_iff] at hout
      obtain ⟨fresh, hsample, hout'⟩ := hout
      apply finishFresh fresh { s with next := some fresh } _ hc (hcoh.next fresh)
        rfl rfl _ hout'
      · rw [hrole, hpar, ← hspar]
        exact hsample
      · rw [s.transcript_next fresh]
        congr 1
        omega
  · simp only [hc, Bool.false_eq_true, ite_false] at hout
    exact sampledFinish_steps hcoh hvalid h hpeer hpar hspar hrem out hout

/-- With a round available, a sampled send succeeds and preserves both party invariants
for the resulting transcript. The sender knows all keys through the reported epoch. -/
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
    s'.Coherent ∧ s'.par = s.par ∧ s.remaining - 1 ≤ s'.remaining ∧ ∃ key? msg epoch st',
      out = some (key?, msg, epoch, st') ∧
      s'.transcript.Valid rkem hDet ik ∧
      (s'.transcript.Agrees → s.transcript.Agrees) ∧ st'.par = ik.1 ∧ tcur ≤ epoch ∧
      SCKAScheme.knownPrefix (recordKey keys key?) epoch = true ∧
      (∀ e key, key? = some (e, key) → keys e = none ∧
        (s'.transcript.Agrees → peerKeys e = none ∨ peerKeys e = some key)) ∧
      PartyInv role ecEk ecCt s'.transcript st' peer
        (Function.update msgs n (some (msg, epoch))) (recordKey keys key?) epoch ∧
      PartyInv role.peer ecEk ecCt s'.transcript peer st' peerMsgs peerKeys peerTcur := by
  obtain ⟨hcoh', hspar', hrem', ready, key?, hV, hR, hpR, hback, hp, ha, hk, ho⟩ :=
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
    refine ⟨hcoh', hspar', hrem', key?, msg, epoch, st', ho.trans hemit,
      hV, hback, hpout.trans hp, ?_, ?_, ?_, hown, hpeerOut⟩
    · rw [hepoch, ha]
      exact h.tcur_le
    · exact knownPrefix_of_partyInv hown hpeerOut epoch hown.tcur_le
    · intro e key he
      refine ⟨hk e key he, ?_⟩
      intro hagree
      apply keys_compatible hown hpeerOut hagree e key
      simp [recordKey, he]

/-! ## The distribution of a sampled send -/

/-- At an enabled encapsulation, the indexed request has exactly the ordinary primitive's
visible output distribution. -/
theorem requestEncaps_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0)
    (hcan : canEncaps st = true) (ek : EK) (dk : DK)
    (hek : st.res.ekPeer st.res.resEpoch = some ek)
    (hdk : st.req.dk.lookup (st.res.resEpoch + 1) = some dk) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (requestEncaps st.res.resEpoch.toNat)).run s =ᵈ
      some <$> role.encaps rkem st.par ek dk := by
  obtain ⟨hrole, fresh, hcurrent, hek', hdk'⟩ :=
    h.canEncaps_sampler_inputs hcoh hvalid hcan
  have he := h.canEncaps_epoch hcan
  have heN : st.res.resEpoch.toNat = s.history.length + 1 := by omega
  have hekeq : ek = s.peer.1 := Option.some.inj (hek.symm.trans hek')
  have hdkeq : dk = fresh.2 := Option.some.inj (hdk.symm.trans hdk')
  rw [heN, requestEncaps_run_current rkem s fresh hrem hcurrent]
  have hm := roundWithFresh_encaps_marginal rkem s.role s.par s.peer fresh
  simpa [map_eq_bind_pure_comp, bind_assoc, hpar, hekeq, hdkeq, hrole] using hm.map some

/-- The full encapsulation and emission stage has the ordinary send-stage marginal under the
protocol and sampler invariants. -/
theorem sampledFinish_marginal_of_inv
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs : ℕ → Option (Message Sym × ℕ)} {keys : ℕ → Option K} {tcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpar : st.par = s.par) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (sampledFinish ecEk ecCt st)).run s =ᵈ
      ordinaryFinish role rkem ecEk ecCt st :=
  sampledFinish_marginal role rkem (samplerImpl rkem) ecEk ecCt st s
    (fun ek dk hc hek hdk => requestEncaps_marginal_of_inv hcoh hvalid h hpar hrem hc ek dk hek hdk)

/-- Indexed sampling has exactly the ordinary send distribution when the sampler and both
protocol states represent the same valid transcript and a round remains available. -/
theorem sampledSend_marginal
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0) :
    Prod.fst <$> (simulateQ (samplerImpl rkem)
      (sampledSend ecEk ecCt st)).run s =ᵈ
      send role rkem ecEk ecCt st := by
  have finishFresh : ∀ (fresh : EK × DK) (u : SamplerState Par EK DK CT K),
      fresh ∈ support (role.keygen rkem st.par) → canAdvance st = true →
      u.Coherent → u.par = s.par → u.remaining = s.remaining →
      u.transcript = s.transcript.setKeypair (st.res.resEpoch + 2 + 1) fresh →
      Prod.fst <$> (simulateQ (samplerImpl rkem)
        (sampledFinish ecEk ecCt (installFresh st fresh))).run u =ᵈ
        ordinaryFinish role rkem ecEk ecCt (installFresh st fresh) := by
    intro fresh u hsample hc hu hup hur hut
    obtain ⟨hV, hF, _⟩ := fresh_supported hvalid h hpeer hpar hc fresh hsample
    rw [← hut] at hV hF
    exact sampledFinish_marginal_of_inv hu hV hF
      (hpar.trans (hup.trans hspar).symm) (by rw [hur]; exact hrem)
  have finishOld := sampledFinish_marginal_of_inv hcoh hvalid h
    (hpar.trans hspar.symm) hrem
  by_cases hc : canAdvance st = true
  · rcases h.canAdvance_sampler_route hcoh hpeer hc with
      ⟨he, hrole, hcurrent⟩ | ⟨he, hrole, hnext⟩
    · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
        ecEk ecCt st s (fun fresh => { s with current := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 1 := by omega
        rw [heNat, requestFresh_run_current rkem s, hcurrent]
        simp only [pendingFresh, hrole, hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with current := some fresh } hsample hc
          (hcoh.current fresh) rfl rfl
        rw [s.transcript_current fresh]
        congr 1
        omega
      · exact fun _ => finishOld
    · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
        ecEk ecCt st s (fun fresh => { s with next := some fresh })
      · intro _
        have heNat : (st.res.resEpoch + 2).toNat = s.history.length + 2 := by omega
        rw [heNat, requestFresh_run_next rkem s hrem, hnext]
        simp only [pendingFresh, hrole, hpar, hspar]
      · intro _ fresh hsample
        apply finishFresh fresh { s with next := some fresh } hsample hc
          (hcoh.next fresh) rfl rfl
        rw [s.transcript_next fresh]
        congr 1
        omega
      · exact fun _ => finishOld
  · apply sampledSend_marginal_of_callbacks role rkem (samplerImpl rkem)
      ecEk ecCt st s (fun _ => s)
    · exact fun hcan => (hc hcan).elim
    · exact fun hcan => (hc hcan).elim
    · exact fun _ => finishOld

/-- If the sampler and both parties agree on a valid transcript and a round remains
available, the ordinary send succeeds. -/
theorem send_ne_none
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {role : Role}
    {ecEk : ErasureCodePayload EK Sym} {ecCt : ErasureCodePayload CT Sym}
    {s : SamplerState Par EK DK CT K} {st peer : State Par EK DK CT Sym}
    {msgs peerMsgs : ℕ → Option (Message Sym × ℕ)}
    {keys peerKeys : ℕ → Option K} {tcur peerTcur : ℕ}
    (hcoh : s.Coherent) (hvalid : s.transcript.Valid rkem hDet ik)
    (h : PartyInv role ecEk ecCt s.transcript st peer msgs keys tcur)
    (hpeer : PartyInv role.peer ecEk ecCt s.transcript peer st peerMsgs peerKeys peerTcur)
    (hpar : st.par = ik.1) (hspar : s.par = ik.1) (hrem : s.remaining ≠ 0) :
    none ∉ support (send role rkem ecEk ecCt st) := by
  intro hnone
  rw [← support_eq_of_evalDistEq (sampledSend_marginal hcoh hvalid h hpeer hpar hspar hrem),
    support_map] at hnone
  obtain ⟨⟨out, s'⟩, hz, hout⟩ := hnone
  obtain ⟨-, -, -, key?, msg, epoch, st', hsome, -⟩ :=
    sampledSend_preserves hcoh hvalid h hpeer hpar hspar hrem 0 out hz
  have hout' : out = none := hout
  rw [hsome] at hout'
  cases hout'

end oppRkemCKA
