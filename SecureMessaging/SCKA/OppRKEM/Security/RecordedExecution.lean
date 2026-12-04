/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.CompletedExecution
public import SecureMessaging.SCKA.OppRKEM.Security.RecordedReceive

/-!
# Security execution with recorded receives

The primitive chain records every decapsulation result before its ciphertext can be delivered.
The replay game reads those results when receiving. Under the completed-game invariant, every
query has exactly the original replay computation; the replacement therefore preserves the
full adaptive execution's output distribution.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- A deterministic receive query using the partial chain's recorded decapsulation results. -/
def recordedReceiveStep (role : Role) (T : Transcript EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (n : ℕ) (s : ProtocolGameState Par EK DK CT K Sym) :
    Option (ℕ × Option ℕ) × ProtocolGameState Par EK DK CT K Sym :=
  match role with
  | .A => match s.msgB n with
    | none => (none, s)
    | some (msg, sentEpoch) => match recvRecorded T ecEk ecCt s.stA msg with
      | none => (none, { s with correct := false })
      | some (key, epoch, st) =>
        (some (epoch, key.map Prod.fst), recvAUpdate s sentEpoch key epoch st)
  | .B => match s.msgA n with
    | none => (none, s)
    | some (msg, sentEpoch) => match recvRecorded T ecEk ecCt s.stB msg with
      | none => (none, { s with correct := false })
      | some (key, epoch, st) =>
        (some (epoch, key.map Prod.fst), recvBUpdate s sentEpoch key epoch st)

/-- The complete security replay with receive queries reading the recorded receiver keys and
updated public keys from its partial chain. -/
def recordedGameImpl {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp)
  | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n) => fun z =>
      let out := recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1
      pure (out.1, (out.2, z.2))
  | sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n) => fun z =>
      let out := recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1
      pure (out.1, (out.2, z.2))
  | t => completedGameImpl leak hDet ecEk ecCt b t

/-- A's completed-game receive is precisely its recorded receive under the control invariant. -/
theorem completedGame_recvA_recorded {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) (n : ℕ) :
    (completedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z =
      (let out := recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1
       pure (out.1, (out.2, z.2))) := by
  have hc := h.control
  have hrun : ((sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z.1) =
      pure (recordedReceiveStep .A z.2.1.forget.transcript ecEk ecCt n z.1) := by
    rcases hm : z.1.msgB n with _ | ⟨msg, epoch⟩
    · simp [sampledSecurityImpl, oppRkemCKA.sampledCorrectnessImpl,
        oppRkemCKA.sampledOracleRecvA, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, recordedReceiveStep, hm, simulateQ_pure]
    · have hr := recv_eq_recvRecorded hc.partyA hc.partyB hm hCt hc.valid hc.parA
      dsimp only [CompletedGameState.online] at hr
      simp [sampledSecurityImpl, oppRkemCKA.sampledCorrectnessImpl,
        oppRkemCKA.sampledOracleRecvA, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, recordedReceiveStep, hm, recvA, hr, simulateQ_pure]
      rfl
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      ((sampledSecurityImpl leak hDet ecEk ecCt b
        (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z.1)).run z.2 = _
  rw [hrun, simulateQ_pure, StateT.run_pure, map_pure]

/-- The version of `completedGame_recvA_recorded` for B. -/
theorem completedGame_recvB_recorded {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) (n : ℕ) :
    (completedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z =
      (let out := recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1
       pure (out.1, (out.2, z.2))) := by
  have hc := h.control
  have hrun : ((sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z.1) =
      pure (recordedReceiveStep .B z.2.1.forget.transcript ecEk ecCt n z.1) := by
    rcases hm : z.1.msgA n with _ | ⟨msg, epoch⟩
    · simp [sampledSecurityImpl, oppRkemCKA.sampledCorrectnessImpl,
        oppRkemCKA.sampledOracleRecvB, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, recordedReceiveStep, hm, simulateQ_pure]
    · have hr := recv_eq_recvRecorded hc.partyB hc.partyA hm hCt hc.valid hc.parB
      dsimp only [CompletedGameState.online] at hr
      simp [sampledSecurityImpl, oppRkemCKA.sampledCorrectnessImpl,
        oppRkemCKA.sampledOracleRecvB, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, recordedReceiveStep, hm, recvB, hr, simulateQ_pure]
      rfl
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      ((sampledSecurityImpl leak hDet ecEk ecCt b
        (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z.1)).run z.2 = _
  rw [hrun, simulateQ_pure, StateT.run_pure, map_pure]

/-- Reading recorded decapsulation results preserves every query computation from a state
satisfying the control invariant. -/
theorem recordedGame_query_eq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) {budget : ℕ}
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget) :
    (recordedGameImpl leak hDet ecEk ecCt b t).run z =
      (completedGameImpl leak hDet ecEk ecCt b t).run z := by
  rcases t with (((((t | u) | u) | e) | u) | u)
  · rcases t with ((((n | u) | u) | n) | n)
    · rfl
    · cases u; rfl
    · cases u; rfl
    · exact (completedGame_recvA_recorded leak hDet hCt b z h n).symm
    · exact (completedGame_recvB_recorded leak hDet hCt b z h n).symm
  · cases u; rfl
  · cases u; rfl
  · rfl
  · cases u; rfl
  · cases u; rfl

/-- Recorded receives preserve the joint adversary-output and final-state distribution for
any adaptive program respecting the remaining send budget. -/
theorem recordedGame_run_eq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (h : CompletedGameInv rkem leak hDet ik ecEk ecCt z q) :
    (simulateQ (completedGameImpl leak hDet ecEk ecCt b) adv).run z =ᵈ
      (simulateQ (recordedGameImpl leak hDet ecEk ecCt b) adv).run z := by
  have hp := simulateQ_projection_of_queryBound
    (recordedGameImpl leak hDet ecEk ecCt b) (completedGameImpl leak hDet ecEk ecCt b) id
    (CompletedGameInv rkem leak hDet ik ecEk ecCt)
    (fun t => sckaSecuritySpec.isSendQuery t = true)
    (fun t z _ hz _ => by
      simp only [id_eq, Prod.mk.eta, id_map']
      rw [recordedGame_query_eq leak hDet hCt b t z hz.control])
    (completedGame_preserves leak hDet ik ecEk ecCt hEk hCt b) adv q hq z h
  simpa only [id_eq, Prod.mk.eta, id_map'] using hp

omit [DecidableEq K] [SampleableType K] in
/-- Every supported initialized tape is a possible conditional completion of the empty
sampler. This includes the sampled public parameter and bootstrap updated pair. -/
theorem completedFromTape_supported {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tape ∈ support (chainTapeRleak leak .A q)) :
    completedFromTape tape q ∈ support
      (completeSampler leak (initialSamplerState tape.par tape.initial q)) := by
  have hc : completedFromTape tape q ∈ support (initialSampler leak q >>= completeSampler leak) :=
    by rw [initialCompletion_eq_chain, support_map]; exact ⟨tape, ht, rfl⟩
  rw [mem_support_bind_iff] at hc
  obtain ⟨s, _, hc⟩ := hc
  have he := completeSampler_fst leak s (completedFromTape tape q) hc
  rw [← he] at hc
  exact hc

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- A supported full tape initializes the completed-game invariant. -/
theorem completedGameInv_initial {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tape ∈ support (chainTapeRleak leak .A q)) :
    CompletedGameInv rkem leak hDet (tape.par, tape.initial) ecEk ecCt
      (initGameState (initialState .A (tape.par, tape.initial))
        (initialState .B (tape.par, tape.initial)), completedFromTape tape q) q :=
  ⟨samplerGameInv_initial rkem hDet (tape.par, tape.initial) ecEk ecCt q,
    completedFromTape_supported leak q tape ht⟩

/-- The security experiment on a full tape, with receives reading recorded results. -/
def recordedSecurityExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) : ProbComp Bool := do
  let tape ← chainTapeRleak leak .A q
  (simulateQ (recordedGameImpl leak hDet ecEk ecCt b) adv).run'
    (initGameState (initialState .A (tape.par, tape.initial))
      (initialState .B (tape.par, tape.initial)), completedFromTape tape q)

/-- Recorded receives preserve the actual fixed-bit security experiment, including randomized
initialization and all ordinary sends, leaking sends, corruptions, and adaptive challenges. -/
theorem recordedSecurityExp_eq_actual {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    recordedSecurityExp leak hDet ecEk ecCt b adv q =ᵈ
      securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  refine EvalDistEq.trans ?_ (replaySecurityExp_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)
  simp only [recordedSecurityExp, replaySecurityExp, replaySecurityExecution, map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun tape ht => ?_
  have he := recordedGame_run_eq leak hDet (tape.par, tape.initial)
    ecEk ecCt hEk hCt b adv q hq _ (completedGameInv_initial leak hDet ecEk ecCt q tape ht)
  have hm := EvalDistEq.map he.symm Prod.fst
  have hf := simulateQ_mapStateTBase_run_eq_map_flattenStateT completedSamplerFullImpl
    (sampledSecurityImpl leak hDet ecEk ecCt b) adv
    (initGameState (initialState .A (tape.par, tape.initial))
      (initialState .B (tape.par, tape.initial))) (completedFromTape tape q)
  have hf' := EvalDistEq.of_forall_prEvent_eq fun p =>
    congrArg (fun c => Pr{let x ← (fun w => w.1.1) <$> c}[p x]) hf
  simp only [completedGameImpl, securityProgram, StateT.run', Functor.map_map] at hm hf' ⊢
  exact hm.trans hf'.symm

end oppRkemCKA.rleakSampler
