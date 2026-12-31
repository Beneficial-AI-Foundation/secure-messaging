/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler.Game
public import ToVCVio.OracleComp.SimSemantics.StateT.QueryBoundProjection

/-!
# Sampling and replay of Opp-RKEM-CKA security queries

This module defines two implementations of the security experiment.

* `sampledSecurityExecution` generates the RKEM rounds as the adversary requests sends.
* `replaySecurityExecution` samples the RKEM rounds and their coins in advance.

Assume deterministic decapsulation and correct erasure codes. For either challenge bit
and at most `q` ordinary and leaking sends combined, sampling and replay preserve the
distribution of the adversary's output (`sampledSecurityExecution_state_eq_actual`,
`replaySecurityExp_eq_actual`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

section Online

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
  (hDet : rkem.DeterministicDecaps)

/-- Each permitted security query preserves `SamplerGameInv`. Only sends decrease the budget. -/
private theorem samplerGame_preserves (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬sckaSecuritySpec.isSendQuery t = true ∨ 0 < budget)
    (w : (securitySpec leak Sym).Range t ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((samplerGameImpl leak hDet ecEk ecCt b t).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if sckaSecuritySpec.isSendQuery t = true then budget - 1 else budget) := by
  rcases t with (((((t | u) | u) | e) | u) | u)
  · change ¬sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true ∨
        0 < budget at hcan
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)] at hcan
    change SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true
        then budget - 1 else budget)
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)]
    exact samplerGame_base_preserves leak hDet ik ecEk ecCt hEk hCt b t z budget h hcan w hw
  · cases u
    exact samplerGame_leak_preserves leak hDet h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) .A w hw
  · cases u
    exact samplerGame_leak_preserves leak hDet h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) .B w hw
  · exact samplerGame_bookkeeping_preserves leak hDet b (.challenge e) h w hw
  · cases u
    exact samplerGame_bookkeeping_preserves leak hDet b .corruptA h w hw
  · cases u
    exact samplerGame_bookkeeping_preserves leak hDet b .corruptB h w hw

/-- For a query within budget, the sampler preserves the joint distribution of the reply
and the protocol game state. -/
private theorem samplerGame_projection (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬sckaSecuritySpec.isSendQuery t = true ∨ 0 < budget) :
    (fun w => (w.1, w.2.1)) <$> (samplerGameImpl leak hDet ecEk ecCt b t).run z =ᵈ
      (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t).run z.1 := by
  rcases t with (((((t | u) | u) | e) | u) | u)
  · change ¬sckaSecuritySpec.isSendQuery (sckaSecuritySpec.OCorrectness t) = true ∨
        0 < budget at hcan
    rw [sckaSecuritySpec.isSendQuery_OCorrectness (Rho := Message Sym)] at hcan
    exact samplerGame_base_projection leak hDet ik ecEk ecCt b t z budget h hcan
  · cases u
    exact samplerGame_leak_projection leak hDet h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) .A
  · cases u
    exact samplerGame_leak_projection leak hDet h
      (hcan.resolve_left (by simp [sckaSecuritySpec.isSendQuery])) .B
  · exact (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b (.challenge e) z).symm ▸
      EvalDistEq.refl _
  · cases u
    exact (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b .corruptA z).symm ▸
      EvalDistEq.refl _
  · cases u
    exact (samplerGame_bookkeeping_projection leak hDet ecEk ecCt b .corruptB z).symm ▸
      EvalDistEq.refl _

/-- For a fixed initial key and an adversary within budget, the sampler preserves the joint
distribution of the adversary's output and the final game state. -/
private theorem samplerGame_run_projection (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    (fun w => (w.1, w.2.1)) <$>
      (simulateQ (samplerGameImpl leak hDet ecEk ecCt b) adv).run
        (initGameState (initA ik) (initB ik),
          initialSamplerState ik.1 ik.2 q) =ᵈ
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initA ik) (initB ik)) :=
  simulateQ_projection_of_queryBound _ _ Prod.fst
    (SamplerGameInv rkem hDet ik ecEk ecCt) (fun t => sckaSecuritySpec.isSendQuery t = true)
    (samplerGame_projection leak hDet ik ecEk ecCt b)
    (samplerGame_preserves leak hDet ik ecEk ecCt hEk hCt b)
    adv q hq _ (samplerGameInv_initial rkem hDet ik ecEk ecCt q)

variable (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Run the security game jointly with its primitive sampler, including randomized setup. -/
def sampledSecurityExecution
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) :
    ProbComp (Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) := do
  let ik ← initKeyGen rkem
  (simulateQ (samplerGameImpl leak hDet ecEk ecCt b) adv).run
    (initGameState (initA ik) (initB ik),
      initialSamplerState ik.1 ik.2 q)

/-- Discarding the sampler preserves the joint distribution of the adversary's output and
the final game state, including its correctness flag. -/
theorem sampledSecurityExecution_state_eq_actual
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    (fun z => (z.1, z.2.1)) <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      (do
        let ik ← initKeyGen rkem
        (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
          adv).run (initGameState (initA ik) (initB ik))) := by
  simp only [sampledSecurityExecution, map_bind]
  exact EvalDistEq.bind_right _ fun ik =>
    samplerGame_run_projection leak hDet ik ecEk ecCt hEk hCt b adv q hq

/-- The sampled and actual fixed-bit security experiments have identical output distributions. -/
private theorem sampledSecurityExecution_eq_actual
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Prod.fst <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      indExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  have hp := (sampledSecurityExecution_state_eq_actual leak hDet ecEk ecCt hEk hCt
    b adv q hq).map Prod.fst
  simpa only [indExpFixedBit, scheme, pure_bind, map_bind, Functor.map_map, bind_pure_comp] using hp

/-- The joint invariant holds after every possible bounded adaptive security execution. -/
theorem sampledSecurityExecution_invariant
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (z : Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : z ∈ support (sampledSecurityExecution leak hDet ecEk ecCt b adv q)) :
    ∃ ik budget, SamplerGameInv rkem hDet ik ecEk ecCt z.2 budget := by
  rw [sampledSecurityExecution, mem_support_bind_iff] at hz
  obtain ⟨ik, _, hz⟩ := hz
  obtain ⟨budget, hb⟩ := simulateQ_preserves_of_queryBound _
    (SamplerGameInv rkem hDet ik ecEk ecCt) (fun t => sckaSecuritySpec.isSendQuery t = true)
    (samplerGame_preserves leak hDet ik ecEk ecCt hEk hCt b)
    adv q hq _ (samplerGameInv_initial rkem hDet ik ecEk ecCt q) z hz
  exact ⟨ik, budget, hb⟩

/-! ## Replay -/

section Replay

variable (b : Bool) (adv : SecurityAdversary leak Sym)

/-- The security game over RKEM sampler queries, returning the adversary's output and
the final game state. -/
def securityProgram (ik : InitKey Par EK DK) :
    OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
      (Bool × ProtocolGameState Par EK DK CT K Sym) :=
  (simulateQ (sampledSecurityImpl leak hDet ecEk ecCt b) adv).run
    (initGameState (initA ik) (initB ik))

/-- Running `securityProgram` on the online sampler gives `sampledSecurityExecution`. -/
theorem sampledSecurityExecution_eq_program (q : ℕ) :
    sampledSecurityExecution leak hDet ecEk ecCt b adv q =
      (fun w => (w.1.1, (w.1.2, w.2))) <$> (do
        let s ← initialSampler leak q
        (simulateQ (samplerFullImpl leak)
          (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial))).run s) := by
  rw [sampledSecurityExecution, initialSampler_eq_initKeyGen]
  simp only [bind_assoc, pure_bind, map_bind]
  apply bind_congr
  intro ik
  rw [securityProgram, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map, samplerGameImpl, initialSamplerState, Prod.mk.eta, id_map']

/-- Execute the indexed security program using a pre-sampled chain and one lookahead pair. -/
def replaySecurityExecution (q : ℕ) :
    ProbComp (Bool × ProtocolGameState Par EK DK CT K Sym) := do
  let tape ← chainTapeRleak leak .A q
  (simulateQ completedSamplerFullImpl
    (securityProgram leak hDet ecEk ecCt b adv (tape.par, tape.initial))).run'
      (completedFromTape tape q)

/-- Sampling the chain in advance preserves the joint distribution of the adversary's output
and the final game state, even for queries chosen after observing leaked coins. -/
private theorem replaySecurityExecution_eq_sampled (q : ℕ) :
    replaySecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      (fun w => (w.1, w.2.1)) <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q := by
  rw [sampledSecurityExecution_eq_program]
  simp only [Functor.map_map, map_bind]
  calc
    _ = (do
      let c ← initialSampler leak q >>= completeSampler leak
      (simulateQ completedSamplerFullImpl
        (securityProgram leak hDet ecEk ecCt b adv (c.1.par, c.1.initial))).run' c) := by
          rw [initialCompletion_eq_chain]
          simp [replaySecurityExecution, completedFromTape, initialSamplerState]
    _ = (do
      let s ← initialSampler leak q
      let c ← completeSampler leak s
      (simulateQ completedSamplerFullImpl
        (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial))).run' c) := by
          simp [completeSampler, bind_assoc]
    _ =ᵈ _ := by
      refine EvalDistEq.bind_right _ fun s => ?_
      exact samplerFull_run'_completion leak
        (securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial)) s

/-- The adversary's output from replay on the full chain. -/
def replaySecurityExp (q : ℕ) : ProbComp Bool :=
  Prod.fst <$> replaySecurityExecution leak hDet ecEk ecCt b adv q

end Replay

/-- For any adversary making at most `q` ordinary and leaking sends combined, replay on a
chain of `q` rounds preserves the output distribution of the fixed-bit security experiment. -/
theorem replaySecurityExp_eq_actual
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    replaySecurityExp leak hDet ecEk ecCt b adv q =ᵈ
      indExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure := by
  have h := EvalDistEq.map
    (replaySecurityExecution_eq_sampled leak hDet ecEk ecCt b adv q) Prod.fst
  simp only [Functor.map_map] at h
  exact h.trans (sampledSecurityExecution_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)

end Online

/-! ## Invariant for the completed game -/

/-- The protocol game paired with a completed primitive sampler. -/
abbrev CompletedGameState (Par EK DK CT K Sym RKey REnc : Type) :=
  ProtocolGameState Par EK DK CT K Sym × CompletedSamplerState Par EK DK CT K RKey REnc

/-- The partial game state obtained by forgetting the unrequested sampled suffix. -/
def CompletedGameState.online (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    SamplerGameState Par EK DK CT K Sym RKey REnc := (z.1, z.2.1)

variable {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)

/-- Sample the unrequested suffix while retaining the protocol game state. -/
def completeGame
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    ProbComp (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :=
  (fun c => (z.1, c)) <$> completeSampler leak z.2

/-- The complete security query interface read from a pre-sampled primitive chain. -/
def completedGameImpl [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  (completedSamplerFullImpl.mapStateTBase
    (sampledSecurityImpl leak hDet ecEk ecCt b)).flattenStateT

/-- Conditional completion leaves the already sampled partial chain unchanged. -/
theorem completeSampler_fst
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (c : CompletedSamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hc : c ∈ support (completeSampler leak s)) : c.1 = s := by
  simp only [completeSampler, mem_support_bind_iff, mem_support_pure_iff] at hc
  obtain ⟨suffix, _, rfl⟩ := hc
  rfl

/-- Completing a security game leaves its protocol state and partial chain unchanged. -/
private theorem completeGame_online
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (c : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hc : c ∈ support (completeGame leak z)) : c.online = z := by
  rw [completeGame, support_map] at hc
  obtain ⟨sampler, hs, rfl⟩ := hc
  exact congrArg (fun s => (z.1, s)) (completeSampler_fst leak z.2 sampler hs)

/-- One security query commutes with conditional completion of the entire primitive chain. -/
private theorem completedGame_completion_step [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : (securitySpec leak Sym).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (do
      let c ← completeGame leak z
      (completedGameImpl leak hDet ecEk ecCt b t).run c) =ᵈ
      (do
        let w ← (samplerGameImpl leak hDet ecEk ecCt b t).run z
        let c ← completeGame leak w.2
        pure (w.1, c)) := by
  have h := EvalDistEq.map
    (samplerFull_completion leak ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1) z.2)
    (fun w => (w.1.1, (w.1.2, w.2)))
  simp only [map_bind, bind_pure_comp, Functor.map_map] at h
  simp only [completeGame, bind_map_left, samplerGameImpl_run, bind_pure_comp, Functor.map_map]
  exact h

/-- The game state and the recorded rounds satisfy `SamplerGameInv`, and the remaining
rounds form a possible completion. -/
structure CompletedGameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (budget : ℕ) : Prop where
  /-- The protocol and partial sampler obey the ordinary control invariant. -/
  control : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget
  /-- The suffix is a possible conditional completion of that partial sampler. -/
  completion : z.2 ∈ support (completeSampler leak z.2.1)

/-- After a query, the updated sampler state is a possible completion of a state
reachable by the same query on the online sampler. -/
private theorem completedGame_support_step [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hc : z.2 ∈ support (completeSampler leak z.2.1))
    (w : (securitySpec leak Sym).Range t ×
      CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((completedGameImpl leak hDet ecEk ecCt b t).run z)) :
    (w.1, w.2.online) ∈ support ((samplerGameImpl leak hDet ecEk ecCt b t).run z.online) ∧
      w.2.2 ∈ support (completeSampler leak w.2.2.1) := by
  have hz : z ∈ support (completeGame leak z.online) := by
    rw [completeGame, support_map]
    exact ⟨z.2, hc, rfl⟩
  have hm := (mem_support_bind_iff _ _ _).mpr ⟨z, hz, hw⟩
  have heq := completedGame_completion_step leak hDet ecEk ecCt b t z.online
  have hs := OracleComp.support_eq_of_evalDistEq heq
  rw [hs, mem_support_bind_iff] at hm
  obtain ⟨v, hv, hm⟩ := hm
  rw [mem_support_bind_iff] at hm
  obtain ⟨c, hc', hw'⟩ := hm
  have he := (mem_support_pure_iff _ _).mp hw'
  subst w
  have hproj := completeGame_online leak v.2 c hc'
  refine ⟨?_, ?_⟩
  · simpa only [hproj, Prod.mk.eta] using hv
  · rw [completeGame, support_map] at hc'
    obtain ⟨sampler, hsampler, rfl⟩ := hc'
    rw [completeSampler_fst leak v.2.2 sampler hsampler]
    exact hsampler

/-- Every permitted query preserves `CompletedGameInv`. Only sends decrease the budget. -/
theorem completedGame_preserves [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : CompletedGameInv rkem leak hDet ik ecEk ecCt z budget)
    (hcan : ¬sckaSecuritySpec.isSendQuery t = true ∨ 0 < budget)
    (w : (securitySpec leak Sym).Range t ×
      CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((completedGameImpl leak hDet ecEk ecCt b t).run z)) :
    CompletedGameInv rkem leak hDet ik ecEk ecCt w.2
      (if sckaSecuritySpec.isSendQuery t = true then budget - 1 else budget) := by
  obtain ⟨ho, hc⟩ := completedGame_support_step leak hDet ecEk ecCt b t z h.completion w hw
  exact ⟨samplerGame_preserves leak hDet ik ecEk ecCt hEk hCt b t z.online budget
    h.control hcan _ ho, hc⟩

end oppRkemCKA.rleakSampler
