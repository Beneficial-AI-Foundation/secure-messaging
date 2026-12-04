/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Replay

/-!
# Invariants during pre-sampled security executions

The completed-chain interpreter preserves the same protocol invariant as online sampling.
Its state also records a possible conditional completion of the current partial chain.
Completing before or after a security query preserves the joint reply and completed state.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- The protocol game paired with a completed primitive sampler. -/
abbrev CompletedGameState (Par EK DK CT K Sym RKey REnc : Type) :=
  ProtocolGameState Par EK DK CT K Sym × CompletedSamplerState Par EK DK CT K RKey REnc

/-- The partial game state obtained by forgetting the unrequested sampled suffix. -/
def CompletedGameState.online (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    SamplerGameState Par EK DK CT K Sym RKey REnc := (z.1, z.2.1)

/-- Sample the unrequested suffix while retaining the protocol game state. -/
def completeGame {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    ProbComp (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :=
  (fun c => (z.1, c)) <$> completeSampler leak z.2

/-- The complete security query interface read from a pre-sampled primitive chain. -/
def completedGameImpl {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl (securitySpec leak Sym)
      (StateT (CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) ProbComp) :=
  (completedSamplerFullImpl.mapStateTBase
    (sampledSecurityImpl leak hDet ecEk ecCt b)).flattenStateT

/-- Conditional completion leaves the already sampled partial chain unchanged. -/
theorem completeSampler_fst {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (c : CompletedSamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hc : c ∈ support (completeSampler leak s)) : c.1 = s := by
  simp only [completeSampler, mem_support_bind_iff, mem_support_pure_iff] at hc
  obtain ⟨suffix, _, rfl⟩ := hc
  rfl

/-- Completing a security game leaves its protocol state and partial chain unchanged. -/
theorem completeGame_online {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (c : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hc : c ∈ support (completeGame leak z)) : c.online = z := by
  rw [completeGame, support_map] at hc
  obtain ⟨sampler, hs, rfl⟩ := hc
  exact congrArg (fun s => (z.1, s)) (completeSampler_fst leak z.2 sampler hs)

/-- One security query commutes with conditional completion of the entire primitive chain. -/
theorem completedGame_completion_step {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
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

/-- The completed game invariant retains both protocol control and a possible unobserved
suffix conditional on its current partial chain. -/
structure CompletedGameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (budget : ℕ) : Prop where
  /-- The protocol and partial sampler obey the ordinary control invariant. -/
  control : SamplerGameInv rkem hDet ik ecEk ecCt z.online budget
  /-- The suffix is a possible conditional completion of that partial sampler. -/
  completion : z.2 ∈ support (completeSampler leak z.2.1)

/-- Every completed security successor projects to a possible online successor and retains a
possible conditional completion of that successor. -/
theorem completedGame_support_step {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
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
  have hs := OracleComp.support_eq_of_evalDistEq (spec := unifSpec) heq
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

/-- A permitted query preserves the completed-game invariant with the same send accounting
as the actual game. -/
theorem completedGame_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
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
