/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerGame

/-!
# Ordinary queries in the security sampler game

Discarding the sampler's coins projects each ordinary query jointly to the correctness
sampler game. Its existing budget-indexed preservation and protocol projection results
therefore apply to these queries, even when previous security queries revealed coins.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- An ordinary security query projects to the correctness sampler jointly in its reply,
protocol state, and partial chain. -/
theorem samplerGame_base_forget {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (fun w => (w.1, (w.2.1, w.2.2.forget))) <$>
      (samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z =
        (oppRkemCKA.samplerGameImpl rkem hDet ecEk ecCt t).run (z.1, z.2.forget) := by
  rw [samplerGameImpl_run, oppRkemCKA.samplerGameImpl_run]
  have h := congrArg
    (fun p => (fun w => (w.1.1, (w.1.2, w.2))) <$> p)
    (simulateQ_forget leak ((oppRkemCKA.sampledCorrectnessImpl rkem hDet ecEk ecCt t).run z.1)
      z.2)
  simp only [Functor.map_map, sampledSecurityImpl, QueryImpl.add_apply_inl,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk] at h ⊢
  exact h

/-- An allowed ordinary query preserves the security sampler invariant with its send cost. -/
theorem samplerGame_base_preserves {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬SCKAScheme.isSendQuery t = true ∨ 0 < budget)
    (w : (sckaCorrectnessSpec (Message Sym)).Range t ×
      SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support
      ((samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z)) :
    SamplerGameInv rkem hDet ik ecEk ecCt w.2
      (if SCKAScheme.isSendQuery t = true then budget - 1 else budget) := by
  have hp : (w.1, (w.2.1, w.2.2.forget)) ∈ support
      ((oppRkemCKA.samplerGameImpl rkem hDet ecEk ecCt t).run (z.1, z.2.forget)) := by
    rw [← samplerGame_base_forget leak hDet ecEk ecCt b t z, support_map]
    exact Set.mem_image_of_mem _ hw
  exact oppRkemCKA.samplerGame_preserves rkem hDet ik ecEk ecCt hEk hCt leak t
    (z.1, z.2.forget) budget h hcan _ hp

/-- An allowed ordinary query projects from the security sampler to its actual protocol
operation, preserving the joint reply and protocol state. -/
theorem samplerGame_base_projection {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (t : (sckaCorrectnessSpec (Message Sym)).Domain)
    (z : SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) (budget : ℕ)
    (h : SamplerGameInv rkem hDet ik ecEk ecCt z budget)
    (hcan : ¬SCKAScheme.isSendQuery t = true ∨ 0 < budget) :
    (fun w => (w.1, w.2.1)) <$>
      (samplerGameImpl leak hDet ecEk ecCt b (sckaSecuritySpec.OCorrectness t)).run z =ᵈ
        (sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak) t).run z.1 := by
  have hp := oppRkemCKA.samplerGame_projection rkem hDet ik ecEk ecCt leak t
    (z.1, z.2.forget) budget h hcan
  rw [← samplerGame_base_forget leak hDet ecEk ecCt b t z] at hp
  rcases t with ((((n | u) | u) | n) | n) <;>
    simpa only [Functor.map_map, sampledSecurityImpl, QueryImpl.add_apply_inl,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk] using hp

end oppRkemCKA.rleakSampler
