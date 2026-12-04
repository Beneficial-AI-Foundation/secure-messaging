/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler

/-!
# Initialized completion and the pre-sampled chain

Completing the empty sampler gives exactly the canonical coin-retaining chain and one fresh
lookahead pair. An arbitrary adaptive primitive program has the same output distribution
when run online or after completion; this includes programs returning a full protocol state.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Initialize a completed sampler from a full chain tape and its round allowance. -/
def completedFromTape (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (q : ℕ) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (initialSamplerState tape.par tape.initial q, (tape.rounds, tape.lookahead))

/-- Completing randomized sampler initialization is exactly sampling a full canonical chain. -/
theorem initialCompletion_eq_chain {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (q : ℕ) :
    (initialSampler leak q >>= completeSampler leak) =
      (fun tape => completedFromTape tape q) <$> chainTapeRleak leak .A q := by
  simp [initialSampler, completeSampler, initialSamplerState, completeTail_empty,
    chainTapeRleak, completedFromTape, map_eq_bind_pure_comp, bind_assoc]

/-- Completing the sampler before an adaptive primitive program preserves its entire output
law after discarding the primitive sampler's final state. -/
theorem samplerFull_run'_completion {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) {α : Type}
    (oa : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do
      let c ← completeSampler leak s
      (simulateQ completedSamplerFullImpl oa).run' c) =ᵈ
      (simulateQ (samplerFullImpl leak) oa).run' s := by
  have h := EvalDistEq.map (samplerFull_completion leak oa s) Prod.fst
  simp only [map_bind, map_pure] at h
  refine h.trans ?_
  simp only [StateT.run', map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z _ => ?_
  simpa [completeSampler] using OracleComp.EvalDistEq.bind_const _ (pure z.1)

/-- Initialization of the bounded sampler samples the construction's shared initialization. -/
theorem initialSampler_eq_initKeyGen {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (q : ℕ) :
    initialSampler leak q = (do
      let ik ← initKeyGen rkem
      pure (initialSamplerState ik.1 ik.2 q)) := by
  simp [initialSampler, initKeyGen, chainInitial, chainUpdated, ChainRole.other]

end oppRkemCKA.rleakSampler
