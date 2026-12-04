/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SamplerProjection

/-!
# Disagreement probability with adaptively revealed primitive coins

Completing the chain before any adaptive primitive program bounds disagreements in its
observed prefix by disagreements in the full chain. Retaining and revealing primitive coins
therefore preserves the bound `q * δcorr + (q - 1) * δdist`, including randomized setup.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme ENNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Whether an online sampler's completed history contains a disagreement. -/
def SamplerState.bad [DecidableEq K] (s : SamplerState Par EK DK CT K RKey REnc) : Bool :=
  s.forget.bad

/-- A disagreement in the completed history is also a disagreement in every full completion. -/
theorem completedSampler_bad_of_history [DecidableEq K]
    (s : CompletedSamplerState Par EK DK CT K RKey REnc) (h : s.1.bad = true) :
    s.tape.forget.bad = true := by
  change (s.1.history.map ChainRoundRleak.toChainRound).any ChainRound.bad = true at h
  change ((s.1.history ++ s.2.1).map ChainRoundRleak.toChainRound).any ChainRound.bad = true
  rw [List.map_append, List.any_append]
  simp only [Bool.or_eq_true]
  exact Or.inl h

/-- Online history failure has the same probability as history failure after eager completion. -/
theorem sampler_history_bad_prob_eq {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    [DecidableEq K] {α : Type}
    (adv : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    Pr{let z ← (simulateQ (samplerFullImpl leak) adv).run s}[z.2.bad = true] =
      Pr{let z ← (do
        let completed ← completeSampler leak s
        (simulateQ completedSamplerFullImpl adv).run completed)}[z.2.1.bad = true] := by
  have hp := (samplerFull_completion leak adv s).prEvent_eq (fun z => z.2.1.bad = true)
  rw [hp]
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : z.2.bad = true <;> simp [completeSampler, hz]

/-- History failure in any randomized adaptive sampler program is bounded by disagreement
in its complete initial tape. -/
theorem sampler_history_bad_le {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    [DecidableEq K] {α : Type}
    (adv : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    Pr{let z ← (simulateQ (samplerFullImpl leak) adv).run s}[z.2.bad = true] ≤
      Pr{let c ← completeSampler leak s}[c.tape.forget.bad = true] := by
  rw [sampler_history_bad_prob_eq]
  refine (prEvent_mono_of_support _ _ _
    (fun z _ hbad => completedSampler_bad_of_history z.2 hbad)).trans ?_
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun c => ?_
  by_cases hc : c.tape.forget.bad = true
  · simpa [hc] using mul_le_of_le_one_right' (prEvent_le_one _)
  · have hz :
        Pr{let z ← (simulateQ completedSamplerFullImpl adv).run c}[z.2.tape.forget.bad = true] =
          0 := by
        apply prEvent_eq_zero_of_forall_mem_support
        intro z hz hbad
        rw [completedSamplerFull_run_tape_preserved adv c z hz] at hbad
        exact hc hbad
    simp [hz, hc]

/-- For any randomized adaptive primitive program, the bounded online sampler encounters a
disagreement with probability at most `q * δcorr + (q - 1) * δdist`. -/
theorem sampler_history_error_le {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    [DecidableEq K] {α : Type}
    (adv : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand →
      OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (q : ℕ) (δcorr δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let z ← (do
      let s ← initialSampler leak q
      (simulateQ (samplerFullImpl leak) (adv s)).run s)}[z.2.bad = true] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hbound : Pr{let z ← (do
        let s ← initialSampler leak q
        (simulateQ (samplerFullImpl leak) (adv s)).run s)}[z.2.bad = true] ≤
      Pr{let c ← initialSampler leak q >>= completeSampler leak}[c.tape.forget.bad = true] := by
    rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    exact tsum_le_tsum fun s =>
      mul_le_mul' le_rfl (sampler_history_bad_le leak (adv s) s)
  refine hbound.trans ?_
  have hcan := chainTapeRleak_error_le leak .A q δcorr δdist h
  rw [← initialSampler_complete_tape leak q] at hcan
  rw [prEvent_map, ← bind_assoc] at hcan
  change Pr{let tape ← ((initialSampler leak q >>= completeSampler leak) >>=
      (pure ∘ CompletedSamplerState.tape))}[tape.forget.bad = true] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist at hcan
  simpa only [Function.comp_def, bind_pure_comp, prEvent_map] using hcan

end oppRkemCKA.rleakSampler
