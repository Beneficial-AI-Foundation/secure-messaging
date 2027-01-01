/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Execution

/-!
# Correctness in the Opp-RKEM-CKA security game

Assume correct erasure codes and a `(δagree, δdist)`-correct RKEM with deterministic
decapsulation. Fix the challenge bit `b`. Let `G` be the final game state for an
adversary making at most `q` ordinary and leaking send queries in total.

## Main result (`security_correctness_failure_le`)

```text
Pr[G.correct = false] ≤ q · δagree + max(q - 1, 0) · δdist.
```

## Proof sketch

1. A failed correctness check implies a key disagreement in a recorded RKEM round.
2. The disagreement persists in every completion of the sampler's `q`-round tape.
   Its probability is bounded by `RKEMScheme.chainTapeRleak_error_le`.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal

namespace oppRkemCKA.Security

/-! ## Disagreement in the sampled rounds -/

variable {Par EK DK CT K Sym RKey REnc : Type} [DecidableEq K]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)

/-- The Boolean test for a key disagreement in any recorded round. -/
def SamplerState.bad (s : SamplerState Par EK DK CT K RKey REnc) : Bool :=
  s.forget.bad

/-- Every recorded disagreement persists in the completed tape. -/
private theorem completedSampler_bad_of_history
    (s : CompletedSamplerState Par EK DK CT K RKey REnc) (h : s.1.bad = true) :
    s.tape.bad = true := by
  change (s.1.history.map ChainRoundRleak.toChainRound).any ChainRound.bad = true at h
  change ((s.1.history ++ s.2.1).map ChainRoundRleak.toChainRound).any ChainRound.bad = true
  rw [List.map_append, List.any_append]
  simp only [Bool.or_eq_true]
  exact Or.inl h

/-- Sampling the entire tape in advance preserves the probability of a recorded disagreement. -/
private theorem sampler_history_bad_prob_eq {α : Type}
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

/-- A recorded disagreement requires a disagreement on the initial tape. -/
private theorem sampler_history_bad_le {α : Type}
    (adv : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    Pr{let z ← (simulateQ (samplerFullImpl leak) adv).run s}[z.2.bad = true] ≤
      Pr{let c ← completeSampler leak s}[c.tape.bad = true] := by
  rw [sampler_history_bad_prob_eq]
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun c _ hc => ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_
  have h := completedSampler_bad_of_history z.2 hbad
  rw [completedSamplerFull_run_tape_preserved adv c z hz] at h
  exact hc h

/-- For a `(δagree, δdist)`-correct RKEM and a budget of `q` rounds, the probability of
recording a key disagreement is at most `q · δagree + max(q - 1, 0) · δdist`. -/
private theorem sampler_history_error_le {α : Type}
    (adv : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand →
      OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (q : ℕ) (δagree δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist) :
    Pr{let z ← (do
      let s ← initialSampler leak q
      (simulateQ (samplerFullImpl leak) (adv s)).run s)}[z.2.bad = true] ≤
      (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hbound : Pr{let z ← (do
        let s ← initialSampler leak q
        (simulateQ (samplerFullImpl leak) (adv s)).run s)}[z.2.bad = true] ≤
      Pr{let c ← initialSampler leak q >>= completeSampler leak}[c.tape.bad = true] := by
    exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun s =>
      sampler_history_bad_le leak (adv s) s
  refine hbound.trans ?_
  have hcan := chainTapeRleak_error_le leak .A q δagree δdist h
  rw [← initialSampler_complete_tape leak q, prEvent_map, ← bind_assoc] at hcan
  simpa only [bind_pure_comp, prEvent_map] using hcan

/-! ## Correctness checks in the security game -/

variable [DecidableEq Sym] [SampleableType K] (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
  (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)

include hEk hCt hq

/-- If the keys agree in all recorded rounds, all correctness checks pass. -/
private theorem sampledSecurityExecution_correct
    (z : Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : z ∈ support (sampledSecurityExecution leak hDet ecEk ecCt b adv q))
    (hgood : z.2.2.bad = false) : z.2.1.correct = true := by
  obtain ⟨ik, budget, h⟩ :=
    sampledSecurityExecution_invariant leak hDet ecEk ecCt hEk hCt b adv q hq z hz
  exact h.correct hgood

/-- The probability of a failed check in the sampled game is bounded by the RKEM chain error. -/
private theorem sampledSecurityExecution_error_le
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist) :
    Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.1.correct = false] ≤
        (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hbad :
      Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.1.correct = false] ≤
      Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.2.bad = true] := by
    apply prEvent_mono_of_support
    intro z hz hc
    cases hg : z.2.2.bad
    · have ht := sampledSecurityExecution_correct leak hDet ecEk ecCt hEk hCt b adv q hq z hz hg
      simp [ht] at hc
    · rfl
  refine hbad.trans ?_
  rw [sampledSecurityExecution_eq_program, prEvent_map]
  exact sampler_history_error_le leak
    (fun s => securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial)) q δagree δdist hcorr

end oppRkemCKA.Security

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Let `Π := scheme rkem hDet ecEk ecCt leak` be the Opp-RKEM-CKA scheme. Assume that

* `rkem` is `(δagree, δdist)`-correct and has deterministic decapsulation,
* both erasure codes are correct, and
* `adv` makes at most `q` ordinary and leaking sends combined (`SecuritySendQueryBound adv q`).

For either challenge bit `b`, the probability that a correctness check fails in the security
game for `Π` is at most `q · δagree + max(q - 1, 0) · δdist`. -/
-- ANCHOR: security_correctness_failure_le
theorem security_correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Pr{let z ← (do
      let ik ← initKeyGen rkem
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initA ik) (initB ik)))}[z.2.correct = false] ≤
      (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
-- ANCHOR_END: security_correctness_failure_le
    := by
  have hp := (Security.sampledSecurityExecution_state_eq_actual
    leak hDet ecEk ecCt hEk hCt b adv q hq).prEvent_eq (fun z => z.2.correct = false)
  rw [← hp, prEvent_map]
  exact Security.sampledSecurityExecution_error_le
    leak hDet ecEk ecCt hEk hCt b adv q hq δagree δdist hcorr

end oppRkemCKA
