/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Replay

/-!
# Quantitative agreement during the full security game

At most `q` ordinary and leaking sends give the same correctness error
`q * δcorr + (q - 1) * δdist` as in the restricted correctness game. The adversary may also
adaptively challenge keys, corrupt parties, and schedule deliveries based on leaked coins.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Every possible sampled execution with an agreeing primitive history satisfies all
protocol correctness assertions. -/
theorem sampledSecurityExecution_correct {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (z : Bool × SamplerGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : z ∈ support (sampledSecurityExecution leak hDet ecEk ecCt b adv q))
    (hgood : z.2.2.bad = false) : z.2.1.correct = true := by
  obtain ⟨ik, budget, h⟩ :=
    sampledSecurityExecution_invariant leak hDet ecEk ecCt hEk hCt b adv q hq z hz
  exact h.correct hgood

/-- Failure of any protocol correctness assertion in the full sampled security execution is
bounded by the complete chain's quantitative disagreement bound. -/
theorem sampledSecurityExecution_error_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.1.correct = false] ≤
        (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hbad :
      Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.1.correct = false] ≤
      Pr{let z ← sampledSecurityExecution leak hDet ecEk ecCt b adv q}[z.2.2.bad = true] := by
    apply prEvent_mono_of_support
    intro z hz hc
    cases hg : z.2.2.bad
    · have ht := sampledSecurityExecution_correct leak hDet ecEk ecCt hEk hCt b adv q hq
        z hz hg
      simp [ht] at hc
    · rfl
  refine hbad.trans ?_
  rw [sampledSecurityExecution_eq_program, prEvent_map]
  exact sampler_history_error_le leak
    (fun s => securityProgram leak hDet ecEk ecCt b adv (s.par, s.initial)) q δcorr δdist hcorr

/-- Projection to the actual initialized security execution retains both its answer and its
final protocol state. -/
theorem sampledSecurityExecution_state_eq_actual
    {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    (fun z => (z.1, z.2.1)) <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q =ᵈ
      (do
        let ik ← initKeyGen rkem
        (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
          adv).run (initGameState (initialState .A ik) (initialState .B ik))) := by
  simp only [sampledSecurityExecution, map_bind]
  exact EvalDistEq.bind_right _ fun ik =>
    samplerGame_run_projection leak hDet ik ecEk ecCt hEk hCt b adv q hq

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Assume deterministic decapsulation, correct erasure codes, and strengthened RKEM
correctness `(δcorr, δdist)`. For either fixed challenge bit, an adaptive adversary making at
most `q` ordinary or leaking sends by either party on every response path violates a correctness
assertion with probability at most `q * δcorr + (q - 1) * δdist`, including corruption and
leakage queries. This bounds the final `correct` flag, separately from guessing advantage. -/
-- ANCHOR: security_correctness_failure_le
theorem security_correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Pr{let z ← (do
      let ik ← initKeyGen rkem
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initialState .A ik) (initialState .B ik)))}[z.2.correct = false] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
-- ANCHOR_END: security_correctness_failure_le
    := by
  have hp := (rleakSampler.sampledSecurityExecution_state_eq_actual
    leak hDet ecEk ecCt hEk hCt b adv q hq).prEvent_eq (fun z => z.2.correct = false)
  rw [← hp, prEvent_map]
  exact rleakSampler.sampledSecurityExecution_error_le
    leak hDet ecEk ecCt hEk hCt b adv q hq δcorr δdist hcorr

end oppRkemCKA
