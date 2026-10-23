/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Replay

/-!
# Quantitative agreement during the full security game

At most `q` ordinary and leaking sends give the same correctness error
`q * δcorr + (q - 1) * δdist` as in the restricted correctness game. The adversary may also
adaptively challenge keys, corrupt parties, and schedule deliveries based on leaked coins.
-/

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
    Pr[fun z => z.2.1.correct = false |
      sampledSecurityExecution leak hDet ecEk ecCt b adv q] ≤
        (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hbad : Pr[fun z => z.2.1.correct = false |
        sampledSecurityExecution leak hDet ecEk ecCt b adv q] ≤
      Pr[fun z => z.2.2.bad = true |
        sampledSecurityExecution leak hDet ecEk ecCt b adv q] := by
    apply probEvent_mono
    intro z hz hc
    cases hg : z.2.2.bad
    · have ht := sampledSecurityExecution_correct leak hDet ecEk ecCt hEk hCt b adv q hq
        z hz hg
      simp [ht] at hc
    · rfl
  refine hbad.trans ?_
  rw [sampledSecurityExecution_eq_program, probEvent_map]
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
    𝒟[(fun z => (z.1, z.2.1)) <$> sampledSecurityExecution leak hDet ecEk ecCt b adv q] =
      𝒟[do
        let ik ← initKeyGen rkem
        (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
          adv).run (initGameState (initialState .A ik) (initialState .B ik))] := by
  simp only [sampledSecurityExecution, map_bind]
  exact evalDist_bind_congr fun ik _ =>
    samplerGame_run_projection leak hDet ik ecEk ecCt hEk hCt b adv q hq

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- During the full Opp-RKEM security game, an adversary making at most `q` ordinary and leaking
sends violates a correctness assertion with probability at most
`q * δcorr + (q - 1) * δdist`. -/
theorem security_correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Pr[fun z => z.2.correct = false | do
      let ik ← initKeyGen rkem
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initialState .A ik) (initialState .B ik))] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hp := probEvent_congr' (p := fun z => z.2.correct = false)
    (fun _ _ => Iff.rfl)
    (rleakSampler.sampledSecurityExecution_state_eq_actual
      leak hDet ecEk ecCt hEk hCt b adv q hq)
  rw [← hp, probEvent_map]
  exact rleakSampler.sampledSecurityExecution_error_le
    leak hDet ecEk ecCt hEk hCt b adv q hq δcorr δdist hcorr

end oppRkemCKA
