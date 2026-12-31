/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Quantitative
public import SecureMessaging.SCKA.OppRKEM.Correctness.Perfect

/-!
# Correctness of Opp-RKEM-CKA

## Proof sketch

Assume correct erasure codes and a `(δcorr, δdist)`-correct RKEM with deterministic
decapsulation. Let `q` bound the total number of send queries on every execution path.
For first sender `P ∈ {A, B}` and peer `Q`, let `D_P(n)` be the probability of at least
one key disagreement in `n` alternating RKEM rounds.

1. **From sends to rounds.** Each send completes at most one round. Coupling each query
   to the sampler preserves the distribution of the completed `q`-round chain. Failure
   requires a disagreement, which persists in every completion. Thus `D_A(q)` bounds
   the failure probability (`correctness_failure_le_chain`).
2. **From rounds to errors.** The first round contributes at most the RKEM agreement
   error `δcorr`. For the next round, replacing `P`'s updated pair by a directly generated
   pair changes its joint distribution with the public parameter by at most `δdist`
   (`RKEMScheme.chainExp_error_le`).

```text
D_P(0)     = 0
D_P(1)     ≤ δcorr
D_P(n + 1) ≤ δcorr + δdist + D_Q(n)    (n ≥ 1)
```
-/

@[expose] public section

open OracleComp ENNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Assume correct erasure codes and a `(δcorr, δdist)`-correct RKEM with deterministic
decapsulation. For every adaptive adversary making at most `q` send queries to A and B
combined on every execution path, the Opp-RKEM-CKA correctness experiment fails with
probability at most `q · δcorr + max(q - 1, 0) · δdist`. -/
-- ANCHOR: correctnessFailureLe
theorem correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
-- ANCHOR_END: correctnessFailureLe
    :=
  (correctness_failure_le_chain rkem hDet ecEk ecCt hEk hCt leak adv q hq).trans
    (rkem.chainExp_error_le .A q δcorr δdist hcorr)

/-- Under the hypotheses of `correctness_failure_le`, the SCKA correctness experiment succeeds
with probability at least `1 - (q · δcorr + max(q - 1, 0) · δdist)`. -/
-- ANCHOR: correctnessTrueGe
theorem correctness_true_ge
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] ≥
      1 - ((q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist)
-- ANCHOR_END: correctnessTrueGe
    := by
  have h := correctness_failure_le rkem hDet ecEk ecCt hEk hCt leak δcorr δdist hcorr adv q hq
  rw [show Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] =
      1 - Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] by
    simpa only [Bool.not_eq_true] using OracleComp.prEvent_not_eq_one_sub _ (· = true),
    tsub_le_iff_right] at h
  rw [ge_iff_le, tsub_le_iff_right]
  rwa [add_comm]

end oppRkemCKA
