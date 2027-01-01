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

Let `G(adv)` be the Opp-RKEM-CKA correctness game for an adaptive adversary `adv`.
Assume correct erasure codes and a `(δagree, δdist)`-correct RKEM with deterministic
decapsulation.

## Main result (`correctness_failure_le`)

If each branch of the query tree of `adv` contains at most `q` queries to `SendA` and `SendB`
combined, then

```text
Pr[G(adv) = false] ≤ q · δagree + max(q - 1, 0) · δdist.
```

## Proof sketch

1. **Reduction.** Each send completes at most one round. Game failure implies a disagreement
   in the coupled chain of `q` RKEM rounds (`correctness_failure_le_chain`).
2. **Induction.** The first round contributes at most `δagree`. Before the next round, replacing
   the updated pair by a directly generated pair changes its joint distribution with the
   public parameter by at most `δdist` (`RKEMScheme.chainExp_error_le`).
-/

@[expose] public section

open OracleComp ENNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Let `Π := scheme rkem hDet ecEk ecCt leak` be the Opp-RKEM-CKA scheme. Assume that

* `rkem` is `(δagree, δdist)`-correct and has deterministic decapsulation,
* the erasure codes `ecEk` and `ecCt` are correct, and
* each branch of the query tree of `adv` contains at most `q` sends (`SendQueryBound adv q`).

Then `Pr[SCKAScheme.correctnessExp Π adv = false] ≤ q · δagree + max(q - 1, 0) · δdist`. -/
-- ANCHOR: correctnessFailureLe
theorem correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] ≤
      (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
-- ANCHOR_END: correctnessFailureLe
    :=
  (correctness_failure_le_chain rkem hDet ecEk ecCt hEk hCt leak adv q hq).trans
    (rkem.chainExp_error_le .A q δagree δdist hcorr)

/-- Under the hypotheses of `correctness_failure_le`, the SCKA correctness experiment succeeds
with probability at least `1 - (q · δagree + max(q - 1, 0) · δdist)`. -/
-- ANCHOR: correctnessTrueGe
theorem correctness_true_ge
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] ≥
      1 - ((q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist)
-- ANCHOR_END: correctnessTrueGe
    := by
  have h := correctness_failure_le rkem hDet ecEk ecCt hEk hCt leak δagree δdist hcorr adv q hq
  rw [show Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] =
      1 - Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] by
    simpa only [Bool.not_eq_true] using OracleComp.prEvent_not_eq_one_sub _ (· = true),
    tsub_le_iff_right] at h
  rw [ge_iff_le, tsub_le_iff_right]
  rwa [add_comm]

end oppRkemCKA
