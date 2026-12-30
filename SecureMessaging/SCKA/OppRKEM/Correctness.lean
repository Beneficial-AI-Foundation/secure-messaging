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

## Failure bound

Assume correct erasure codes, deterministic decapsulation and `RKEMScheme.deltaCorrect`
with errors `(δcorr, δdist)`. Let `q` bound the total number of sends by A and B on every
execution path of `𝒜`. Then `correctness_failure_le` gives

```text
Pr[correctnessExp(𝒜) = false] ≤ q · δcorr + max(q - 1, 0) · δdist.
```

## Proof

1. **From sends to rounds** (`correctness_failure_le_chain`). Each send performs at most one
   encapsulation. By `ControlInv.correct`, failure requires a key disagreement. Extending the
   transcript to `q` alternating RKEM rounds preserves any disagreement, even for adaptive sends.
2. **From rounds to errors** (`RKEMScheme.chainExp_error_le`). Each round starting from a
   directly sampled pair contributes at most `δcorr`. At each transition, replacing the updated
   pair by a directly sampled pair costs at most `δdist` in statistical distance. Both
   distributions include the shared public parameter `par`.

## Further guarantees

* `correctness_of_perfectRKEM` gives success with probability one for any number of sends
  when both errors vanish.
* `sends_never_rejected` rules out send failures in every reachable state, even without
  RKEM correctness.
-/

@[expose] public section

open OracleComp ENNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- With deterministic decapsulation, correct erasure codes, and RKEM correctness,
an adversary making at most `q` sends causes failure with probability at most
`q * δcorr + (q - 1) * δdist`. -/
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

/-- Under the same assumptions, the correctness game succeeds with probability at least
`1 - (q * δcorr + (q - 1) * δdist)`, where `q - 1` is natural subtraction. -/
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
