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

## Correctness theorem (`correctness_failure_le`)

Let `Π` be the Opp-RKEM-CKA scheme constructed from an RKEM and two erasure codes for
encapsulation keys and ciphertexts. Assume deterministic decapsulation and correctness
of both erasure codes.

Assume the RKEM is `(δcorr, δdist)`-correct (`RKEMScheme.deltaCorrect`). For either choice
of sender, consider one round with a fresh sender key pair and a receiver key pair
generated in updated mode.

* The probability that the parties derive different keys is at most `δcorr`.
* The sender's updated key pair and a pair generated directly in updated mode, each taken
  jointly with the public parameter `par`, have statistical distance at most `δdist`.

For every `q ∈ ℕ` and every adaptive adversary `𝒜` making at most `q` queries in total to
`O-Send-A` and `O-Send-B` on every execution path (`SCKAScheme.SendQueryBound`), the failure
probability in the SCKA correctness experiment satisfies

```text
Pr[correctnessExp(Π, 𝒜) = false] ≤ q · δcorr + max(q - 1, 0) · δdist.
```

## Proof sketch

Let `D_P(n) := Pr[chainExp(P, n) = true]` be the probability of at least one key disagreement
in `n ∈ ℕ` alternating RKEM rounds with first sender `P ∈ {A, B}`. Let `Q` be the other party.

**1. From sends to rounds** (`correctness_failure_le_chain`).
Each send completes at most one round. Coupling each query with the sampler preserves the
distribution of the completed `q`-round chain with A sending first (`samplerGame_step`).
Failure implies a recorded disagreement (`ControlInv.correct`), which persists in every
completion. Hence

```text
Pr[correctnessExp(Π, 𝒜) = false] ≤ D_A(q).
```

**2. From rounds to errors** (`RKEMScheme.chainExp_error_le`).
The first round contributes at most `δcorr`. The next round has `Q` sending to `P`.
Replacing `P`'s updated pair by a directly generated pair changes its joint distribution
with `par` by at most `δdist`. Running the remaining rounds cannot increase this distance.

```text
D_P(0)     = 0
D_P(1)     ≤ δcorr
D_P(n + 1) ≤ δcorr + δdist + D_Q(n)    (n ≥ 1)
```

Induction on `n` for both choices of `P` gives `D_A(q) ≤ q · δcorr + max(q - 1, 0) · δdist`.

## Further guarantees

* If `δcorr = δdist = 0`, the correctness experiment succeeds with probability one for every
  adversary, without a send bound (`correctness_of_perfectRKEM`).
* Neither party rejects a send in any reachable game state, even without the RKEM correctness
  assumption (`sends_never_rejected`).
-/

@[expose] public section

open OracleComp ENNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Assume correct erasure codes and a `(δcorr, δdist)`-correct RKEM with deterministic
decapsulation. For every adversary making at most `q` send queries across both parties on
every path, the failure probability is at most `q · δcorr + max(q - 1, 0) · δdist`. -/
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
