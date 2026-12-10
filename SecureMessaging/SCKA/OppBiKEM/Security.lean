/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppBiKEM.Security.Defs
public import SecureMessaging.SCKA.OppBiKEM.Security.Proofs

/-!
# Opp-BiKEM — Security

This module states the public security results. Their proofs are in `Proofs`.

Opp-BiKEM is a sparse continuous key agreement (SCKA) protocol. The security game stores session
keys produced by either party in tables indexed by a natural-number *epoch*. A *recorded key*
is an entry in one of these tables. This module bounds an adversary's ability to distinguish
the session key of an unexposed epoch from an independent uniform key.

**Setting.** Throughout this module, we consider:

- the Opp-BiKEM protocol `scka := scheme kem hDet ecEk ecCt leak` over a key encapsulation
  mechanism (KEM) `kem`, with deterministic decapsulation `hDet` and correct erasure codes
  `ecEk` (public keys) and `ecCt` (ciphertexts);
- a randomness-leakage package `leak`: key generation and encapsulation can also return the
  randomness they used, and discarding it gives the ordinary KEM operations (`kem.RandLeak`);
- an SCKA adversary `adv : SecurityAdversary leak Sym` making at most `q` ordinary and leaking
  send queries in total, including rejected queries, on every possible sequence of oracle
  replies (`SCKAScheme.SecuritySendQueryBound adv q`).

**Security game and advantage functions.**

Let:
- `G_b` be the SCKA security game of `scka` with its challenge bit fixed to `b`: uniform keys
  for `true`, recorded keys for `false` (`indExpFixedBit`), under the exposure policy
  `exposure` (`Exposure`);
- `AdvInd_SCKA(scka, adv) := |Pr[b' = b] − 1/2| = |Pr[G_true = true] − Pr[G_false = true]| / 2`
  be the indistinguishability advantage of `adv`, its advantage in guessing the challenge bit
  (`sckaIndAdvantage`). In `Pr[b' = b]`, `b ←$ Bool` is drawn once for the run, and `b'` is the
  adversary's guess.
- `AdvINDCPA_KEM(kem, R) := |Pr[R_real = true] − Pr[R_random = true]|` be the advantage of an
  IND-CPA adversary `R` against `kem` (`IND_CPA_Advantage_eq_fixed_branch_dist`), where
  `R_real` and `R_random` are the IND-CPA experiments handing `R` the encapsulated key and an
  independent uniform key. Both experiments also give `R` the public key and ciphertext;
- `ε` be the KEM correctness error (`kem.correctnessError`): the probability that an honest
  encapsulation `(c, k) ← Encaps(pk)` under `(pk, sk) ← KeyGen` does not decapsulate to `k`.

**Hybrids and hops.** The *ideal game* `I_b := idealSecurityExp … b adv` is `G_b` with the
receive recovery step replaced by a lookup of the peer's recorded key instead of decapsulation
(`IdealReceive`). For a threshold `T`, the *hybrid game* `H_T := hybridExp … T adv` uses these
ideal receives and answers eligible challenges below `T` with independent uniform keys and
all other eligible challenges with recorded keys (`Hybrid`). Each game returns the adversary's
output bit. Write `p_T := Pr[hybridExp … T adv = true]` for the probability that the adversary
outputs true in hybrid H_T.

A *hop at epoch `t`* compares the adjacent hybrids `H_t` and `H_{t+1}`. Their challenge oracles
differ only in their answer to an eligible challenge at `t`: the former returns its recorded
key and the latter a uniform key.
The size of this hop is `|p_{t+1} − p_t|`. Epoch `0` never has a recorded key, so its hop has
size zero. Under the send bound, every recorded key has an epoch in `1, …, 2q` (`EpochCount`).

**Reduction.** A *reduction* constructs a KEM adversary from the SCKA adversary.
For each fixed *target epoch* `t`, let `R_t := reduction … adv t`. This adversary embeds its
KEM challenge in the key generation and encapsulation of epoch `t`, and runs a simulation of
`adv` (`Reduction`). The combined adversary `B := securityReduction … adv q`
chooses one target uniformly from `1, …, 2q` and runs that target's reduction once. For `q = 0`,
it chooses target `1`.

**Main theorems** (`indistinguishability`, `security`). For every `q : ℕ`,

```text
AdvInd_SCKA(scka, adv) ≤ q · ε + q · AdvINDCPA_KEM(kem, B)
AdvSec_SCKA(scka, adv) ≤ 2q · ε + q · AdvINDCPA_KEM(kem, B)
```

The security advantage `AdvSec_SCKA` also counts a failed correctness assertion as a win
(`SCKA.Security`). An assertion fails with probability at most `q · ε`
(`correctness_failure_le_security`), hence the additional `q · ε`.

The indistinguishability theorems delegate to the lemmas of the same name in the namespace
`Proofs`, whose module docstring gives the proof structure. `Defs` collects checked restatements
of the definitions underlying these security statements. -/

@[expose] public section

open OracleSpec OracleComp KEMScheme ENNReal

namespace oppBiKemCKA

variable {K PK SK C Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]
  (kem : KEMScheme ProbComp K PK SK C) (hDet : kem.DeterministicDecaps)
  (ecEk : ErasureCodePayload PK Sym) (ecCt : ErasureCodePayload C Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : kem.RandLeak)

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `0 < t`.

Then the distance between the acceptance probabilities of `H_t` and `H_{t+1}` (the hop at `t`)
is the IND-CPA advantage of the reduction at target `t`:
`|p_{t+1} − p_t| = AdvINDCPA_KEM(kem, R_t)`, where `p_T := Pr[hybridExp … T adv = true]` and
`R_t := reduction … adv t`. -/
theorem hybrid_hop_eq_reduction (adv : SecurityAdversary leak Sym) (t : ℕ) (ht : 0 < t) :
    |(Pr{let x ← hybridExp kem hDet ecEk ecCt leak (t + 1) adv}[x = true]).toReal -
        (Pr{let x ← hybridExp kem hDet ecEk ecCt leak t adv}[x = true]).toReal| =
      (kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (reduction kem hDet ecEk ecCt leak adv t)).toReal :=
  Proofs.hybrid_hop_eq_reduction kem hDet ecEk ecCt hEk hCt leak adv t ht

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking send queries.

Then `AdvInd_SCKA(scka, adv) ≤ q · ε + q · AdvINDCPA_KEM(kem, B)`, where `ε` is the
correctness error of `kem` and `B := securityReduction … adv q` chooses a target uniformly
from `1, …, 2q` when `q > 0` and runs its reduction once. For `q = 0`, it chooses target `1`
and the bound is zero. -/
-- ANCHOR: indistinguishability
theorem indistinguishability (adv : SecurityAdversary leak Sym) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    SCKAScheme.sckaIndAdvantage (scheme kem hDet ecEk ecCt leak) adv
        (exposure .A leak) (exposure .B leak) ≤
      (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal +
      (q : ℝ) * (kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (securityReduction kem hDet ecEk ecCt leak adv q)).toReal
-- ANCHOR_END: indistinguishability
    :=
  Proofs.indistinguishability kem hDet ecEk ecCt hEk hCt leak adv q hq

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking send queries.

Then `AdvSec_SCKA(scka, adv) ≤ 2q · ε + q · AdvINDCPA_KEM(kem, B)`, where `ε` and `B` are as in
`indistinguishability`. The additional `q · ε` bounds the probability that a correctness assertion
fails (`correctness_failure_le_security`). -/
-- ANCHOR: security
theorem security (adv : SecurityAdversary leak Sym) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    SCKAScheme.sckaSecAdvantage (scheme kem hDet ecEk ecCt leak) adv
        (exposure .A leak) (exposure .B leak) ≤
      2 * (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal +
      (q : ℝ) * (kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (securityReduction kem hDet ecEk ecCt leak adv q)).toReal
-- ANCHOR_END: security
    := by
  have hind := indistinguishability kem hDet ecEk ecCt hEk hCt leak adv q hq
  have hδ : (q : ℝ≥0∞) * kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme kem hDet ecEk ecCt leak) adv
    (exposure .A leak) (exposure .B leak) hδ fun ik stA hA stB hB b => by
      simp only [scheme, initA, initB, init, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact correctness_failure_le_security kem hDet ecEk ecCt hEk hCt leak b adv q hq
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking send queries.

Then `AdvInd_SCKA(scka, adv) ≤ q · ε + (1/2) · Σ_{t=1}^{2q} AdvINDCPA_KEM(kem, R_t)`, where `ε`
is the correctness error of `kem` and `R_t := reduction … adv t`. -/
theorem indistinguishability_positive (adv : SecurityAdversary leak Sym) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    SCKAScheme.sckaIndAdvantage (scheme kem hDet ecEk ecCt leak) adv
        (exposure .A leak) (exposure .B leak) ≤
      (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal +
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (2 * q), (kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (reduction kem hDet ecEk ecCt leak adv (i + 1))).toReal
    :=
  Proofs.indistinguishability_positive kem hDet ecEk ecCt hEk hCt leak adv q hq

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking send queries.

Then `AdvInd_SCKA(scka, adv) ≤ q · ε + (1/2) · Σ_{t=0}^{2q} AdvINDCPA_KEM(kem, R_t)`, where `ε`
is the correctness error of `kem` and `R_t := reduction … adv t`. The summand at `t = 0` only
adds its non-negativity to `indistinguishability_positive`. -/
theorem indistinguishability_sum (adv : SecurityAdversary leak Sym) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    SCKAScheme.sckaIndAdvantage (scheme kem hDet ecEk ecCt leak) adv
        (exposure .A leak) (exposure .B leak) ≤
      (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal +
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range (2 * q + 1),
        (kem.IND_CPA_Advantage ProbCompRuntime.probComp
          (reduction kem hDet ecEk ecCt leak adv t)).toReal :=
  Proofs.indistinguishability_sum kem hDet ecEk ecCt hEk hCt leak adv q hq

include hEk hCt in
/-- Assume:

* `kem` has deterministic decapsulation;
* `ecEk` and `ecCt` are correct erasure codes;
* `adv` makes at most `q` ordinary or leaking send queries;
* every reduction `reduction adv t` at a positive target `t ≤ 2q` has IND-CPA advantage at
  most `δ`.

Then `AdvInd_SCKA(scka, adv) ≤ q · ε + q · δ`, where `ε` is the correctness error of `kem`. -/
theorem indistinguishability_uniform (adv : SecurityAdversary leak Sym) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) (δ : ℝ)
    (hδ : ∀ t, 0 < t → t ≤ 2 * q →
      (kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (reduction kem hDet ecEk ecCt leak adv t)).toReal ≤ δ) :
    SCKAScheme.sckaIndAdvantage (scheme kem hDet ecEk ecCt leak) adv
        (exposure .A leak) (exposure .B leak) ≤
      (q : ℝ) * (kem.correctnessError ProbCompRuntime.probComp).toReal + (q : ℝ) * δ
    :=
  Proofs.indistinguishability_uniform kem hDet ecEk ecCt hEk hCt leak adv q hq δ hδ

end oppBiKemCKA
