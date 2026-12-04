/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Exposure
public import SecureMessaging.SCKA.OppRKEM.Security.Perfect
public import SecureMessaging.SCKA.OppRKEM.Security.Refusal
public import SecureMessaging.SCKA.OppRKEM.Security.QuantitativeCorrectness
public import SecureMessaging.SCKA.OppRKEM.Security.InitializedStopping
public import SecureMessaging.SCKA.OppRKEM.Security.Normalized
public import SecureMessaging.SCKA.OppRKEM.Security.BootstrapReduction
public import SecureMessaging.SCKA.OppRKEM.Security.TapeHistory
public import SecureMessaging.SCKA.OppRKEM.Security.BootstrapSecurity
public import SecureMessaging.SCKA.OppRKEM.Security.InteriorSimulation
public import SecureMessaging.SCKA.OppRKEM.Security.Secrecy
public import SecureMessaging.RKEM.Security.ForwardSuffix
public import SecureMessaging.RKEM.Security.JointSuffix
public import SecureMessaging.RKEM.Security.PrefixBound
public import SecureMessaging.SCKA.Security.Advantage

/-!
# Adaptive security of Opp-RKEM-CKA

Let `scka := scheme rkem hDet ecEk ecCt leak` be Opp-RKEM with deterministic decapsulation,
a faithful randomness-leakage witness, and correct erasure codes. Let `adv` make at most `q`
ordinary or leaking sends by either party on every oracle-response path
(`SecuritySendQueryBound adv q`). Assume:

- strengthened RKEM correctness `(δcorr, δdist)`, retaining the public parameter jointly with
  the updated pair;
- reconstruction of fresh key pairs from the public parameter and generation coins;
- base-key, updated-key, and joint ciphertext simulation bounds `(εbase, εupd, εctxt)` for one
  simulator (`RKEMScheme.SimulationBounds`). The joint ciphertext view retains the updated
  secret key used by the following round.

For `𝓑 i := securityReduction … adv q i`, let `a i` be its RKEM FS guessing advantage,
maximized over the two roles. The theorem `security` proves

```text
AdvGuess_SCKA(scka, adv) ≤ ∑ i < q, a i
  + 2(q - 1)εbase + (q - 1)(q - 2)εupd + 2(q - 1)εctxt
  + q δcorr + (q - 1)δdist.
```

All query-count subtractions are natural. Both SCKA and RKEM FS advantages use
`|Pr[win] - 1/2|`, and both fixed-bit experiments use `true` for uniform challenge keys.
Simulation bounds use the same guessing normalization and quantify over all distinguishers
in the probabilistic computation interface; the model imposes no polynomial-time restriction.
The corollary `security_advantage_le` replaces the sum by `q * εFS` when every `a i ≤ εFS`.
Perfect correctness and zero simulation error remove the corresponding terms. Forward security
remains an independent assumption, including for the non-forward-secure DH instance.

The reduction at index `i` embeds a challenge at epoch `i + 1`. It samples the future using
the challenge's updated pair and simulates the preceding history and ciphertext when `i > 0`.
Earlier challenge epochs receive uniform keys, the target receives the supplied key, and later
epochs receive their recorded keys. The reduction returns `false` when exposure would reveal
excluded target material, and otherwise returns `adv`'s guess. Randomized initialization,
adaptive challenges, leakage, corruption, refused sends, and arbitrary delivery schedules
are included.

**Assertion failures.** Figure 1 of [SCKA] treats failed assertions as winning conditions.
`SCKAScheme.securityExp` instead returns only whether the guess equals the challenge bit.
The separate theorem `security_correctness_failure_le` bounds failure of any assertion in the
full security interface by `q * δcorr + (q - 1) * δdist` for either fixed bit.
`security_correct_probability_one` proves probability-one agreement under perfect RKEM
correctness without a send bound. Thus the guessing theorem and assertion theorem describe
separate events in the same full-interface executions.
-/

@[expose] public section
