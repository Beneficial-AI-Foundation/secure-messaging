/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness
public import SecureMessaging.SCKA.OppUniKEM.Security.Endpoints
public import SecureMessaging.SCKA.OppUniKEM.Security.IdealHybrids
public import SecureMessaging.SCKA.OppUniKEM.Security.Reduction.Deferral
public import SecureMessaging.SCKA.OppUniKEM.Security.Reduction.HybridGame
public import ToVCVio.CryptoFoundations.KeyEncapMech.Advantage

/-!
# Opp-UniKEM SCKA security

Let `scka := scheme kem onoff hDet ecEk ecCt0 ecCt1 leak` be Opp-UniKEM over a KEM `kem` with
deterministic decapsulation `hDet`, on/off factorization `onoff`, leakage witness `leak`, and
correct erasure codes `ecEk`, `ecCt0`, `ecCt1`. Let `ε` be the correctness error of `kem`.

For every SCKA adversary `adv : SecurityAdversary leak Sym` making at most `q` ordinary or leaking
sends across both parties on every response path (`SCKAScheme.SecuritySendQueryBound adv q`), the
IND-CPA adversary `𝓑 := Security.Embedding.securityReduction … adv q` (`Reduction.Simulator`)
satisfies

```text
AdvInd_SCKA(scka, adv) ≤ (q / 2) · AdvINDCPA_KEM(kem, 𝓑) + q · ε        -- indistinguishability
AdvSec_SCKA(scka, adv) ≤ (q / 2) · AdvINDCPA_KEM(kem, 𝓑) + 2q · ε       -- security
```

The security advantage `AdvSec_SCKA` also counts a failed correctness assertion as a win
(`SCKA.Security`). Under the full security interface, an assertion fails with probability at most
`q · ε` (`correctness_failure_le_security`, `OppUniKEM.Correctness`), hence the additional `q · ε`.
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme

namespace oppUniKemCKA

variable {K PK SK C Sym : Type}

/-! ## Exposure cancellation and averaging -/

namespace Security.Embedding

variable (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
  (hDet : kem.DeterministicDecaps)
variable (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
variable (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
variable (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
variable (leak : kem.OnOffRandLeak onoff)

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

include hEk hCt0 hCt1 in
/-- At epoch `i + 1`, the acceptance gap between the real (`true`) and random (`false`) branches of
`fixedBranch` equals `Pr[H_i = true] - Pr[H_{i+1} = true]`. -/
private theorem fixedBranch_signed_gap_eq (adv : SecurityAdversary leak Sym) (i : ℕ) :
    (Pr{let x ← fixedBranch kem onoff ecEk ecCt0 ecCt1 leak adv (i + 1) true}[x = true]).toReal -
      (Pr{let x ← (fixedBranch
          kem onoff ecEk ecCt0 ecCt1 leak adv (i + 1) false)}[x = true]).toReal =
    (Pr{let x ← idealEpochHybridExp kem onoff hDet ecEk ecCt0 ecCt1 leak adv i}[x = true]).toReal -
      (Pr{let x ← (idealEpochHybridExp
        kem onoff hDet ecEk ecCt0 ecCt1 leak adv (i + 1))}[x = true]).toReal := by
  rw [fixedBranch_eq_ideal kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1
      leak (i + 1) (Nat.succ_pos i) true adv,
    fixedBranch_eq_ideal kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1
      leak (i + 1) (Nat.succ_pos i) false adv]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  have hstop := idealEpochHybrid_signed_gap_stop_eq kem onoff hDet ecEk ecCt0 ecCt1
    leak i adv (oppUniKemCKA.Reduction.Internal.initialGame kem onoff)
    (by simp [oppUniKemCKA.Reduction.Internal.initialGame, SCKAScheme.initGameState])
  dsimp only [idealEpochHybridExp, idealSecurityExp, stoppedHybridExp,
    idealEpochHybridImpl] at hstop ⊢
  linarith only [hstop]

include hEk hCt0 hCt1 in
/-- For `q ≠ 0`, the IND-CPA acceptance difference of `securityReduction` equals
`(Pr[H_0 = true] - Pr[H_q = true]) / q`. -/
private theorem securityReduction_signed_gap_eq (adv : SecurityAdversary leak Sym)
    (q : ℕ) (hq : q ≠ 0) :
    (Pr{let x ← (kem.IND_CPA_Experiment ProbCompRuntime.probComp
      (securityReduction kem onoff ecEk ecCt0 ecCt1 leak adv q) true)}[x = true]).toReal -
    (Pr{let x ← (kem.IND_CPA_Experiment ProbCompRuntime.probComp
      (securityReduction kem onoff ecEk ecCt0 ecCt1 leak adv q) false)}[x = true]).toReal =
    (q : ℝ)⁻¹ *
      ((Pr{let x ← (idealEpochHybridExp
          kem onoff hDet ecEk ecCt0 ecCt1 leak adv 0)}[x = true]).toReal -
       (Pr{let x ← (idealEpochHybridExp
           kem onoff hDet ecEk ecCt0 ecCt1 leak adv q)}[x = true]).toReal) := by
  rw [securityReduction_signed_gap_average kem onoff ecEk ecCt0 ecCt1 leak adv q hq]
  simp_rw [fixedBranch_signed_gap_eq kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1 leak adv]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (Pr{let x ← idealEpochHybridExp kem onoff hDet ecEk ecCt0 ecCt1 leak adv i}[x = true]).toReal -
    (Pr{let x ← (idealEpochHybridExp
        kem onoff hDet ecEk ecCt0 ecCt1 leak adv (i + 1))}[x = true]).toReal) q,
    Finset.sum_range_sub']

include hEk hCt0 hCt1 in
/-- `|Pr[H_0 = true] - Pr[H_q = true]| = q · AdvINDCPA_KEM(kem, securityReduction … adv q)`. -/
theorem hybrid_gap_eq_query_factor (adv : SecurityAdversary leak Sym) (q : ℕ) :
    |(Pr{let x ← (idealEpochHybridExp
        kem onoff hDet ecEk ecCt0 ecCt1 leak adv 0)}[x = true]).toReal -
      (Pr{let x ← (idealEpochHybridExp
          kem onoff hDet ecEk ecCt0 ecCt1 leak adv q)}[x = true]).toReal| =
    (q : ℝ) * (kem.IND_CPA_Advantage ProbCompRuntime.probComp
      (securityReduction kem onoff ecEk ecCt0 ecCt1 leak adv q)).toReal := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · simp
  have hq : q ≠ 0 := hpos.ne'
  rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _),
    securityReduction_signed_gap_eq kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1
      leak adv q hq, abs_mul, abs_inv,
    abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q),
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hq), one_mul]

end Security.Embedding

/-! ## The indistinguishability theorem -/

section

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Assume correct erasure codes and an SCKA adversary `adv` making at most `q` ordinary or leaking
sends of A and B together, on every response path (`SCKAScheme.SecuritySendQueryBound adv q`).
For `𝓑 := securityReduction … adv q`,
`AdvInd_SCKA(scka, adv) ≤ (q / 2) · AdvINDCPA_KEM(kem, 𝓑) + q · ε`. -/
-- ANCHOR: indistinguishability
theorem indistinguishability
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
    (leak : kem.OnOffRandLeak onoff)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme kem onoff hDet ecEk ecCt0 ecCt1 leak
    let 𝓑 := Security.Embedding.securityReduction kem onoff ecEk ecCt0 ecCt1 leak adv q
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv (exposureA kem onoff leak) (exposureB kem onoff leak) ≤
      (q / 2 : ℝ) * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑).toReal + q * ε
-- ANCHOR_END: indistinguishability
    := by
  dsimp only
  have h := Security.security_ind_le_hybrid_gap kem onoff hDet ecEk hEk
    ecCt0 hCt0 ecCt1 hCt1 leak adv q hq
  have hgap := Security.Embedding.hybrid_gap_eq_query_factor kem onoff hDet ecEk hEk
    ecCt0 hCt0 ecCt1 hCt1 leak adv q
  linarith

/-- Under the hypotheses of `indistinguishability`, for `𝓑 := securityReduction … adv q`,
`AdvSec_SCKA(scka, adv) ≤ (q / 2) · AdvINDCPA_KEM(kem, 𝓑) + 2q · ε`. The additional `q · ε` bounds
the probability that a correctness assertion fails (`correctness_failure_le_security`). -/
-- ANCHOR: security
theorem security
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : kem.DeterministicDecaps)
    (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
    (leak : kem.OnOffRandLeak onoff)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme kem onoff hDet ecEk ecCt0 ecCt1 leak
    let 𝓑 := Security.Embedding.securityReduction kem onoff ecEk ecCt0 ecCt1 leak adv q
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv (exposureA kem onoff leak) (exposureB kem onoff leak) ≤
      (q / 2 : ℝ) * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑).toReal + 2 * q * ε
-- ANCHOR_END: security
    := by
  dsimp only
  have hind := indistinguishability kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1 leak adv q hq
  dsimp only at hind
  have hδ : (q : ENNReal) * kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) adv
    (exposureA kem onoff leak) (exposureB kem onoff leak) hδ fun ik stA hA stB hB b => by
      simp only [scheme, initA, initB, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact correctness_failure_le_security kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1 leak
        adv b q hq
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith

end

end oppUniKemCKA
