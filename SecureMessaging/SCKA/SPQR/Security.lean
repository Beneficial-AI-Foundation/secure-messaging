/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Ideal
public import SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions
public import ToVCVio.EvalDist.BoolDist

/-!
# SPQR SCKA security

For SPQR with a parameter set `P` and a ratcheted authenticator `auth`, this module bounds the
advantage of an SCKA adversary by the advantages of three adversaries constructed from it:
`𝓑_KEM` against the IND-CPA security of the KEM of `P` (`P.det.toKEM`), `𝓑_KDF` against its
key-derivation function `P.kdfOK` as a PRF keyed by the KEM key, and `𝓑_Auth` against the key
hiding of `auth`.

**Setting.**

- `scka := scheme P auth sampleInitKey` is the SPQR protocol, for a sampler `sampleInitKey` of the
  initial key.
- `adv` is an SCKA adversary that makes at most `q` ordinary or leaking sends on every response
  path, counting both parties (`SCKAScheme.SecuritySendQueryBound adv q`).
- `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` are constructed from `adv` and `q` in `Reduction.Reductions`.
- `ε` is the correctness error of `P.det.toKEM`.

**Exposure policy.** The advantages of `adv` are taken under the exposure policy
`vuln P AuthState` (`SPQR.Construction`). For a party state `st` of the epoch `e`:

- corrupting `st` exposes `e` and `e + 1` if `st` stores a decapsulation key or a first-stage
  encapsulation state; otherwise it exposes `e + 1` if the authenticator state of `st` has been
  updated with the epoch key of `e`, and `e` if not;
- a leaking send from `st` exposes `e` and `e + 1` if it draws fresh coins, and no epoch
  otherwise.

**Main results.** If the four stream decoders of `P` are sound for their erasure codes, then

```text
AdvInd_SCKA(scka, adv) ≤ β + q · ε         -- indistinguishability
AdvSec_SCKA(scka, adv) ≤ β + 2q · ε        -- security

β := 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvPRF(P.kdfOK, 𝓑_KDF)
       + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth)
```

`AdvInd_SCKA` and `AdvSec_SCKA` are the indistinguishability and the security advantage of
[SCKA] (`SCKA.Security`). The advantages in `β` are the IND-CPA advantage of the KEM, the PRF
advantage of `P.kdfOK` with uniform keys (`PRFScheme.prfAdvantage`), against which `𝓑_KDF` makes
one query, and the key-hiding advantage (`RatchetedAuthenticator.authHideAdvantage`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace SPQR

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-- **SPQR SCKA indistinguishability.** Let:

* `scka := scheme P auth sampleInitKey` be the SPQR protocol, where the four stream decoders of
  `P` are sound for their erasure codes;
* `adv` be an SCKA adversary that makes at most `q` sends
  (`SCKAScheme.SecuritySendQueryBound adv q`), under the exposure policy `vuln P AuthState`;
* `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` be the adversaries constructed from `adv` and `q`;
* `ε` be the correctness error of `P.det.toKEM`.

Then

`AdvInd_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvPRF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + q · ε`. -/
-- ANCHOR: indistinguishability
theorem indistinguishability (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
-- ANCHOR_END: indistinguishability
    := by
  dsimp only
  have hSound : P.DecodersSound := ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩
  have h := security_ind_le_hybrid_gap auth sampleInitKey hSound adv q hq
  have hgap := hybrid_gap_eq_reductions auth sampleInitKey hSound adv q
  rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _)]
  rw [PRFScheme.toReal_prfAdvantage, RatchetedAuthenticator.authHideAdvantage,
    ToVCVio.toReal_boolDist_evalDist]
  -- The triangle inequality bounds `|q · (4 Δ_KEM + 4 Δ_KDF + Δ_Auth)| / 2` termwise.
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have key (x y z : ℝ) :
      |(q : ℝ) * (4 * x + 4 * y + z)| / 2 ≤ 2 * q * |x| + 2 * q * |y| + q / 2 * |z| := by
    have hsum := abs_add_three (4 * x) (4 * y) z
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsum
    rw [abs_mul, abs_of_nonneg hq0]
    nlinarith [mul_le_mul_of_nonneg_left hsum hq0]
  rw [hgap] at h
  exact h.trans (add_le_add (key _ _ _) le_rfl)

/-- **SPQR SCKA security.** Let:

* `scka := scheme P auth sampleInitKey` be the SPQR protocol, where the four stream decoders of
  `P` are sound for their erasure codes;
* `adv` be an SCKA adversary that makes at most `q` sends
  (`SCKAScheme.SecuritySendQueryBound adv q`), under the exposure policy `vuln P AuthState`;
* `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` be the adversaries constructed from `adv` and `q`;
* `ε` be the correctness error of `P.det.toKEM`.

Then

`AdvSec_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.det.toKEM, 𝓑_KEM) + 2q · AdvPRF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + 2q · ε`.

The additional `q · ε` over `indistinguishability` bounds the probability that a correctness
assertion fails (`correctness_failure_le_security`). -/
-- ANCHOR: security
theorem security (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
-- ANCHOR_END: security
    := by
  dsimp only
  have hsec := indistinguishability P auth sampleInitKey hHdrSound hEkSound hCt1Sound hCt2Sound
    adv q hq
  dsimp only at hsec
  have hδ : (q : ENNReal) * P.det.toKEM.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme P auth sampleInitKey) adv
    (vuln P AuthState) (vuln P AuthState) hδ fun ik stA hA stB hB b => by
      simp only [scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact correctness_failure_le_security auth sampleInitKey
        ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩ b adv q hq ik
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith

end SPQR

/-!
## References

[SCKA] defines the security game with exposure functions and counts failed assertions as wins.

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
