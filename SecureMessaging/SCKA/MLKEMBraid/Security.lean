/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Reductions
public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Unkeyed
public import SecureMessaging.SCKA.MLKEMBraid.Instances
public import ToVCVio.EvalDist.BoolDist

/-!
# Passive SCKA security of ML-KEM Braid

Consider Braid with parameters `P`, a ratcheted authenticator `auth`, KEM randomness leakage
`irl` and an initial key sampler `sampleInitKey`. Write `scka` for the resulting SCKA scheme
`Braid.scheme P auth irl sampleInitKey`.

Let `adv` be an SCKA adversary that controls delivery of recorded messages and may request
corruptions and leaking sends under the exposure policy `Braid.vuln`. In the indistinguishability
game, `adv` wins by guessing whether eligible challenges return recorded or independent uniform
keys. In the security game, a failed correctness assertion also counts as a win. Write
`AdvInd_SCKA` and `AdvSec_SCKA` for `|Pr[win] - 1/2|` in the respective games.

Let `q` bound the total number of ordinary and leaking sends by both parties on every response
path (`SCKAScheme.SecuritySendQueryBound adv q`). From `adv` and `q`, the reductions in
`Reduction.Reductions` construct three adversaries.

- `𝓑_KEM` attacks the IND-CPA security of `P.kem`.
- `𝓑_KDF` distinguishes the output of the key derivation function `P.kdfOK` from a uniform key.
- `𝓑_Auth` attacks the key-hiding property of `auth`.

**Main results** (`Braid.indistinguishability`, `Braid.security`). Let `ε` be the
correctness error of `P.kem` and `β` the weighted sum of the three reductions' advantages
defined below. If all four stream decoders are sound for their erasure codes, then the
advantages of `adv` under `Braid.vuln` satisfy

```text
AdvInd_SCKA(scka, adv) ≤ β + q · ε
AdvSec_SCKA(scka, adv) ≤ β + 2q · ε

β := 2q · AdvINDCPA_KEM(P.kem, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
       + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth)
```

`MLKEMBraid.indistinguishability` and `MLKEMBraid.security` specialize both bounds to `mlkemBraidScheme` assuming the four payload
erasure codes are correct.

**Authenticators that ignore epoch keys** (`indistinguishability_of_keyIndependent`,
`security_of_keyIndependent`). If the update of `auth` ignores the epoch key, both bounds hold
under the smaller exposure policy `Braid.vulnUnkeyed`, with

```text
β := (q / 2) · (AdvINDCPA_KEM(P.kem, 𝓑_KEM) + AdvKDF(P.kdfOK, 𝓑_KDF))
```

for the adversaries `𝓑_KEM := unkeyedKemReduction` and `𝓑_KDF := unkeyedKdfReduction`.
`Security.NoAuth` instantiates these bounds for Braid without authentication.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Braid

variable {InitKey AuthState : Type}

section Reductions

variable (P : Parameters ProbComp) [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
    (P.inc.C₁ × P.inc.C₂) P.Mac)
  (sampleInitKey : ProbComp InitKey) (irl : P.kem.IncrementalRandLeak P.inc)
  (adv : SecurityAdversary P AuthState irl) (q : ℕ)

/-- The IND-CPA adversary `𝓑_KEM` against `P.kem`, constructed from `adv` and `q`. -/
abbrev kemReduction : P.kem.IND_CPA_Adversary :=
  Security.kemReduction (P := ⟨P, irl, true⟩) auth sampleInitKey adv q

/-- The key-derivation adversary `𝓑_KDF` against `P.kdfOK`, constructed from `adv` and `q`. -/
abbrev kdfReduction : Braid.KDFContextAdversary P.EpochKey :=
  Security.kdfReduction (P := ⟨P, irl, true⟩) auth sampleInitKey adv q

/-- The key-hiding adversary `𝓑_Auth` against `auth`, constructed from `adv` and `q`. -/
abbrev authReduction : RatchetedAuthenticator.AuthHideAdversary P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac :=
  Security.authReduction (P := ⟨P, irl, true⟩) auth sampleInitKey adv q

/-- The IND-CPA adversary against `P.kem` for an authenticator whose update ignores the epoch
key, constructed from `adv` and `q`. -/
abbrev unkeyedKemReduction : P.kem.IND_CPA_Adversary :=
  Security.unkeyedKemReduction (P := ⟨P, irl, false⟩) auth sampleInitKey adv q

/-- The key-derivation adversary against `P.kdfOK` for an authenticator whose update ignores the
epoch key, constructed from `adv` and `q`. -/
abbrev unkeyedKdfReduction : Braid.KDFContextAdversary P.EpochKey :=
  Security.unkeyedKdfReduction (P := ⟨P, irl, false⟩) auth sampleInitKey adv q

end Reductions

/-- Assuming sound stream decoders and at most `q` sends, the indistinguishability advantage
under `Braid.vuln` is at most `2q · (AdvINDCPA_KEM + AdvKDF) + (q / 2) · AdvAuth + q · ε`
for the three reductions from `adv` and the KEM correctness error `ε`. -/
-- ANCHOR: Braid_indistinguishability
theorem indistinguishability (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
-- ANCHOR_END: Braid_indistinguishability
    := by
  dsimp only
  let C : Security.Config := ⟨P, irl, true⟩
  have hSound : C.DecodersSound := ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩
  have h := Security.security_ind_le_hybrid_gap (P := C) auth sampleInitKey hSound adv q hq
  have hgap := Security.hybrid_gap_eq_reductions (P := C) auth sampleInitKey hSound rfl adv q
  rw [hgap, Security.vuln_of_keyed (P := C) rfl] at h
  rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _),
    Braid.kdfAdvantage, RatchetedAuthenticator.authHideAdvantage,
    ToVCVio.toReal_boolDist_evalDist, ToVCVio.toReal_boolDist_evalDist]
  have key (x y z : ℝ) :
      |(q : ℝ) * (4 * x + 4 * y + z)| / 2 ≤ 2 * q * |x| + 2 * q * |y| + q / 2 * |z| := by
    have hsum := abs_add_three (4 * x) (4 * y) z
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsum
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [abs_mul, abs_of_nonneg hq0]
    nlinarith [mul_le_mul_of_nonneg_left hsum hq0]
  exact h.trans (add_le_add (key _ _ _) le_rfl)

/-- Under the hypotheses of `indistinguishability`, the SCKA security bound adds `q` times
the KEM correctness error to account for failed correctness assertions. -/
-- ANCHOR: Braid_security
theorem security (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
-- ANCHOR_END: Braid_security
    := by
  dsimp only
  have h := indistinguishability P auth irl sampleInitKey
    hHdrSound hEkSound hCt1Sound hCt2Sound adv q hq
  dsimp only at h
  have hδ : (q : ENNReal) * P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  let C : Security.Config := ⟨P, irl, true⟩
  have hsec := SCKAScheme.sckaSecAdvantage_le_add (Braid.scheme P auth irl sampleInitKey) adv
    (Security.vuln C AuthState) (Security.vuln C AuthState) hδ fun ik stA hA stB hB b => by
      simp only [Braid.scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact Security.correctness_failure_le_security (P := C) auth sampleInitKey
        ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩ b adv q hq ik
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Security.vuln_of_keyed (P := C) rfl] at hsec
  linarith

/-- If the update of `auth` ignores the epoch key, then, assuming sound stream decoders and at
most `q` sends, the indistinguishability advantage under `Braid.vulnUnkeyed` is at most
`(q / 2) · (AdvINDCPA_KEM + AdvKDF) + q · ε` for the two reductions from `adv` and the KEM
correctness error `ε`. -/
-- ANCHOR: Braid_indistinguishability_of_keyIndependent
theorem indistinguishability_of_keyIndependent (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (hKey : auth.KeyIndependent) (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vulnUnkeyed P irl AuthState
    let 𝓑_KEM := unkeyedKemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := unkeyedKdfReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        Braid.kdfAdvantage P.kdfOK 𝓑_KDF) + q * ε
-- ANCHOR_END: Braid_indistinguishability_of_keyIndependent
    := by
  dsimp only
  let C : Security.Config := ⟨P, irl, false⟩
  have hSound : C.DecodersSound := ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩
  have h := Security.security_ind_le_hybrid_gap (P := C) auth sampleInitKey hSound adv q hq
  have hgap := Security.hybrid_gap_eq_unkeyedReductions (P := C) auth sampleInitKey adv q hSound
    hKey
  rw [hgap, Security.vuln_of_not_keyed (P := C) rfl] at h
  rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _), Braid.kdfAdvantage,
    ToVCVio.toReal_boolDist_evalDist]
  have key (x y : ℝ) : |(q : ℝ) * (x + y)| / 2 ≤ q / 2 * (|x| + |y|) := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [abs_mul, abs_of_nonneg hq0]
    nlinarith [mul_le_mul_of_nonneg_left (abs_add_le x y) hq0]
  exact h.trans (add_le_add (key _ _) le_rfl)

/-- Under the hypotheses of `indistinguishability_of_keyIndependent`, the SCKA security bound adds
`q` times the KEM correctness error to account for failed correctness assertions. -/
-- ANCHOR: Braid_security_of_keyIndependent
theorem security_of_keyIndependent (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (hKey : auth.KeyIndependent) (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vulnUnkeyed P irl AuthState
    let 𝓑_KEM := unkeyedKemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := unkeyedKdfReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        Braid.kdfAdvantage P.kdfOK 𝓑_KDF) + 2 * q * ε
-- ANCHOR_END: Braid_security_of_keyIndependent
    := by
  dsimp only
  have h := indistinguishability_of_keyIndependent P auth irl sampleInitKey
    hHdrSound hEkSound hCt1Sound hCt2Sound hKey adv q hq
  dsimp only at h
  have hδ : (q : ENNReal) * P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  let C : Security.Config := ⟨P, irl, false⟩
  have hsec := SCKAScheme.sckaSecAdvantage_le_add (Braid.scheme P auth irl sampleInitKey) adv
    (Security.vuln C AuthState) (Security.vuln C AuthState) hδ fun ik stA hA stB hB b => by
      simp only [Braid.scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact Security.correctness_failure_le_security (P := C) auth sampleInitKey
        ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩ b adv q hq ik
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Security.vuln_of_not_keyed (P := C) rfl] at hsec
  linarith

end Braid

namespace MLKEMBraid

open ErasureCodePayload.Streaming

variable (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
  (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
    (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
  {InitKey AuthState EpochKey Mac Sym : Type}
  [SampleableType EpochKey] [DecidableEq EpochKey] [DecidableEq Sym]
  (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
  (ecpHdr : ErasureCodePayload ((MLKEM.mlkemIncremental p ring prims).PKheader × Mac) Sym)
  (ecpEk : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).PKvector Sym)
  (ecpCt1 : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).C₁ Sym)
  (ecpCt2 : ErasureCodePayload ((MLKEM.mlkemIncremental p ring prims).C₂ × Mac) Sym)
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState
    (MLKEM.mlkemIncremental p ring prims).PKheader
    ((MLKEM.mlkemIncremental p ring prims).C₁ × (MLKEM.mlkemIncremental p ring prims).C₂) Mac)
  (sampleInitKey : ProbComp InitKey)

local notation "params" => mlkemBraidParameters p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2
local notation "leak" => MLKEM.mlkemIncrementalRandLeak p ring prims

/-- Uniform sampling of ML-KEM shared secrets for `params`. -/
local instance : SampleableType (params).K := inferInstanceAs (SampleableType MLKEM.SharedSecret)
/-- Uniform sampling of epoch keys for `params`. -/
local instance : SampleableType (params).EpochKey := inferInstanceAs (SampleableType EpochKey)
/-- Decidable equality of ML-KEM shared secrets for `params`. -/
local instance : DecidableEq (params).K := inferInstanceAs (DecidableEq MLKEM.SharedSecret)
/-- Decidable equality of epoch keys for `params`. -/
local instance : DecidableEq (params).EpochKey := inferInstanceAs (DecidableEq EpochKey)
/-- Decidable equality of erasure-code symbols for `params`. -/
local instance : DecidableEq (params).Sym := inferInstanceAs (DecidableEq Sym)

/-- The bound of `Braid.indistinguishability` for `mlkemBraidScheme`, assuming the four
payload erasure codes are correct. -/
-- ANCHOR: MLKEMBraid_indistinguishability
theorem indistinguishability (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.SecurityAdversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
-- ANCHOR_END: MLKEMBraid_indistinguishability
    :=
  Braid.indistinguishability params auth leak sampleInitKey
    (setDecoder_sound _ hHdr) (setDecoder_sound _ hEk)
    (setDecoder_sound _ hCt1) (setDecoder_sound _ hCt2) adv q hq

/-- The bound of `Braid.security` for `mlkemBraidScheme`, assuming the four payload erasure
codes are correct. -/
-- ANCHOR: MLKEMBraid_security
theorem security (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.SecurityAdversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
-- ANCHOR_END: MLKEMBraid_security
    :=
  Braid.security params auth leak sampleInitKey
    (setDecoder_sound _ hHdr) (setDecoder_sound _ hEk)
    (setDecoder_sound _ hCt1) (setDecoder_sound _ hCt2) adv q hq

end MLKEMBraid

/-!
## References

[SCKA] defines the security game with exposure functions and counts failed assertions as wins.

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
