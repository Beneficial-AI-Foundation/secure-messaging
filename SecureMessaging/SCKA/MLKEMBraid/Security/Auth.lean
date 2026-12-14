/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Reductions
public import SecureMessaging.SCKA.MLKEMBraid.Instances
public import ToVCVio.EvalDist.BoolDist

/-!
# Authenticated ML-KEM Braid SCKA security

For ML-KEM Braid with a parameter set `P` and a ratcheted authenticator `auth`, this module bounds
the advantage of an SCKA adversary by the advantages of three adversaries constructed from it:
`𝓑_KEM` against the IND-CPA security of the KEM of `P` (`P.kem`), `𝓑_KDF` against the
pseudorandomness of its key-derivation function (`P.kdfOK`), and `𝓑_Auth` against the key hiding
of `auth`.

**Setting.**

- `scka := Braid.scheme P auth irl sampleInitKey` is the ML-KEM Braid protocol, for randomness
  leakage `irl` of its incremental KEM and a sampler `sampleInitKey` of the initial key.
- The network is passive. The adversary `adv` controls the delivery order of recorded messages
  and can request corruptions and leaking sends. It makes at most `q` ordinary or leaking sends
  on every response path, counting both parties (`SCKAScheme.SecuritySendQueryBound adv q`).
- `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` are constructed from `adv` and `q` in `Reduction.Reductions`.
- `ε` is the correctness error of `P.kem`.

**Exposure policy.** The advantages of `adv` are taken under the exposure policy
`Braid.vuln P irl AuthState` (`MLKEMBraid.Construction`). For a party state `st` of the epoch `e`:

- corrupting `st` exposes `e` and `e + 1` if `st` stores a decapsulation key or a first-stage
  encapsulation state; otherwise it exposes `e + 1` if the authenticator state of `st` has been
  updated with the epoch key of `e`, and `e` if not;
- a leaking send from `st` exposes `e` and `e + 1` if it draws fresh coins, and no epoch
  otherwise.

**Main results.** If the four stream decoders of `P` are sound for their erasure codes, then

```text
AdvInd_SCKA(scka, adv) ≤ β + q · ε         -- indistinguishability
AdvSec_SCKA(scka, adv) ≤ β + 2q · ε        -- security

β := 2q · AdvINDCPA_KEM(P.kem, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
       + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth)
```

`MLKEMBraid.Auth.indistinguishability` and `MLKEMBraid.Auth.security` specialize both bounds to
`MLKEMBraid.mlkemBraidScheme`, where `P.kem` is `MLKEM.mlkemScheme p ring prims` and the four
payload erasure codes are assumed correct.

## Proof outline

1. **Ideal endpoints.** In the ideal game the receiver of a complete ciphertext uses the
   epoch key recorded by its peer, then updates the authenticator and checks the tag as usual.
   The correctness proof's failure potential bounds the change in acceptance probability by
   `q · ε` for either challenge bit (`Proof.security_correctness_endpoint_le`).
   Let `p_i` be the acceptance probability of the ideal hybrid `H_i` that answers eligible
   challenges through epoch `i` with uniform keys and later ones with recorded keys. Every
   recorded epoch lies between `1` and `q` under the send bound. Thus
   `AdvInd_SCKA(scka, adv) ≤ |p_0 - p_q| / 2 + q · ε` (`Proof.security_ind_le_hybrid_gap`).

2. **Stop at exposure.** The adjacent hybrids `H_{e-1}` and `H_e` differ only in their answer
   to a challenge at `e`. Exposure of `e` precludes that challenge and conversely. Runs that
   expose `e` therefore contribute equally to both probabilities. Returning `false` at the
   first exposure preserves the signed gap `p_{e-1} - p_e`
   (`SCKAScheme.hybridImpl_signed_gap_stop_eq`).

3. **Nine game hops.** On each side of the gap, randomize the authenticator update key at
   `e - 1`, then at `e`. At each epoch `t`, IND-CPA replaces the encapsulated secret in
   `P.kdfOK` by an independent uniform secret, then the KDF hop replaces the derived key by
   a uniform epoch key. This gives four hops on each side. For `e = 1` the two hops at
   `e - 1` on each side contribute zero.
   On the `H_{e-1}` side the challenge answer at `e` follows the update key of `e`. On the
   `H_e` side it stays independent. The ninth hop bridges these two cases by key hiding
   at `e - 1`. The reduction answers the challenge with its own challenge key and queries
   the hidden authenticator for operations on the state of `e` (`Proof.simulateQ_simRunQ`,
   `Proof.prEvent_stoppedRun_withHidden`).

4. **Simulation.** Each KEM sample at `t` is used at most once, so the reduction can fix the
   key pair and encapsulation in advance (`Proof.stoppedRun_material_deferred`). It can then
   embed the chosen update key at `t` using the public key, ciphertext and dummy secrets.
   A corruption or leaking send revealing a replaced secret exposes both `t` and `t + 1`,
   so it stops the game at `e` (`Proof.prEvent_stoppedRun_sim_eq_honest`).

5. **Signed averaging.** For `q > 0` each reduction samples `e` uniformly from `1, …, q`.
   The KEM and KDF reductions also sample the side and the epoch `t` uniformly, negating
   the output on the `H_e` side (`Proof.stepOutput`). Write `Δ` for each reduction's
   acceptance probability in branch `true` minus that in branch `false`. Summing the gaps
   gives `p_0 - p_q = q · (4 Δ_KEM + 4 Δ_KDF + Δ_Auth)` (`Proof.hybrid_gap_eq_reductions`).
   The triangle inequality gives the bound on indistinguishability. For security, failed
   assertions contribute at most another `q · ε` (`Proof.correctness_failure_le_security`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace Braid.Auth

variable {InitKey AuthState : Type}

section Reductions

variable (P : Parameters ProbComp) [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
    (P.inc.C₁ × P.inc.C₂) P.Mac)
  (sampleInitKey : ProbComp InitKey) (irl : P.kem.IncrementalRandLeak P.inc)
  (adv : Adversary P AuthState irl) (q : ℕ)

/-- The IND-CPA adversary `𝓑_KEM` against `P.kem`, constructed from `adv` and `q`. -/
abbrev kemReduction : P.kem.IND_CPA_Adversary :=
  Proof.kemReduction (P := ⟨P, irl⟩) auth sampleInitKey adv q

/-- The key-derivation adversary `𝓑_KDF` against `P.kdfOK`, constructed from `adv` and `q`. -/
abbrev kdfReduction : Braid.KDFContextAdversary P.EpochKey :=
  Proof.kdfReduction (P := ⟨P, irl⟩) auth sampleInitKey adv q

/-- The key-hiding adversary `𝓑_Auth` against `auth`, constructed from `adv` and `q`. -/
abbrev authReduction : RatchetedAuthenticator.AuthHideAdversary P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac :=
  Proof.authReduction (P := ⟨P, irl⟩) auth sampleInitKey adv q

end Reductions

/-- **Authenticated Braid SCKA indistinguishability.** Let:

* `scka := Braid.scheme P auth irl sampleInitKey` be the Braid protocol, where the four stream
  decoders of `P` are sound for their erasure codes;
* `adv` be an SCKA adversary that makes at most `q` sends
  (`SCKAScheme.SecuritySendQueryBound adv q`), under the exposure policy
  `Braid.vuln P irl AuthState`;
* `𝓑_KEM`, `𝓑_KDF`, and `𝓑_Auth` be the adversaries constructed from `adv` and `q`;
* `ε` be the correctness error of `P.kem`.

Then

`AdvInd_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.kem, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + q · ε`. -/
-- ANCHOR: BraidAuth_indistinguishability
theorem indistinguishability (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : Adversary P AuthState irl) (q : ℕ)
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
-- ANCHOR_END: BraidAuth_indistinguishability
    := by
  dsimp only
  let C : Proof.Config := ⟨P, irl⟩
  have hSound : C.DecodersSound := ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩
  have h := Proof.security_ind_le_hybrid_gap (P := C) auth sampleInitKey hSound adv q hq
  have hgap := Proof.hybrid_gap_eq_reductions (P := C) auth sampleInitKey hSound adv q
  rw [hgap] at h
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

/-- **Authenticated Braid SCKA security.** Under the hypotheses of `indistinguishability`,

`AdvSec_SCKA(scka, adv) ≤ 2q · AdvINDCPA_KEM(P.kem, 𝓑_KEM) + 2q · AdvKDF(P.kdfOK, 𝓑_KDF)
  + (q / 2) · AdvAuth(auth, sampleInitKey, 𝓑_Auth) + 2q · ε`.

The additional `q · ε` over `indistinguishability` bounds the probability that a correctness
assertion fails (`Proof.correctness_failure_le_security`). -/
-- ANCHOR: BraidAuth_security
theorem security (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : Adversary P AuthState irl) (q : ℕ)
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
-- ANCHOR_END: BraidAuth_security
    := by
  dsimp only
  have h := indistinguishability P auth irl sampleInitKey
    hHdrSound hEkSound hCt1Sound hCt2Sound adv q hq
  dsimp only at h
  have hδ : (q : ENNReal) * P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hsec := SCKAScheme.sckaSecAdvantage_le_add (Braid.scheme P auth irl sampleInitKey) adv
    (Braid.vuln P irl AuthState) (Braid.vuln P irl AuthState) hδ fun ik stA hA stB hB b => by
      simp only [Braid.scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      exact Proof.correctness_failure_le_security (P := ⟨P, irl⟩) auth sampleInitKey
        ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩ b adv q hq ik
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hsec
  linarith

end Braid.Auth

namespace MLKEMBraid.Auth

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

/-- **ML-KEM Braid SCKA indistinguishability.** Specialization of
`Braid.Auth.indistinguishability` to `mlkemBraidScheme`, assuming the four payload erasure codes
are correct; `𝓑_KEM` attacks `MLKEM.mlkemScheme p ring prims`, and `ε` is its correctness error. -/
-- ANCHOR: MLKEMBraidAuth_indistinguishability
theorem indistinguishability (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.Auth.Adversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.Auth.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.Auth.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.Auth.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
-- ANCHOR_END: MLKEMBraidAuth_indistinguishability
    :=
  Braid.Auth.indistinguishability params auth leak sampleInitKey
    (setDecoder_sound _ hHdr) (setDecoder_sound _ hEk)
    (setDecoder_sound _ hCt1) (setDecoder_sound _ hCt2) adv q hq

/-- **ML-KEM Braid SCKA security.** Specialization of `Braid.Auth.security` to `mlkemBraidScheme`,
assuming the four payload erasure codes are correct. -/
-- ANCHOR: MLKEMBraidAuth_security
theorem security (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.Auth.Adversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.Auth.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.Auth.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.Auth.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
-- ANCHOR_END: MLKEMBraidAuth_security
    :=
  Braid.Auth.security params auth leak sampleInitKey
    (setDecoder_sound _ hHdr) (setDecoder_sound _ hEk)
    (setDecoder_sound _ hCt1) (setDecoder_sound _ hCt2) adv q hq

end MLKEMBraid.Auth

/-!
## References

[SCKA] defines the security game with exposure functions and counts failed assertions as wins.

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
