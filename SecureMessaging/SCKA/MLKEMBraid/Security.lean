/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Hybrids
public import SecureMessaging.SCKA.MLKEMBraid.Security.Risk
public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Average
public import SecureMessaging.SCKA.MLKEMBraid.BoundedInstances

/-!
# Passive SCKA security of ML-KEM Braid without internal authentication

Consider Braid with unit tags, an incremental KEM with randomness leakage and four sound stream
decoders. The adversary `A` controls delivery of recorded messages and may request corruptions
and leaking sends. Assume at most `q` ordinary or leaking sends across both parties on every
response path (`SCKAScheme.SecuritySendQueryBound`).

Under `nativeExposure`, corruption exposes the current epoch exactly when the party holds a
decapsulation key or first-stage encapsulation state. A leaking send exposes the current epoch
exactly when it generates a key pair or runs first-stage encapsulation.

A uniform challenge bit determines whether eligible challenges return recorded keys (`false`)
or independent uniform keys (`true`). In the indistinguishability game, `A` wins by guessing
this bit. In the security game, a failed correctness assertion also counts as a win.
Write `AdvInd(A)` and `AdvSec(A)` for `|Pr[win] - 1/2|` in the respective games.

The bounds use the KEM correctness error `ε` and two adversaries constructed from `A` and `q`.

- The IND-CPA adversary `ℬ := kemMixReduction … A q` receives a public key, a ciphertext and
  either the encapsulated shared secret or an independent uniform key.
- The KDF adversary `𝒞 := kdfMixReduction … A q` chooses an epoch label `e`, then receives
  `kdfOK u e` for a fresh uniform shared secret `u` or an independent uniform epoch key.

Each reduction's advantage is the absolute difference between its acceptance probabilities
for the two possible challenges.

```text
β := (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞))
AdvInd(A) ≤ β + q · ε
AdvSec(A) ≤ β + 2q · ε
```

In the *repaired game*, the ciphertext receiver derives its epoch key from the recorded shared
secret. For either challenge bit, the probability that `A` returns `true` changes by at most
`q · ε` (`fixed_repaired_gap_le`, `badEvent_le`).
The hybrids replace one epoch's challenge key at a time, first deriving it from a uniform
shared secret and then sampling it uniformly (`kem_signed_gap_eq`, `kdf_signed_gap_eq`).
Averaging over the epoch gives the factor `q` (`hybrid_gap_eq_query_factor`). Failed assertions
contribute at most another `q · ε` (`correctness_failure_le_security`).

**Scope.** `MLKEMBraid.NoAuth` specializes both bounds to finite-payload Reed–Solomon codes
and raw ML-KEM (`MLKEM.Bounded.liftAdversary`, `MLKEM.Bounded.correctnessError_eq`).

- The ML-KEM model takes ring operations and hash primitives as parameters. Relating the hash
  arguments `vector seed` to `ek_seed ‖ ek_vector`, establishing SHA-3/SHAKE semantics and
  bounding `ε` numerically require further results, including `NTTRingLaws` and
  `CoefficientFailureBound`. The specification's HKDF also requires separate analysis.
- With authentication enabled, epoch keys also determine MAC tags through `auth.update`.
  The bound in `Braid.Auth.security` then includes the authenticator's key-hiding advantage.
- Composition with messaging requires a separate proof. The model excludes C/FFI code, NTT
  implementations, entropy and sampler failure, constant time and physical erasure.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

/-- Let `P` be Braid parameters with tag space `Unit`, whose KEM is incremental with randomness
leakage `irl` and whose header, encapsulation-key, `ct₁` and `ct₂` decoders are sound for their
erasure codes. Let `A` be an adversary against Braid without authentication that makes at most `q`
sends, leaking or not (`SCKAScheme.SecuritySendQueryBound A q`). Let `ℬ := kemMixReduction A q`,
`𝒞 := kdfMixReduction A q`, and let `ε` be the correctness error of the KEM. Then, with the
exposure functions `nativeExposure` for both parties,
`AdvInd(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞)) + q · ε`. -/
-- ANCHOR: genericIndistinguishability
theorem Braid.NoAuth.indistinguishability (P : Parameters ProbComp)
    [SampleableType P.K] [SampleableType P.EpochKey]
    [DecidableEq P.K] [DecidableEq P.EpochKey]
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (A : Adversary P irl) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound A q) :
    let ℬ := kemMixReduction P hMac irl A q
    let 𝒞 := kdfMixReduction P hMac irl A q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A
        (nativeExposure P irl) (nativeExposure P irl) ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
        kdfAdvantage P.kdfOK 𝒞) + q * ε
-- ANCHOR_END: genericIndistinguishability
    := by
  dsimp only
  have hcE : P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.sub_ne_top ENNReal.one_ne_top
  -- The real game and the repaired game differ by at most `q · ε`, for either bit.
  have hbad : ∀ b : Bool, (𝒟[fixed P hMac irl A b].boolDist
      𝒟[Prod.fst <$> run P hMac irl true (fun _ => if b then .uniform else .real) A]).toReal ≤
        (q : ℝ) * (P.kem.correctnessError ProbCompRuntime.probComp).toReal := by
    intro b
    refine (fixed_repaired_gap_le P hMac irl hHdrSound hEkSound hCt1Sound hCt2Sound A
      b).trans ?_
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hcE)
      (badEvent_le P hMac irl hHdrSound hEkSound hCt1Sound hCt2Sound A q hq b)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  -- The repaired games are the hybrids with no uniform epoch and with uniform epochs `1, …, q`.
  have hend := hybrid_endpoints P hMac irl hHdrSound hEkSound hCt1Sound hCt2Sound A q hq
  have h0 := hend.1.prEvent_eq (fun x => x = true)
  have hqEnd := hend.2.prEvent_eq (fun x => x = true)
  have h1 := hbad true
  have h2 := hbad false
  rw [ToVCVio.toReal_boolDist_evalDist] at h1 h2
  rw [← hqEnd] at h1
  rw [← h0] at h2
  rw [fixed_eq_native] at h1 h2
  have htri := SCKAScheme.sckaIndAdvantage_le_of_abs_sub_le (scheme P hMac irl) A
    (nativeExposure P irl) (nativeExposure P irl)
    (fun b => if b then (Pr{let x ← hybrid P hMac irl A q}[x = true]).toReal
      else (Pr{let x ← hybrid P hMac irl A 0}[x = true]).toReal) _
    fun b => by
      cases b
      · exact h2
      · exact h1
  simp only [↓reduceIte, Bool.false_eq_true] at htri
  -- The hybrid gap is `q` times the sum of the two signed reduction gaps.
  have hK : (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp
      (kemMixReduction P hMac irl A q)).toReal =
      |(Pr{let x ← (P.kem.IND_CPA_Experiment ProbCompRuntime.probComp
          (kemMixReduction P hMac irl A q) true)}[x = true]).toReal -
        (Pr{let x ← (P.kem.IND_CPA_Experiment ProbCompRuntime.probComp
          (kemMixReduction P hMac irl A q) false)}[x = true]).toReal| := by
    rw [KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
      ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _)]
  have hgap : |(Pr{let x ← hybrid P hMac irl A q}[x = true]).toReal -
      (Pr{let x ← hybrid P hMac irl A 0}[x = true]).toReal| ≤
      (q : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp
        (kemMixReduction P hMac irl A q)).toReal +
          kdfAdvantage P.kdfOK (kdfMixReduction P hMac irl A q))
      := by
    rw [abs_sub_comm, hybrid_gap_eq_query_factor P hMac irl hHdrSound hEkSound hCt1Sound
      hCt2Sound A q, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), hK, kdfAdvantage,
      ToVCVio.toReal_boolDist_evalDist]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg q)
  linarith

/-- Under the hypotheses of `Braid.NoAuth.indistinguishability`, with the same `ℬ`, `𝒞` and `ε`,
`AdvSec(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞)) + 2q · ε`. The additional `q · ε` bounds the
probability that a correctness assertion fails (`correctness_failure_le_security`). -/
-- ANCHOR: genericSecurity
theorem Braid.NoAuth.security (P : Parameters ProbComp)
    [SampleableType P.K] [SampleableType P.EpochKey]
    [DecidableEq P.K] [DecidableEq P.EpochKey]
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (A : Adversary P irl) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound A q) :
    let ℬ := kemMixReduction P hMac irl A q
    let 𝒞 := kdfMixReduction P hMac irl A q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage (scheme P hMac irl) A
        (nativeExposure P irl) (nativeExposure P irl) ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
        kdfAdvantage P.kdfOK 𝒞) + 2 * q * ε
-- ANCHOR_END: genericSecurity
    := by
  dsimp only
  have hind := Braid.NoAuth.indistinguishability P hMac irl hHdrSound hEkSound hCt1Sound
    hCt2Sound A q hq
  dsimp only at hind
  have hδ : (q : ENNReal) * P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme P hMac irl) A
    (nativeExposure P irl) (nativeExposure P irl) hδ fun ik stA hA stB hB b => by
      have hA' : (scheme P hMac irl).initA ik = pure (Braid.initA P (auth P hMac) ik) := rfl
      have hB' : (scheme P hMac irl).initB ik = pure (Braid.initB P (auth P hMac) ik) := rfl
      rw [hA', support_pure, Set.mem_singleton_iff] at hA
      rw [hB', support_pure, Set.mem_singleton_iff] at hB
      subst hA hB
      exact correctness_failure_le_security P hMac irl hHdrSound hEkSound hCt1Sound hCt2Sound
        A q hq b
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  linarith

noncomputable section

/-- Let `P` be the Braid parameters over ML-KEM with finite-payload Reed–Solomon codes and the
set-based decoders (`Bounded.parameters`). Let `A` be an adversary against Braid without
authentication that makes at most `q` sends, leaking or not. Let `ℬ` be `kemMixReduction A q`, run
on raw ML-KEM inputs through `MLKEM.Bounded.liftAdversary`, let `𝒞 := kdfMixReduction A q`, and
let `ε` be the correctness error of ML-KEM. Then, with the exposure functions `nativeExposure` for
both parties, `AdvInd(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞)) + q · ε`, where the IND-CPA
game is the one of ML-KEM. -/
-- ANCHOR: MLKEMBraidNoAuth_indistinguishability
theorem MLKEMBraid.NoAuth.indistinguishability
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} [SampleableType EpochKey] [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey) :
    let P := MLKEMBraid.Bounded.parameters p ring prims kdfOK
    let irl := MLKEM.incrementalRandLeak ring
      (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
      (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
    ∀ (A : Braid.NoAuth.Adversary P irl) (q : ℕ),
      SCKAScheme.SecuritySendQueryBound A q →
      let ℬ := MLKEM.Bounded.liftAdversary p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q)
      let 𝒞 := Braid.NoAuth.kdfMixReduction P rfl irl A q
      let ε := ((MLKEM.mlkemScheme p ring prims).correctnessError
        ProbCompRuntime.probComp).toReal
      SCKAScheme.sckaIndAdvantage
        (Braid.NoAuth.scheme P rfl irl) A
        (Braid.NoAuth.nativeExposure P irl)
        (Braid.NoAuth.nativeExposure P irl) ≤
        (q / 2 : ℝ) *
          (((MLKEM.mlkemScheme p ring prims).IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
            Braid.kdfAdvantage P.kdfOK 𝒞) + q * ε
-- ANCHOR_END: MLKEMBraidNoAuth_indistinguishability
    := by
  intro P irl A q hq
  dsimp only
  obtain ⟨hHdr, hEk, hCt1, hCt2⟩ := MLKEMBraid.Bounded.payloads_correct p
  refine le_trans (Braid.NoAuth.indistinguishability P rfl irl
    (ErasureCodePayload.Streaming.setDecoder_sound _ hHdr)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hEk)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hCt1)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hCt2) A q hq) ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact le_of_eq (congrArg ENNReal.toReal (MLKEM.Bounded.indCPAAdvantage_lift p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q))).symm
    · exact le_rfl
  · exact le_of_eq (congrArg (fun x => (q : ℝ) * x.toReal)
      (MLKEM.Bounded.correctnessError_eq p ring prims))

/-- Under the hypotheses of `MLKEMBraid.NoAuth.indistinguishability`, with the same `ℬ`, `𝒞` and
`ε`, `AdvSec(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞)) + 2q · ε`. The additional `q · ε` bounds
the probability that a correctness assertion fails. -/
-- ANCHOR: security
theorem MLKEMBraid.NoAuth.security
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} [SampleableType EpochKey] [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey) :
    let P := MLKEMBraid.Bounded.parameters p ring prims kdfOK
    let irl := MLKEM.incrementalRandLeak ring
      (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
      (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
    ∀ (A : Braid.NoAuth.Adversary P irl) (q : ℕ),
      SCKAScheme.SecuritySendQueryBound A q →
      let ℬ := MLKEM.Bounded.liftAdversary p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q)
      let 𝒞 := Braid.NoAuth.kdfMixReduction P rfl irl A q
      let ε := ((MLKEM.mlkemScheme p ring prims).correctnessError
        ProbCompRuntime.probComp).toReal
      SCKAScheme.sckaSecAdvantage
        (Braid.NoAuth.scheme P rfl irl) A
        (Braid.NoAuth.nativeExposure P irl)
        (Braid.NoAuth.nativeExposure P irl) ≤
        (q / 2 : ℝ) *
          (((MLKEM.mlkemScheme p ring prims).IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
            Braid.kdfAdvantage P.kdfOK 𝒞) + 2 * q * ε
-- ANCHOR_END: security
    := by
  intro P irl A q hq
  dsimp only
  obtain ⟨hHdr, hEk, hCt1, hCt2⟩ := MLKEMBraid.Bounded.payloads_correct p
  refine le_trans (Braid.NoAuth.security P rfl irl
    (ErasureCodePayload.Streaming.setDecoder_sound _ hHdr)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hEk)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hCt1)
    (ErasureCodePayload.Streaming.setDecoder_sound _ hCt2) A q hq) ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact le_of_eq (congrArg ENNReal.toReal (MLKEM.Bounded.indCPAAdvantage_lift p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q))).symm
    · exact le_rfl
  · exact le_of_eq (congrArg (fun x => 2 * (q : ℝ) * x.toReal)
      (MLKEM.Bounded.correctnessError_eq p ring prims))

end
