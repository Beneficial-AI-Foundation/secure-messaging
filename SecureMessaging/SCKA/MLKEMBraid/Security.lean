/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth
public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Unkeyed
public import SecureMessaging.SCKA.MLKEMBraid.BoundedInstances
public import ToVCVio.EvalDist.BoolDist

/-!
# Passive SCKA security of ML-KEM Braid without internal authentication

Consider Braid with unit tags and an incremental KEM with randomness leakage. Let `A` be an
SCKA adversary that controls delivery of recorded messages and may request corruptions and
leaking sends. Let `q` bound the total number of ordinary and leaking sends by both parties on
every response path (`SCKAScheme.SecuritySendQueryBound A q`).

Under `nativeExposure`, corruption exposes the current epoch exactly when the party holds a
decapsulation key or first-stage encapsulation state. A leaking send exposes the current epoch
exactly when it generates a key pair or runs first-stage encapsulation.

A uniform challenge bit determines whether eligible challenges return recorded keys (`false`)
or independent uniform keys (`true`). In the indistinguishability game, `A` wins by guessing
this bit. In the security game, a failed correctness assertion also counts as a win.
Write `AdvInd(A)` and `AdvSec(A)` for `|Pr[win] - 1/2|` in the respective games.

The reductions construct two adversaries from `A` and `q`.

- The IND-CPA adversary `ℬ := kemMixReduction … A q` receives a public key, a ciphertext and
  either the encapsulated shared secret or an independent uniform key.
- The KDF adversary `𝒞 := kdfMixReduction … A q` chooses an epoch label `e`, then receives
  `kdfOK u e` for a fresh uniform shared secret `u` or an independent uniform epoch key.

Each reduction's advantage is the absolute difference between its acceptance probabilities
for the two possible challenges.

Both bounds are the instance, for the authenticator with unit state, of the argument for
authenticators that ignore epoch keys (`Auth.Reduction.Unkeyed`). It uses the ideal game, the
simulation of an epoch and the deferral of its KEM samples of `Braid.Auth.security`, under the
unkeyed exposure policy.

**Main results** (`Braid.NoAuth.indistinguishability`, `Braid.NoAuth.security`). Let `ε` be the
KEM correctness error and `β` the weighted sum of the two reductions' advantages defined below.
If all four stream decoders are sound for their erasure codes, then the advantages of `A`
under `nativeExposure` satisfy

```text
AdvInd(A) ≤ β + q · ε
AdvSec(A) ≤ β + 2q · ε

β := (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞))
```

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

namespace Braid.NoAuth

variable (P : Parameters ProbComp) [SampleableType P.EpochKey] [DecidableEq P.EpochKey]
  (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)

omit [SampleableType P.EpochKey] [DecidableEq P.EpochKey] in
/-- The update of the authenticator `auth P hMac` ignores the epoch key. -/
theorem auth_keyIndependent : (auth P hMac).KeyIndependent := fun _ _ _ _ => rfl

/-- The IND-CPA adversary against `P.kem` constructed from `A` and `q`: it embeds its public key
and ciphertext at an epoch `e` drawn uniformly from `{1, …, q}`, and the key derived from its
challenge key (`Auth.Proof.unkeyedKemReduction`). -/
-- ANCHOR: kemMixReduction
def kemMixReduction (A : Adversary P irl) (q : ℕ) : P.kem.IND_CPA_Adversary :=
  Auth.Proof.unkeyedKemReduction (P := ⟨P, irl, false⟩) (auth P hMac) (pure ()) A q
-- ANCHOR_END: kemMixReduction

/-- The key-derivation adversary constructed from `A` and `q`: it chooses an epoch `e` drawn
uniformly from `{1, …, q}` as its label and embeds its challenge key at `e`
(`Auth.Proof.unkeyedKdfReduction`). -/
-- ANCHOR: kdfMixReduction
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : KDFContextAdversary P.EpochKey :=
  Auth.Proof.unkeyedKdfReduction (P := ⟨P, irl, false⟩) (auth P hMac) (pure ()) A q
-- ANCHOR_END: kdfMixReduction

/-- The security oracles of Braid without authentication under `nativeExposure` are those under
the unkeyed policy of the proof games, which reads the exposure of a leaking send from the
sender's state. -/
private theorem securityImpl_nativeExposure (b : Bool) :
    SCKAScheme.sckaSecurityImpl b (nativeExposure P irl) (nativeExposure P irl)
        (scheme P hMac irl) =
      SCKAScheme.sckaSecurityImpl b (Auth.Proof.vuln ⟨P, irl, false⟩ Unit)
        (Auth.Proof.vuln ⟨P, irl, false⟩ Unit) (scheme P hMac irl) := by
  have hc : (nativeExposure P irl).corrupt = (Auth.Proof.vuln ⟨P, irl, false⟩ Unit).corrupt := by
    funext st
    cases st <;> simp [nativeExposure, vuln, Auth.Proof.vuln, Auth.Proof.Config.secretSpan,
      State.holdsSecret, State.epoch]
  have hA : SCKAScheme.oracleSendArleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendArleak (Auth.Proof.vuln ⟨P, irl, false⟩ Unit).rleak
        (scheme P hMac irl) := by
    funext u
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendArleak_run_eq, SCKAScheme.oracleSendArleak_run_eq]
    generalize s.stA = st
    cases st <;> simp [scheme, Braid.scheme, Braid.sendRleak, nativeExposure, sendExposure,
      Auth.Proof.vuln, Auth.Proof.Config.secretSpan, State.samplesRand, State.epoch,
      map_eq_bind_pure_comp]
  have hB : SCKAScheme.oracleSendBrleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendBrleak (Auth.Proof.vuln ⟨P, irl, false⟩ Unit).rleak
        (scheme P hMac irl) := by
    funext u
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendBrleak_run_eq, SCKAScheme.oracleSendBrleak_run_eq]
    generalize s.stB = st
    cases st <;> simp [scheme, Braid.scheme, Braid.sendRleak, nativeExposure, sendExposure,
      Auth.Proof.vuln, Auth.Proof.Config.secretSpan, State.samplesRand, State.epoch,
      map_eq_bind_pure_comp]
  simp only [SCKAScheme.sckaSecurityImpl, hc, hA, hB]

end Braid.NoAuth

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
  let C : Auth.Proof.Config := ⟨P, irl, false⟩
  have hSound : C.DecodersSound := ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩
  have h := Auth.Proof.security_ind_le_hybrid_gap (P := C) (auth P hMac) (pure ()) hSound A q hq
  have hgap := Auth.Proof.hybrid_gap_eq_unkeyedReductions (P := C) (auth P hMac) (pure ()) A q
    hSound (auth_keyIndependent P hMac)
  rw [hgap] at h
  have hV : SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A (nativeExposure P irl)
      (nativeExposure P irl) = SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A
        (Auth.Proof.vuln C Unit) (Auth.Proof.vuln C Unit) := by
    simp only [SCKAScheme.sckaIndAdvantage, SCKAScheme.indExp, securityImpl_nativeExposure, C]
  rw [hV, KEMScheme.IND_CPA_Advantage_eq_fixed_branch_dist,
    ENNReal.absDiff_toReal (prEvent_ne_top _) (prEvent_ne_top _), kdfAdvantage,
    ToVCVio.toReal_boolDist_evalDist]
  have key (x y : ℝ) : |(q : ℝ) * (x + y)| / 2 ≤ q / 2 * (|x| + |y|) := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [abs_mul, abs_of_nonneg hq0]
    nlinarith [mul_le_mul_of_nonneg_left (abs_add_le x y) hq0]
  exact h.trans (add_le_add (key _ _) le_rfl)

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
  let C : Auth.Proof.Config := ⟨P, irl, false⟩
  have hδ : (q : ENNReal) * P.kem.correctnessError ProbCompRuntime.probComp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle := SCKAScheme.sckaSecAdvantage_le_add (scheme P hMac irl) A
    (nativeExposure P irl) (nativeExposure P irl) hδ fun ik stA hA stB hB b => by
      simp only [scheme, Braid.scheme, support_pure, Set.mem_singleton_iff] at hA hB
      subst hA hB
      rw [securityImpl_nativeExposure]
      exact Auth.Proof.correctness_failure_le_security (P := C) (auth P hMac) (pure ())
        ⟨hHdrSound, hEkSound, hCt1Sound, hCt2Sound⟩ b A q hq ik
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
