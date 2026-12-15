/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security
public import SecureMessaging.SCKA.MLKEMBraid.BoundedInstances

/-!
# ML-KEM Braid without internal authentication

`Braid.NoAuth.scheme` is Braid with the authenticator `auth`, which keeps no state, emits unit
tags and accepts every tag.

**Exposure policy** (`nativeExposure`). Corrupting a party in state `st` exposes the epochs
`vuln st`: the current epoch exactly when `st` holds a decapsulation key or a first-stage
encapsulation state. A leaking send exposes the current epoch exactly when it generates a key
pair or runs first-stage encapsulation (`sendExposure`). For every possible leaking send from
`st` with successor state `st'` and disclosed coins `coins`, this is the rule of [SCKA, Fig. 1]
(`sendExposure_eq_delta`):

`sendExposure st coins = vuln st' \ vuln st`.

**Security** (`Braid.NoAuth.indistinguishability`, `Braid.NoAuth.security`). Let `A` be an SCKA
adversary that makes at most `q` ordinary or leaking sends on every response path, counting both
parties (`SCKAScheme.SecuritySendQueryBound A q`). Let `ε` be the KEM correctness error. If all
four stream decoders are sound for their erasure codes, then the advantages of `A` under
`nativeExposure` satisfy

```text
AdvInd(A) ≤ β + q · ε
AdvSec(A) ≤ β + 2q · ε

β := (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞))
```

for the IND-CPA adversary `ℬ := kemMixReduction … A q` and the key-derivation adversary
`𝒞 := kdfMixReduction … A q`. Both bounds are the instance, for `auth`, of the bounds for
authenticators whose update ignores the epoch key (`Braid.security_of_keyIndependent`):
`nativeExposure` and `Braid.vulnUnkeyed` define the same security oracles.

**Scope.** `MLKEMBraid.NoAuth` specializes both bounds to finite-payload Reed–Solomon codes
and raw ML-KEM (`MLKEM.Bounded.liftAdversary`, `MLKEM.Bounded.correctnessError_eq`).

- The ML-KEM model takes ring operations and hash primitives as parameters. Relating the hash
  arguments `vector seed` to `ek_seed ‖ ek_vector`, establishing SHA-3/SHAKE semantics and
  bounding `ε` numerically require further results, including `NTTRingLaws` and
  `CoefficientFailureBound`. The specification's HKDF also requires separate analysis.
- Composition with messaging requires a separate proof. The model excludes C/FFI code, NTT
  implementations, entropy and sampler failure, constant time and physical erasure.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace Braid.NoAuth

/-- The authenticator with unit state and unit tags that accepts every tag. -/
-- ANCHOR: noAuthAuthenticator
def auth (P : Parameters ProbComp) (hMac : P.Mac = Unit) :
    RatchetedAuthenticator Unit P.EpochKey Unit
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac where
  init := fun _ _ => ()
  update := fun _ _ _ => ()
  macHeader := fun _ _ _ => hMac.symm ▸ ()
  macCiphertext := fun _ _ _ => hMac.symm ▸ ()
  verifyHeader := fun _ _ _ _ => true
  verifyCiphertext := fun _ _ _ _ => true
  verifyHeader_correct := fun _ _ _ => rfl
  verifyCiphertext_correct := fun _ _ _ => rfl
-- ANCHOR_END: noAuthAuthenticator

/-- The Braid scheme with the authenticator `auth`. -/
-- ANCHOR: noAuthScheme
def scheme (P : Parameters ProbComp)
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc) :=
  Braid.scheme P (auth P hMac) irl (pure ())
-- ANCHOR_END: noAuthScheme

/-- A Boolean-output adversary for the SCKA security interface of Braid without
authentication. -/
abbrev Adversary (P : Parameters ProbComp)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  Braid.SecurityAdversary P Unit irl

/-- The epochs that revealing the local state exposes: none before key generation, while
awaiting a header, after receiving a header and before first-stage encapsulation, or after the
second stage of encapsulation, when the state keeps only the encoder of `ct₂` (`ct2Sampled`).
Otherwise the current epoch. -/
-- ANCHOR: noAuthVuln
def vuln {P : Parameters ProbComp} (st : State P Unit) : Finset ℕ :=
  match st with
  | .keysUnsampled .. | .noHeaderReceived .. | .headerReceived .. | .ct2Sampled .. => ∅
  | _ => {st.epoch}
-- ANCHOR_END: noAuthVuln

/-- The epochs that a send exposes when it reveals its coins: the current epoch for the coins of
key generation or of first-stage encapsulation, and none otherwise. -/
-- ANCHOR: noAuthSendExposure
def sendExposure {P : Parameters ProbComp} {KeygenRand Encaps1Rand : Type}
    (st : State P Unit) (coins : SendRand KeygenRand Encaps1Rand) : Finset ℕ :=
  match coins with
  | .none => ∅
  | .keygen _ | .encaps1 _ => {st.epoch}
-- ANCHOR_END: noAuthSendExposure

/-- The exposure functions of Braid without authentication: `vuln` for corruption and
`sendExposure` for a send that reveals its coins. -/
-- ANCHOR: nativeExposure
def nativeExposure (P : Parameters ProbComp)
    (irl : P.kem.IncrementalRandLeak P.inc) :
    SCKAScheme.VulnerableEpochs (State P Unit)
      (SendRand irl.KeygenRand irl.Encaps1Rand) where
  corrupt := vuln
  rleak := sendExposure
-- ANCHOR_END: nativeExposure

/-- On every output of the leaking send from `st`, the epochs that the coins expose are
`vuln st' \ vuln st`, where `st'` is the new state. This is the rule of [SCKA, Fig. 1]. -/
-- ANCHOR: noAuthSendExposure_eq_delta
theorem sendExposure_eq_delta
    (P : Parameters ProbComp) (hMac : P.Mac = Unit)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (st : State P Unit)
    (out : SendResult P Unit × SendRand irl.KeygenRand irl.Encaps1Rand)
    (hout : out ∈ support
      (Braid.sendRleak P irl (auth P hMac) st)) :
    (nativeExposure P irl).rleak st out.2 = vuln out.1.state \ vuln st
-- ANCHOR_END: noAuthSendExposure_eq_delta
    := by
  cases st
  case keysUnsampled e a =>
    simp only [Braid.sendRleak, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨⟨⟨pk, sk⟩, r⟩, _, rfl⟩ := hout
    simp [nativeExposure, sendExposure, vuln, State.epoch]
  case headerReceived e a hdr dec =>
    simp only [Braid.sendRleak, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨⟨⟨es, ct1, k⟩, r⟩, _, rfl⟩ := hout
    simp [nativeExposure, sendExposure, vuln, State.epoch]
  all_goals
    simp only [Braid.sendRleak, Braid.send, map_pure, mem_support_pure_iff] at hout
    subst hout
    simp [nativeExposure, sendExposure, vuln, State.epoch]

variable (P : Parameters ProbComp) [SampleableType P.EpochKey] [DecidableEq P.EpochKey]
  (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)

omit [SampleableType P.EpochKey] [DecidableEq P.EpochKey] in
/-- The update of the authenticator `auth P hMac` ignores the epoch key. -/
theorem auth_keyIndependent : (auth P hMac).KeyIndependent := fun _ _ _ _ => rfl

/-- The IND-CPA adversary against `P.kem` constructed from `A` and `q`: it embeds its public key
and ciphertext at an epoch `e` drawn uniformly from `{1, …, q}`, and the key derived from its
challenge key (`Braid.unkeyedKemReduction`). -/
-- ANCHOR: kemMixReduction
def kemMixReduction (A : Adversary P irl) (q : ℕ) : P.kem.IND_CPA_Adversary :=
  Braid.unkeyedKemReduction P (auth P hMac) (pure ()) irl A q
-- ANCHOR_END: kemMixReduction

/-- The key-derivation adversary constructed from `A` and `q`: it chooses an epoch `e` drawn
uniformly from `{1, …, q}` as its label and embeds its challenge key at `e`
(`Braid.unkeyedKdfReduction`). -/
-- ANCHOR: kdfMixReduction
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : KDFContextAdversary P.EpochKey :=
  Braid.unkeyedKdfReduction P (auth P hMac) (pure ()) irl A q
-- ANCHOR_END: kdfMixReduction

/-- The security oracles of Braid without authentication under `nativeExposure` are those under
`Braid.vulnUnkeyed`, which reads the exposure of a leaking send from the sender's state. -/
private theorem securityImpl_nativeExposure (b : Bool) :
    SCKAScheme.sckaSecurityImpl b (nativeExposure P irl) (nativeExposure P irl)
        (scheme P hMac irl) =
      SCKAScheme.sckaSecurityImpl b (vulnUnkeyed P irl Unit)
        (vulnUnkeyed P irl Unit) (scheme P hMac irl) := by
  have hc : (nativeExposure P irl).corrupt = (vulnUnkeyed P irl Unit).corrupt := by
    funext st
    cases st <;> simp [nativeExposure, vuln, vulnUnkeyed, State.holdsSecret, State.epoch]
  have hA : SCKAScheme.oracleSendArleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendArleak (vulnUnkeyed P irl Unit).rleak
        (scheme P hMac irl) := by
    funext u
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendArleak_run_eq, SCKAScheme.oracleSendArleak_run_eq]
    generalize s.stA = st
    cases st <;> simp [scheme, Braid.scheme, Braid.sendRleak, nativeExposure, sendExposure,
      vulnUnkeyed, State.samplesRand, State.epoch, map_eq_bind_pure_comp]
  have hB : SCKAScheme.oracleSendBrleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendBrleak (vulnUnkeyed P irl Unit).rleak
        (scheme P hMac irl) := by
    funext u
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendBrleak_run_eq, SCKAScheme.oracleSendBrleak_run_eq]
    generalize s.stB = st
    cases st <;> simp [scheme, Braid.scheme, Braid.sendRleak, nativeExposure, sendExposure,
      vulnUnkeyed, State.samplesRand, State.epoch, map_eq_bind_pure_comp]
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
  have h := Braid.indistinguishability_of_keyIndependent P (auth P hMac) irl (pure ()) hHdrSound
    hEkSound hCt1Sound hCt2Sound (auth_keyIndependent P hMac) A q hq
  have hV : SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A (nativeExposure P irl)
      (nativeExposure P irl) = SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A
        (vulnUnkeyed P irl Unit) (vulnUnkeyed P irl Unit) := by
    simp only [SCKAScheme.sckaIndAdvantage, SCKAScheme.indExp, securityImpl_nativeExposure]
  rw [hV]
  exact h

/-- Under the hypotheses of `Braid.NoAuth.indistinguishability`, with the same `ℬ`, `𝒞` and `ε`,
`AdvSec(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvKDF(𝒞)) + 2q · ε`. The additional `q · ε` bounds the
probability that a correctness assertion fails
(`Braid.Security.correctness_failure_le_security`). -/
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
  have h := Braid.security_of_keyIndependent P (auth P hMac) irl (pure ()) hHdrSound
    hEkSound hCt1Sound hCt2Sound (auth_keyIndependent P hMac) A q hq
  have hV : SCKAScheme.sckaSecAdvantage (scheme P hMac irl) A (nativeExposure P irl)
      (nativeExposure P irl) = SCKAScheme.sckaSecAdvantage (scheme P hMac irl) A
        (vulnUnkeyed P irl Unit) (vulnUnkeyed P irl Unit) := by
    simp only [SCKAScheme.sckaSecAdvantage, SCKAScheme.securityExp, securityImpl_nativeExposure]
  rw [hV]
  exact h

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

/-!
## References

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/
