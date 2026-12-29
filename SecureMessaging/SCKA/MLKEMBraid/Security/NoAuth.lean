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

This module instantiates the Braid security theorems for the *trivial authenticator*
`Braid.NoAuth.auth`, which keeps no state, emits unit tags and accepts every tag.

**Exposure policy** (`nativeExposure`). Let `st` be a party state at an epoch `e`.

- *Corruption* (`vuln`). Corrupting `st` exposes `{e}` if `st` holds a decapsulation key or a
  first-stage encapsulation state, and `∅` otherwise.
- *Leaking send* (`sendExposure`). A leaking send from `st` exposes `{e}` if it draws fresh
  coins, and `∅` otherwise. For the successor state `st'` of the send, this set equals
  `vuln st' \ vuln st`, the exposure that [SCKA, Fig. 1] derives from the corruption exposure
  (`sendExposure_eq_delta`).

**Security** (`Braid.NoAuth.indistinguishability`, `Braid.NoAuth.security`). The update of `auth`
ignores the epoch key, and `nativeExposure` defines the same security oracles as
`Braid.vulnUnkeyed`. The bounds of `Braid.security_of_keyIndependent` therefore apply: if the
stream decoders are sound and the adversary `A` makes at most `q` sends, then

```text
AdvInd(A) ≤ β + q · ε
AdvSec(A) ≤ β + 2q · ε

β := (q / 2) · (AdvINDCPA(ℬ) + AdvPRF(𝒞))
```

where `ε` is the KEM correctness error, `ℬ := kemMixReduction … A q` and
`𝒞 := kdfMixReduction … A q`.

**ML-KEM instance** (`MLKEMBraid.NoAuth`). Both bounds hold for raw ML-KEM with finite-payload
Reed–Solomon codes. The ML-KEM model takes its ring operations and hash primitives as
parameters, and gives no numerical bound on `ε`.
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

/-- The epochs exposed by corrupting a party in state `st`: the current epoch if `st` holds a
decapsulation key or a first-stage encapsulation state, and no epoch otherwise. -/
-- ANCHOR: noAuthVuln
def vuln {P : Parameters ProbComp} (st : State P Unit) : Finset ℕ :=
  match st with
  | .keysUnsampled .. | .noHeaderReceived .. | .headerReceived .. | .ct2Sampled .. => ∅
  | _ => {st.epoch}
-- ANCHOR_END: noAuthVuln

/-- The epochs exposed by the coins of a leaking send from `st`: the current epoch for the coins
of key generation or of first-stage encapsulation, and no epoch otherwise. -/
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

/-- On every output of the leaking send from `st`, with new state `st'`, the coins expose
`vuln st' \ vuln st`. The separate leaking-send exposure `sendExposure` thus coincides with the
one that [SCKA, Fig. 1] derives from the corruption exposure. -/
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
    simp only [nativeExposure, sendExposure, State.epoch, vuln, Finset.sdiff_empty]
  case headerReceived e a hdr dec =>
    simp only [Braid.sendRleak, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨⟨⟨es, ct1, k⟩, r⟩, _, rfl⟩ := hout
    simp only [nativeExposure, sendExposure, State.epoch, vuln, Finset.sdiff_empty]
  all_goals
    simp only [Braid.sendRleak, Braid.send, map_pure, mem_support_pure_iff] at hout
    subst hout
    simp only [nativeExposure, sendExposure, vuln, State.epoch, sdiff_self, Finset.bot_eq_empty]

variable (P : Parameters ProbComp) [SampleableType P.EpochKey] [DecidableEq P.EpochKey]
  (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)

omit [SampleableType P.EpochKey] [DecidableEq P.EpochKey] in
/-- The update of the authenticator `auth P hMac` ignores the epoch key. -/
theorem auth_keyIndependent : (auth P hMac).KeyIndependent := fun _ _ _ _ => rfl

/-- The IND-CPA adversary `ℬ` against `P.kem` constructed from `A` and `q`:
`Braid.unkeyedKemReduction` for the trivial authenticator. -/
-- ANCHOR: kemMixReduction
def kemMixReduction (A : Adversary P irl) (q : ℕ) : P.kem.IND_CPA_Adversary :=
  Braid.unkeyedKemReduction P (auth P hMac) (pure ()) irl A q
-- ANCHOR_END: kemMixReduction

/-- The one-query PRF adversary `𝒞` against `P.kdfOK` constructed from `A` and `q`:
`Braid.unkeyedKdfReduction` for the trivial authenticator. -/
-- ANCHOR: kdfMixReduction
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : PRFScheme.PRFAdversary ℕ P.EpochKey :=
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
    cases st <;> simp only [nativeExposure, vuln, vulnUnkeyed, State.holdsSecret, State.epoch,
        Bool.false_eq_true, ↓reduceIte]
  have hA : SCKAScheme.oracleSendArleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendArleak (vulnUnkeyed P irl Unit).rleak
        (scheme P hMac irl) := by
    refine QueryImpl.ext fun u => ?_
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendArleak_run_eq, SCKAScheme.oracleSendArleak_run_eq]
    generalize s.stA = st
    cases st <;> simp only [nativeExposure, sendExposure, State.epoch, ne_eq,
        Finset.ne_empty_iff_nonempty, scheme, Braid.scheme, bind_pure_comp, map_eq_bind_pure_comp,
        sendRleak, bind_assoc, Function.comp_apply, pure_bind, Option.map_none,
        Finset.union_singleton, vulnUnkeyed, State.samplesRand, ↓reduceIte, Finset.empty_subset,
        inf_of_le_left, Finset.not_nonempty_empty, sup_of_le_left, Bool.false_eq_true,
        not_true_eq_false, Option.map_some]
  have hB : SCKAScheme.oracleSendBrleak (nativeExposure P irl).rleak (scheme P hMac irl) =
      SCKAScheme.oracleSendBrleak (vulnUnkeyed P irl Unit).rleak
        (scheme P hMac irl) := by
    refine QueryImpl.ext fun u => ?_
    cases u
    refine StateT.ext fun s => ?_
    rw [SCKAScheme.oracleSendBrleak_run_eq, SCKAScheme.oracleSendBrleak_run_eq]
    generalize s.stB = st
    cases st <;> simp only [nativeExposure, sendExposure, State.epoch, ne_eq,
        Finset.ne_empty_iff_nonempty, scheme, Braid.scheme, bind_pure_comp, map_eq_bind_pure_comp,
        sendRleak, bind_assoc, Function.comp_apply, pure_bind, Option.map_none,
        Finset.union_singleton, vulnUnkeyed, State.samplesRand, ↓reduceIte, Finset.empty_subset,
        inf_of_le_left, Finset.not_nonempty_empty, sup_of_le_left, Bool.false_eq_true,
        not_true_eq_false, Option.map_some]
  simp only [SCKAScheme.sckaSecurityImpl, hc, hA, hB]

end Braid.NoAuth

/-- **Indistinguishability of Braid without authentication.** Let:

* `P` be Braid parameters with tag space `Unit` and randomness leakage `irl`, whose four stream
  decoders are sound for their erasure codes;
* `A` be an SCKA adversary that makes at most `q` sends
  (`SCKAScheme.SecuritySendQueryBound A q`), under the exposure policy `nativeExposure`;
* `ℬ := kemMixReduction A q` and `𝒞 := kdfMixReduction A q`;
* `ε` be the correctness error of `P.kem`.

Then

`AdvInd(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvPRF(𝒞)) + q · ε`. -/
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
        (P.kdfPRF.prfAdvantage 𝒞).toReal) + q * ε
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

/-- **Security of Braid without authentication.** In the setting of
`Braid.NoAuth.indistinguishability`,

`AdvSec(A) ≤ (q / 2) · (AdvINDCPA(ℬ) + AdvPRF(𝒞)) + 2q · ε`.

The additional `q · ε` bounds the probability that a correctness assertion fails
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
        (P.kdfPRF.prfAdvantage 𝒞).toReal) + 2 * q * ε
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

/-- **Indistinguishability for ML-KEM.** The bound of `Braid.NoAuth.indistinguishability`, where:

* `P` is the Braid parameters over ML-KEM with finite-payload Reed–Solomon codes and set-based
  decoders (`Bounded.parameters`);
* `ℬ` is `kemMixReduction A q` run on raw ML-KEM inputs (`MLKEM.Bounded.liftAdversary`);
* `ε` and the IND-CPA advantage are those of ML-KEM. -/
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
            (P.kdfPRF.prfAdvantage 𝒞).toReal) + q * ε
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

/-- **Security for ML-KEM.** The bound of `Braid.NoAuth.security` in the setting of
`MLKEMBraid.NoAuth.indistinguishability`. -/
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
            (P.kdfPRF.prfAdvantage 𝒞).toReal) + 2 * q * ε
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
