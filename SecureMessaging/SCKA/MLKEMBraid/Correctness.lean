/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Instances
public import SecureMessaging.SCKA.MLKEMBraid.Correctness.PotentialDrift

/-!
# ML-KEM Braid correctness

In each epoch of ML-KEM Braid one party samples a key pair of an incremental KEM and the other
encapsulates against it; both parties then derive the key of the epoch. The public key and the
ciphertext travel in erasure-coded chunks. `MLKEMBraid.Basic` traces one epoch.

Let:

* `Π := scheme P auth irl sampleInitKey` be the ML-KEM Braid SCKA scheme;
* `G(Adv) := SCKAScheme.correctnessExp Π Adv` be its correctness game for an adversary `Adv`;
* `ε := P.kem.correctnessError ProbCompRuntime.probComp` be the correctness error of the
  underlying KEM.

The adversary chooses which party sends and which recorded message each party receives. It names
a recorded message by its index, so it may omit, delay, reorder, duplicate or replay messages.
The game keeps a correctness flag. The flag becomes false when a receive refuses a recorded
message, or when one of the following checks fails:

* the two parties never output different keys for the same epoch;
* each party outputs at most one key per epoch;
* the receive of a message reports the epoch that its send reported;
* no send reports an epoch below the sender's current epoch;
* every epoch from `1` up to a party's current epoch has a key of that party.

Braid sends never refuse.

## Main results

If the four stream decoders of `P` are sound for their erasure codes (`StreamDecoder.Sound`)
and `Adv` makes at most `q` send queries (`SCKAScheme.SendQueryBound Adv q`), then

* `correctness_error_le`: `1 - Pr[G(Adv) = true] ≤ q · ε`;
* `mlkemBraidScheme_correctness_error_le`: the same bound for `mlkemBraidScheme` when its four
  erasure codes are correct, where `ε` is the correctness error of ML-KEM.

The bound limits violations of the correctness-game invariants. It does not guarantee that
decoding or key production ever happens: `StreamDecoder.Sound` holds for a decoder that never
decodes.

Deterministic decapsulation and deterministic second-stage encapsulation are part of `P`.
The scheme also takes an incremental-KEM randomness-leakage package `irl`.

## References

The protocol is Signal's *The ML-KEM Braid Protocol*
(https://signal.org/docs/specifications/mlkembraid/), sections 1.1 and 2.2 to 2.6. The correctness
game follows Definition 3.1, Figure 1, and Appendix B.1 of:

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267
-/

@[expose] public section
open OracleSpec OracleComp ENNReal

universe u

namespace Braid

/-- With sound stream decoders, every query preserves `CorrectnessInv auth ik` on supported
outcomes for every initial key `ik`. -/
theorem correctnessImpl_preserves_correctnessInv
    {P : Parameters ProbComp} [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (ik : InitKey) :
    QueryImpl.PreservesInv
      (SCKAScheme.sckaCorrectnessImpl (scheme P auth irl sampleInitKey))
      (CorrectnessInv auth ik) :=
  SCKAScheme.sckaCorrectnessImpl_preservesInv _
    (oracleSend_preserves_correctnessInv auth irl sampleInitKey ik true)
    (oracleSend_preserves_correctnessInv auth irl sampleInitKey ik false)
    (oracleRecv_preserves_correctnessInv auth irl sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound ik true)
    (oracleRecv_preserves_correctnessInv auth irl sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound ik false)

/-- With sound stream decoders, `CorrectnessInv auth` and `failurePotential` form a potential
bound for `scheme P auth irl sampleInitKey` with the KEM correctness error per send. -/
-- ANCHOR: Braid_potentialBound
noncomputable def potentialBound
    (P : Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2) :
    SCKAScheme.PotentialBound (scheme P auth irl sampleInitKey)
      (P.kem.correctnessError ProbCompRuntime.probComp)
-- ANCHOR_END: Braid_potentialBound
    :=
  SCKAScheme.PotentialBound.ofKeyed _ (CorrectnessInv auth) failurePotential
    (fun s hs => by
      simp only [failurePotential, hs, Bool.false_eq_true, ↓reduceIte, Std.le_refl])
    (fun ik _ stA hA stB hB => by
      simp only [scheme, mem_support_pure_iff] at hA hB
      subst hA hB
      refine ⟨Or.inr ⟨_, transcriptConsistent_initGameState auth ik⟩, ?_⟩
      simp only [failurePotential, SCKAScheme.initGameState, initA, initB, ↓reduceIte,
          currentEpochFailure, State.epoch, State.controlPosition, ne_eq, not_true_eq_false,
          pairFailure])
    (correctnessImpl_preserves_correctnessInv auth irl sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound)
    (wp_failurePotential_query_le auth irl sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound)

/-- With sound stream decoders, every adversary making at most `q` sends across both parties causes
a false correctness flag with probability at most `q` times the KEM correctness error. -/
-- ANCHOR: Braid_correctness_error_le
theorem correctness_error_le
    (P : Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message P.Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← SCKAScheme.correctnessExp (scheme P auth irl sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * P.kem.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: Braid_correctness_error_le
    :=
  SCKAScheme.correctness_error_le_of_potential _
    (potentialBound P auth irl sampleInitKey hHdrSound hEkSound hCt1Sound hCt2Sound) adv q hq

end Braid

namespace MLKEMBraid

/-- The bound of `Braid.correctness_error_le` for `mlkemBraidScheme`, using the correctness error of
`MLKEM.mlkemScheme p ring prims`. -/
-- ANCHOR: MLKEMBraid_correctness_error_le
theorem mlkemBraidScheme_correctness_error_le
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {InitKey AuthState EpochKey Mac Sym : Type}
    [DecidableEq EpochKey] [DecidableEq Sym]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (ecpHdr : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).PKheader × Mac) Sym)
    (ecpEk : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).PKvector Sym)
    (ecpCt1 : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).C₁ Sym)
    (ecpCt2 : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).C₂ × Mac) Sym)
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState
      (MLKEM.mlkemIncremental p ring prims).PKheader
      ((MLKEM.mlkemIncremental p ring prims).C₁ ×
        (MLKEM.mlkemIncremental p ring prims).C₂) Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrCorrect : ecpHdr.ec.Correct)
    (hEkCorrect : ecpEk.ec.Correct)
    (hCt1Correct : ecpCt1.ec.Correct)
    (hCt2Correct : ecpCt2.ec.Correct)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Braid.Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (mlkemBraidScheme p ring prims kdfOK
          ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) *
        (MLKEM.mlkemScheme p ring prims).correctnessError
          ProbCompRuntime.probComp
-- ANCHOR_END: MLKEMBraid_correctness_error_le
    := by
    let P₀ := mlkemBraidParameters p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2
    let : DecidableEq P₀.K := by
      change DecidableEq MLKEM.SharedSecret
      infer_instance
    let : DecidableEq P₀.EpochKey := by
      change DecidableEq EpochKey
      infer_instance
    let : DecidableEq P₀.Sym := by
      change DecidableEq Sym
      infer_instance
    exact Braid.correctness_error_le P₀ auth
      (MLKEM.mlkemIncrementalRandLeak p ring prims) sampleInitKey
      (ErasureCodePayload.Streaming.setDecoder_sound _ hHdrCorrect)
      (ErasureCodePayload.Streaming.setDecoder_sound _ hEkCorrect)
      (ErasureCodePayload.Streaming.setDecoder_sound _ hCt1Correct)
      (ErasureCodePayload.Streaming.setDecoder_sound _ hCt2Correct) adv q hq

end MLKEMBraid
