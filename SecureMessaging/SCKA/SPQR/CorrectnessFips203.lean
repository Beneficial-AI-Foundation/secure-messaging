/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Correctness
public import SecureMessaging.KEM.MLKEM.Correctness
public import SecureMessaging.KEM.MLKEM.Correctness.EasyCryptBoundary

/-!
# SPQR v1 correctness with concrete ML-KEM-768 rates

Let `Π := v1Scheme …` be SPQR v1 and `G(Adv) := SCKAScheme.correctnessExp Π Adv` its correctness
game. `v1Scheme_correctness_error_le` bounds `1 - Pr[G(Adv) = true]` by `q · ε`, where `ε` is the
correctness error of ML-KEM-768. This file gives two conditional bounds on `ε`.

## Main results

If `Adv` makes at most `q` send queries, then

* `v1Scheme_correctness_error_le_of_deltaCorrect`: `1 - Pr[G(Adv) = true] ≤ q · δ` for every `δ`
  such that ML-KEM-768 is `δ`-correct;
* `v1Scheme_correctness_error_le_fips203`: `1 - Pr[G(Adv) = true] ≤ q · 2^(-164.8)`, under the
  unproved premise `MLKEM.CoefficientFailureBound`;
* `v1Scheme_correctness_error_le_easycrypt`:
  `1 - Pr[G(Adv) = true] ≤ q · (failprob + hsadv + 2 · prfadv)`, under the bounds on the EasyCrypt
  quantities. It depends on the axioms `MLKEM.EasyCryptMLKEM768.romCorrectnessError_le` and
  `MLKEM.EasyCryptMLKEM768.correctnessError_le_romCorrectnessError`.
-/

@[expose] public section

open OracleComp KEMScheme ENNReal
open ErasureCode.SPQRReedSolomon (Chunk GF16)

namespace SPQR

variable {InitKey AuthState EpochKey Mac : Type} [DecidableEq EpochKey]
  (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
  (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
  (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
  (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
  (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
  (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
  (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
  (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
  (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
  (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
  (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
  (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
  (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState
    v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac)
  (sampleInitKey : ProbComp InitKey)
  (adv : SCKAScheme.SCKACorrectnessAdversary (Chunked.Message (Chunk GF16)))
  (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q)

include hq

/-- Let ML-KEM-768 be `δ`-correct and let `adv` make at most `q` send queries. Then `adv` makes
the correctness flag of SPQR v1 false with probability at most `q · δ`. -/
-- ANCHOR: SPQR_v1Scheme_correctness_error_le_of_deltaCorrect
theorem v1Scheme_correctness_error_le_of_deltaCorrect {δ : ℝ≥0∞}
    (hδ : MLKEM.mlkem768Scheme.deltaCorrect ProbCompRuntime.probComp δ) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤ (q : ℝ≥0∞) * δ
-- ANCHOR_END: SPQR_v1Scheme_correctness_error_le_of_deltaCorrect
    := by
  refine (v1Scheme_correctness_error_le kdfOK serializeHdr parseHdr parseHdr_serializeHdr
    serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
    serializeCt2 parseCt2 parseCt2_serializeCt2 auth sampleInitKey adv q hq).trans ?_
  gcongr
  exact hδ

/-- Let `hModel` be the coefficient-distribution comparison `MLKEM.CoefficientFailureBound` for
ML-KEM-768, and let `adv` make at most `q` send queries. Then `adv` makes the correctness flag of
SPQR v1 false with probability at most `q · 2^(-164.8)`. -/
-- ANCHOR: SPQR_v1Scheme_correctness_error_le_fips203
theorem v1Scheme_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem768Primitives) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
-- ANCHOR_END: SPQR_v1Scheme_correctness_error_le_fips203
    :=
  v1Scheme_correctness_error_le_of_deltaCorrect kdfOK serializeHdr parseHdr parseHdr_serializeHdr
    serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
    serializeCt2 parseCt2 parseCt2_serializeCt2 auth sampleInitKey adv q hq
    (MLKEM.deltaCorrect_mlkem768 hModel)

/-- Let `failprob`, `hsadv` and `prfadv` bound the EasyCrypt quantities of ML-KEM-768 as in
`MLKEM.deltaCorrect_mlkem768_easycrypt_of_le`, and let `adv` make at most `q` send queries. Then
`adv` makes the correctness flag of SPQR v1 false with probability at most
`q · (failprob + hsadv + 2 · prfadv)`. The proof uses the axioms
`MLKEM.EasyCryptMLKEM768.romCorrectnessError_le` and
`MLKEM.EasyCryptMLKEM768.correctnessError_le_romCorrectnessError`. -/
-- ANCHOR: SPQR_v1Scheme_correctness_error_le_easycrypt
theorem v1Scheme_correctness_error_le_easycrypt {failprob hsadv prfadv : ℝ≥0∞}
    (hcb : MLKEM.EasyCryptMLKEM768.correctnessBoundError ≤ failprob)
    (hhs : MLKEM.EasyCryptMLKEM768.smoothingAdvantage ≤ hsadv)
    (hkg : MLKEM.EasyCryptMLKEM768.keygenPRFAdvantage ≤ prfadv)
    (henc : MLKEM.EasyCryptMLKEM768.encapsPRFAdvantage ≤ prfadv) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) * (failprob + hsadv + 2 * prfadv)
-- ANCHOR_END: SPQR_v1Scheme_correctness_error_le_easycrypt
    :=
  v1Scheme_correctness_error_le_of_deltaCorrect kdfOK serializeHdr parseHdr parseHdr_serializeHdr
    serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
    serializeCt2 parseCt2 parseCt2_serializeCt2 auth sampleInitKey adv q hq
    (MLKEM.deltaCorrect_mlkem768_easycrypt_of_le hcb hhs hkg henc)

end SPQR
