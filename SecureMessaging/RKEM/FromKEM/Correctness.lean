/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.FromKEM.Construction
public import ToVCVio.CryptoFoundations.KeyEncapMech
public import ToVCVio.EvalDist.Monad.Basic

/-!
# RKEM from KEM — Correctness

If the underlying KEM is `δ`-correct and its decapsulation is total, the RKEM of
[TripleRatchet, Fig. 26] is `(δ, 0)`-correct (`deltaCorrect`).

* **Key agreement.** The parties compare the keys of the underlying KEM's correctness
  experiment (`evalDistEq_keysAgreeA_correctnessExperiment`).
* **Updated-key distribution.** Encapsulation samples the updated pair by KEM key
  generation. Both experiments return this pair together with the public parameter `()`
  (`evalDistEq_updPairA_genPairA`).

Both parties run the same algorithms, so the two directions have identical experiments.
-/

@[expose] public section

open ToVCVio OracleSpec OracleComp ENNReal KEMScheme RKEMScheme

namespace kemRKEM

variable {K PK SK C : Type}

/-- `keysAgreeA` at the RKEM-from-KEM scheme has the same distribution as the underlying KEM's
own correctness experiment: the extra independent key pairs sampled along the way (`A`'s own fresh
pair, and the fresh pair generated inside `rencA`) don't affect the comparison. Holds
unconditionally, for any KEM (not just a correct one). -/
theorem evalDistEq_keysAgreeA_correctnessExperiment [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (total : TotalDecaps kem) :
    RKEMScheme.keysAgreeA (scheme kem total) =ᵈ kem.correctnessExperiment := by
  unfold RKEMScheme.keysAgreeA KEMScheme.correctnessExperiment
  simp only [scheme, rkeygen, renc, rdec, total.decaps_eq,
    map_eq_bind_pure_comp, Function.comp, pure_bind, bind_assoc]
  refine (EvalDistEq.bind_const kem.keygen _).trans ?_
  refine EvalDistEq.bind_right kem.keygen fun p : PK × SK =>
    EvalDistEq.bind_right (kem.encaps p.1) fun q : C × K => ?_
  simp only [Option.some.injEq, eq_comm (a := q.2)]
  exact EvalDistEq.bind_const _ _

/-- Encapsulation samples A's updated pair by KEM key generation. Both experiments return
the public parameter `()` and the pair, independently of whether the shared keys agree. -/
theorem evalDistEq_updPairA_genPairA
    (kem : KEMScheme ProbComp K PK SK C) (total : TotalDecaps kem) :
    (scheme kem total).updPairA =ᵈ (scheme kem total).genPairA := by
  simp only [updPairA, genPairA, scheme, rkeygen, renc, rdec, pure_bind, bind_assoc, Prod.mk.eta]
  refine (EvalDistEq.bind_const kem.keygen _).trans ?_
  refine .trans ?_ (EvalDistEq.bind_const kem.keygen _)
  refine EvalDistEq.bind_right _ fun p => ?_
  refine .trans ?_ (EvalDistEq.bind_const (kem.encaps p.1) _)
  exact EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

/-- A `δ`-correct KEM with total decapsulation yields a `(δ, 0)`-correct RKEM. -/
-- ANCHOR: deltaCorrect
theorem deltaCorrect [DecidableEq K] (kem : KEMScheme ProbComp K PK SK C)
    (total : TotalDecaps kem) (δ : ℝ≥0∞) (hkem : kem.deltaCorrect ProbCompRuntime.probComp δ) :
    RKEMScheme.deltaCorrect (scheme kem total) ProbCompRuntime.probComp δ 0
-- ANCHOR_END: deltaCorrect
    := by
  have hcorr : (scheme kem total).correctnessErrorA ProbCompRuntime.probComp ≤ δ := by
    unfold RKEMScheme.correctnessErrorA
    rw [ProbCompRuntime.probComp_evalDist,
      (evalDistEq_keysAgreeA_correctnessExperiment kem total).evalDist_eq,
      ← ProbCompRuntime.probComp_evalDist]
    exact hkem
  have hdist : (scheme kem total).updateKeyDistErrorA ProbCompRuntime.probComp ≤ 0 := by
    unfold RKEMScheme.updateKeyDistErrorA
    let : MeasurableSpace (Unit × PK × SK) := ⊤
    rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist,
      (evalDistEq_updPairA_genPairA kem total).evalDist_eq, MeasureTheory.Measure.statEDist_self]
  exact ⟨⟨hcorr, hcorr⟩, hdist, hdist⟩

/-- **Perfect correctness** of the RKEM-from-KEM construction, as the `δ = 0` special case of
`deltaCorrect`: if the underlying KEM is perfectly correct, so is the construction. -/
theorem deltaCorrect_of_perfectlyCorrect [DecidableEq K] (kem : KEMScheme ProbComp K PK SK C)
    (total : TotalDecaps kem) (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp) :
    RKEMScheme.deltaCorrect (scheme kem total) ProbCompRuntime.probComp 0 0 :=
  deltaCorrect kem total 0
    ((correctnessError_eq_zero_iff_perfectlyCorrect kem ProbCompRuntime.probComp).mpr hkem).le

end kemRKEM
