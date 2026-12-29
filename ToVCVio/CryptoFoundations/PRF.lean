/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
module

public import VCVio.CryptoFoundations.PRF
public import ToVCVio.EvalDist.BoolDist
public import ToVCVio.OracleComp.EvalDist

/-!
# Additions to the PRF game of VCVio

The PRF advantage as a number in `ℝ`, and adversaries that make one query.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace PRFScheme

/-! ### The advantage in `ℝ`

VCVio's `prfAdvantage` takes values in `ℝ≥0∞`. Security bounds use its conversion to `ℝ`. -/

/-- Let `adversary` attack the PRF `prf`. Then its advantage, converted from `ℝ≥0∞` to `ℝ`, is
`|Pr[prfRealExperiment = true] - Pr[prfIdealExperiment = true]|`. -/
theorem toReal_prfAdvantage {K D R : Type} [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (adversary : PRFAdversary D R) :
    (prfAdvantage prf adversary).toReal =
      |(Pr{let x ← prf.prfRealExperiment adversary}[x = true]).toReal -
        (Pr{let x ← prfIdealExperiment adversary}[x = true]).toReal| :=
  ToVCVio.toReal_boolDist_evalDist _ _

/-! ### One-query adversaries

An adversary that queries its function oracle once, at an input `d` of its choice, receives the
value of the PRF at `d` under a fresh key in the real experiment, and a uniform value in the ideal
one. -/

variable {K D R : Type}

/-- The PRF experiment selected by a bit: the real experiment for `true`, and the ideal
experiment for `false`. -/
def prfExperiment [DecidableEq D] [SampleableType R] (prf : PRFScheme K D R)
    (adversary : PRFAdversary D R) : Bool → ProbComp Bool
  | true => prf.prfRealExperiment adversary
  | false => prfIdealExperiment adversary

/-- The one-query adversary: `context` chooses an input `d` and a state `st`, the adversary queries
its function oracle at `d`, and `guess st y` outputs a bit from the answer `y`. -/
-- ANCHOR: oneQuery
def oneQuery {σ : Type} (context : ProbComp (D × σ)) (guess : σ → R → ProbComp Bool) :
    PRFAdversary D R :=
  (do
    let p ← OracleComp.liftComp context (PRFOracleSpec D R)
    let y ← functionQuery p.1
    OracleComp.liftComp (guess p.2 y) (PRFOracleSpec D R) :
      OracleComp (PRFOracleSpec D R) Bool)
-- ANCHOR_END: oneQuery

/-- **One query to a PRF.** Let `F` be a PRF and `𝒜 := oneQuery context guess`. Then
`Pr[PRF-real_F(𝒜) = 1] = Pr[G_real = 1]` and `Pr[PRF-ideal(𝒜) = 1] = Pr[G_ideal = 1]` for the games

```text
G_real:   (d, st) ← context;  k ← F.keygen;  return guess st (F.eval k d)
G_ideal:  (d, st) ← context;  y ←$ R;        return guess st y
```
-/
theorem prEvent_prfExperiment_oneQuery [DecidableEq D] [SampleableType R] {σ : Type}
    (prf : PRFScheme K D R) (context : ProbComp (D × σ)) (guess : σ → R → ProbComp Bool)
    (real : Bool) :
    Pr{let b ← prfExperiment prf (oneQuery context guess) real}[b = true] =
      Pr{let b ← (do
        let (d, st) ← context
        if real then do
          let k ← prf.keygen
          guess st (prf.eval k d)
        else do
          let y ← ($ᵗ R : ProbComp R)
          guess st y)}[b = true] := by
  cases real
  · simp only [prfExperiment, prfIdealExperiment, oneQuery, simulateQ_bind,
      simulateQ_prfIdealQueryImpl_liftComp, simulateQ_prfIdealQueryImpl_functionQuery,
      Bool.false_eq_true, ↓reduceIte]
    simp only [QueryImpl.withCaching_apply, uniformSampleImpl_apply, bind_assoc, StateT.run'_eq,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp, StateT.run_get,
        pure_bind, bind_map_left, QueryCache.empty_apply, StateT.run_modifyGet, Functor.map_map,
        map_bind, id_map']
  · simp only [prfExperiment, prfRealExperiment, oneQuery, simulateQ_bind,
      simulateQ_prfRealQueryImpl_liftComp, simulateQ_prfRealQueryImpl_functionQuery, pure_bind,
      ↓reduceIte]
    exact (OracleComp.EvalDistEq.bind_bind_swap prf.keygen context _).prEvent_eq _

end PRFScheme
