/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.EvalDist.BoolDist
public import ToVCVio.EvalDist.Monad.Basic

/-!
# Real-valued Boolean distinguishing advantage

`ProbComp.boolDistAdvantage p q` is `|Pr[p = true] - Pr[q = true]|` in `ℝ`, the real value of
VCVio's Boolean distance `𝒟[p].boolDist 𝒟[q]` (`boolDistAdvantage_eq_toReal_boolDist`).
For a uniform hidden bit selecting between two games, twice the guessing advantage
`|Pr[win] - 1/2|` equals the distinguishing advantage of the two games
(`two_mul_abs_uniformBool_branch_sub_half`).
-/

@[expose] public section

open OracleComp ENNReal

namespace ProbComp

/-- Distinguishing advantage of two Boolean games: `|Pr[p = true] - Pr[q = true]|`. -/
noncomputable def boolDistAdvantage (p q : ProbComp Bool) : ℝ :=
  |(Pr{let x ← p}[x = true]).toReal - (Pr{let x ← q}[x = true]).toReal|

/-- The distinguishing advantage is the real value of VCVio's Boolean distance. -/
theorem boolDistAdvantage_eq_toReal_boolDist (p q : ProbComp Bool) :
    p.boolDistAdvantage q = (𝒟[p].boolDist 𝒟[q]).toReal :=
  (ToVCVio.toReal_boolDist_evalDist p q).symm

/-- Triangle inequality for the distinguishing advantage. -/
theorem boolDistAdvantage_triangle (p q r : ProbComp Bool) :
    p.boolDistAdvantage r ≤ p.boolDistAdvantage q + q.boolDistAdvantage r :=
  abs_sub_le _ _ _

/-- Twice the guessing advantage of a uniform hidden bit selecting `real` or `rand` is the
distinguishing advantage of the two games. -/
theorem two_mul_abs_uniformBool_branch_sub_half (real rand : ProbComp Bool) :
    2 * |(Pr{let x ← (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let z ← if b then real else rand
      pure (b == z))}[x = true]).toReal - 1 / 2| = real.boolDistAdvantage rand := by
  rw [ToVCVio.prEvent_uniformBool_branch_toReal_sub_half, boolDistAdvantage, abs_div, abs_two,
    mul_div_cancel₀ _ two_ne_zero]

end ProbComp
