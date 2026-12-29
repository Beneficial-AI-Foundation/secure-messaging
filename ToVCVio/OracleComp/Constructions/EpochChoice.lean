/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.Constructions.SampleableType
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import ToVCVio.OracleComp.EvalDist

/-!
# Uniform choice of an index in `{1, …, q}`

`epochChoice q` samples an index uniformly from `{1, …, q}` when `q > 0` and returns `1` when
`q = 0` (`pos_of_mem_support_epochChoice`).

For `q ≠ 0`, event probabilities after `e ← epochChoice q` equal the averages over `1, …, q`
(`toReal_prEvent_epochChoice_bind`).
-/

@[expose] public section

namespace ToVCVio

/-- Draws an index uniformly from `{1, …, q}` when `q > 0`, and returns `1` when `q = 0`. -/
def epochChoice (q : ℕ) : ProbComp ℕ :=
  if hq : q = 0 then pure 1
  else
    letI : NeZero q := ⟨hq⟩
    (fun i : Fin q => i.val + 1) <$> ($ᵗ (Fin q) : ProbComp (Fin q))

/-- For `q ≠ 0`, the probability of an event after `e ← epochChoice q; X e` is the average of its
probabilities for `X 1, …, X q`. -/
theorem toReal_prEvent_epochChoice_bind {α : Type} (q : ℕ) (hq : q ≠ 0) (X : ℕ → ProbComp α)
    (p : α → Prop) :
    (Pr{let x ← epochChoice q >>= X}[p x]).toReal =
      (q : ℝ)⁻¹ * ∑ i : Fin q, (Pr{let x ← X (i.val + 1)}[p x]).toReal := by
  let : NeZero q := ⟨hq⟩
  simp only [epochChoice, hq, ↓reduceDIte, bind_map_left]
  rw [OracleComp.prEvent_uniform_bind_toReal, Fintype.card_fin]

open OracleComp in
/-- Every possible output of `epochChoice q` is positive. -/
theorem pos_of_mem_support_epochChoice {q e : ℕ}
    (he : e ∈ support (epochChoice q)) : 0 < e := by
  unfold epochChoice at he
  split_ifs at he with hq
  · have h1 : e = 1 := by simpa only [MonadAttach.support_pure, Set.mem_singleton_iff] using he
    omega
  · let : NeZero q := ⟨hq⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin q, i.val + 1 = e := by simpa only [MonadAttach.support_map,
        support_uniformSample, Set.image_univ, Set.mem_range] using he
    omega

end ToVCVio
