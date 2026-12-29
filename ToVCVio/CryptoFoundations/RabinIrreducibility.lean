/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.FieldTheory.Finite.Extension

/-!
# Rabin's irreducibility test over a finite field

A polynomial `f` of positive degree `n` over a finite field with `q` elements is irreducible iff

1. `f ∣ X^(qⁿ) − X`, and
2. `f` is coprime to `X^(q^(n/p)) − X` for every prime `p ∣ n`.

This is Rabin's test (M. O. Rabin, *Probabilistic algorithms in finite fields*, SIAM J. Comput.
9(2), 1980), which Mathlib states as
`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime'`. `irreducible_of_rabin_root`
restates both conditions inside `AdjoinRoot f`, where they can be checked by kernel computation
for a concrete `f`.
-/

@[expose] public section

open Polynomial

namespace ToVCVio

section Rabin
variable {K : Type*} [Field K] [Finite K]

/-- If `a` is a unit modulo `f`, then `f` and `a` are coprime. -/
theorem isCoprime_of_isUnit_mk {R : Type*} [CommRing R] {f a : R[X]}
    (h : IsUnit (AdjoinRoot.mk f a)) : IsCoprime f a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (g := f) (↑u⁻¹ : AdjoinRoot f)
  have hz : AdjoinRoot.mk f (a * b - 1) = 0 := by
    rw [map_sub, map_mul, hb, map_one, ← hu]; simp only [Units.mul_inv, sub_self]
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.1 hz
  exact ⟨-c, b, by linear_combination hc⟩

/-- Rabin's test in `AdjoinRoot f`, sufficiency. Let `f` have degree `n > 0` over a finite field
with `q` elements, and let `α = root f` be the class of `X` in `K[X]/(f)`. Then `f` is
irreducible if

1. `α^(qⁿ) = α`, and
2. `α^(q^(n/p)) − α` is a unit in `K[X]/(f)` for every prime `p ∣ n`.

Keep this shape: at `ZMod 2` the polynomial-subtraction form of the same hypotheses makes
elaboration diverge through mismatched `Semiring`/`Sub` instance paths. -/
theorem irreducible_of_rabin_root {f : K[X]} (hdeg : 0 < f.natDegree)
    (h1 : (AdjoinRoot.root f) ^ (Nat.card K ^ f.natDegree) = AdjoinRoot.root f)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ f.natDegree →
      IsUnit ((AdjoinRoot.root f) ^ (Nat.card K ^ (f.natDegree / p)) - AdjoinRoot.root f)) :
    Irreducible f := by
  refine Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime'.2
    ⟨hdeg, ?_, fun p hp hpn => ?_⟩
  · -- `f` divides a polynomial exactly when its class mod `f` is zero, and the class of
    -- `X^(qⁿ) − X` is `α^(qⁿ) − α = 0`.
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, h1, sub_self]
  · -- A polynomial whose class mod `f` is a unit is coprime to `f`, and the class of
    -- `X^(q^(n/p)) − X` is `α^(q^(n/p)) − α`.
    refine isCoprime_of_isUnit_mk ?_
    rw [map_sub, map_pow, AdjoinRoot.mk_X]
    exact h2 p hp hpn

end Rabin

end ToVCVio
