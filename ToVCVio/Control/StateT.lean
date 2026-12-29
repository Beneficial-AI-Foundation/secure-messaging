/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.Control.SimpAttr
public import ToMathlib.Control.StateT
public import Aesop.BuiltinRules
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.SetLike
public import Std.Do.Triple.SpecLemmas

/-!
# `StateT.run` rewrites

Small rewrites for `StateT` computations that first read the current state with
`get`, then choose the rest of the computation from that state. The basic rewrite
`StateT.run_get_bind` is in VCVio's `ToMathlib.Control.StateT`.

This file also fixes the membership of the `stateTrun` simp set declared in
`ToVCVio/Control/SimpAttr.lean`.
-/

@[expose] public section

attribute [stateTrun]
  StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self pure_bind

namespace StateT

universe u v

variable {m : Type u → Type v} {σ α : Type u}

/-- If a state-dependent guard is false at the initial state, the computation
that first reads the state and branches on the guard reduces to the else branch. -/
lemma run_get_bind_ite_eq_else_of_pred_false [Monad m] [LawfulMonad m]
    (cond : σ → Bool) (thenBranch : σ → StateT σ m α) (elseBranch : StateT σ m α)
    (s : σ) (h_pred : cond s = false) :
    (do let t ← (get : StateT σ m σ);
        if cond t then thenBranch t else elseBranch).run s =
      elseBranch.run s := by
  rw [run_get_bind]
  simp only [h_pred, Bool.false_eq_true, ↓reduceIte]

/-- Let the guard hold at the initial state. Then reading the state and branching
on the guard runs as the then branch instantiated at that state. -/
lemma run_get_bind_ite_eq_then_of_pred_true [Monad m] [LawfulMonad m]
    (cond : σ → Bool) (thenBranch : σ → StateT σ m α) (elseBranch : StateT σ m α)
    (s : σ) (h_pred : cond s = true) :
    (do let t ← (get : StateT σ m σ);
        if cond t then thenBranch t else elseBranch).run s =
      (thenBranch s).run s := by
  rw [run_get_bind]
  simp only [h_pred, ↓reduceIte]

end StateT
