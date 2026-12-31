/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Reachable states of a stateful oracle implementation

`QueryImpl.Reachable impl init s` holds if `s` is a possible initial state of `init`, or a
possible next state of one query to `impl` from a reachable state.

Reachability is the least invariant: it holds initially, every query preserves it
(`QueryImpl.Reachable.preservesInv`), and every predicate with these two properties holds at every
reachable state (`QueryImpl.Reachable.invariant`).
-/

public section

open OracleSpec

namespace QueryImpl

variable {m : Type → Type*} [MonadAttach m] {ι : Type*} {spec : OracleSpec.{_, 0} ι} {σ : Type}

/-- The states reachable from `init` by finitely many queries to `impl`. -/
inductive Reachable (impl : QueryImpl spec (StateT σ m)) (init : m σ) : σ → Prop where
  | init {s : σ} (hs : s ∈ support init) : Reachable impl init s
  | step {s : σ} (hs : Reachable impl init s) (t : spec.Domain) {z : spec.Range t × σ}
      (hz : z ∈ support ((impl t).run s)) : Reachable impl init z.2

variable {impl : QueryImpl spec (StateT σ m)} {init : m σ}

/-- Every query preserves reachability. -/
theorem Reachable.preservesInv : PreservesInv impl (Reachable impl init) :=
  fun t _ hs _ hz => .step hs t hz

/-- Let `Inv` hold at every possible initial state, and let every query preserve `Inv`. Then `Inv`
holds at every reachable state. -/
theorem Reachable.invariant {s : σ} (hs : Reachable impl init s) {Inv : σ → Prop}
    (hinit : ∀ u ∈ support init, Inv u) (hpres : PreservesInv impl Inv) : Inv s := by
  induction hs with
  | init h => exact hinit _ h
  | step _ t hz ih => exact hpres t _ ih _ hz

end QueryImpl
