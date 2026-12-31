/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.WPBound
public import ToVCVio.ProgramLogic.Unary.WP

/-!
# Potential bounds for stateful simulation

A stateful game simulates the oracles of `spec` by `impl` over states `σ`, from an initial state
sampled by `init`. A `PotentialBound` with error `ε` gives an invariant `Inv` and a potential
`V : σ → ℝ≥0∞` with these properties: `V` is at least `1` on bad states, `0` on initial states,
and on states of `Inv` a counted query raises its expected value by at most `ε` and other queries
do not raise it.

**Main result** (`PotentialBound.probEvent_bad_le`). If a potential bound with error `ε` exists,
then for every computation that makes at most `q` counted queries, the final state of the game is
bad with probability at most `q · ε`.

`Inv` holds at every initial state and every query preserves it. Every state that the game can
reach therefore satisfies `Inv`, and the step bound is needed only at the states of `Inv`.

The invariant does not depend on the number of counted queries left. For an invariant that
does, use `wp_simulateQ_run_le_budget` directly.
-/

@[expose] public section

open OracleSpec ENNReal
open OracleComp.ProgramLogic

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- Let `impl` implement the oracles of `spec` over states `σ`, let `init` sample the initial
state, let `bad` be a predicate on states, and let `p : ι → Prop` mark the counted oracles. A
_potential bound_ with error `ε` is an invariant `Inv` and a potential `V : σ → ℝ≥0∞` such that:

* `V s ≥ 1` for every bad state `s`;
* every initial state satisfies `Inv` and has potential `0`;
* every query preserves `Inv`;
* for every state `s` that satisfies `Inv`, the expected potential after the query `t` is at
  most `V s + ε` if `p t`, and at most `V s` otherwise. -/
-- ANCHOR: OracleComp_PotentialBound
structure PotentialBound (impl : QueryImpl spec (StateT σ ProbComp)) (init : ProbComp σ)
    (bad : σ → Prop) (p : ι → Prop) [DecidablePred p] (ε : ℝ≥0∞) where
  /-- The invariant of the game. -/
  Inv : σ → Prop
  /-- The potential of a state. -/
  V : σ → ℝ≥0∞
  one_le : ∀ s, bad s → 1 ≤ V s
  init : ∀ s ∈ support init, Inv s ∧ V s = 0
  pres : QueryImpl.PreservesInv impl Inv
  step : ∀ t s, Inv s → wp ((impl t).run s) (fun z => V z.2) ≤ V s + if p t then ε else 0
-- ANCHOR_END: OracleComp_PotentialBound

variable {impl : QueryImpl spec (StateT σ ProbComp)} {init : ProbComp σ} {bad : σ → Prop}
  {p : ι → Prop} [DecidablePred p] {ε : ℝ≥0∞}

/-- Let `pb` be a potential bound with error `ε`, and let `oa` make at most `q` counted queries.
Then the final state of the simulation of `oa` from `init` is bad with probability at most
`q · ε`. -/
-- ANCHOR: OracleComp_PotentialBound_probEvent_bad_le
theorem PotentialBound.probEvent_bad_le (pb : PotentialBound impl init bad p ε)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q) :
    Pr{let z ← init >>= fun s => (simulateQ impl oa).run s}[bad z.2] ≤ (q : ℝ≥0∞) * ε
-- ANCHOR_END: OracleComp_PotentialBound_probEvent_bad_le
    := by
  refine (prEvent_le_wp _ (fun z : α × σ => bad z.2) (fun z => pb.V z.2)
    fun z hz => pb.one_le z.2 hz).trans ?_
  rw [wp_bind]
  refine wp_le_const_of_support _ fun s hs => ?_
  obtain ⟨hinv, h0⟩ := pb.init s hs
  have h := wp_simulateQ_run_le impl pb.Inv pb.V p ε pb.pres pb.step oa q hq s hinv
  rwa [h0, zero_add] at h

end OracleComp
