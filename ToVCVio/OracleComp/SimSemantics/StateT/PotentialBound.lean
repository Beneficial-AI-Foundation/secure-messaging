/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.Reachable
public import ToVCVio.OracleComp.SimSemantics.StateT.WPBound
public import ToVCVio.ProgramLogic.Unary.WP

/-!
# Potential bounds for stateful simulation

A stateful game simulates the oracles of `spec` by `impl` over states `σ`, from an initial state
sampled by `init`. A `PotentialBound` with error `ε` is a potential `V : σ → ℝ≥0∞` that is `0` on
initial states and at least `1` on bad states, such that from every reachable state
(`QueryImpl.Reachable`) a counted query raises its expected value by at most `ε` and other queries
do not raise it.

**Main result** (`PotentialBound.probEvent_bad_le`). If a potential bound with error `ε` exists,
then for every computation that makes at most `q` counted queries, the final state of the game is
bad with probability at most `q · ε`.

`PotentialBound.ofInvariant` builds a potential bound from a step bound on the states of an
invariant, which holds at every reachable state.
-/

@[expose] public section

open OracleSpec ENNReal
open OracleComp.ProgramLogic

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- Let `impl` implement the oracles of `spec` over states `σ`, let `init` sample the initial
state, let `bad` be a predicate on states, and let `p : ι → Prop` mark the counted oracles. A
_potential bound_ with error `ε` is a potential `V : σ → ℝ≥0∞` such that:

* every initial state has potential `0`;
* `V s ≥ 1` for every bad state `s`;
* for every reachable state `s`, the expected potential after the query `t` is at most `V s + ε`
  if `p t`, and at most `V s` otherwise. -/
-- ANCHOR: OracleComp_PotentialBound
structure PotentialBound (impl : QueryImpl spec (StateT σ ProbComp)) (init : ProbComp σ)
    (bad : σ → Prop) (p : ι → Prop) [DecidablePred p] (ε : ℝ≥0∞) where
  /-- The potential of a state. -/
  V : σ → ℝ≥0∞
  zero : ∀ s ∈ support init, V s = 0
  one_le : ∀ s, bad s → 1 ≤ V s
  step : ∀ t s, impl.Reachable init s →
    wp ((impl t).run s) (fun z => V z.2) ≤ V s + if p t then ε else 0
-- ANCHOR_END: OracleComp_PotentialBound

variable {impl : QueryImpl spec (StateT σ ProbComp)} {init : ProbComp σ} {bad : σ → Prop}
  {p : ι → Prop} [DecidablePred p] {ε : ℝ≥0∞}

/-- Let `Inv` be an invariant: it holds at every initial state and every query preserves it. Let
`V` be `0` on initial states and at least `1` on bad states, and let a counted query raise the
expected value of `V` by at most `ε` and other queries not raise it, from every state of `Inv`.
Then `V` is a potential bound with error `ε`. -/
def PotentialBound.ofInvariant (Inv : σ → Prop) (V : σ → ℝ≥0∞)
    (hinit : ∀ s ∈ support init, Inv s ∧ V s = 0) (hpres : QueryImpl.PreservesInv impl Inv)
    (one_le : ∀ s, bad s → 1 ≤ V s)
    (step : ∀ t s, Inv s → wp ((impl t).run s) (fun z => V z.2) ≤ V s + if p t then ε else 0) :
    PotentialBound impl init bad p ε where
  V := V
  zero s hs := (hinit s hs).2
  one_le := one_le
  step t s hs := step t s (hs.invariant (fun u hu => (hinit u hu).1) hpres)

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
  have h := wp_simulateQ_run_le impl (impl.Reachable init) pb.V p ε
    QueryImpl.Reachable.preservesInv pb.step oa q hq s (.init hs)
  rwa [pb.zero s hs, zero_add] at h

end OracleComp
