/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# State projection under a query bound

Let `Inv s b` be an invariant on a state `s` and the remaining number `b` of queries
satisfying `costly`. Assume each permitted query preserves the invariant, decreasing
`b` by one exactly when the query satisfies `costly`.

* `simulateQ_preserves_of_queryBound` proves that every final state of a bounded
  computation satisfies the invariant for some remaining budget.
* `simulateQ_projection_of_queryBound` proves that a state projection preserving the joint
  distribution of each reply and successor state preserves it for the whole computation.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

/-- If each query preserves the joint distribution of its reply and projected state, so does
every adaptive computation within the query bound. -/
theorem simulateQ_projection_of_queryBound
    {ι σ τ α : Type} {spec : OracleSpec ι}
    (real : QueryImpl spec (StateT σ ProbComp))
    (joint : QueryImpl spec (StateT τ ProbComp)) (proj : τ → σ)
    (Inv : τ → ℕ → Prop) (costly : ι → Prop) [DecidablePred costly]
    (hstep : ∀ t s b, Inv s b → (¬costly t ∨ 0 < b) →
      (fun z => (z.1, proj z.2)) <$> (joint t).run s =ᵈ (real t).run (proj s))
    (hpres : ∀ t s b, Inv s b → (¬costly t ∨ 0 < b) →
      ∀ z ∈ support ((joint t).run s), Inv z.2 (if costly t then b - 1 else b))
    (adv : OracleComp spec α) (b : ℕ) (hbound : adv.IsQueryBoundP costly b)
    (s : τ) (hs : Inv s b) :
    (fun z => (z.1, proj z.2)) <$> (simulateQ joint adv).run s =ᵈ
      (simulateQ real adv).run (proj s) := by
  induction adv using OracleComp.inductionOn generalizing b s with
  | pure a => simp
  | query_bind t adv ih =>
      obtain ⟨hcan, hcont⟩ := (isQueryBoundP_query_bind_iff costly t adv b).mp hbound
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      refine (EvalDistEq.bind_congr_of_support _ fun z hz =>
        ih z.1 (if costly t then b - 1 else b) (hcont z.1) z.2
          (hpres t s b hs hcan z hz)).trans ?_
      have h := (hstep t s b hs hcan).bind_left
        (fun z => (simulateQ real (adv z.1)).run z.2)
      simpa only [bind_map_left] using h

/-- The invariant holds at every possible final state for some remaining query budget. -/
theorem simulateQ_preserves_of_queryBound
    {ι τ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT τ ProbComp))
    (Inv : τ → ℕ → Prop) (costly : ι → Prop) [DecidablePred costly]
    (hpres : ∀ t s b, Inv s b → (¬costly t ∨ 0 < b) →
      ∀ z ∈ support ((impl t).run s), Inv z.2 (if costly t then b - 1 else b))
    (adv : OracleComp spec α) (b : ℕ) (hbound : adv.IsQueryBoundP costly b)
    (s : τ) (hs : Inv s b) (z : α × τ)
    (hz : z ∈ support ((simulateQ impl adv).run s)) : ∃ b', Inv z.2 b' := by
  induction adv using OracleComp.inductionOn generalizing b s z with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨b, hs⟩
  | query_bind t adv ih =>
      obtain ⟨hcan, hcont⟩ := (isQueryBoundP_query_bind_iff costly t adv b).mp hbound
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      exact ih w.1 (if costly t then b - 1 else b) (hcont w.1) w.2
        (hpres t s b hs hcan w hw) z hz

end OracleComp
