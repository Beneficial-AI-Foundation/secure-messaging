/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Output distributions of intertwined handlers

`OracleComp.simulateQ_intertwine_of_invariant` relates the joint law of the output and the mapped
final state of two stateful handlers. Most uses need only the output. This file states that
consequence for `run'`.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

/-- Let `kernel` intertwine `source` with `target` on the states that satisfy `invariant`, and let
`source` preserve `invariant`. Then the output of `source` from a state `s` that satisfies
`invariant` has the distribution of `kernel s` followed by the output of `target`. -/
theorem simulateQ_run'_evalDistEq_of_intertwine {ι : Type} {spec : OracleSpec ι} {S T A : Type}
    (source : QueryImpl spec (StateT S ProbComp)) (target : QueryImpl spec (StateT T ProbComp))
    (kernel : S → ProbComp T) (invariant : S → Prop)
    (closed : ∀ q s, invariant s → ∀ z ∈ support ((source q).run s), invariant z.2)
    (step : ∀ (q : spec.Domain) (s : S), invariant s →
      (source q).run s >>= (fun z => kernel z.2 >>= fun t => pure (z.1, t)) =ᵈ
        kernel s >>= fun t => (target q).run t)
    (oa : OracleComp spec A) (s : S) (hs : invariant s) :
    (simulateQ source oa).run' s =ᵈ kernel s >>= fun t => (simulateQ target oa).run' t := by
  have h := simulateQ_intertwine_of_invariant source target kernel invariant closed step oa s hs
  let : MeasurableSpace (A × T) := ⊤
  have h' := (EvalDistEq.of_evalDist_eq h).map Prod.fst
  simp only [map_bind, map_pure] at h'
  refine EvalDistEq.trans ?_ (h'.trans ?_)
  · rw [StateT.run'_eq, map_eq_bind_pure_comp]
    exact (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const _ _).symm
  · simp only [StateT.run'_eq]
    exact EvalDistEq.refl _

end OracleComp
