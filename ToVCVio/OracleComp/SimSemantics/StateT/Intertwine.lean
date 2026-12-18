/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Output distributions of intertwined handlers

Let `source` and `target` be stateful handlers of the same oracles, on the state types `S` and
`T`. A kernel `kernel : S → ProbComp T` *intertwines* `source` with `target` at a state `s` if,
for every query `q`, a step of `source` from `s` followed by `kernel` on the new state has the
joint law of answer and `T`-state of `kernel s` followed by a step of `target`:

```text
(u, s') ← source(q, s); t' ← kernel(s'); return (u, t')
    ≡    t ← kernel(s); target(q, t)
```

VCVio's `OracleComp.simulateQ_intertwine_of_invariant` lifts this condition from one step to a
whole run, for the joint law of the output and the final `T`-state. The condition is needed only
at the states of an invariant that `source` preserves.

**Main result.** Let `kernel` intertwine `source` with `target` at every state that satisfies
`invariant`, and let `source` preserve `invariant`. Then, for every computation `oa` and every
state `s` that satisfies `invariant`, the outputs alone satisfy
(`OracleComp.simulateQ_run'_evalDistEq_of_intertwine`):

```text
the output of oa with source from s    ≡    t ← kernel(s); the output of oa with target from t
```
-/

@[expose] public section

open OracleSpec

namespace OracleComp

/-- Let `source` and `target` be stateful handlers on the state types `S` and `T`, let
`kernel : S → ProbComp T`, and let `invariant` be a predicate on `S`. Assume:
- every step of `source` from a state that satisfies `invariant` reaches only states that satisfy
  `invariant`;
- from every state `s` that satisfies `invariant`, a step of `source` followed by `kernel` on the
  new state has the joint law of answer and `T`-state of `kernel s` followed by the step of
  `target`.

Then, for every computation `oa` and every state `s` that satisfies `invariant`, the output of
`oa` with `source` from `s` has the law of the output of `oa` with `target` from a state drawn by
`kernel s`. -/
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
