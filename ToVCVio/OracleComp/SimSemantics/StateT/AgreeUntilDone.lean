/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import ToVCVio.OracleComp.EvalDist

/-!
# Stateful handlers that agree until the outcome is decided

This module proves that two stateful handlers give the same law of a Boolean outcome if they
agree step by step until the outcome is decided.

**Setting.** `impl₁` on the state type `σ₁` and `impl₂` on the state type `σ₂` are stateful
handlers of the same oracles, and both run the same computation `oa`.

- The map `π : σ₁ → σ₂` relates the states of the two handlers.
- The test `done` on `σ₂` marks the states where the outcome is *decided*, and `win : σ₂ → Bool`
  gives the outcome at such a state. The *final outcome* of a run is `done ∧ win` at the final
  state.
- The predicate `inv` is an invariant on `σ₁`.
- The *view* of a step result (`OracleComp.doneView`) is the outcome `win` alone if `done` holds
  at the new state, and the answer with the new state if not.

**Main result** (`OracleComp.map_simulateQ_run_evalDistEq_of_agree_until_done`). Assume:

1. `impl₁` preserves `inv` from every state `s` with `¬done (π s)`.
2. From every state `s` with `inv s` and `¬done (π s)`, a step of `impl₁` from `s`, with its new
   state mapped by `π`, and a step of `impl₂` from `π s` have the same law of the view.
3. Once `done` holds, each handler keeps `done` and keeps `win`.

Then, for every state `s` with `inv s`:

```text
Pr[done ∧ win at the end of oa with impl₁ from s]
  = Pr[done ∧ win at the end of oa with impl₂ from π s]
```

Assumption 2 lets the answers and the states of the two handlers differ at the step that reaches
`done`, and no assumption relates them after it. This is the difference from identical-until-bad,
where the bad event is the outcome and both handlers must agree on every state that is not bad.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι}

/-- The *view* of a step result `z`, which is the part of `z` that two handlers must agree on:
the outcome `win z.2` alone if `done` holds at the new state `z.2`, and all of `z` if not. -/
def doneView {σ β : Type} (done : σ → Prop) [DecidablePred done] (win : σ → Bool) (z : β × σ) :
    Bool ⊕ (β × σ) :=
  if done z.2 then .inl (win z.2) else .inr z

/-- Let `f` take the value `c` on every possible output of `mx`. Then `f <$> mx` has the law of
`pure c`. -/
theorem map_evalDistEq_pure_of_forall_mem_support {α β : Type} (mx : ProbComp α) (f : α → β)
    (c : β) (h : ∀ x ∈ support mx, f x = c) : f <$> mx =ᵈ (pure c : ProbComp β) :=
  let : MeasurableSpace β := ⊤
  (evalDist_map_congr_support mx f _ h).trans
    (EvalDistEq.of_evalDist_eq (by rw [evalDist_map_const, evalDist_pure]))

/-- Let `impl` keep `done` and the outcome `win` once `done` holds, and let `done` hold at `s`. Then
the final outcome `done ∧ win` of a run from `s` is `win s`. -/
theorem map_simulateQ_run_evalDistEq_of_done {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (done : σ → Prop) [DecidablePred done]
    (win : σ → Bool)
    (hfrz : ∀ t s, done s → ∀ z ∈ support ((impl t).run s), done z.2 ∧ win z.2 = win s)
    (oa : OracleComp spec α) {s : σ} (hs : done s) :
    (fun z => decide (done z.2) && win z.2) <$> (simulateQ impl oa).run s =ᵈ
      (pure (win s) : ProbComp Bool) := by
  have hall := ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl
    (fun s' => done s' ∧ win s' = win s)
    (fun t u hu z hz => ⟨(hfrz t u hu.1 z hz).1, (hfrz t u hu.1 z hz).2.trans hu.2⟩)
    oa ⟨hs, rfl⟩
  refine map_evalDistEq_pure_of_forall_mem_support _ _ _ fun z hz => ?_
  obtain ⟨hd, hw⟩ := hall z hz
  simp only [hd, decide_true, Bool.true_and, hw]

/-- Let `impl₁` on `σ₁` and `impl₂` on `σ₂` be stateful handlers, `π : σ₁ → σ₂` a state map,
`inv` a predicate on `σ₁`, and `done` and `win` a test and an outcome on `σ₂`. Assume:
- every step of `impl₁` from a state `s` with `inv s` and `¬done (π s)` reaches only states that
  satisfy `inv`;
- from every state `s` with `inv s` and `¬done (π s)`, a step of `impl₁` from `s`, with its new
  state mapped by `π`, and a step of `impl₂` from `π s` have the same law of `doneView done win`;
- every step of `impl₁` from a state `s` with `done (π s)` reaches only states `s'` with
  `done (π s')` and `win (π s') = win (π s)`, and every step of `impl₂` from a state `s` with
  `done s` reaches only states `s'` with `done s'` and `win s' = win s`.

Then, for every computation `oa` and every state `s` with `inv s`, the final outcome `done ∧ win`
of the run of `oa` with `impl₁` from `s`, read through `π`, has the law of the final outcome of
the run of `oa` with `impl₂` from `π s`. -/
theorem map_simulateQ_run_evalDistEq_of_agree_until_done {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (π : σ₁ → σ₂) (inv : σ₁ → Prop) (done : σ₂ → Prop) [DecidablePred done] (win : σ₂ → Bool)
    (hinv : ∀ t s, inv s → ¬done (π s) → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hstep : ∀ t s, inv s → ¬done (π s) →
      (fun z => doneView done win (z.1, π z.2)) <$> (impl₁ t).run s =ᵈ
        doneView done win <$> (impl₂ t).run (π s))
    (hfrz₁ : ∀ t s, done (π s) → ∀ z ∈ support ((impl₁ t).run s),
      done (π z.2) ∧ win (π z.2) = win (π s))
    (hfrz₂ : ∀ t s, done s → ∀ z ∈ support ((impl₂ t).run s), done z.2 ∧ win z.2 = win s)
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    (fun z => decide (done (π z.2)) && win (π z.2)) <$> (simulateQ impl₁ oa).run s =ᵈ
      (fun z => decide (done z.2) && win z.2) <$> (simulateQ impl₂ oa).run (π s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, EvalDistEq.refl]
  | query_bind t k ih =>
    by_cases hd : done (π s)
    · exact (map_simulateQ_run_evalDistEq_of_done impl₁ (fun u => done (π u)) (fun u => win (π u))
        hfrz₁ _ hd).trans (map_simulateQ_run_evalDistEq_of_done impl₂ done win hfrz₂ _ hd).symm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    let K : Bool ⊕ (spec.Range t × σ₂) → ProbComp Bool := fun
      | .inl w => pure w
      | .inr y => (fun z => decide (done z.2) && win z.2) <$> (simulateQ impl₂ (k y.1)).run y.2
    calc _ =ᵈ (impl₁ t).run s >>= fun z => K (doneView done win (z.1, π z.2)) := by
          refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
          by_cases hdz : done (π z.2)
          · simp only [doneView, hdz, ↓reduceIte, K]
            exact map_simulateQ_run_evalDistEq_of_done impl₁ (fun u => done (π u))
              (fun u => win (π u)) hfrz₁ _ hdz
          · simp only [doneView, hdz, ↓reduceIte, K]
            exact ih z.1 z.2 (hinv t s hs hd z hz)
      _ = ((fun z => doneView done win (z.1, π z.2)) <$> (impl₁ t).run s) >>= K := by
          rw [bind_map_left]
      _ =ᵈ (doneView done win <$> (impl₂ t).run (π s)) >>= K := (hstep t s hs hd).bind_left K
      _ = (impl₂ t).run (π s) >>= fun z => K (doneView done win z) := by rw [bind_map_left]
      _ =ᵈ _ := by
          refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
          by_cases hdz : done z.2
          · simp only [doneView, hdz, ↓reduceIte, K]
            exact (map_simulateQ_run_evalDistEq_of_done impl₂ done win hfrz₂ _ hdz).symm
          · simp only [doneView, hdz, ↓reduceIte, K, EvalDistEq.refl]

end OracleComp
