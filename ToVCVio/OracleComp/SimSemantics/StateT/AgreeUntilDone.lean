/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import ToVCVio.OracleComp.EvalDist

/-!
# Stateful simulations that agree until a frozen outcome

Two stateful handlers `impl₁` on `σ₁` and `impl₂` on `σ₂` run the same computation. A map
`π : σ₁ → σ₂` relates their states. A test `done` on `σ₂` marks the states where the outcome is
decided, and `win` gives the outcome. Once `done` holds, both handlers keep it and keep the outcome.

Before `done`, the handlers agree on the answer and the mapped successor, up to the outcome of
the successors where `done` holds: their answers and states may differ there
(`OracleComp.doneView`). Then the final outcome `done ∧ win` has the same distribution in both runs
(`map_simulateQ_run_evalDistEq_of_agree_until_done`).

The games may diverge after `done`. This is the difference from identical-until-bad, where the bad
event is the outcome and both handlers must agree on every state that is not bad.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι}

/-- The view of a step result `z` that a handler gives before the outcome is decided: the outcome
`win z.2` if `done` holds at the successor `z.2`, and `z` itself otherwise. -/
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
`inv` an invariant on `σ₁`, and `done` and `win` a test and an outcome on `σ₂`. Assume:
- `impl₁` preserves `inv` from the states where `done` fails;
- from a state `s` with `inv s` and `¬done (π s)`, `impl₁` from `s` and `impl₂` from `π s` give the
  same law of `doneView done win` of the answer and the mapped successor;
- both handlers keep `done` and `win` once `done` holds.
Then the final outcome `done ∧ win` of a run of `impl₁` from a state `s` with `inv s` has the law
of the final outcome of the run of `impl₂` from `π s`. -/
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
