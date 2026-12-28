/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.Stop

/-!
# Sampling a parameter once or at every oracle query

**Setting.** Let

- `sample : ProbComp τ` be a randomized computation returning a parameter `a : τ`;
- `impl : τ → QueryImpl spec (OptionT (StateT σ ProbComp))` be a family of randomized stateful
  oracle implementations indexed by `a : τ`, with query interface `spec` and state space `σ`.

For an adaptive adversary `oa : OracleComp spec Bool` and initial state `s : σ`, write
`Run(I, oa, s) := optionRun I oa s` for the run of `oa` from `s` with oracle implementation `I`.
It returns the adversary's output bit, or `false` if an oracle returns `none`.

**Two experiments.** Define

```text
G_once(oa, s):                                    -- one parameter for the whole run
  a ← sample
  return Run(impl a, oa, s)

G_each(oa, s):                                    -- a fresh parameter at every query
  return Run(sampleEachQuery sample impl, oa, s)
```

**Main theorem** (`optionRun_sample_once_eq_sampleEachQuery`). If every run uses the parameter
in at most one query, then `Pr[G_once(oa, s) = true] = Pr[G_each(oa, s) = true]`.

**Stopped executions** (`stoppedRun_sample_once_eq`). Under the same condition, the equality
also holds for runs stopped by a state test `stop` (returning `false` at the first query whose
successor state satisfies `stop`), with `G_each` replaced by any oracle `target` that answers each
query like `impl a` for a fresh `a ← sample`:

```text
Pr[a ← sample; stoppedRun (impl a) stop oa s = true] = Pr[stoppedRun target stop oa s = true]
```

`evalDistEq_sampleEachQuery_stopOnState` transfers equality of base query distributions
through fresh sampling and a common stop test.
-/

@[expose] public section

open OracleSpec ENNReal

namespace OracleComp

variable {ι σ τ : Type} {spec : OracleSpec ι}

/-- Stateful oracle implementation for `spec`: given a parameter sampler
`sample` and a family of oracle implementations `impl a`, it answers each
query `t` in state `s` by drawing a fresh `a ← sample` and running `impl a t`
from `s`, returning the optional response and next state. -/
def sampleEachQuery (sample : ProbComp τ)
    (impl : τ → QueryImpl spec (OptionT (StateT σ ProbComp))) :
    QueryImpl spec (OptionT (StateT σ ProbComp)) :=
  ⟨fun t => OptionT.mk fun s => do
    let a ← sample
    ((impl a t).run).run s⟩

/-- For every query `t` and state `s`, running `sampleEachQuery sample impl t`
from `s` equals drawing `a ← sample` and then running `impl a t` from `s`. -/
theorem sampleEachQuery_run (sample : ProbComp τ)
    (impl : τ → QueryImpl spec (OptionT (StateT σ ProbComp)))
    (t : spec.Domain) (s : σ) :
    ((sampleEachQuery sample impl t).run).run s = (do
      let a ← sample
      ((impl a t).run).run s) := by
  rfl

/-- Lift a per-query sampling equivalence through a common stop test.
If sampling `a` and running `base a` matches `base'`, their stopped query distributions agree. -/
lemma evalDistEq_sampleEachQuery_stopOnState {ι σ τ : Type} {spec : OracleSpec ι}
    (sample : ProbComp τ) (base : τ → QueryImpl spec (StateT σ ProbComp))
    (base' : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (q : spec.Domain) (s : σ)
    (h : (do let a ← sample; (base a q).run s) =ᵈ (base' q).run s) :
    ((sampleEachQuery sample (fun a => stopOnState (base a) stop) q).run).run s =ᵈ
      ((stopOnState base' stop q).run).run s := by
  have h' : (do let a ← sample; base a q s) =ᵈ base' q s := h
  rw [sampleEachQuery_run]
  simp only [stopOnState, OptionT.run_mk, StateT.run]
  rw [← bind_assoc]
  exact h'.bind_left _

/-- Computations equal in distribution give the same event probability after a common
continuation. -/
private theorem prEvent_bind_congr_of_evalDistEq {α : Type} {mx my : ProbComp α}
    (h : mx =ᵈ my) (f : α → ProbComp Prop) : prEvent (mx >>= f) = prEvent (my >>= f) := by
  simpa only [id_map'] using (h.bind (f := f) (g := f) fun _ ↦ .rfl).prEvent_eq fun x ↦ x

/-- For `a ∈ support sample` and `s` with `Inv s` and `used s`,
`optionRun (impl a) oa s` and `optionRun (sampleEachQuery sample impl) oa s`
return `true` with equal probability, given that queries preserve `Inv` and
`used`, and that query distributions from `used` states do not depend on the
parameter. -/
private theorem optionRun_sampleEachQuery_eq_of_used
    (sample : ProbComp τ) (impl : τ → QueryImpl spec (OptionT (StateT σ ProbComp)))
    (Inv used : σ → Prop)
    (hpres : ∀ a ∈ support sample, ∀ t s, Inv s →
      ∀ z ∈ support (((impl a t).run).run s), z.1.isSome → Inv z.2)
    (hused : ∀ a ∈ support sample, ∀ t s, Inv s → used s →
      ∀ z ∈ support (((impl a t).run).run s), z.1.isSome → used z.2)
    (hindep : ∀ t s, Inv s → used s → ∀ a ∈ support sample, ∀ a' ∈ support sample,
      ((impl a t).run).run s =ᵈ ((impl a' t).run).run s)
    (oa : OracleComp spec Bool) (a : τ) (ha : a ∈ support sample)
    (s : σ) (hs : Inv s) (hu : used s) :
    Pr{let x ← optionRun (impl a) oa s}[x = true] =
      Pr{let x ← optionRun (sampleEachQuery sample impl) oa s}[x = true] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => simp [optionRun_pure]
  | query_bind t cont ih =>
    rw [optionRun_query_bind, optionRun_query_bind]
    simp only [sampleEachQuery_run, bind_assoc]
    trans Pr{let x ← (do
      let z ← ((impl a t).run).run s
      match z.1 with
      | none => pure false
      | some answer => optionRun (sampleEachQuery sample impl) (cont answer) z.2)}[x = true]
    · simp only [map_bind]
      refine prEvent_bind_congr_of_support _ _ _ ?_
      intro z hz
      cases hr : z.1 with
      | none => rfl
      | some answer =>
        have hc : z.1.isSome := by simp [hr]
        simpa only [hr] using ih answer z.2 (hpres a ha t s hs z hz hc)
          (hused a ha t s hs hu z hz hc)
    · symm
      trans Pr{let x ← (do
        let _ ← sample
        let z ← ((impl a t).run).run s
        match z.1 with
        | none => pure false
        | some answer => optionRun (sampleEachQuery sample impl) (cont answer) z.2)}[x = true]
      · simp only [map_bind]
        refine prEvent_bind_congr_of_support _ _ _ ?_
        intro a' ha'
        refine (prEvent_bind_congr_of_evalDistEq (hindep t s hs hu a' ha' a ha) _).trans
          (prEvent_bind_congr_of_support _ _ _ fun z _ ↦ ?_)
        rcases z with ⟨_ | _, _⟩ <;> rfl
      · rw [map_bind]
        exact prEvent_bind_const _ _

/-- One-use sampling: if every run uses the parameter in at most one query, drawing it once or at
every query gives the same acceptance probability.

Let `Inv : σ → Prop` be a state invariant,
`used : σ → Prop` mark states in which the parameter has been used, and
`hit : spec.Domain → σ → Bool` mark queries that may use it. Assume that for all
`a, a' ∈ support sample`, queries `t`, and states `u` with `Inv u`:

- every `(some r, u')` in the support of `((impl a t).run).run u` satisfies `Inv u'` (`hpres`),
  and also `used u'` if `used u` (`hused`);
- if `hit t u = false`, then `((impl a t).run).run u =ᵈ ((impl a' t).run).run u` (`hindep`);
- if `used u`, then `hit t u = false` (`hnohit`);
- if `hit t u = true`, every `(some r, u')` in that support satisfies `used u'` (`hfirst`).

Then for every `oa` and `s` with `Inv s`, `Pr[a ← sample; optionRun (impl a) oa s = true] =
Pr[optionRun (sampleEachQuery sample impl) oa s = true]`. -/
theorem optionRun_sample_once_eq_sampleEachQuery
    (sample : ProbComp τ) (impl : τ → QueryImpl spec (OptionT (StateT σ ProbComp)))
    (Inv used : σ → Prop) (hit : spec.Domain → σ → Bool)
    (hpres : ∀ a ∈ support sample, ∀ t s, Inv s →
      ∀ z ∈ support (((impl a t).run).run s), z.1.isSome → Inv z.2)
    (hused : ∀ a ∈ support sample, ∀ t s, Inv s → used s →
      ∀ z ∈ support (((impl a t).run).run s), z.1.isSome → used z.2)
    (hindep : ∀ t s, Inv s → hit t s = false →
      ∀ a ∈ support sample, ∀ a' ∈ support sample,
      ((impl a t).run).run s =ᵈ ((impl a' t).run).run s)
    (hnohit : ∀ t s, Inv s → used s → hit t s = false)
    (hfirst : ∀ a ∈ support sample, ∀ t s, Inv s → hit t s = true →
      ∀ z ∈ support (((impl a t).run).run s), z.1.isSome → used z.2)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← do let a ← sample; optionRun (impl a) oa s}[x = true] =
      Pr{let x ← optionRun (sampleEachQuery sample impl) oa s}[x = true] := by
  obtain ⟨a₀, ha₀⟩ := OracleComp.support_nonempty sample
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => cases b <;> simp [optionRun_pure, prEvent_const_of_not, prEvent_true_eq_one]
  | query_bind t cont ih =>
    simp_rw [optionRun_query_bind]
    simp only [sampleEachQuery_run, bind_assoc]
    cases hh : hit t s with
    | false =>
      trans Pr{let x ← (do
        let a ← sample
        let z ← ((impl a₀ t).run).run s
        match z.1 with
        | none => pure false
        | some answer => optionRun (impl a) (cont answer) z.2)}[x = true]
      · simp only [map_bind]
        refine prEvent_bind_congr_of_support _ _ _ ?_
        intro a ha
        refine (prEvent_bind_congr_of_evalDistEq (hindep t s hs hh a ha a₀ ha₀) _).trans
          (prEvent_bind_congr_of_support _ _ _ fun z _ ↦ ?_)
        rcases z with ⟨_ | _, _⟩ <;> rfl
      · simp only [map_bind]
        rw [prEvent_bind_bind_swap]
        trans Pr{let x ← (do
          let z ← ((impl a₀ t).run).run s
          match z.1 with
          | none => pure false
          | some answer => optionRun (sampleEachQuery sample impl) (cont answer) z.2)}[x = true]
        · simp only [map_bind]
          refine prEvent_bind_congr_of_support _ _ _ ?_
          intro z hz
          cases hr : z.1 with
          | none => simp
          | some answer =>
            have hc : z.1.isSome := by simp [hr]
            simpa only [hr, map_bind] using ih answer z.2 (hpres a₀ ha₀ t s hs z hz hc)
        · symm
          trans Pr{let x ← (do
            let _ ← sample
            let z ← ((impl a₀ t).run).run s
            match z.1 with
            | none => pure false
            | some answer => optionRun (sampleEachQuery sample impl) (cont answer) z.2)}[x = true]
          · simp only [map_bind]
            refine prEvent_bind_congr_of_support _ _ _ ?_
            intro a ha
            refine (prEvent_bind_congr_of_evalDistEq (hindep t s hs hh a ha a₀ ha₀) _).trans
              (prEvent_bind_congr_of_support _ _ _ fun z _ ↦ ?_)
            rcases z with ⟨_ | _, _⟩ <;> rfl
          · rw [map_bind]
            exact prEvent_bind_const _ _
    | true =>
      simp only [map_bind]
      refine prEvent_bind_congr_of_support _ _ _ ?_
      intro a ha
      refine prEvent_bind_congr_of_support _ _ _ ?_
      intro z hz
      cases hr : z.1 with
      | none => rfl
      | some answer =>
        have hc : z.1.isSome := by simp [hr]
        simpa only [hr] using optionRun_sampleEachQuery_eq_of_used sample impl Inv used
          hpres hused (fun t s hi hu => hindep t s hi (hnohit t s hi hu))
          (cont answer) a ha z.2 (hpres a ha t s hs z hz hc)
          (hfirst a ha t s hs hh z hz hc)

/-- One-use sampling for stopped runs: if every run uses the parameter in at most one query, then
drawing it once and running `impl a` accepts with the same probability as running `target`, which
answers each query like `impl a` for a fresh `a ← sample`. Runs are stopped by `stop`: they return
`false` at the first query whose successor state satisfies `stop`.

Let `Inv : σ → Prop` be a state invariant, `used : σ → Prop` mark states in which the parameter
has been used, and `hit : spec.Domain → σ → Bool` mark queries that may use it. Assume that for
all `a, a' ∈ support sample`, queries `t`, and states `u` with `Inv u`:

- every `(r, u')` in the support of `(impl a t).run u` with `stop u' = false` satisfies `Inv u'`
  (`hpres`), and also `used u'` if `used u` (`hused`);
- if `hit t u = false`, then `(impl a t).run u =ᵈ (impl a' t).run u` (`hindep`);
- if `used u`, then `hit t u = false` (`hnohit`);
- if `hit t u = true`, every such `(r, u')` satisfies `used u'` (`hfirst`);
- `(a ← sample; (impl a t).run u) =ᵈ (target t).run u` (`havg`).

Then for every `oa` and `s` with `Inv s`,
`Pr[a ← sample; stoppedRun (impl a) stop oa s = true] = Pr[stoppedRun target stop oa s = true]`. -/
theorem stoppedRun_sample_once_eq
    (sample : ProbComp τ) (impl : τ → QueryImpl spec (StateT σ ProbComp))
    (target : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool)
    (Inv used : σ → Prop) (hit : spec.Domain → σ → Bool)
    (hpres : ∀ a ∈ support sample, ∀ t s, Inv s →
      ∀ z ∈ support ((impl a t).run s), stop z.2 = false → Inv z.2)
    (hused : ∀ a ∈ support sample, ∀ t s, Inv s → used s →
      ∀ z ∈ support ((impl a t).run s), stop z.2 = false → used z.2)
    (hindep : ∀ t s, Inv s → hit t s = false →
      ∀ a ∈ support sample, ∀ a' ∈ support sample,
      (impl a t).run s =ᵈ (impl a' t).run s)
    (hnohit : ∀ t s, Inv s → used s → hit t s = false)
    (hfirst : ∀ a ∈ support sample, ∀ t s, Inv s → hit t s = true →
      ∀ z ∈ support ((impl a t).run s), stop z.2 = false → used z.2)
    (havg : ∀ t s, Inv s →
      (do let a ← sample; (impl a t).run s) =ᵈ (target t).run s)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← (do let a ← sample; stoppedRun (impl a) stop oa s)}[x = true] =
      Pr{let x ← stoppedRun target stop oa s}[x = true] := by
  rw [map_bind]
  have hpres' : ∀ a ∈ support sample, ∀ t s, Inv s →
      ∀ z ∈ support (((stopOnState (impl a) stop t).run).run s), z.1.isSome → Inv z.2 := by
    intro a ha t s hs z hz hsome
    obtain ⟨y, hy, hstop, hzy⟩ := exists_of_mem_support_stopOnState _ stop t s z hz hsome
    exact hzy ▸ hpres a ha t s hs y hy hstop
  unfold stoppedRun
  rw [optionRun_sample_once_eq_sampleEachQuery sample (fun a => stopOnState (impl a) stop)
    Inv used hit hpres'
    (fun a ha t s hs hu z hz hsome => by
      obtain ⟨y, hy, hstop, hzy⟩ := exists_of_mem_support_stopOnState _ stop t s z hz hsome
      exact hzy ▸ hused a ha t s hs hu y hy hstop)
    (fun t s hs hh a ha a' ha' => by
      rw [stopOnState_run_eq_map, stopOnState_run_eq_map]
      exact (hindep t s hs hh a ha a' ha').map _)
    hnohit
    (fun a ha t s hs hh z hz hsome => by
      obtain ⟨y, hy, hstop, hzy⟩ := exists_of_mem_support_stopOnState _ stop t s z hz hsome
      exact hzy ▸ hfirst a ha t s hs hh y hy hstop) oa s hs]
  refine (prEvent_optionRun_eq_of_state_map _ (stopOnState target stop) id Inv ?_ ?_
    oa s hs).symm
  · intro t s hs z hz hsome
    rw [sampleEachQuery_run] at hz
    obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact hpres' a ha t s hs z hz hsome
  · intro t s hs
    rw [Prod.map_id, id_map, sampleEachQuery_run]
    have h : (do let a ← sample; ((stopOnState (impl a) stop t).run).run s) =
        (fun y => (if stop y.2 then none else some y.1, y.2)) <$>
          (do let a ← sample; (impl a t).run s) := by
      simp only [stopOnState_run_eq_map, map_bind]
    rw [h, stopOnState_run_eq_map]
    exact ((havg t s hs).map _).symm

/-- If `L` samples at its first hit and `I a` uses the installed value `a`, sampling once before
execution has the same acceptance probability as `L`. The hypotheses preserve the invariant,
mark the first hit as used, exclude subsequent hits, and compare the joint query outcomes. -/
theorem optionRun_install {ι σ α : Type} {spec : OracleSpec ι} (sample : ProbComp α)
    (I : α → QueryImpl spec (OptionT (StateT σ ProbComp)))
    (L : QueryImpl spec (OptionT (StateT σ ProbComp))) (Inv used : σ → Prop)
    (hit : spec.Domain → σ → Bool)
    (hpres : ∀ a ∈ support sample, ∀ t s, Inv s →
      ∀ z ∈ support (((I a t).run).run s), z.1.isSome → Inv z.2)
    (hused : ∀ a ∈ support sample, ∀ t s, Inv s → used s →
      ∀ z ∈ support (((I a t).run).run s), z.1.isSome → used z.2)
    (hnohit : ∀ t s, Inv s → used s → hit t s = false)
    (hfirst : ∀ a ∈ support sample, ∀ t s, Inv s → hit t s = true →
      ∀ z ∈ support (((I a t).run).run s), z.1.isSome → used z.2)
    (hoff : ∀ t s, Inv s → hit t s = false → ∀ a ∈ support sample,
      ((I a t).run).run s =ᵈ ((L t).run).run s)
    (hon : ∀ t s, Inv s → hit t s = true →
      ((L t).run).run s =ᵈ sample >>= fun a => ((I a t).run).run s)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← do let a ← sample; optionRun (I a) oa s}[x = true] =
      Pr{let x ← optionRun L oa s}[x = true] := by
  have hU := optionRun_sample_once_eq_sampleEachQuery sample I Inv used hit hpres hused
    (fun t s hs hh a ha a' ha' => (hoff t s hs hh a ha).trans (hoff t s hs hh a' ha').symm)
    hnohit hfirst oa s hs
  have hS : Pr{let x ← optionRun L oa s}[x = true] =
      Pr{let x ← optionRun (sampleEachQuery sample I) oa s}[x = true] :=
    prEvent_optionRun_eq_of_state_map (sampleEachQuery sample I) L id Inv
      (fun t s hs z hz hsome => by
        rw [sampleEachQuery_run, mem_support_bind_iff] at hz
        obtain ⟨a, ha, hz⟩ := hz
        exact hpres a ha t s hs z hz hsome)
      (fun t s hs => by
        rw [sampleEachQuery_run, Prod.map_id, id_map]
        cases hh : hit t s
        · exact ((EvalDistEq.bind_congr_of_support sample fun a ha => hoff t s hs hh a ha).trans
            (EvalDistEq.bind_const _ _)).symm
        · exact hon t s hs hh)
      oa s hs
  exact hU.trans hS.symm

end OracleComp
