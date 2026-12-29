/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.Monad.Basic

/-!
# Stopping stateful simulations and comparing their outputs

**Setting.** Let

- `ι` be a type and `spec : OracleSpec ι` a query interface with query type `spec.Domain = ι`
  and answer type `spec.Range t` for each query `t : ι`;
- `σ` be a state space, `s : σ` a state, and `stop : σ → Bool` a test on states;
- `oa : OracleComp spec Bool` be a Boolean oracle computation;
- `impl : QueryImpl spec (OptionT (StateT σ ProbComp))` and
  `base : QueryImpl spec (StateT σ ProbComp)` be stateful oracles.

**Notation.**

Write `O(t; u)` for the computation in which a stateful oracle `O` answers a query
`t : spec.Domain` from a state `u : σ`; it returns the answer together with the successor state.
The possible answers depend on the type of `O`:

- if `O` has the type of `base`, it always answers with some `a : spec.Range t`, and
  `O(t; u)` is `(O t).run u`;
- if `O` has the type of `impl`, it may also answer `⊥`, which stands for `none`, while an
  answer `a ≠ ⊥` stands for `some a`; here `O(t; u)` is `((O t).run).run u`.

**Definitions.**

`optionRun impl oa s : ProbComp Bool` runs `oa` from `s`, answering its queries
with `impl`. It returns the output bit of `oa` if no answer is `⊥`, and `false` at the first
answer `⊥` without issuing further queries; the final state is discarded.

```text
Base case:
  optionRun(impl, return b, s) = return b
Induction:
  optionRun(impl, (a ← query(t); cont(a)), s) =
      (a, s') ← impl(t; s)
      if a = ⊥ then return false
      optionRun(impl, cont(a), s')
```

`stopOnState base stop : QueryImpl spec (OptionT (StateT σ ProbComp))` answers each query as
`base` does, except that the answer becomes `⊥` when `stop` holds on the successor state:

```text
stopOnState(base, stop)(t; s) =
  (a, s') ← base(t; s)
  if stop(s') = true then return (⊥, s')
  return (a, s')
```

`stoppedRun base stop oa s : ProbComp Bool` runs `oa` from `s`, answering its queries with `base`.
It returns `false` at the first query whose successor state satisfies `stop`, and otherwise the
output bit of `oa`: `stoppedRun base stop oa s = optionRun (stopOnState base stop) oa s`.

The support lemmas recover the underlying base query and its successor state, including when
the stopped response is `none`.

The same run without stopping is `(simulateQ base oa).run' s : ProbComp Bool`: `simulateQ base oa`
replaces each query `t` of `oa` by `base t`, and `.run' s` starts from `s` and discards the final
state.

**Results.** A run *accepts* if it returns `true`.

- `prEvent_optionRun_eq_of_state_map`: for two oracles `left` and `right` of the type of
  `impl`, whose state spaces are related by a map `f`: if `right` answers each query from `f u` as
  `left` does from `u`, then `left` from `s` and `right` from `f s` accept with the same
  probability. The agreement is needed only at states satisfying an invariant of `left`.
- `prEvent_optionRun_eq_of_state_map_some`: the same transport when only the answers
  `a ≠ ⊥` and their successors are compared; an answer `⊥` contributes its mass alone, so the
  states at which the runs stop need not be related by `f`.

  For oracles `left` and `right` of the type of `base` whose state spaces are related by `f`, and
  a test `stop'` on the states of `right` with `stop' ∘ f = stop`, assume that `right` from `f u`
  has the joint distribution of answer and successor of `left` from `u`, with the successor
  mapped by `f`. Then

  - the same holds for the stopped oracles `stopOnState right stop'` and `stopOnState left stop`
    (`evalDistEq_stopOnState_of_map`);
  - discarding the successors of `⊥` answers gives the per-query hypothesis above
    (`evalDist_stopped_map_of_base`).
- `prEvent_stoppedRun_eq_of_inv`: stopping has no effect when an invariant of `base` keeps
  `stop` false; the stopped and ordinary runs accept with the same probability.
- `prEvent_stoppedRun_eq_of_query_eq`: if two oracles `left` and `right` of the type of `base`
  answer every query by the same computation from every state satisfying an invariant `Inv` of
  `left`, their stopped runs from such a state accept with the same probability.
- `signed_gap_stoppedRun_eq`: if two oracles `left` and `right` of the type of `base` answer
  queries identically until both enter states where `stop` stays false, and accept with equal
  probability from every state where `stop` holds, then stopping both runs leaves the difference
  of their acceptance probabilities unchanged.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace OracleComp

variable {ι σ : Type} {spec : OracleSpec ι}

/-! ### Boolean output of an `OptionT` simulation -/

/-- Execute an oracle computation `oa : OracleComp spec Bool` from an initial
state `s : σ`, answering its queries with the stateful implementation
`impl : QueryImpl spec (OptionT (StateT σ m))` over a base monad `m`. Return the output bit
on completion, or `false` if a query returns `none`; discard the final state. -/
def optionRun {m : Type → Type} [Monad m] (impl : QueryImpl spec (OptionT (StateT σ m)))
    (oa : OracleComp spec Bool) (s : σ) : m Bool :=
  (fun z => z.1.getD false) <$> ((simulateQ impl oa).run).run s

/-- For every implementation, Boolean `a`, and initial state, executing
`pure a` through `optionRun` returns `a`. -/
theorem optionRun_pure (impl : QueryImpl spec (OptionT (StateT σ ProbComp)))
    (a : Bool) (s : σ) : optionRun impl (pure a) s = pure a := by
  simp only [optionRun, simulateQ_pure, OptionT.run_pure, StateT.run_pure, map_pure,
      Option.getD_some]

/-- For a query `t : spec.Domain` and continuation
`cont : spec.Range t → OracleComp spec Bool`, the following computations are equal:

```text
optionRun(impl, (a ← query(t); cont(a)), s) =
  (a, s') ← impl(t; s)
  if a = ⊥ then return false
  optionRun(impl, cont(a), s')
```
-/
theorem optionRun_query_bind (impl : QueryImpl spec (OptionT (StateT σ ProbComp)))
    (t : spec.Domain) (cont : spec.Range t → OracleComp spec Bool) (s : σ) :
    optionRun impl (liftM (OracleSpec.query t) >>= cont) s = (do
      let z ← ((impl t).run).run s
      match z.1 with
      | none => pure false
      | some a => optionRun impl (cont a) z.2) := by
  simp only [optionRun, simulateQ_query_bind, OracleQuery.input_query,
    monadLift_self, OptionT.run_bind, Option.elimM, StateT.run_bind, map_bind]
  apply bind_congr
  intro z
  cases z.1 <;> simp only [OracleQuery.cont_query, OracleQuery.input_query, id_eq, Option.elim_none,
      StateT.run_pure, map_pure, Option.getD_none, Option.elim_some]

/-- Let `left` and `right` be oracle implementations with state spaces `σ`
and `τ`, `f : σ → τ` a state map, and `Inv : σ → Prop` an invariant. Assume
that for every query `t` and state `s` satisfying `Inv s`:

- every `(some a, s')` in the support of `((left t).run).run s` satisfies `Inv s'`;
- the response and next state under `right` from `f s` are equal in distribution
  to those under `left` from `s` after mapping the next state through `f`.

Then, for every Boolean computation `oa` and state `s` satisfying `Inv s`,
`optionRun right oa (f s)` and `optionRun left oa s` return `true` with equal
probability. -/
theorem prEvent_optionRun_eq_of_state_map {τ : Type}
    (left : QueryImpl spec (OptionT (StateT σ ProbComp)))
    (right : QueryImpl spec (OptionT (StateT τ ProbComp)))
    (f : σ → τ) (Inv : σ → Prop)
    (hpres : ∀ t s, Inv s → ∀ z ∈ support (((left t).run).run s),
      z.1.isSome → Inv z.2)
    (hstep : ∀ t s, Inv s →
      ((right t).run).run (f s) =ᵈ Prod.map id f <$> ((left t).run).run s)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← optionRun right oa (f s)}[x = true] = Pr{let x ← optionRun left oa s}[x = true] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => simp only [optionRun_pure, map_pure, prEvent_pure_prop]
  | query_bind t cont ih =>
    rw [optionRun_query_bind, optionRun_query_bind]
    trans Pr{let x ← (do
      let z ← Prod.map id f <$> ((left t).run).run s
      match z.1 with
      | none => pure false
      | some a => optionRun right (cont a) z.2)}[x = true]
    · exact ((hstep t s hs).bind_left _).prEvent_eq _
    · simp only [bind_map_left]
      rw [map_bind, map_bind]
      refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
      simp only [Prod.map]
      cases hr : z.1 with
      | none => rfl
      | some a =>
        exact ih a z.2 (hpres t s hs z hz (by simp only [hr, Option.isSome_some]))

/-! ### Stopping on a state test -/

/-- Stateful oracle implementation for `spec` over a base monad `m` that answers each query as
`impl` does, except that the answer becomes `none` when `stop` holds on the successor state; that
state is kept. -/
def stopOnState {m : Type → Type} [Monad m] (impl : QueryImpl spec (StateT σ m))
    (stop : σ → Bool) : QueryImpl spec (OptionT (StateT σ m)) :=
  ⟨fun t => OptionT.mk fun s => do
    let (answer, next) ← (impl t).run s
    pure (if stop next then none else some answer, next)⟩

/-- Equal base query computations remain equal after applying the same stop test. -/
lemma stopOnState_run_run_eq {ι σ : Type} {spec : OracleSpec ι}
    (base base' : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (q : spec.Domain)
    (s : σ) (h : (base q).run s = (base' q).run s) :
    ((stopOnState base stop q).run).run s = ((stopOnState base' stop q).run).run s := by
  have h' : base q s = base' q s := h
  simp only [stopOnState, OptionT.run_mk, StateT.run, h']

/-- Characterize each possible stopped response by an underlying base response.
The stop test can replace the answer with `none`, while keeping the successor state. -/
lemma mem_support_stopOnState {ι σ : Type} {spec : OracleSpec ι}
    (base : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (q : spec.Domain) (s : σ)
    (z : Option (spec.Range q) × σ) :
    z ∈ support (((stopOnState base stop q).run).run s) ↔
      ∃ w ∈ support ((base q).run s), z = (if stop w.2 then none else some w.1, w.2) := by
  simp only [stopOnState, OptionT.run_mk, StateT.run, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff]

/-- Every stopped response has the successor state of a possible base response.
This includes responses that stop the simulation; it is the projection of
`mem_support_stopOnState` that forgets the answer. For continuing responses, see
`exists_of_mem_support_stopOnState`, which also gives `stop y.2 = false`. -/
lemma exists_base_of_mem_stopOnState {ι σ : Type} {spec : OracleSpec ι}
    {base : QueryImpl spec (StateT σ ProbComp)} {stop : σ → Bool} {q : spec.Domain} {s : σ}
    {z : Option (spec.Range q) × σ}
    (hz : z ∈ support (((stopOnState base stop q).run).run s)) :
    ∃ w ∈ support ((base q).run s), z.2 = w.2 := by
  obtain ⟨w, hw, rfl⟩ := (mem_support_stopOnState _ _ q s z).1 hz
  exact ⟨w, hw, rfl⟩

/-- A possible result `(a, s')` of `impl t` from `s` with `stop s' = false` gives the possible
result `(some a, s')` of `stopOnState impl stop t` from `s`. -/
theorem mem_support_stopOnState_of_mem
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (t : spec.Domain) (s : σ)
    (z : spec.Range t × σ) (hz : z ∈ support ((impl t).run s)) (hstop : stop z.2 = false) :
    (some z.1, z.2) ∈ support (((stopOnState impl stop t).run).run s) := by
  change (some z.1, z.2) ∈ support (do
    let y ← (impl t).run s
    pure (if stop y.2 then none else some y.1, y.2))
  exact (mem_support_bind_iff _ _ _).mpr ⟨z, hz, by simp only [hstop, Bool.false_eq_true,
      ↓reduceIte, MonadAttach.support_pure, Set.mem_singleton_iff]⟩

/-- Converse of `mem_support_stopOnState_of_mem` (see also `exists_base_of_mem_stopOnState`
for responses that stop): a possible result `z` of
`stopOnState impl stop t` with `z.1 ≠ none` has `z.2 = y.2` for some
`y ∈ support ((impl t).run s)` with `stop y.2 = false`. -/
theorem exists_of_mem_support_stopOnState
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (t : spec.Domain) (s : σ)
    (z : Option (spec.Range t) × σ) (hz : z ∈ support (((stopOnState impl stop t).run).run s))
    (hsome : z.1.isSome) :
    ∃ y ∈ support ((impl t).run s), stop y.2 = false ∧ z.2 = y.2 := by
  change z ∈ support (do
    let y ← (impl t).run s
    pure (if stop y.2 then none else some y.1, y.2)) at hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain rfl := (mem_support_pure_iff _ _).mp hz
  cases hstop : stop y.2
  · exact ⟨y, hy, hstop, rfl⟩
  · simp only [hstop, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hsome

/-- `stopOnState impl stop t` runs `impl t` and answers `none` if `stop` holds on the successor. -/
theorem stopOnState_run_eq_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec (StateT σ m)) (stop : σ → Bool) (t : spec.Domain) (s : σ) :
    ((stopOnState impl stop t).run).run s =
      (fun y => (if stop y.2 then none else some y.1, y.2)) <$> (impl t).run s := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- For every query `t` and state `s`, if `stop s' = false` for every `(a, s')` in the support
of `(impl t).run s`, then the response and next state under `stopOnState impl stop t` are
equal in distribution to `(impl t).run s` with each response wrapped in `some`. -/
theorem evalDistEq_stopOnState_of_support
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool)
    (t : spec.Domain) (s : σ)
    (hstop : ∀ z ∈ support ((impl t).run s), stop z.2 = false) :
    ((stopOnState impl stop t).run).run s =ᵈ
      (fun z => (some z.1, z.2)) <$> (impl t).run s := by
  change (do
    let z ← (impl t).run s
    pure (if stop z.2 then none else some z.1, z.2)) =ᵈ _
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  simp only [hstop z hz, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, EvalDistEq.refl]

/-- Let `left` and `right` be stateful implementations and `f : σ → τ` a
state map. For a query `t` and state `s`, assume that the response and next state
under `right` from `f s` are equal in distribution to those under `left` from `s`
after mapping the next state through `f`. Assume also that `stop s' = false` for
every `(a, s')` in the support of `(left t).run s`.

Then lifting `right t` into `OptionT` from `f s` is equal in distribution to
`stopOnState left stop t` from `s` with its next state mapped through `f`. -/
theorem evalDistEq_lift_stopOnState_map {τ : Type}
    (left : QueryImpl spec (StateT σ ProbComp))
    (right : QueryImpl spec (StateT τ ProbComp)) (f : σ → τ)
    (stop : σ → Bool) (t : spec.Domain) (s : σ)
    (hmap : (right t).run (f s) =ᵈ Prod.map id f <$> (left t).run s)
    (hstop : ∀ z ∈ support ((left t).run s), stop z.2 = false) :
    ((liftM (right t) : OptionT (StateT τ ProbComp) (spec.Range t)).run).run (f s) =ᵈ
      Prod.map id f <$> ((stopOnState left stop t).run).run s := by
  refine EvalDistEq.trans ?_
    ((evalDistEq_stopOnState_of_support left stop t s hstop).map (Prod.map id f)).symm
  simp only [OptionT.liftM_def, OptionT.lift, OptionT.run_mk,
    StateT.run_map, bind_pure_comp, Functor.map_map]
  exact (hmap.map _).trans (by simp only [Functor.map_map]; rfl)

/-- Run a Boolean computation `oa` from `s`, answering its queries with `impl`; return `false` at
the first query whose successor state satisfies `stop`, and otherwise the output bit of `oa`.
By definition, `stoppedRun impl stop oa s = optionRun (stopOnState impl stop) oa s`. -/
def stoppedRun {m : Type → Type} [Monad m] (impl : QueryImpl spec (StateT σ m))
    (stop : σ → Bool) (oa : OracleComp spec Bool) (s : σ) : m Bool :=
  optionRun (stopOnState impl stop) oa s

/-- For every Boolean `a` and state `s`, the stopped execution of `pure a`
equals `pure a`. -/
theorem stoppedRun_pure (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool)
    (a : Bool) (s : σ) : stoppedRun impl stop (pure a) s = pure a :=
  optionRun_pure _ a s

/-- For a query `t : spec.Domain` and continuation
`cont : spec.Range t → OracleComp spec Bool`, the following computations are equal:

```text
stoppedRun(impl, stop, (a ← query(t); cont(a)), s) =
  (a, s') ← impl(t; s)
  if stop(s') = true then return false
  stoppedRun(impl, stop, cont(a), s')
```
-/
theorem stoppedRun_query_bind (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool)
    (t : spec.Domain) (cont : spec.Range t → OracleComp spec Bool) (s : σ) :
    stoppedRun impl stop (liftM (OracleSpec.query t) >>= cont) s = (do
      let z ← (impl t).run s
      if stop z.2 then pure false else stoppedRun impl stop (cont z.1) z.2) := by
  rw [stoppedRun, optionRun_query_bind]
  change (do
    let z ← (do
      let z ← (impl t).run s
      pure (if stop z.2 then none else some z.1, z.2))
    match z.1 with
    | none => pure false
    | some a => optionRun (stopOnState impl stop) (cont a) z.2) = _
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro z
  cases stop z.2 <;> rfl

/-- Assume that `impl` preserves an invariant `Inv : σ → Prop` and that
`stop u = false` for every state `u` satisfying `Inv u`. Then, for every
Boolean computation `oa` and initial state `s` satisfying `Inv s`,
`stoppedRun impl stop oa s` and `(simulateQ impl oa).run' s` return `true`
with equal probability. -/
theorem prEvent_stoppedRun_eq_of_inv
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (Inv : σ → Prop)
    (hpres : QueryImpl.PreservesInv impl Inv) (hstop : ∀ s, Inv s → stop s = false)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← stoppedRun impl stop oa s}[x = true] =
      Pr{let x ← (simulateQ impl oa).run' s}[x = true] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [stoppedRun_pure, map_pure, prEvent_pure_prop, simulateQ_pure,
      StateT.run'_eq, StateT.run_pure]
  | query_bind t cont ih =>
    rw [stoppedRun_query_bind]
    simp only [simulateQ_query_bind, OracleQuery.input_query,
      StateT.run'_eq, StateT.run_bind, map_bind]
    refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
    have hi := hpres t s hs z hz
    rw [hstop z.2 hi]
    simpa only [Bool.false_eq_true, ↓reduceIte, OracleQuery.cont_query, OracleQuery.input_query,
        id_eq, Functor.map_map, StateT.run'_eq] using ih z.1 z.2 hi

/-- Let `left` preserve `Inv` and `right` answer every query from a state satisfying `Inv` by the
same computation as `left`. Then the stopped runs of `right` and `left` from a state satisfying
`Inv` accept with the same probability. -/
theorem prEvent_stoppedRun_eq_of_query_eq
    (left right : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (Inv : σ → Prop)
    (hpres : QueryImpl.PreservesInv left Inv)
    (hquery : ∀ t s, Inv s → (right t).run s = (left t).run s)
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← (stoppedRun right stop oa
        s)}[x = true] = Pr{let x ← stoppedRun left stop oa s}[x = true] := by
  unfold stoppedRun
  refine prEvent_optionRun_eq_of_state_map _ _ id Inv ?_ ?_ oa s hs
  · intro t s hs z hz hsome
    obtain ⟨y, hy, -, hzy⟩ := exists_of_mem_support_stopOnState _ stop t s z hz hsome
    rw [hzy]
    exact hpres t s hs y hy
  · intro t s hs
    rw [Prod.map_id, id_map, id, stopOnState_run_eq_map, stopOnState_run_eq_map, hquery t s hs]

/-! ### Cancellation of terminated paths -/

/-- If `impl` preserves `Inv`, `Inv u` implies `stop u = false`, and every `(a, s')` in the
support of `(impl t).run s` satisfies `Inv s'`, then the stopped and ordinary runs of
`a ← query(t); cont(a)` from `s` return `true` with equal probability. -/
private theorem prEvent_stoppedRun_query_eq
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool) (Inv : σ → Prop)
    (hpres : QueryImpl.PreservesInv impl Inv) (hstop : ∀ s, Inv s → stop s = false)
    (t : spec.Domain) (cont : spec.Range t → OracleComp spec Bool) (s : σ)
    (hnext : ∀ z ∈ support ((impl t).run s), Inv z.2) :
    Pr{let x ← stoppedRun impl stop (liftM (OracleSpec.query t) >>= cont) s}[x = true] =
      Pr{let x ← (simulateQ impl (liftM (OracleSpec.query t) >>= cont)).run' s}[x = true] := by
  rw [stoppedRun_query_bind]
  simp only [simulateQ_query_bind, OracleQuery.input_query,
    StateT.run'_eq, StateT.run_bind, map_bind, monadLift_self]
  refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
  rw [hstop z.2 (hnext z hz)]
  simpa only [Bool.false_eq_true, ↓reduceIte, OracleQuery.cont_query, OracleQuery.input_query,
      id_eq, Functor.map_map, StateT.run'_eq] using
    prEvent_stoppedRun_eq_of_inv impl stop Inv hpres hstop (cont z.1) z.2 (hnext z hz)

/-- Under the hypotheses of `signed_gap_stoppedRun_eq`, for every Boolean
computation `oa` and initial state satisfying `Inv`,
`p_left + p_right_stop = p_right + p_left_stop`, where `p_left` and `p_right`
are the probabilities of returning `true` in the ordinary simulations,
and `p_left_stop` and `p_right_stop` are those in the stopped simulations. -/
private theorem prEvent_stop_cross_add
    (left right : QueryImpl spec (StateT σ ProbComp))
    (Inv committed : σ → Prop) (stop : σ → Bool)
    (hleft : QueryImpl.PreservesInv left Inv)
    (hcommitL : QueryImpl.PreservesInv left committed)
    (hcommitR : QueryImpl.PreservesInv right committed)
    (hstop : ∀ s, committed s → stop s = false)
    (hquery : ∀ t s, Inv s →
      (left t).run s = (right t).run s ∨
      ((∀ z ∈ support ((left t).run s), committed z.2) ∧
       (∀ z ∈ support ((right t).run s), committed z.2)))
    (hdead : ∀ s, Inv s → stop s = true → ∀ oa : OracleComp spec Bool,
      Pr{let x ← (simulateQ left oa).run' s}[x = true] =
        Pr{let x ← (simulateQ right oa).run' s}[x = true])
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← (simulateQ left oa).run' s}[x = true] +
        Pr{let x ← stoppedRun right stop oa s}[x = true] =
      Pr{let x ← (simulateQ right oa).run' s}[x = true] +
        Pr{let x ← stoppedRun left stop oa s}[x = true] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
      prEvent_pure_prop, stoppedRun_pure]
  | query_bind t cont ih =>
    rcases hquery t s hs with heq | ⟨hnextL, hnextR⟩
    · rw [stoppedRun_query_bind, stoppedRun_query_bind]
      simp only [simulateQ_query_bind, OracleQuery.input_query,
        StateT.run'_eq, StateT.run_bind, map_bind, monadLift_self]
      dsimp only [OracleSpec.query, OracleQuery.cont, OracleQuery.input]
      simp only [← heq]
      simp only [OracleComp.prEvent_bind_eq_tsum_prEvent]
      rw [← tsum_add, ← tsum_add]
      apply tsum_congr
      intro z
      by_cases hz : z ∈ support ((left t).run s)
      · have hi := hleft t s hs z hz
        rw [← mul_add, ← mul_add]
        congr 1
        cases hb : stop z.2
        · simpa only [PFunctor.Obj.snd_mk, id_eq, Functor.map_map, Bool.false_eq_true, ↓reduceIte,
            StateT.run'_eq] using ih z.1 z.2 hi
        · simpa only [PFunctor.Obj.snd_mk, id_eq, Functor.map_map, ↓reduceIte, map_pure,
            Bool.false_eq_true, prEvent_pure_prop, add_zero,
            StateT.run'_eq] using hdead z.2 hi hb (cont z.1)
      · simp only [(prEvent_eq_zero_of_not_mem_support _) hz, PFunctor.Obj.snd_mk, id_eq,
          Functor.map_map, zero_mul, add_zero]
    · rw [prEvent_stoppedRun_query_eq left stop committed hcommitL hstop t cont s hnextL,
        prEvent_stoppedRun_query_eq right stop committed hcommitR hstop t cont s hnextR]
      exact add_comm _ _

/-- Let `left` and `right` be stateful oracle implementations,
`Inv, committed : σ → Prop` be state predicates, and `stop : σ → Bool` be
a stopping test. Here `committed` marks states from which execution continues
without stopping. Assume:

- `left` preserves `Inv`, and both implementations preserve `committed`;
- for every state `u`, `committed u` implies `stop u = false`;
- for every query `t` and state `u` satisfying `Inv u`, one of the following holds:
  - `(left t).run u = (right t).run u`, or
  - every `(a, u')` in the support of `(left t).run u` or of `(right t).run u` satisfies
    `committed u'`;
- for every state `u` with `Inv u` and `stop u = true`, every Boolean
  computation has equal probabilities of returning `true` under `left`
  and `right` from `u`.

For every Boolean computation `oa` and initial state `s` satisfying `Inv s`,
let `p_left`, `p_right` be its probabilities of returning `true` in the
ordinary simulations, and `p_left_stop`, `p_right_stop` those in the stopped
simulations.

Then `p_left - p_right = p_left_stop - p_right_stop`, with subtraction in `ℝ`. -/
theorem signed_gap_stoppedRun_eq
    (left right : QueryImpl spec (StateT σ ProbComp))
    (Inv committed : σ → Prop) (stop : σ → Bool)
    (hleft : QueryImpl.PreservesInv left Inv)
    (hcommitL : QueryImpl.PreservesInv left committed)
    (hcommitR : QueryImpl.PreservesInv right committed)
    (hstop : ∀ s, committed s → stop s = false)
    (hquery : ∀ t s, Inv s →
      (left t).run s = (right t).run s ∨
      ((∀ z ∈ support ((left t).run s), committed z.2) ∧
       (∀ z ∈ support ((right t).run s), committed z.2)))
    (hdead : ∀ s, Inv s → stop s = true → ∀ oa : OracleComp spec Bool,
      Pr{let x ← (simulateQ left oa).run' s}[x = true] =
        Pr{let x ← (simulateQ right oa).run' s}[x = true])
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    (Pr{let x ← (simulateQ left oa).run' s}[x = true]).toReal -
        (Pr{let x ← (simulateQ right oa).run' s}[x = true]).toReal =
      (Pr{let x ← stoppedRun left stop oa s}[x = true]).toReal -
        (Pr{let x ← stoppedRun right stop oa s}[x = true]).toReal := by
  have h := congrArg ENNReal.toReal
    (prEvent_stop_cross_add left right Inv committed stop hleft hcommitL hcommitR
      hstop hquery hdead oa s hs)
  rw [ENNReal.toReal_add (by simp only [StateT.run'_eq, Functor.map_map, ne_eq, prEvent_ne_top,
      not_false_eq_true]) (by simp only [ne_eq, prEvent_ne_top, not_false_eq_true]),
    ENNReal.toReal_add (by simp only [StateT.run'_eq, Functor.map_map, ne_eq, prEvent_ne_top,
        not_false_eq_true]) (by simp only [ne_eq, prEvent_ne_top, not_false_eq_true])] at h
  linarith

/-! ### State-map transport with unrelated stopped states -/

/-- Let `left` and `right` be oracle implementations with state spaces `σ` and `τ`, `f : σ → τ`
a state map, and `Inv : σ → Prop` an invariant. Assume that for every query `t` and state `s`
satisfying `Inv s`:

- every `(some a, s')` in the support of `((left t).run).run s` satisfies `Inv s'`;
- the distribution of the answer paired with the next state on `some` answers, with the next
  state of `left` mapped through `f`, agrees under `right` from `f s` and under `left` from `s`;
  a `none` answer contributes only its mass, and its state is not compared.

Then, for every Boolean computation `oa` and state `s` satisfying `Inv s`,
`optionRun right oa (f s)` and `optionRun left oa s` return `true` with equal probability. This
weakens `prEvent_optionRun_eq_of_state_map` to runs whose stopped states need not be related
by `f`. -/
theorem prEvent_optionRun_eq_of_state_map_some {τ : Type}
    (left : QueryImpl spec (OptionT (StateT σ ProbComp)))
    (right : QueryImpl spec (OptionT (StateT τ ProbComp)))
    (f : σ → τ) (Inv : σ → Prop)
    (hpres : ∀ t s, Inv s → ∀ z ∈ support (((left t).run).run s),
      z.1.isSome → Inv z.2)
    (hstep : ∀ t s, Inv s →
      ((fun z => z.1.map fun a => (a, z.2)) <$> ((right t).run).run (f s)) =ᵈ
        ((fun z => z.1.map fun a => (a, f z.2)) <$> ((left t).run).run s))
    (oa : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    Pr{let x ← optionRun right oa (f s)}[x = true] = Pr{let x ← optionRun left oa s}[x = true] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => simp only [optionRun_pure, map_pure, prEvent_pure_prop]
  | query_bind t cont ih =>
    rw [optionRun_query_bind, optionRun_query_bind]
    trans Pr{let x ← (do
      let w ← (fun z : Option (spec.Range t) × σ => z.1.map fun a => (a, f z.2)) <$>
        ((left t).run).run s
      match w with
      | none => pure false
      | some (a, s') => optionRun right (cont a) s')}[x = true]
    · trans Pr{let x ← (do
        let w ← (fun z : Option (spec.Range t) × τ => z.1.map fun a => (a, z.2)) <$>
          ((right t).run).run (f s)
        match w with
        | none => pure false
        | some (a, s') => optionRun right (cont a) s')}[x = true]
      · have h : (do
            let z ← ((right t).run).run (f s)
            match z.1 with
            | none => pure false
            | some a => optionRun right (cont a) z.2) = (do
            let w ← (fun z : Option (spec.Range t) × τ => z.1.map fun a => (a, z.2)) <$>
              ((right t).run).run (f s)
            match w with
            | none => pure false
            | some (a, s') => optionRun right (cont a) s') := by
          simp only [bind_map_left]
          refine bind_congr fun z => ?_
          rcases z with ⟨_ | a, s'⟩ <;> rfl
        rw [h]
      · exact ((hstep t s hs).bind_left _).prEvent_eq _
    · simp only [bind_map_left]
      rw [map_bind, map_bind]
      refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
      rcases z with ⟨_ | a, s'⟩
      · rfl
      · exact ih a s' (hpres t s hs (some a, s') hz rfl)

/-! ### Lifting a base-level state map to stopped answers -/

/-- Let `t` be a query and `s` a state. Assume that

- `stop' (f u) = stop u` for every `u`;
- `right` answering `t` from `f s` has the joint distribution of answer and successor of `left`
  from `s`, with the successor mapped by `f`.

Then the same holds for `stopOnState right stop'` and `stopOnState left stop`. -/
theorem evalDistEq_stopOnState_of_map {τ : Type}
    (left : QueryImpl spec (StateT σ ProbComp))
    (right : QueryImpl spec (StateT τ ProbComp)) (f : σ → τ)
    (stop : σ → Bool) (stop' : τ → Bool) (hstop : ∀ u, stop' (f u) = stop u)
    (t : spec.Domain) (s : σ)
    (hmap : (right t).run (f s) =ᵈ Prod.map id f <$> (left t).run s) :
    ((stopOnState right stop' t).run).run (f s) =ᵈ
      Prod.map id f <$> ((stopOnState left stop t).run).run s := by
  rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
  refine (hmap.map _).trans ?_
  rw [Functor.map_map]
  convert EvalDistEq.rfl using 2
  funext y
  simp only [Prod.map, id_eq, hstop]

/-- Let `q` be a query and `s` a state. Assume that

- `stop' (f u) = stop u` for every `u`;
- `right` answering `q` from `f s` has the joint distribution of answer and successor of `left`
  from `s`, with the successor mapped by `f`.

Then the same holds for `stopOnState right stop'` and `stopOnState left stop` once the successors
of `⊥` answers are discarded, as `prEvent_optionRun_eq_of_state_map_some` requires. -/
lemma evalDist_stopped_map_of_base {τ : Type} (left : QueryImpl spec (StateT σ ProbComp))
    (right : QueryImpl spec (StateT τ ProbComp)) (f : σ → τ) (stop : σ → Bool)
    (stop' : τ → Bool) (hstop : ∀ u, stop' (f u) = stop u) (q : spec.Domain) (s : σ)
    (h : (right q).run (f s) =ᵈ Prod.map id f <$> (left q).run s) :
    ((fun z => z.1.map fun a => (a, z.2)) <$> ((stopOnState right stop' q).run).run (f s)) =ᵈ
      ((fun z => z.1.map fun a => (a, f z.2)) <$> ((stopOnState left stop q).run).run s) := by
  refine ((evalDistEq_stopOnState_of_map left right f stop stop' hstop q s h).map _).trans ?_
  rw [Functor.map_map]
  convert EvalDistEq.rfl using 2
  funext z
  rcases z with ⟨_ | a, u⟩ <;> rfl

end OracleComp
