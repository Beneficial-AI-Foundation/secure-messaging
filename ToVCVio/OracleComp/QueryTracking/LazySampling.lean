/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ
public import VCVio.OracleComp.Constructions.SampleableType
public import ToVCVio.EvalDist.Monad.Basic

/-!
# External-sample commutation under `simulateQ`

Distributional equivalence theorems for `simulateQ`-based oracle simulation
targeting `StateT σ ProbComp`, stated at the level of an arbitrary adversary
program over `OracleSpec`: the commutation of an external sample into the first
oracle query that consumes it.

An oracle implementation `impl : QueryImpl spec (StateT σ ProbComp)` takes an
oracle query `t` and returns a stateful probabilistic computation `impl t`.
Running it on a starting state `s` (via `.run s`) produces a response and an
updated state `(a', s') : spec.Range t × σ`.

## Main results

* `evalDistEq_simulateQ_greedyLazy_run'_eq` — **external-sample commutation**.

  A top-level sample `a ← $ᵗ τ` consumed only inside oracle bodies can be
  delayed into the first query via the canonical `greedyLazy`
  construction. Formally, for any family
  `implFam : τ → QueryImpl spec (StateT σ ProbComp)`,
  `(do let a ← $ᵗ τ; (simulateQ (implFam a) oa).run' s)`
    `=ᵈ (simulateQ (greedyLazy implFam) oa).run' (s, none)`.

* `evalDistEq_simulateQ_consumeLazy_run'_eq` — **external-sample consume-site commutation**.

  Given a "hit" predicate `hit : spec.Domain → Bool` marking the queries
  that consume the external sample `a : τ`, a top-level sample `a ← $ᵗ τ`
  can be deferred to the first hit query
  via the `consumeLazy` construction, *provided* `implFam` is
  constant in `τ` at non-hit queries (the `h_indep` hypothesis). Under that
  hypothesis,
  `(do let a ← $ᵗ τ; (simulateQ (implFam a) oa).run' s)`
    `=ᵈ (simulateQ (consumeLazy implFam hit) oa).run' (s, none)`.

* The joint output-and-state forms behind it, which keep the final state and so
  are the ones that induct:
  `run_simulateQ_consumeLazy_some_eq` (a populated cache runs as `implFam a`),
  `evalDistEq_simulateQ_consumeLazy_run_sample_eq` (the commutation with the
  top-level sample retained) and `evalDistEq_simulateQ_consumeLazy_run_eq` (the
  sample deferred).

-/

@[expose] public section

open ToVCVio OracleComp OracleSpec ENNReal

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type} {spec : OracleSpec ι}
variable {σ α : Type}

/-! ## External-sample commutation via greedy lazy sampling -/

variable {τ : Type} [SampleableType τ]

/-- **Greedy-lazy lift** of a `τ`-parameterized impl-family.

Given a family `implFam : τ → QueryImpl spec (StateT σ ProbComp)` of oracle
implementations over a state space `σ`, produce a single implementation
over the augmented state space `σ × Option τ`, where the `Option τ` component
is a one-slot cache holding a single uniform sample of `τ`, shared across all
queries.

On the first invocation the cache is `none`: sample `a ← $ᵗ τ` uniformly,
run `implFam a`, and write `some a` to the cache. On every subsequent
invocation the cache is `some a` and that same `a` is reused as the
parameter to `implFam`, for any `t : spec.Domain`. -/
@[simps -isSimp]
noncomputable def greedyLazy
    (implFam : τ → QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Option τ) ProbComp) :=
  -- per-query handler: answer query `t` from augmented state `(state, cache)`,
  -- returning the response and the updated augmented state
  ⟨fun t (state, cache) => do
    let a ← (match cache with
      | some a => (pure a : ProbComp τ)
      | none => ($ᵗ τ : ProbComp τ))
    -- run `implFam a` on query `t` and the current state
    let (u, state') ← (implFam a t) state
    pure (u, (state', some a))⟩

/-- **Auxiliary for `evalDistEq_simulateQ_greedyLazy_run'_eq`**.

For any adversary `oa : OracleComp spec α`, running it under `greedyLazy implFam` starting
from the augmented state `(s, some a)` (cache pre-populated to `a`) yields
the same output distribution as running it directly under `implFam a`
starting from `s`. -/
private theorem evalDistEq_simulateQ_greedyLazy_run'_some_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec α) (a : τ) (s : σ) :
    (simulateQ (implFam a) oa).run' s =ᵈ
      (simulateQ (greedyLazy implFam) oa).run' (s, some a) := by
  revert s
  induction oa using OracleComp.inductionOn with
  | pure x => intro s; simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
      EvalDistEq.refl]
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run'_eq, StateT.run_bind, map_bind]
    -- Unfold `greedyLazy` at `some a` to a pure post-processing.
    have hg : (greedyLazy implFam t).run (s, some a) =
        (implFam a t).run s >>= fun p => (pure (p.1, p.2, some a) : ProbComp _) := by
      simp only [StateT.run, greedyLazy, bind_pure_comp, QueryImpl.mk_apply, pure_bind]
    rw [hg]
    simp only [monad_norm]
    -- Apply the inductive hypothesis pointwise.
    refine EvalDistEq.bind_right _ fun p => ?_
    have := ih p.1 p.2
    simp only [StateT.run'_eq] at this
    simpa only [map_eq_bind_pure_comp] using this

/-- **External-sample commutation into `simulateQ` via greedy lazy sampling.**

Sampling `a ← $ᵗ τ` at the top level and then running `simulateQ (implFam a)`
on the adversary is output-equivalent to running `simulateQ (greedyLazy implFam)`
starting from an empty cache. The lazy form samples at most once, at the first
query; with no query the eager sample is discarded.

For multi-sample cases (e.g. two external scalars `a, b`), apply sequentially:
peel `a` with this lemma, then `b` on the resulting half-lazy impl. -/
theorem evalDistEq_simulateQ_greedyLazy_run'_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec α) (s : σ) :
    (do
      let a ← ($ᵗ τ : ProbComp τ)
      (simulateQ (implFam a) oa).run' s) =ᵈ
    (simulateQ (greedyLazy implFam) oa).run' (s, none) := by
  revert s
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run'_eq, StateT.run_bind, map_bind]
    -- Unfold `greedyLazy` at `none`: samples `a`, runs `implFam a`, caches.
    have hg : (greedyLazy implFam t).run (s, none) =
        (do let a ← ($ᵗ τ : ProbComp τ)
            let p ← (implFam a t).run s
            pure (p.1, p.2, some a)) := by
      simp only [StateT.run, greedyLazy, bind_pure_comp, QueryImpl.mk_apply]
    rw [hg]
    -- Push bind associativity on both sides so the outer `$ᵗ τ` is shared.
    simp only [monad_norm]
    -- After reassociation both sides share the outer
    -- `$ᵗ τ >>= fun a => (implFam a t).run s >>= ...`; reduce to pointwise
    -- equality and close via the cached-case lemma.
    refine EvalDistEq.bind_right _ fun a => ?_
    refine EvalDistEq.bind_right _ fun p => ?_
    -- At this point, LHS continuation is `(simulateQ (implFam a) (k p.1)).run' p.2`
    -- and RHS continuation is `(simulateQ (greedyLazy implFam) (k p.1)).run' (p.2, some a)`
    -- (modulo the `Prod.fst <$> .run` / `.run'` conversion). Apply the cached lemma.
    have h_cached := evalDistEq_simulateQ_greedyLazy_run'_some_eq
      implFam (k p.1) a p.2
    simp only [StateT.run'_eq] at h_cached
    simpa only [map_eq_bind_pure_comp] using h_cached

/-! ## Consume-site-lazy variant

`consumeLazy implFam hit` samples and caches the external `τ` only at queries
flagged by `hit : spec.Domain → Bool` — matching the pattern where the
external sample is consumed at specific oracle sites rather than on every
query. Requires the hypothesis that at non-hit queries, `implFam` is constant
in `τ` (its output distribution does not depend on the external value). -/

/-- **Consume-site-lazy lift.** Samples `a ← $ᵗ τ` only at queries where
`hit t = true` (and caches the first such sample). At `hit t = false`, uses
whatever is in the cache (or `default` if still empty) without observable
effect — under the hypothesis that `implFam` doesn't depend on `τ` at such
queries. -/
@[simps -isSimp]
noncomputable def consumeLazy
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (hit : spec.Domain → Bool) [Inhabited τ] :
    QueryImpl spec (StateT (σ × Option τ) ProbComp) :=
  -- per-query handler: answer query `t` from augmented state `(state, cache)`,
  -- returning the response and the updated augmented state
  ⟨fun t (state, cache) => do
    if hit t then
      let a ← (match cache with
        | some a => (pure a : ProbComp τ)
        | none => ($ᵗ τ : ProbComp τ))
      let (u, state') ← (implFam a t) state
      pure (u, (state', some a))
    else
      let a : τ := cache.getD default
      let (u, state') ← (implFam a t) state
      pure (u, (state', cache))⟩

/-! ## Joint output-and-state consume-site commutation

The commutation is proved for the pair `(output, final state)` with the top-level sample
retained, `evalDistEq_simulateQ_consumeLazy_run_sample_eq`, and the `run'`-level statement
`evalDistEq_simulateQ_consumeLazy_run'_eq` is obtained from it by projection. Keeping the
state is what makes the statement inductive: the induction hypothesis is applied at the
post-query state. -/

/-- From a populated cache `some a`, `consumeLazy implFam hit` runs exactly as `implFam a` and
never overwrites the cache. -/
theorem run_simulateQ_consumeLazy_some_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (hit : spec.Domain → Bool) [Inhabited τ]
    (oa : OracleComp spec α) (a : τ) (s : σ) :
    (simulateQ (consumeLazy implFam hit) oa).run (s, some a) =
      (fun p => (p.1, (p.2, some a))) <$> (simulateQ (implFam a) oa).run s := by
  -- One step from a populated cache behaves as `implFam a` and keeps the cache, whether or
  -- not `hit t`; `simulateQ_run_eq_of_snd_invariant` then fixes the cache along the whole run.
  have hg : ∀ (t : spec.Domain) (s : σ), (consumeLazy implFam hit t).run (s, some a) =
      (implFam a t).run s >>= fun p => (pure (p.1, p.2, some a) : ProbComp _) := by
    intro t s
    simp only [consumeLazy, StateT.run]
    split_ifs <;> simp only [bind_pure_comp, pure_bind, Option.getD]
  have hfix : QueryImpl.fixSndStateT (consumeLazy implFam hit) (some a) = implFam a := by
    refine QueryImpl.ext fun t => ?_
    refine StateT.ext fun s => ?_
    simp only [QueryImpl.fixSndStateT, hg, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
        Prod.mk.eta, id_map', QueryImpl.mk_apply, StateT.run_mk]
  rw [simulateQ_run_eq_of_snd_invariant _ (some a) (fun t s x hx => ?_) oa s, hfix]
  rw [hg] at hx
  obtain ⟨p, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hx
  rw [mem_support_pure_iff] at hp
  rw [hp]

/-- Let `oa : OracleComp spec α`, let `s : σ` be the starting state, and let `h_indep` say that
`implFam a` does not depend on `a` at queries `t` with `hit t = false`. The eager run of `oa`
draws `a ← $ᵗ τ` up front and simulates `oa` with `implFam a` from `s`. The lazy run simulates
`oa` with `consumeLazy implFam hit` from `(s, none)`, which draws `a` at the first `hit` query
and caches it. Then the two runs give the same joint law of `a`, the output and the final `σ`
state. In the lazy run `a` is read back from the cache. If no `hit` query fired, the cache is
still `none` and the run did not depend on `a`, so `a` is drawn uniformly afresh. With
`pure default` there instead, `a` would always be `default` on those runs, while in the eager
run it is uniform. -/
theorem evalDistEq_simulateQ_consumeLazy_run_sample_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (hit : spec.Domain → Bool) [Inhabited τ]
    (h_indep : ∀ (t : spec.Domain) (s : σ) (a₁ a₂ : τ),
      hit t = false → (implFam a₁ t).run s = (implFam a₂ t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (do
      let a ← ($ᵗ τ : ProbComp τ)
      (fun z => (a, z)) <$> (simulateQ (implFam a) oa).run s) =ᵈ
    (do
      let z ← (simulateQ (consumeLazy implFam hit) oa).run (s, none)
      let a ← (match z.2.2 with
               | some a => (pure a : ProbComp τ)
               | none => ($ᵗ τ : ProbComp τ))
      pure (a, z.1, z.2.1)) := by
  revert s
  induction oa using OracleComp.inductionOn with
  | pure x =>
    -- No query fires, so the cache is still `none`: both sides are
    -- (uniform on `τ`) ⊗ (the trivial run).
    intro s
    refine OracleComp.evalDistEq_of_forall_prEvent_eq_output fun y => ?_
    simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp, Functor.map_map,
        pure_bind]
  | query_bind t k ih =>
    intro s
    by_cases h : hit t = true
    · -- Hit query at empty cache: sample `a`, cache it, and let
      -- `run_simulateQ_consumeLazy_some_eq` carry `some a` to the end, where the completion
      -- `match` reads it back. Both sides are equal as terms, not merely in distribution.
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
        OracleQuery.input_query, StateT.run_bind, map_bind, bind_assoc]
      have hg : (consumeLazy implFam hit t).run (s, none) =
          (do let a ← ($ᵗ τ : ProbComp τ)
              let p ← (implFam a t).run s
              pure (p.1, p.2, some a)) := by
        simp only [StateT.run, consumeLazy, bind_pure_comp, QueryImpl.mk_apply, h, ↓reduceIte]
      rw [hg]
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun a => ?_
      refine EvalDistEq.bind_right _ fun p => ?_
      rw [run_simulateQ_consumeLazy_some_eq implFam hit (k p.1) a p.2]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        EvalDistEq.refl]
    · -- Non-hit query at empty cache: the impl is `τ`-independent here, so the outer
      -- sample commutes past this query and the induction hypothesis applies.
      have h_false : hit t = false := by
        cases ht : hit t with
        | true => exact absurd ht h
        | false => rfl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
        OracleQuery.input_query, StateT.run_bind, map_bind]
      have hg : (consumeLazy implFam hit t).run (s, none) =
          (implFam (default : τ) t).run s >>= fun p =>
            (pure (p.1, p.2, (none : Option τ)) : ProbComp _) := by
        simp only [StateT.run, consumeLazy, bind_pure_comp, Option.getD, QueryImpl.mk_apply,
            h_false, Bool.false_eq_true, ↓reduceIte]
      rw [hg]
      simp only [bind_assoc, pure_bind]
      have h_impl : ∀ a : τ, (implFam a t).run s = (implFam default t).run s :=
        fun a => h_indep t s a default h_false
      -- Step 1: replace `implFam a t s` by `implFam default t s` under `a ← $ᵗ τ`.
      refine (EvalDistEq.bind_right _ fun a => by rw [h_impl a]).trans ?_
      -- Step 2: swap `a ← $ᵗ τ` past `p ← implFam default t s`.
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      -- Step 3: pointwise over `p`, apply the induction hypothesis at `p.2`.
      exact EvalDistEq.bind_right _ fun p => ih p.1 p.2

/-- Let `oa : OracleComp spec α`, let `s : σ` be the starting state, and let `h_indep` say that
`implFam a` does not depend on `a` at queries `t` with `hit t = false`. The eager run of `oa`
draws `a ← $ᵗ τ` up front and simulates `oa` with `implFam a` from `s`. The lazy run simulates
`oa` with `consumeLazy implFam hit` from `(s, none)`. Then the two runs give the same joint law
of the output and the final `σ` state (the cache slot dropped). -/
theorem evalDistEq_simulateQ_consumeLazy_run_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (hit : spec.Domain → Bool) [Inhabited τ]
    (h_indep : ∀ (t : spec.Domain) (s : σ) (a₁ a₂ : τ),
      hit t = false → (implFam a₁ t).run s = (implFam a₂ t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (do
      let a ← ($ᵗ τ : ProbComp τ)
      (simulateQ (implFam a) oa).run s) =ᵈ
    (Prod.map id Prod.fst <$>
      (simulateQ (consumeLazy implFam hit) oa).run (s, none)) := by
  -- Map the sample-preserving form by `Prod.snd`, dropping the `τ` component.
  have hplus := (evalDistEq_simulateQ_consumeLazy_run_sample_eq implFam hit h_indep oa s).map
    (Prod.snd : τ × (α × σ) → α × σ)
  have hL : (Prod.snd : τ × (α × σ) → α × σ) <$> (do
        let a ← ($ᵗ τ : ProbComp τ)
        (fun z => (a, z)) <$> (simulateQ (implFam a) oa).run s) =
      (do let a ← ($ᵗ τ : ProbComp τ)
          (simulateQ (implFam a) oa).run s) := by
    simp only [map_bind, Functor.map_map, id_map']
  have hR : (Prod.snd : τ × (α × σ) → α × σ) <$> (do
        let z ← (simulateQ (consumeLazy implFam hit) oa).run (s, none)
        let a ← (match z.2.2 with
                 | some a => (pure a : ProbComp τ)
                 | none => ($ᵗ τ : ProbComp τ))
        pure (a, z.1, z.2.1)) =
      (do let z ← (simulateQ (consumeLazy implFam hit) oa).run (s, none)
          let _ ← (match z.2.2 with
                   | some a => (pure a : ProbComp τ)
                   | none => ($ᵗ τ : ProbComp τ))
          (pure (z.1, z.2.1) : ProbComp (α × σ))) := by
    simp only [bind_pure_comp, map_bind, Functor.map_map]
  rw [hL, hR] at hplus
  refine hplus.trans ?_
  -- The completion draw is value-irrelevant and never fails, so it drops out.
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z => OracleComp.EvalDistEq.bind_const _ _

/-- Let `oa : OracleComp spec α`, let `s : σ` be the starting state, and let `h_indep` say that
`implFam a` does not depend on `a` at queries `t` with `hit t = false`. The eager run of `oa`
draws `a ← $ᵗ τ` up front and simulates `oa` with `implFam a` from `s`. The lazy run simulates
`oa` with `consumeLazy implFam hit` from `(s, none)`. Then the two runs give the same output
distribution. -/
theorem evalDistEq_simulateQ_consumeLazy_run'_eq
    (implFam : τ → QueryImpl spec (StateT σ ProbComp))
    (hit : spec.Domain → Bool) [Inhabited τ]
    (h_indep : ∀ (t : spec.Domain) (s : σ) (a₁ a₂ : τ),
      hit t = false → (implFam a₁ t).run s = (implFam a₂ t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (do
      let a ← ($ᵗ τ : ProbComp τ)
      (simulateQ (implFam a) oa).run' s) =ᵈ
    (simulateQ (consumeLazy implFam hit) oa).run' (s, none) := by
  have h := (evalDistEq_simulateQ_consumeLazy_run_eq implFam hit h_indep oa s).map
    (Prod.fst : α × σ → α)
  simp only [map_bind, Functor.map_map] at h
  simpa only [StateT.run'_eq, Function.comp_def, Prod.map_fst, id] using h

end OracleComp.ProgramLogic.Relational
