/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Lazy random oracle equals eager table under a stateful handler

This module proves that a lazy random oracle and a uniform table give the same law to a
computation that also queries other oracles, which a stateful handler answers.

**Setting.** `spec` is an oracle specification whose computations lift `ProbComp`, `D` is finite,
and `oa : OracleComp (spec + (D →ₒ R)) α` queries the oracles of `spec` and a hash oracle
`D →ₒ R`.

- A *lazy random oracle* answers a new input by a uniform value and keeps the value in a cache
  for the later queries of the same input. `OracleComp.lazyFwdImpl` passes the queries of `spec`
  on and answers `D →ₒ R` by a lazy random oracle.
- `OracleComp.tableFwdImpl g` passes the queries of `spec` on and answers `D →ₒ R` by the table
  `g : D → R`.
- `outer : QueryImpl spec (StateT σ ProbComp)` is a stateful handler of `spec`. The premise on
  `outer` is `simulateQ outer (liftM p) = liftM p` for every `p : ProbComp β`: `outer` answers a
  lifted `ProbComp` computation by `p` itself and keeps its state. A handler that counts its
  uniform draws does not satisfy the premise.

**Main results.**

- `OracleComp.simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending`: let `outer` satisfy the
  premise. Then, for every cache `c` and every state `s` of `outer`, the two runs below have the
  same joint law of the output and the final state of `outer`.

  ```text
  oa with lazyFwdImpl from c, under outer from s
  g ←$ (D → R); oa with tableFwdImpl (c overlaid on g), under outer from s
  ```

- `OracleComp.rom_evalDist_empty_eq_uniformTable`: the case `spec = unifSpec` from the empty
  cache. The runtime `ProbCompRuntime.rom (D →ₒ R)` has the output distribution of a run that
  draws a uniform table `g` first and answers `D →ₒ R` by `g`. It follows from VCVio's
  `OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable`.

**Relation to VCVio.** `OracleComp.evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable` is
the case in which the hash oracle is the only oracle of the computation. This module is a
candidate for upstream VCVio, next to `VCVio/OracleComp/QueryTracking/RandomOracle/EagerTable.lean`.
-/

@[expose] public section

open MeasureTheory OracleSpec

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} [MonadLiftT ProbComp (OracleComp spec)]
  {D R : Type} [DecidableEq D] [SampleableType R]

/-- The handler of `spec + (D →ₒ R)` over `OracleComp spec` that passes the queries of `spec` on
and answers the oracle `D →ₒ R` by the table `g`. -/
def tableFwdImpl (g : D → R) : QueryImpl (spec + (D →ₒ R)) (OracleComp spec) :=
  (QueryImpl.id' spec).addLift (QueryImpl.ofFn g)

/-- The handler of `spec + (D →ₒ R)` over `StateT (D →ₒ R).QueryCache (OracleComp spec)` that passes
the queries of `spec` on and answers the oracle `D →ₒ R` by a lazy random oracle: a new input gets
a uniform value, which the cache keeps for the later queries of the same input. -/
def lazyFwdImpl :
    QueryImpl (spec + (D →ₒ R)) (StateT (D →ₒ R).QueryCache (OracleComp spec)) :=
  (QueryImpl.id' spec).liftTarget (StateT (D →ₒ R).QueryCache (OracleComp spec)) +
    (uniformSampleImpl.liftTarget (OracleComp spec) : QueryImpl (D →ₒ R) _).withCaching

variable [Finite D] [SampleableType (D → R)] {σ : Type} (outer : QueryImpl spec (StateT σ ProbComp))
  (hlift : ∀ {β : Type} (p : ProbComp β),
    simulateQ outer (liftM p : OracleComp spec β) = (liftM p : StateT σ ProbComp β))
include hlift

/-- Let `D` be finite, and let `outer` be a stateful handler of `spec` that answers every lifted
`ProbComp` computation by its lift. Let `oa` be a computation, `c` a cache and `s` a state of
`outer`. Then the run of `oa` under `outer` from `s`, with `D →ₒ R` answered by the lazy random
oracle of `lazyFwdImpl` from `c`, has the joint law of output and final state of the run under
`outer` from `s` that draws a uniform table `g : D → R` and answers `D →ₒ R` by the table that
overlays `c` on `g`. -/
theorem simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending {α : Type}
    (oa : OracleComp (spec + (D →ₒ R)) α) (c : (D →ₒ R).QueryCache) (s : σ) :
    (simulateQ outer ((simulateQ lazyFwdImpl oa).run' c)).run s =ᵈ
      (do
        let g ← $ᵗ (D → R)
        (simulateQ outer (simulateQ (tableFwdImpl (tableExtending c g)) oa)).run s) := by
  induction oa using OracleComp.inductionOn generalizing c s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    rcases t with t | d
    · have hl : (simulateQ lazyFwdImpl
            (liftM ((spec + (D →ₒ R)).query (.inl t)) >>= k)).run' c =
          (liftM (spec.query t) : OracleComp spec _) >>= fun u =>
            (simulateQ lazyFwdImpl (k u)).run' c := by
        simp only [lazyFwdImpl, add_apply_inl, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inl,
          PFunctor.Handler.liftTarget_apply, ofPFunctor_toPFunctor, QueryImpl.id'_apply, id_map,
          StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          bind_map_left, map_bind]
      have hr : ∀ g : D → R, simulateQ (tableFwdImpl g)
            (liftM ((spec + (D →ₒ R)).query (.inl t)) >>= k) =
          (liftM (spec.query t) : OracleComp spec _) >>= fun u =>
            simulateQ (tableFwdImpl g) (k u) := fun g =>
        QueryImpl.simulateQ_add_query_bind_left _ _ t k
      rw [hl]
      simp_rw [hr]
      simp only [simulateQ_bind, StateT.run_bind]
      refine (EvalDistEq.bind_right _ fun (p : spec.Range t × σ) => (ih p.1 c p.2 :)).trans ?_
      exact EvalDistEq.bind_bind_swap _ _ _
    · have hl : (simulateQ lazyFwdImpl
            (liftM ((spec + (D →ₒ R)).query (.inr d)) >>= k)).run' c =
          ((uniformSampleImpl.liftTarget (OracleComp spec) : QueryImpl (D →ₒ R) _).withCaching
              d).run c >>= fun p => (simulateQ lazyFwdImpl (k p.1)).run' p.2 := by
        simp only [lazyFwdImpl, add_apply_inr, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inr,
          QueryImpl.withCaching_apply, PFunctor.Handler.liftTarget_apply, ofPFunctor_toPFunctor,
          uniformSampleImpl_apply, map_bind, id_map, bind_assoc, StateT.run'_eq, StateT.run_bind,
          StateT.run_get, pure_bind]
      have hr : ∀ g : D → R, simulateQ (tableFwdImpl g)
            (liftM ((spec + (D →ₒ R)).query (.inr d)) >>= k) =
          simulateQ (tableFwdImpl g) (k (g d)) := fun g =>
        (QueryImpl.simulateQ_add_query_bind_right _ _ d k).trans (pure_bind _ _)
      rw [hl]
      simp_rw [hr]
      rcases hc : c d with _ | u
      · rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
        simp only [QueryImpl.liftTarget_apply, uniformSampleImpl_apply, simulateQ_bind, hlift,
          StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        set F : (D → R) → ProbComp (α × σ) := fun g => (simulateQ outer
          (simulateQ (tableFwdImpl (tableExtending c g)) (k (tableExtending c g d)))).run s with hF
        have hk : ∀ (u : R) (g : D → R), (simulateQ outer (simulateQ
            (tableFwdImpl (tableExtending (c.cacheQuery d u) g)) (k u))).run s =
              F (Function.update g d u) := fun u g => by
          rw [hF, tableExtending_cacheQuery, tableExtending_update_of_none c g hc u]
          simp only [tableExtending, add_apply_inr, hc, Function.update_self, Option.getD_none]
        refine (EvalDistEq.bind_right _ fun u => ih u (c.cacheQuery d u) s).trans ?_
        simp_rw [hk]
        let : MeasurableSpace R := ⊤
        let : MeasurableSpace (α × σ) := ⊤
        exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R))
          SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample d F)
      · rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
        have h : ∀ g : D → R, tableExtending c g d = u := fun g => by
          simp only [tableExtending, hc, Option.getD_some]
        simp_rw [h]
        exact ih u c s

end OracleComp

/-! ## The random oracle model -/

namespace OracleComp

variable {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]

/-- **Lazy random oracle equals eager table in the random oracle model.** Running `oa` in the
random oracle model from the empty cache has the same output distribution as drawing a uniform
table `g : D → R` and running `oa` with uniform queries passed through and hash queries answered
by `g`. -/
theorem rom_evalDist_empty_eq_uniformTable {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist oa =
      𝒟[do let g ← $ᵗ (D → R); simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) oa] := by
  rw [ProbCompRuntime.rom_evalDist, evalDist_simulateQ_romImpl_run'_eq_completeTable oa ∅]
  simp_rw [completeTable_empty]

end OracleComp
