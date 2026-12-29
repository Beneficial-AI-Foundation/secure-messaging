/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.OracleComp.QueryTracking.RandomOracle.Presampling

/-!
# Discarded random-oracle query removal under `simulateQ`

Let `p : OracleComp (unifSpec + (D →ₒ R)) β`, run against the lazy random oracle
`PRFScheme.prfIdealQueryImpl`. Prepending a query at `d` and discarding its result
does not change the output distribution:

```
(simulateQ prfIdealQueryImpl (query d >>= fun _ => p)).run' qc
  =ᵈ (simulateQ prfIdealQueryImpl p).run' qc.
```

For a query implementation with state `σ × (D →ₒ R).QueryCache`,
`RespectsRO impl` states that each handler factors through an oracle computation
simulated by `prfIdealQueryImpl`. The theorem `evalDistEq_simulateQ_run'_discardRO` lifts
discarded-query removal to such query implementations.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open PRFScheme (prfIdealQueryImpl prfIdealQueryImpl_apply_inr)

namespace OracleComp

variable {D R : Type} [DecidableEq D] [SampleableType R]
  {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-! ## Discarded-query absorption -/

/-- **Resampling marginal.** Let the cache `qc` miss `d`. Then pre-sampling a uniform value at `d`
into the cache and running `simulateQ prfIdealQueryImpl p` is equal in distribution to running
`simulateQ prfIdealQueryImpl p` from `qc`. This is VCVio's
`RandomOraclePresampling.evalDist_prepend_fresh` for `prfIdealQueryImpl`. -/
theorem evalDistEq_uniformSample_bind_simulateQ_prfIdealQueryImpl_run'
    {β : Type} (d : D) :
    ∀ (p : OracleComp (unifSpec + (D →ₒ R)) β) (qc : (D →ₒ R).QueryCache), qc d = none →
      (($ᵗ R) >>= fun r => (simulateQ prfIdealQueryImpl p).run' (qc.cacheQuery d r)) =ᵈ
        (simulateQ prfIdealQueryImpl p).run' qc := fun p qc hqc => by
  simp only [StateT.run'_eq]
  exact (RandomOraclePresampling.evalDist_prepend_fresh (QueryImpl.ofLift unifSpec ProbComp)
    p qc d hqc).symm

/-- Prepending a query at `d` and discarding its result preserves the output
distribution of a computation interpreted by `PRFScheme.prfIdealQueryImpl`. This is VCVio's
`RandomOraclePresampling.evalDist_prepend_prefix` for a single query. -/
theorem evalDistEq_simulateQ_prfIdealQueryImpl_discard_run' {β : Type}
    (d : D) (p : OracleComp (unifSpec + (D →ₒ R)) β) (qc : (D →ₒ R).QueryCache) :
    (simulateQ (prfIdealQueryImpl (D := D) (R := R))
        ((unifSpec + (D →ₒ R)).query (Sum.inr d) >>= fun _ => p)).run' qc =ᵈ
      (simulateQ prfIdealQueryImpl p).run' qc := by
  simp only [StateT.run'_eq]
  exact (RandomOraclePresampling.evalDist_prepend_prefix (QueryImpl.ofLift unifSpec ProbComp)
    _ p qc).symm

/-! ## The `RespectsRO` predicate -/

/-- `RespectsRO impl` holds when each handler of `impl` is represented by a
computation over `unifSpec + (D →ₒ R)` interpreted by `prfIdealQueryImpl`. The representation
threads the auxiliary state `σ` as output data and leaves cache access to `prfIdealQueryImpl`. -/
def RespectsRO (impl : QueryImpl spec (StateT (σ × (D →ₒ R).QueryCache) ProbComp)) : Prop :=
  ∃ B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ),
    ∀ (t : spec.Domain) (s : σ) (qc : (D →ₒ R).QueryCache),
      (impl t).run (s, qc) =
        (fun z : (spec.Range t × σ) × (D →ₒ R).QueryCache => (z.1.1, (z.1.2, z.2))) <$>
          (simulateQ prfIdealQueryImpl (B t s)).run qc

/-! ## Compiling a `RespectsRO` simulation to the random oracle -/

/-- A `RespectsRO` body `B`, bundled as a `StateT σ (OracleComp (unifSpec + (D →ₒ R)))` query
implementation: each query computes its response and the next `σ`-state via `B t s`. -/
@[simps -isSimp]
def bodyImpl (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ)) :
    QueryImpl spec (StateT σ (OracleComp (unifSpec + (D →ₒ R)))) :=
  ⟨fun t => StateT.mk fun s => B t s⟩

/-- Inline a `RespectsRO` body `B` along an adversary `adv`, threading the `σ`-state as a *return
value*: a single `OracleComp (unifSpec + (D →ₒ R)) (α × σ)`. The `simulateQ impl₁` run over the
product state `(σ × cache)` then equals `simulateQ prfIdealQueryImpl` of this compiled computation
(`run_simulateQ_eq_compile`). -/
def compile (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ))
    (adv : OracleComp spec α) (s : σ) : OracleComp (unifSpec + (D →ₒ R)) (α × σ) :=
  (simulateQ (bodyImpl B) adv).run s

omit [DecidableEq D] [SampleableType R] in
/-- `compile` on `pure`. -/
@[simp] private lemma compile_pure
    (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ))
    (x : α) (s : σ) : compile (α := α) B (pure x) s = pure (x, s) := by
  simp only [compile, simulateQ_pure, StateT.run_pure]

omit [DecidableEq D] [SampleableType R] in
/-- `compile` on a `query >>= k`. -/
private lemma compile_query_bind
    (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ))
    (t : spec.Domain) (k : spec.Range t → OracleComp spec α) (s : σ) :
    compile (α := α) B (liftM (spec.query t) >>= k) s =
      B t s >>= fun z => compile B (k z.1) z.2 := by
  simp only [compile, bodyImpl, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    StateT.run_mk]

/-- **Bridge.** Let `pack s qc : S` store the auxiliary state `s` and the random-oracle cache `qc`
in the handler state. If every handler of `impl₁` runs as the body `B` simulated by
`prfIdealQueryImpl`, repacked, then so does the whole simulation of `adv`, with body
`compile B adv`. `RespectsRO` is the case `pack := Prod.mk`. -/
theorem run_simulateQ_eq_compile {S : Type} (pack : σ → (D →ₒ R).QueryCache → S)
    (impl₁ : QueryImpl spec (StateT S ProbComp))
    (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ))
    (hB : ∀ (t : spec.Domain) (s : σ) (qc : (D →ₒ R).QueryCache),
      (impl₁ t).run (pack s qc) =
        (fun z : (spec.Range t × σ) × (D →ₒ R).QueryCache => (z.1.1, pack z.1.2 z.2)) <$>
          (simulateQ prfIdealQueryImpl (B t s)).run qc)
    (adv : OracleComp spec α) (s : σ) (qc : (D →ₒ R).QueryCache) :
    (simulateQ impl₁ adv).run (pack s qc) =
      (fun z : (α × σ) × (D →ₒ R).QueryCache => (z.1.1, pack z.1.2 z.2)) <$>
        (simulateQ prfIdealQueryImpl (compile B adv s)).run qc := by
  induction adv using OracleComp.inductionOn generalizing s qc with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, compile_pure, map_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [hB t s, compile_query_bind]
    simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
    refine bind_congr fun z => ?_
    exact ih z.1.1 z.1.2 z.2

/-- `run'` corollary of `run_simulateQ_eq_compile`: the output distribution of the simulation
is that of `Prod.fst <$> compile B adv s` under `prfIdealQueryImpl`. -/
theorem run'_simulateQ_eq_compile {S : Type} (pack : σ → (D →ₒ R).QueryCache → S)
    (impl₁ : QueryImpl spec (StateT S ProbComp))
    (B : (t : spec.Domain) → σ → OracleComp (unifSpec + (D →ₒ R)) (spec.Range t × σ))
    (hB : ∀ (t : spec.Domain) (s : σ) (qc : (D →ₒ R).QueryCache),
      (impl₁ t).run (pack s qc) =
        (fun z : (spec.Range t × σ) × (D →ₒ R).QueryCache => (z.1.1, pack z.1.2 z.2)) <$>
          (simulateQ prfIdealQueryImpl (B t s)).run qc)
    (adv : OracleComp spec α) (s : σ) (qc : (D →ₒ R).QueryCache) :
    (simulateQ impl₁ adv).run' (pack s qc) =
      (simulateQ prfIdealQueryImpl (Prod.fst <$> compile B adv s)).run' qc := by
  rw [StateT.run'_eq, run_simulateQ_eq_compile pack impl₁ B hB adv s qc, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-! ## Discarded random-oracle query removal under `simulateQ` -/

/-- Suppose `impl₁` satisfies `RespectsRO`. If each handler of `impl₂` either
equals the corresponding handler of `impl₁` or prepends one discarded
random-oracle query, then their simulations are equal in distribution. -/
theorem evalDistEq_simulateQ_run'_discardRO
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × (D →ₒ R).QueryCache) ProbComp))
    (h₁ : RespectsRO (D := D) (R := R) impl₁)
    (hstep : ∀ (t : spec.Domain) (s : σ) (qc : (D →ₒ R).QueryCache),
      (impl₂ t).run (s, qc) = (impl₁ t).run (s, qc) ∨
      ∃ d : D, (impl₂ t).run (s, qc) =
        ((D →ₒ R).randomOracle d).run qc >>= fun p => (impl₁ t).run (s, p.2))
    (adv : OracleComp spec α) (s₀ : σ) (qc₀ : (D →ₒ R).QueryCache) :
    (simulateQ impl₂ adv).run' (s₀, qc₀) =ᵈ (simulateQ impl₁ adv).run' (s₀, qc₀) := by
  obtain ⟨B, hB⟩ := h₁
  -- `simulateQ` induction over `adv`, generalizing the whole product state `(s₀, qc₀)`.
  induction adv using OracleComp.inductionOn generalizing s₀ qc₀ with
  | pure x => exact .rfl
  | query_bind t k ih =>
    rcases hstep t s₀ qc₀ with hmatch | ⟨d, hdisc⟩
    · -- Handlers agree on this query; recurse on the tail from every reachable state.
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind]
      rw [hmatch, map_bind, map_bind]
      exact EvalDistEq.bind_right _ fun p => by
        simpa only [StateT.run'_eq] using ih p.1 p.2.1 p.2.2
    · -- `impl₂` prepends a discarded RO query; rewrite the tail by IH, then drop the discard.
      classical
      -- Abbreviate the per-step adversary and the compiled RO computation of its `impl₁`-tail.
      set adv' : OracleComp spec α := liftM (spec.query t) >>= k with hadv'
      set P : OracleComp (unifSpec + (D →ₒ R)) α := Prod.fst <$> compile B adv' s₀ with hP
      -- Both `(simulateQ implᵢ adv').run'` equal `simulateQ prfIdealQueryImpl P` over the cache via
      -- the compile bridge (for impl₁) resp. the same bridge prefixed by a discarded query (impl₂).
      have hbridge : ∀ c : (D →ₒ R).QueryCache,
          (simulateQ impl₁ adv').run' (s₀, c) =
            (simulateQ prfIdealQueryImpl P).run' c := by
        intro c; rw [hP]; exact run'_simulateQ_eq_compile Prod.mk impl₁ B hB adv' s₀ c
      -- The `impl₂` side is the discarded query prepended to `P`.
      have key :
          (simulateQ impl₂ adv').run' (s₀, qc₀) =ᵈ
            (simulateQ prfIdealQueryImpl
                ((unifSpec + (D →ₒ R)).query (Sum.inr d) >>= fun _ => P :
                  OracleComp (unifSpec + (D →ₒ R)) α)).run' qc₀ := by
        have hfoldc :
            (simulateQ prfIdealQueryImpl
                ((unifSpec + (D →ₒ R)).query (Sum.inr d) >>= fun _ => P :
                  OracleComp (unifSpec + (D →ₒ R)) α)).run' qc₀ =
              ((D →ₒ R).randomOracle d).run qc₀ >>= fun r =>
                (simulateQ prfIdealQueryImpl P).run' r.2 := by
          simp only [simulateQ_bind, simulateQ_spec_query, prfIdealQueryImpl_apply_inr,
            StateT.run'_eq, StateT.run_bind, map_bind]
          rfl
        rw [hfoldc]
        -- LHS: reduce `simulateQ impl₂ adv'` and apply `hdisc` to the head query.
        conv_lhs => rw [hadv']
        rw [show (simulateQ impl₂ (liftM (spec.query t) >>= k)).run' (s₀, qc₀) =
              Prod.fst <$> ((impl₂ t).run (s₀, qc₀) >>= fun z =>
                (simulateQ impl₂ (k z.1)).run z.2) from by
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind]]
        rw [hdisc, bind_assoc, map_bind]
        refine EvalDistEq.bind_right _ fun r => ?_
        -- Push `Prod.fst` in, rewrite the impl₂-tail to impl₁ by IH, fold to `simulateQ impl₁`,
        -- then bridge to `P`.
        rw [map_bind]
        have hfold₁ :
            ((impl₁ t).run (s₀, r.2) >>= fun z =>
                Prod.fst <$> (simulateQ impl₁ (k z.1)).run z.2) =
              (simulateQ impl₁ adv').run' (s₀, r.2) := by
          rw [hadv']
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
            map_bind]
        refine (EvalDistEq.bind_right _ fun z => ?_).trans (by rw [hfold₁, hbridge])
        simpa only [StateT.run'_eq] using ih z.1 z.2.1 z.2.2
      rw [hbridge qc₀]
      exact key.trans (evalDistEq_simulateQ_prfIdealQueryImpl_discard_run' d P qc₀)

end OracleComp
