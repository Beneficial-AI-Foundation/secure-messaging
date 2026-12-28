/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Invariant
public import ToVCVio.OracleComp.Constructions.SampleableType
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# The last hybrid of the PRF-PRNG proof

This module proves that the hybrid `H_q` of the security proof of `fromPRPPRG prp prg` has the
same output distribution in world 0 and in world 1, for an adversary that makes at most `q`
counted queries on every path.

**Setting.**

- `Π` (`prp`), `G` (`prg`), the worlds, the counted queries, the query counter, the rules, the eager
  hybrid (`hybExp`) and the hybrid `H_j` (`hybGame`) are those of `Security.Hybrids`. `H_q` has rule
  `uniformPair` below position `q`.
- `U_b` is the eager hybrid in world `b` with rule `uniformPair` at every position. Its oracles
  are `hybImplWorld prp prg b F`. An accepted `chall-prng` draws `(σ', R) ←$ S × R`. It returns `R`
  in world 0 and an independent uniform value in world 1. An accepted `chall-prf(I)` returns the
  pair `(σ', R)` that the cache holds at `I`, which a cache miss draws uniformly. World 1 returns
  `F(I)` in place of `R`.
- `h.withTable T` is the hybrid state `h` with `T(I)` in place of the second component of the
  pair that the cache holds at `I`, for a table `T : X → R` and every cached input `I`.
- `cacheTable c T` is the function that maps `I` to the second component of the pair that the
  cache `c` holds at `I`, and to `T(I)` if `c` holds no pair at `I`.
- `worldKernel h` is a random map from a state `h` of `U_0` to a state of `U_1` and a function
  `F`. It draws `T ←$ (X → R)` and returns `(h.withTable T, cacheTable h.cache T)`.

**Main results.** Let `A` make at most `q` counted queries on every path (`IsQueryBoundP` with
`isCountedQuery`). Then

```text
H_q in world b  =ᵈ  U_b                  -- hybGame_evalDistEq_hybExp_uniformPair
U_0  =ᵈ  U_1                             -- hybExp_uniformPair_world_evalDistEq
H_q in world 0  =ᵈ  H_q in world 1       -- hybGame_world_evalDistEq
```

where `=ᵈ` is equality of the output distributions. The second line needs no bound on the
counted queries. Its proof shows that every oracle of `U_0` followed by `worldKernel` has the
distribution of `worldKernel` followed by the same oracle of `U_1` (`hybImplWorld_world_step`).
World 1 never reads the second components of the cached pairs, and world 0 never reads `F`.

`SecureMessaging.PRFPRNG.FromPRPPRG.Security` joins the chains of hybrids of the two worlds with
`hybGame_world_evalDistEq`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-! ## The query bound -/

section QueryBound

/-- Let `rules₁` and `rules₂` agree below `q`, let `oa` make at most `n` counted queries on every
path, and let the query counter `c` of the hybrid state `h` satisfy `c + n ≤ q`. Then the runs of
`oa` from `h` in the hybrids with `rules₁` and with `rules₂` have the same distribution of output
and final state. -/
private theorem simulateQ_hybImpl_run_evalDistEq_of_queryBound (evalSeed : X → ProbComp X)
    (defer : Bool)
    {rules₁ rules₂ : ℕ → UpdateRule S R} {q : ℕ} (hl : ∀ k < q, rules₁ k = rules₂ k)
    (b : Bool) (F : X → R)
    {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hq : oa.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) n)
    (h : HybState S X R) (hh : h.queryCount + n ≤ q) :
    (simulateQ (hybImpl prp prg evalSeed defer rules₁ b F) oa).run h =ᵈ
      (simulateQ (hybImpl prp prg evalSeed defer rules₂ b F) oa).run h := by
  refine ProgramLogic.Relational.evalDistEq_simulateQ_run_of_impl_eq_queryBound _ _
    (fun s n => s.queryCount + n ≤ q) _ _ oa n hq (fun t s n hs hcan => ?_)
    (fun t s n hs hcan z hz => ?_) h hh
  · cases ht : isCountedQuery t
    · exact hybImpl_run_of_not_countedQuery prp prg b F evalSeed defer rules₁ rules₂ ht s
    · have hn : 0 < n := hcan.resolve_left (by simp only [ht, not_true_eq_false,
        not_false_eq_true])
      exact hybImpl_run_congr_lvl prp prg evalSeed defer b F t s (hl _ (by omega))
  · have hcl := (hybImpl_support prp prg evalSeed defer rules₂ b F t s hz).1
    cases ht : isCountedQuery t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcl ⊢
      rw [hcl]
      exact hs
    · have hn : 0 < n := hcan.resolve_left (by simp only [ht, not_true_eq_false,
        not_false_eq_true])
      simp only [ht, ↓reduceIte] at hcl ⊢
      omega

/-- Let the adversary make at most `q` counted queries on every path, and let `rules₁` and `rules₂`
agree below `q`. Then the hybrids with `rules₁` and with `rules₂` (`hybExp`) have the same output
distribution. -/
private theorem hybExp_evalDistEq_of_queryBound [SampleableType (X → R)] (evalSeed : X → ProbComp X)
    (defer : Bool) {rules₁ rules₂ : ℕ → UpdateRule S R} {q : ℕ} (hl : ∀ k < q, rules₁ k = rules₂ k)
    (b : Bool) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    hybExp prp prg evalSeed defer rules₁ b adversary =ᵈ hybExp prp prg evalSeed defer rules₂ b
        adversary := by
  have key : ∀ σ₀ F, (simulateQ (hybImpl prp prg evalSeed defer rules₁ b F) adversary).run'
      (HybState.init σ₀) =ᵈ
        (simulateQ (hybImpl prp prg evalSeed defer rules₂ b F) adversary).run' (HybState.init σ₀) :=
    fun σ₀ F => by
      simp only [StateT.run'_eq]
      exact
          (simulateQ_hybImpl_run_evalDistEq_of_queryBound prp prg evalSeed defer hl b F adversary q
        hq _ (by simp only [HybState.init, Nat.zero_add, le_refl])).map Prod.fst
  cases defer
  · simp only [hybExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
    exact EvalDistEq.bind_right _ fun σ => EvalDistEq.bind_right _ fun F => key _ F
  · simp only [hybExp, ↓reduceIte, pure_bind]
    exact EvalDistEq.bind_right _ fun F => key _ F

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `k < q`. Then `hybRule q k` is `uniformPair`. -/
private theorem hybRule_of_lt {q k : ℕ} (hk : k < q) :
    (hybRule q k : UpdateRule S R) = .uniformPair := by
  simp only [hybRule, hk, ↓reduceIte]

/-- Let the adversary make at most `q` counted queries on every path. Then `H_q` in world `b` has
the output distribution of the eager hybrid in world `b` with rule `uniformPair` at every
position. -/
private theorem hybGame_evalDistEq_hybExp_uniformPair [SampleableType (X → R)] (q : ℕ) (b : Bool)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    hybGame prp prg q b adversary =ᵈ
      hybExp prp prg pure false (fun _ => .uniformPair) b adversary :=
  hybExp_evalDistEq_of_queryBound prp prg pure false (fun _ hk => hybRule_of_lt hk) b
    adversary hq

end QueryBound

/-! ## World 0 and world 1 of the hybrid with rule `uniformPair` at every position -/

section WorldIndependence

/-- The hybrid state `h` with `T(I)` in place of the second component of the pair that the cache
holds at `I`, for every cached input `I`. -/
def HybState.withTable (h : HybState S X R) (T : X → R) : HybState S X R :=
  { h with cache := fun x => (h.cache x).map fun p => (p.1, T x) }

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The function that maps an input `I` to the second component of the pair that the cache `c`
holds at `I`, and to `T(I)` if `c` holds no pair at `I`. -/
def cacheTable (c : X → Option (S × R)) (T : X → R) : X → R :=
  tableExtending (QueryCache.ofFn fun x => (c x).map Prod.snd) T

/-- A random map from a state `h` of the eager hybrid with rule `uniformPair` at every position
in world 0 to a state of that hybrid in world 1 and a function `F : X → R`. It draws a uniform
table `T : X → R`. The new state is `h.withTable T`. The function is `cacheTable h.cache T`: `F(I)`
is the second component of the pair that `h` caches at `I`, and `T(I)` if `h` caches no pair
at `I`. -/
def worldKernel [SampleableType (X → R)] (h : HybState S X R) :
    ProbComp (HybState S X R × (X → R)) :=
  (fun T => (h.withTable T, cacheTable h.cache T)) <$> ($ᵗ (X → R))

/-- The oracles of the eager hybrid with rule `uniformPair` at every position, in world `b` with
the function `F`. -/
abbrev hybImplWorld (b : Bool) (F : X → R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) ProbComp) :=
  hybImpl prp prg pure false (fun _ => .uniformPair) b F

/-- The oracles `hybImplWorld` in world `b` with the function `F` in the state: from the state
`(h, F)`, a query is answered by `hybImplWorld prp prg b F` from `h`, and `F` is kept. -/
def hybImplTable (b : Bool) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × (X → R)) ProbComp) :=
  fun t s => (fun z => (z.1, (z.2, s.2))) <$>
    (hybImplWorld prp prg b s.2 t).run s.1

/-- Let `h` be a hybrid state and `F` a function. Then the run of `oa` with `hybImplTable` from the
state `(h, F)` is the run of `oa` with `hybImplWorld prp prg b F` from `h`, with `F` added to the
final state. -/
private theorem simulateQ_hybImplTable_run (b : Bool) {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (h : HybState S X R) (F : X → R) :
    (simulateQ (hybImplTable prp prg b) oa).run (h, F) =
      (fun z => (z.1, (z.2, F))) <$>
        (simulateQ (hybImplWorld prp prg b F) oa).run h := by
  have hfix : QueryImpl.fixSndStateT (hybImplTable prp prg b) F = hybImplWorld prp prg b F := by
    funext t
    simp only [QueryImpl.fixSndStateT, hybImplTable, StateT.run, Functor.map_map, Prod.map,
      id_eq, Prod.mk.eta, id_map']
    rfl
  refine (simulateQ_run_eq_of_snd_invariant _ F (fun t s x hx => ?_) oa h).trans (by rw [hfix])
  simp only [hybImplTable, StateT.run, support_map, Set.mem_image] at hx
  obtain ⟨z, -, rfl⟩ := hx
  rfl

variable [SampleableType (X → R)]

/-- Let `t` be a query and `h` a hybrid state. Assume:
- `hc`: every state that `hybImplWorld` in world 0 with `F₀` reaches by `t` from `h` has the cache
  of `h`;
- `hcomm`: for every table `T` and function `F`, the answer of `hybImplWorld` in world 1 with `F` to
  `t` from `h.withTable T` has the distribution of the answer in world 0 with `F₀` from `h`,
  followed by `withTable T` on the new state.

Then the answer of `hybImplWorld` in world 0 with `F₀` to `t` from `h`, followed by `worldKernel`,
has the distribution of `worldKernel h` followed by the answer of `hybImplTable` in world 1 to `t`.
-/
private theorem world_step_of_commute (F₀ : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R)
    (hc : ∀ z ∈ support ((hybImplWorld prp prg false F₀ t).run h), z.2.cache = h.cache)
    (hcomm : ∀ T F, (hybImplWorld prp prg true F t).run (h.withTable T) =ᵈ
      (fun z => (z.1, z.2.withTable T)) <$> (hybImplWorld prp prg false F₀ t).run h) :
    (hybImplWorld prp prg false F₀ t).run h >>=
        (fun z => worldKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      worldKernel h >>= fun s => (hybImplTable prp prg true t).run s := by
  refine (EvalDistEq.bind_congr_of_support (spec := unifSpec) _
    (g := fun (z : (pppSecuritySpec S X R).Range t × HybState S X R) =>
    ($ᵗ (X → R)) >>= fun T => pure (z.1, (z.2.withTable T, cacheTable h.cache T)))
    fun z hz => ?_).trans ((EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans ?_)
  · simp only [worldKernel, bind_map_left, hc z hz]
    exact EvalDistEq.refl _
  · simp only [worldKernel, bind_map_left]
    refine EvalDistEq.bind_right _ fun T => ?_
    have h₁ := ((hcomm T (cacheTable h.cache T)).map
      (fun z => (z.1, (z.2, cacheTable h.cache T)))).symm
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h₁
    refine h₁.trans ?_
    simp only [hybImplTable, StateT.run, map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.refl _

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] in
/-- Let `h` be a hybrid state and `T` a table. Then the uniform oracle of the hybrid from
`h.withTable T` has the distribution of the uniform oracle from `h`, followed by `withTable T` on
the new state. Every state that the uniform oracle reaches from `h` has the cache of `h`. -/
private theorem hybUnif_withTable (n : ℕ) (h : HybState S X R) (T : X → R) :
    (hybUnif n : StateT (HybState S X R) ProbComp _).run (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybUnif n : StateT (HybState S X R) ProbComp _).run h ∧
      ∀ z ∈ support ((hybUnif n : StateT (HybState S X R) ProbComp _).run h),
        z.2.cache = h.cache := by
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [hybUnif_run, Functor.map_map]
    exact EvalDistEq.refl _
  · simp only [hybUnif_run, monadLift_self, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz
    rfl

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `h` be a hybrid state and `T` a table, and let `process(I)` be the oracle of the eager
hybrid with rule `uniformPair` at every position. Then `process(I)` from `h.withTable T` has the
distribution of `process(I)` from `h`, followed by `withTable T` on the new state. Every state
that `process(I)` reaches from `h` has the cache of `h`. -/
private theorem hybProcess_withTable (i : Option X) (h : HybState S X R) (T : X → R) :
    (hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) i).run
        (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) i).run h ∧
      ∀ z ∈ support ((hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair)
        i).run h), z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  refine ⟨?_, fun z hz => ?_⟩
  · cases pf <;> simp only [hybProcess_run, HybState.withTable, HybState.tick, Bool.false_eq_true,
      ↓reduceIte, map_bind, map_pure] <;> exact EvalDistEq.refl _
  · cases pf <;> simp only [hybProcess_run, Bool.false_eq_true, ↓reduceIte, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    · obtain ⟨p, -, rfl⟩ := hz
      rfl
    · subst hz
      rfl

omit [SampleableType X] [SampleableType R] [DecidableEq X] [SampleableType (X → R)] in
/-- Let `h` be a hybrid state and `T` a table. Then `corr` of the hybrid from `h.withTable T` has
the distribution of `corr` from `h`, followed by `withTable T` on the new state. Every state that
`corr` reaches from `h` has the cache of `h`. -/
private theorem hybCorr_withTable (h : HybState S X R) (T : X → R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybCorr () : StateT (HybState S X R) ProbComp _).run h ∧
      ∀ z ∈ support ((hybCorr () : StateT (HybState S X R) ProbComp _).run h),
        z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  refine ⟨?_, fun z hz => ?_⟩
  · cases pf <;> simp only [hybCorr_run, HybState.withTable, Bool.false_eq_true, ↓reduceIte,
      map_bind, map_pure] <;> exact EvalDistEq.refl _
  · cases pf <;> simp only [hybCorr_run, Bool.false_eq_true, ↓reduceIte, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    · obtain ⟨p, -, rfl⟩ := hz
      rfl
    · subst hz
      rfl

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `h` be a hybrid state and `T` a table, and let `chall-prng(I)` be the oracle of the eager
hybrid with rule `uniformPair` at every position. Then `chall-prng(I)` in world 1 from
`h.withTable T` has the distribution of `chall-prng(I)` in world 0 from `h`, followed by
`withTable T` on the new state. Every state that `chall-prng(I)` reaches in world 0 from `h` has
the cache of `h`. -/
private theorem hybChallPrng_withTable (i : Option X) (h : HybState S X R) (T : X → R) :
    (hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) true i).run
        (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) false
            i).run h ∧
      ∀ z ∈ support ((hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair)
        false i).run h), z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hybChallPrng_run, hybChallPrng_run]
    by_cases hc : ((i.isSome && c) || pf) = true
    · simp only [HybState.withTable, HybState.tick, hc, ↓reduceIte, map_pure]
      exact EvalDistEq.refl _
    · simp only [HybState.withTable, HybState.tick, hc, Bool.false_eq_true, ↓reduceIte, hybUp,
        monadLift_self, map_bind, map_pure, pure_bind, bind_map_left]
      exact (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
        (ToVCVio.uniformSample_prod_replace_snd fun v : S × R =>
          (pure (some v.2, (⟨⟨some v.1, false, pf, true⟩, qc + 1, ei,
            fun x => (cache x).map fun p => (p.1, T x)⟩ : HybState S X R)) :
            ProbComp (Option R × HybState S X R)))
  · rw [hybChallPrng_run] at hz
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hz
    split_ifs at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hz
      obtain ⟨p, -, rfl⟩ := hz
      rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `worldKernel h` followed by `f` draws `T ←$ (X → R)` and
continues with `f (h.withTable T, cacheTable h.cache T)`. -/
private theorem worldKernel_bind {γ : Type} (h : HybState S X R)
    (f : HybState S X R × (X → R) → ProbComp γ) :
    worldKernel h >>= f = ($ᵗ (X → R)) >>= fun T => f (h.withTable T, cacheTable h.cache T) := by
  simp only [worldKernel, bind_map_left]

/-- Let `h` be a hybrid state, and let `chall-prf(I)` be the oracle of the hybrid with rule
`uniformPair` at every position. Then `chall-prf(I)` in world 0 with `F₀` from `h`, followed by
`worldKernel`, has the distribution of `worldKernel h` followed by `chall-prf(I)` in world 1 with
the function that `worldKernel h` returns, which is kept in the state. -/
private theorem hybChallPrf_world_step (F₀ : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg (pure : X → ProbComp X) (fun _ => .uniformPair) false F₀ i).run h >>=
        (fun z => worldKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      worldKernel h >>= fun s => (fun z => (z.1, (z.2, s.2))) <$>
        (hybChallPrf prp prg (pure : X → ProbComp X) (fun _ => .uniformPair) true s.2 i).run
          s.1 := by
  simp only [worldKernel_bind]
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  by_cases hc : (c || pg) = true
  · simp only [hybChallPrf_run, HybState.withTable, HybState.tick, hc, ↓reduceIte, pure_bind,
      map_pure]
    exact EvalDistEq.refl _
  · cases hk : cache i with
    | none =>
      simp only [hybChallPrf_run, HybState.withTable, HybState.tick, hc, Bool.false_eq_true,
        ↓reduceIte, hk, Option.map_none, hybUpMiss, monadLift_self, map_bind, map_pure, pure_bind,
        bind_map_left, bind_assoc]
      rw [SampleableType.uniformSample_prod_eq_bind]
      simp only [bind_assoc, pure_bind]
      let : MeasurableSpace R := ⊤
      let : MeasurableSpace (Option (S × R) × HybState S X R × (X → R)) := ⊤
      have hR := SampleableType.evalDist_uniformSample (β := R)
      have hT := SampleableType.evalDist_uniformSample (β := X → R)
      refine (EvalDistEq.bind_right _ fun s => EvalDistEq.bind_right _ fun r =>
        (EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ hR hT i _)).symm).trans
          (EvalDistEq.trans ?_
            (EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update _ _ hR hT i _)))
      refine (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
        (EvalDistEq.bind_right _ fun r => ?_)
      refine (EvalDistEq.bind_right _ fun s =>
        EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
          ((EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
            (EvalDistEq.bind_right _ fun g => EvalDistEq.bind_right _ fun s =>
              EvalDistEq.bind_right _ fun u => ?_))
      have hc₁ : (fun y => (Function.update cache i (some (s, r)) y).map
            fun p => (p.1, Function.update g i u y)) =
          Function.update (fun y => (cache y).map fun p => (p.1, Function.update g i r y)) i
            (some (s, u)) := by
        funext y
        by_cases hy : y = i
        · subst hy
          simp only [Function.update_self, Option.map_some]
        · simp only [Function.update_of_ne hy]
      have hF : cacheTable (Function.update cache i (some (s, r))) (Function.update g i u) =
          cacheTable cache (Function.update g i r) := by
        funext y
        by_cases hy : y = i
        · subst hy
          simp only [cacheTable, tableExtending, QueryCache.ofFn_apply, Function.update_self, hk,
            Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
        · simp only [cacheTable, tableExtending, QueryCache.ofFn_apply, Function.update_of_ne hy]
      have ha : cacheTable cache (Function.update g i r) i = r := by
        simp only [cacheTable, tableExtending, QueryCache.ofFn_apply, hk, Option.map_none,
          Option.getD_none, Function.update_self]
      rw [hc₁, hF, ha]
    | some p =>
      simp only [hybChallPrf_run, HybState.withTable, HybState.tick, hc, Bool.false_eq_true,
        ↓reduceIte, hk, Option.map_some, map_pure, pure_bind]
      have ha : ∀ T : X → R, cacheTable cache T i = p.2 := fun T => by
        simp only [cacheTable, tableExtending, QueryCache.ofFn_apply, hk, Option.map_some,
          Option.getD_some]
      simp only [ha]
      exact EvalDistEq.refl _

/-- Let `F₀` be a function, `t` a query and `h` a hybrid state. Then the answer of `hybImplWorld` in
world 0 with `F₀` to `t` from `h`, followed by `worldKernel`, has the distribution of `worldKernel
h` followed by the answer of `hybImplTable` in world 1 to `t`. -/
private theorem hybImplWorld_world_step (F₀ : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImplWorld prp prg false F₀ t).run h >>=
        (fun z => worldKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      worldKernel h >>= fun s => (hybImplTable prp prg true t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact world_step_of_commute prp prg F₀ _ h (hybUnif_withTable n h F₀).2
      fun T _ => (hybUnif_withTable n h T).1
  · exact world_step_of_commute prp prg F₀ _ h (hybProcess_withTable prp prg i h F₀).2
      fun T _ => (hybProcess_withTable prp prg i h T).1
  · exact hybChallPrf_world_step prp prg F₀ i h
  · exact world_step_of_commute prp prg F₀ _ h (hybChallPrng_withTable prp prg i h F₀).2
      fun T _ => (hybChallPrng_withTable prp prg i h T).1
  · exact world_step_of_commute prp prg F₀ _ h (hybCorr_withTable h F₀).2
      fun T _ => (hybCorr_withTable h T).1

/-- Let `A` be a PRF-PRNG adversary. Then the eager hybrid with rule `uniformPair` at every
position has the same output distribution in world 0 and in world 1. -/
private theorem hybExp_uniformPair_world_evalDistEq (adversary : PPPAdversary S X R) :
    hybExp prp prg pure false (fun _ => .uniformPair) false adversary =ᵈ
      hybExp prp prg pure false (fun _ => .uniformPair) true adversary := by
  have hrun : ∀ (F₀ : X → R) (σ : S),
      (simulateQ (hybImplWorld prp prg false F₀) adversary).run' (HybState.init (some σ)) =ᵈ
        ($ᵗ (X → R) >>= fun F =>
          (simulateQ (hybImplWorld prp prg true F) adversary).run' (HybState.init (some σ))) := by
    intro F₀ σ
    refine (simulateQ_run'_evalDistEq_of_intertwine (hybImplWorld prp prg false F₀)
      (hybImplTable prp prg true) worldKernel (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun t s _ => hybImplWorld_world_step prp prg F₀ t s) adversary (HybState.init (some σ))
      trivial).trans ?_
    simp only [worldKernel_bind, StateT.run'_eq, simulateQ_hybImplTable_run, Functor.map_map]
    exact EvalDistEq.refl _
  simp only [hybExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
  refine EvalDistEq.bind_right _ fun σ => ?_
  exact (EvalDistEq.bind_right _ fun F₀ => hrun F₀ σ).trans (EvalDistEq.bind_const _ _)

/-- **`H_q` does not depend on the world.** Let `Π` be a PRP on `X` with the key space `S` (`prp`),
let `G : X → S × R` be a PRG (`prg`), let `A` be a PRF-PRNG adversary and `q` a natural number.
Assume `hq`: `A` makes at most `q` counted queries on every path, where a counted query is one call
of `process`, `chall-prng` or `chall-prf` (`isCountedQuery`). Then the hybrid `H_q` in world 0
(`hybGame prp prg q false A`) and the hybrid `H_q` in world 1 (`hybGame prp prg q true A`) have
the same output distribution. -/
theorem hybGame_world_evalDistEq (q : ℕ) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    hybGame prp prg q false adversary =ᵈ hybGame prp prg q true adversary :=
  (hybGame_evalDistEq_hybExp_uniformPair prp prg q false adversary hq).trans
    ((hybExp_uniformPair_world_evalDistEq prp prg adversary).trans
      (hybGame_evalDistEq_hybExp_uniformPair prp prg q true adversary hq).symm)

end WorldIndependence

end PRFPRNGScheme
