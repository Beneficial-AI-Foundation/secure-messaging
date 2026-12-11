/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.HybridSupport
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# PRF-PRNG security of `fromPRPPRG` — the end step

Let the adversary make at most `q` attempts on every path (`IsQueryBoundP` with `isAttempt`). Then
no attempt finds the clock at a position `k ≥ q`, and two level functions that agree below `q` give
hybrids with the same output distribution (`hybExp_evalDistEq_of_queryBound`). The hybrid `H_q` is
the hybrid with level `uniformPair` at every position (`hybGame_evalDistEq_hybExp_uniformPair`).

The end step: the hybrid with level `uniformPair` at every position has the same output
distribution in world 0 and world 1 (`hybExp_uniformPair_world_evalDistEq`).
- `chall-prng`: the output of a uniform pair is replaced with an independent uniform value
  (`uniformSample_prod_replace_snd`).
- `chall-prf`: the second components of the cached pairs form a lazily sampled random function,
  and world 1 answers with the eagerly sampled `F`. The kernel `endKernel` draws a uniform table
  `T`. It puts `T` in the second components of the cache, and it builds `F` from the cache on the
  cached inputs and from `T` elsewhere. World 1 never reads the second components of the cache, and
  world 0 never reads `F`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-! ## The query bound -/

section QueryBound

/-- Let `lvl₁` and `lvl₂` agree below `q`, let `oa` make at most `n` attempts on every path, and let
the clock `c` of the hybrid state `h` satisfy `c + n ≤ q`. Then the hybrid runs of `oa` with `lvl₁`
and `lvl₂` from `h` are equal in distribution. -/
theorem simulateQ_hybImpl_run_evalDistEq_of_queryBound (ev : X → ProbComp X) (lazy : Bool)
    {lvl₁ lvl₂ : ℕ → WorkLevel S R} {q : ℕ} (hl : ∀ k < q, lvl₁ k = lvl₂ k) (b : Bool) (F : X → R)
    {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hq : oa.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) n) (h : HybState S X R)
    (hh : h.clock + n ≤ q) :
    (simulateQ (hybImpl prp prg ev lazy lvl₁ b F) oa).run h =ᵈ
      (simulateQ (hybImpl prp prg ev lazy lvl₂ b F) oa).run h := by
  refine ProgramLogic.Relational.evalDistEq_simulateQ_run_of_impl_eq_queryBound _ _
    (fun s n => s.clock + n ≤ q) _ _ oa n hq (fun t s n hs hcan => ?_)
    (fun t s n hs hcan z hz => ?_) h hh
  · cases ht : isAttempt t
    · exact hybImpl_run_of_not_attempt prp prg b F ev lazy lvl₁ lvl₂ ht s
    · have hn : 0 < n := hcan.resolve_left (by simp only [ht, not_true_eq_false,
        not_false_eq_true])
      exact hybImpl_run_congr_lvl prp prg ev lazy b F t s (hl _ (by omega))
  · have hcl := (hybImpl_support prp prg ev lazy lvl₂ b F t s hz).1
    cases ht : isAttempt t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcl ⊢
      rw [hcl]
      exact hs
    · have hn : 0 < n := hcan.resolve_left (by simp only [ht, not_true_eq_false,
        not_false_eq_true])
      simp only [ht, ↓reduceIte] at hcl ⊢
      omega

/-- Let the adversary make at most `q` attempts on every path, and let `lvl₁` and `lvl₂` agree
below `q`. Then the hybrid experiments with `lvl₁` and `lvl₂` have the same output
distribution. -/
theorem hybExp_evalDistEq_of_queryBound [SampleableType (X → R)] (ev : X → ProbComp X)
    (lazy : Bool) {lvl₁ lvl₂ : ℕ → WorkLevel S R} {q : ℕ} (hl : ∀ k < q, lvl₁ k = lvl₂ k)
    (b : Bool) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    hybExp prp prg ev lazy lvl₁ b adversary =ᵈ hybExp prp prg ev lazy lvl₂ b adversary := by
  have key : ∀ σ₀ F, (simulateQ (hybImpl prp prg ev lazy lvl₁ b F) adversary).run'
      (HybState.init σ₀) =ᵈ
        (simulateQ (hybImpl prp prg ev lazy lvl₂ b F) adversary).run' (HybState.init σ₀) :=
    fun σ₀ F => by
      simp only [StateT.run'_eq]
      exact (simulateQ_hybImpl_run_evalDistEq_of_queryBound prp prg ev lazy hl b F adversary q
        hq _ (by simp only [HybState.init, Nat.zero_add, le_refl])).map Prod.fst
  cases lazy
  · simp only [hybExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
    exact EvalDistEq.bind_right _ fun σ => EvalDistEq.bind_right _ fun F => key _ F
  · simp only [hybExp, ↓reduceIte, pure_bind]
    exact EvalDistEq.bind_right _ fun F => key _ F

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `k < q`. Then `hybLevel q k` is `uniformPair`. -/
theorem hybLevel_of_lt {q k : ℕ} (hk : k < q) : (hybLevel q k : WorkLevel S R) = .uniformPair := by
  simp only [hybLevel, hk, ↓reduceIte]

/-- Let the adversary make at most `q` attempts on every path. Then `H_q` has the output
distribution of the eager hybrid with level `uniformPair` at every position. -/
theorem hybGame_evalDistEq_hybExp_uniformPair [SampleableType (X → R)] (q : ℕ) (b : Bool)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    hybGame prp prg q b adversary =ᵈ
      hybExp prp prg pure false (fun _ => .uniformPair) b adversary :=
  hybExp_evalDistEq_of_queryBound prp prg pure false (fun _ hk => hybLevel_of_lt hk) b
    adversary hq

end QueryBound

/-! ## The end step -/

section EndStep

/-- The hybrid state `h` with the second components of its cache replaced by the table `T`. -/
def HybState.withTable (h : HybState S X R) (T : X → R) : HybState S X R :=
  { h with cache := fun x => (h.cache x).map fun p => (p.1, T x) }

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The function that is the second component of the cached pair on a cached input, and `T` on
the other inputs. -/
def cacheTable (c : X → Option (S × R)) (T : X → R) : X → R :=
  tableExtending (QueryCache.ofFn fun x => (c x).map Prod.snd) T

/-- The kernel of the end step. It draws a uniform table `T`, puts it in the second components of
the cache, and returns the function that is the cache on the cached inputs and `T` elsewhere. -/
def endKernel [SampleableType (X → R)] (h : HybState S X R) :
    ProbComp (HybState S X R × (X → R)) :=
  (fun T => (h.withTable T, cacheTable h.cache T)) <$> ($ᵗ (X → R))

/-- The eager hybrid with level `uniformPair` at every position, in world `b` with the function
`F`. -/
abbrev hybImplEnd (b : Bool) (F : X → R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) ProbComp) :=
  hybImpl prp prg pure false (fun _ => .uniformPair) b F

/-- The eager hybrid with level `uniformPair` at every position, in world `b`, with the function
`F` kept in the state. -/
def hybImplTable (b : Bool) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R × (X → R)) ProbComp) :=
  fun t s => (fun z => (z.1, (z.2, s.2))) <$>
    (hybImplEnd prp prg b s.2 t).run s.1

/-- Let `F` be a function. Then the run of `hybImplTable` from the state `(h, F)` is the run of the
hybrid with `F` from `h`, with `F` kept in the state. -/
theorem simulateQ_hybImplTable_run (b : Bool) {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (h : HybState S X R) (F : X → R) :
    (simulateQ (hybImplTable prp prg b) oa).run (h, F) =
      (fun z => (z.1, (z.2, F))) <$>
        (simulateQ (hybImplEnd prp prg b F) oa).run h := by
  have hfix : QueryImpl.fixSndStateT (hybImplTable prp prg b) F = hybImplEnd prp prg b F := by
    funext t
    simp only [QueryImpl.fixSndStateT, hybImplTable, StateT.run, Functor.map_map, Prod.map,
      id_eq, Prod.mk.eta, id_map']
    rfl
  refine (simulateQ_run_eq_of_snd_invariant _ F (fun t s x hx => ?_) oa h).trans (by rw [hfix])
  simp only [hybImplTable, StateT.run, support_map, Set.mem_image] at hx
  obtain ⟨z, -, rfl⟩ := hx
  rfl

variable [SampleableType (X → R)]

/-- Let `t` be an oracle that keeps the cache in world 0 from `h`, and that runs in world 1 from
`h` with the table `T` as in world 0 followed by putting `T` in the cache. Then world 0 at `t`
followed by `endKernel` has the law of `endKernel` followed by `hybImplTable` in world 1. -/
theorem end_step_of_commute (F₀ : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R)
    (hc : ∀ z ∈ support ((hybImplEnd prp prg false F₀ t).run h), z.2.cache = h.cache)
    (hcomm : ∀ T F, (hybImplEnd prp prg true F t).run (h.withTable T) =ᵈ
      (fun z => (z.1, z.2.withTable T)) <$> (hybImplEnd prp prg false F₀ t).run h) :
    (hybImplEnd prp prg false F₀ t).run h >>=
        (fun z => endKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      endKernel h >>= fun s => (hybImplTable prp prg true t).run s := by
  refine (EvalDistEq.bind_congr_of_support (spec := unifSpec) _
    (g := fun (z : (pppSecuritySpec S X R).Range t × HybState S X R) =>
    ($ᵗ (X → R)) >>= fun T => pure (z.1, (z.2.withTable T, cacheTable h.cache T)))
    fun z hz => ?_).trans ((EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans ?_)
  · simp only [endKernel, bind_map_left, hc z hz]
    exact EvalDistEq.refl _
  · simp only [endKernel, bind_map_left]
    refine EvalDistEq.bind_right _ fun T => ?_
    have h₁ := ((hcomm T (cacheTable h.cache T)).map
      (fun z => (z.1, (z.2, cacheTable h.cache T)))).symm
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h₁
    refine h₁.trans ?_
    simp only [hybImplTable, StateT.run, map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.refl _

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] in
/-- Let `h` be a hybrid state and `T` a table. Then the uniform oracle from `h` with `T` in the
cache runs as from `h`, followed by putting `T` in the cache, and keeps the cache. -/
theorem hybUnif_withTable (n : ℕ) (h : HybState S X R) (T : X → R) :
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
/-- Let `h` be a hybrid state and `T` a table. Then `process(I)` from `h` with `T` in the cache
runs as from `h`, followed by putting `T` in the cache, and keeps the cache. -/
theorem hybProcess_withTable (i : Option X) (h : HybState S X R) (T : X → R) :
    (hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) i).run
        (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) i).run h ∧
      ∀ z ∈ support ((hybProcess prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair)
        i).run h), z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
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
/-- Let `h` be a hybrid state and `T` a table. Then `corr` from `h` with `T` in the cache runs as
from `h`, followed by putting `T` in the cache, and keeps the cache. -/
theorem hybCorr_withTable (h : HybState S X R) (T : X → R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybCorr () : StateT (HybState S X R) ProbComp _).run h ∧
      ∀ z ∈ support ((hybCorr () : StateT (HybState S X R) ProbComp _).run h),
        z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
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
/-- Let `h` be a hybrid state and `T` a table. Then `chall-prng(I)` in world 1 from `h` with `T`
in the cache has the law of `chall-prng(I)` in world 0 from `h`, followed by putting `T` in the
cache. In world 0, `chall-prng(I)` keeps the cache. -/
theorem hybChallPrng_withTable (i : Option X) (h : HybState S X R) (T : X → R) :
    (hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) true i).run
        (h.withTable T) =ᵈ
        (fun z => (z.1, z.2.withTable T)) <$>
          (hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair) false
            i).run h ∧
      ∀ z ∈ support ((hybChallPrng prp prg (pure : X → ProbComp X) false (fun _ => .uniformPair)
        false i).run h), z.2.cache = h.cache := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hybChallPrng_run, hybChallPrng_run]
    by_cases hc : ((i.isSome && c) || pf) = true
    · simp only [HybState.withTable, HybState.tick, hc, ↓reduceIte, map_pure]
      exact EvalDistEq.refl _
    · simp only [HybState.withTable, HybState.tick, hc, Bool.false_eq_true, ↓reduceIte, updateWork,
        monadLift_self, map_bind, map_pure, pure_bind, bind_map_left]
      exact (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
        (ToVCVio.uniformSample_prod_replace_snd fun v : S × R =>
          (pure (some v.2, (⟨⟨some v.1, false, pf, true⟩, clk + 1, ei,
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
/-- Let `h` be a hybrid state. Then `endKernel h` followed by `f` draws a table `T` and continues
with `f` on the state `h` with `T` in the cache and the function `cacheTable h.cache T`. -/
theorem endKernel_bind {γ : Type} (h : HybState S X R) (f : HybState S X R × (X → R) → ProbComp γ) :
    endKernel h >>= f = ($ᵗ (X → R)) >>= fun T => f (h.withTable T, cacheTable h.cache T) := by
  simp only [endKernel, bind_map_left]

/-- Let `h` be a hybrid state. Then `chall-prf(I)` in world 0 from `h` followed by `endKernel` has
the law of `endKernel h` followed by `chall-prf(I)` of `hybImplTable` in world 1. -/
theorem hybChallPrf_end_step (F₀ : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg (pure : X → ProbComp X) (fun _ => .uniformPair) false F₀ i).run h >>=
        (fun z => endKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      endKernel h >>= fun s => (fun z => (z.1, (z.2, s.2))) <$>
        (hybChallPrf prp prg (pure : X → ProbComp X) (fun _ => .uniformPair) true s.2 i).run
          s.1 := by
  simp only [endKernel_bind]
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  by_cases hc : (c || pg) = true
  · simp only [hybChallPrf_run, HybState.withTable, HybState.tick, hc, ↓reduceIte, pure_bind,
      map_pure]
    exact EvalDistEq.refl _
  · cases hk : cache i with
    | none =>
      simp only [hybChallPrf_run, HybState.withTable, HybState.tick, hc, Bool.false_eq_true,
        ↓reduceIte, hk, Option.map_none, missWork, monadLift_self, map_bind, map_pure, pure_bind,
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

/-- Let `F₀` be a function. Then every oracle of the hybrid in world 0 followed by `endKernel` has
the law of `endKernel` followed by the oracle of `hybImplTable` in world 1. -/
theorem hybImplEnd_end_step (F₀ : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImplEnd prp prg false F₀ t).run h >>=
        (fun z => endKernel z.2 >>= fun s => pure (z.1, s)) =ᵈ
      endKernel h >>= fun s => (hybImplTable prp prg true t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact end_step_of_commute prp prg F₀ _ h (hybUnif_withTable n h F₀).2
      fun T _ => (hybUnif_withTable n h T).1
  · exact end_step_of_commute prp prg F₀ _ h (hybProcess_withTable prp prg i h F₀).2
      fun T _ => (hybProcess_withTable prp prg i h T).1
  · exact hybChallPrf_end_step prp prg F₀ i h
  · exact end_step_of_commute prp prg F₀ _ h (hybChallPrng_withTable prp prg i h F₀).2
      fun T _ => (hybChallPrng_withTable prp prg i h T).1
  · exact end_step_of_commute prp prg F₀ _ h (hybCorr_withTable h F₀).2
      fun T _ => (hybCorr_withTable h T).1

/-- The end step. Let `A` be a PRF-PRNG adversary. Then the eager hybrid with level `uniformPair`
at every position has the same output distribution in world 0 and world 1. -/
theorem hybExp_uniformPair_world_evalDistEq (adversary : PPPAdversary S X R) :
    hybExp prp prg pure false (fun _ => .uniformPair) false adversary =ᵈ
      hybExp prp prg pure false (fun _ => .uniformPair) true adversary := by
  have hrun : ∀ (F₀ : X → R) (σ : S),
      (simulateQ (hybImplEnd prp prg false F₀) adversary).run' (HybState.init (some σ)) =ᵈ
        ($ᵗ (X → R) >>= fun F =>
          (simulateQ (hybImplEnd prp prg true F) adversary).run' (HybState.init (some σ))) := by
    intro F₀ σ
    refine (simulateQ_run'_evalDistEq_of_intertwine (hybImplEnd prp prg false F₀)
      (hybImplTable prp prg true) endKernel (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun t s _ => hybImplEnd_end_step prp prg F₀ t s) adversary (HybState.init (some σ))
      trivial).trans ?_
    simp only [endKernel_bind, StateT.run'_eq, simulateQ_hybImplTable_run, Functor.map_map]
    exact EvalDistEq.refl _
  simp only [hybExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
  refine EvalDistEq.bind_right _ fun σ => ?_
  exact (EvalDistEq.bind_right _ fun F₀ => hrun F₀ σ).trans (EvalDistEq.bind_const _ _)

/-- The end step on `H_q`. Let the adversary make at most `q` attempts on every path. Then `H_q`
has the same output distribution in world 0 and world 1. -/
theorem hybGame_world_evalDistEq (q : ℕ) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    hybGame prp prg q false adversary =ᵈ hybGame prp prg q true adversary :=
  (hybGame_evalDistEq_hybExp_uniformPair prp prg q false adversary hq).trans
    ((hybExp_uniformPair_world_evalDistEq prp prg adversary).trans
      (hybGame_evalDistEq_hybExp_uniformPair prp prg q true adversary hq).symm)

end EndStep

end PRFPRNGScheme
