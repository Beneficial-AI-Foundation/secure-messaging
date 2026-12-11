/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.CryptoFoundations.PRP
public import ToVCVio.CryptoFoundations.PRF
public import ToVCVio.OracleComp.SimSemantics.UnifLift
public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import VCVio.OracleComp.QueryTracking.Birthday
public import VCVio.OracleComp.QueryTracking.Instability.Collision
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
public import VCVio.OracleComp.QueryTracking.QueryBound.Counter

/-!
# PRP/PRF switching

Let `X` be a finite set and `B` an adversary with uniform randomness and a function oracle
`X → X`. The PRF ideal game answers the oracle with a lazily sampled random function, the PRP
ideal game with a uniformly random permutation of `X`. The real games are the same: the PRP
real game is by definition the PRF real game of `prp.toPRFScheme`. The PRF and PRP advantages
of `B` differ by at most the distance between the two ideal games.

We bound that distance in two levels, after Lemma 1 of [BR06].

* Collision form: the distance is at most `collisionProb B`, the probability that two distinct
  function-oracle inputs get the same answer in the PRF ideal game.
* Birthday form: if `B` makes at most `n` function-oracle queries for every choice of its
  internal randomness (the uniform-oracle answers) and every sequence of function-oracle
  answers, then `collisionProb B ≤ n(n − 1)/(2|X|)`. Queries to the uniform oracle do not
  count.

`B` is adaptive: it chooses each query from the earlier answers and can stop at any time.

The proof has three steps.

1. The uniform permutation equals a lazy permutation `lazyPermImpl` that answers a new input
   with a uniform unused output (`simulateQ_lazyPermImpl_run'_evalDistEq`). The proof
   intertwines the lazy run with a uniform permutation that extends the trace of answered
   queries, by the conditioning lemmas of `PermutationConditioning` in VCVio.
2. The lazy permutation equals `permFlagImpl`, which draws a uniform output and, if the output
   is already used, sets a flag and redraws it among the unused outputs
   (`uniformSample_bind_ite_unusedSample`).
3. `permFlagImpl` and the lazy random function `funFlagImpl` are identical until a bad state:
   the flag is set or the cache has a collision. The flag stays set and a collision stays in the
   cache. VCVio's `measureETVDist_simulateQ_run'_le_prEvent_bad` bounds the distance by the
   probability of the bad event. On the side of the random function, the flag is never set, and
   the bad event is the collision event of the final cache. The proof does not condition on the
   absence of a collision.

The birthday form charges VCVio's per-miss count `card_responses_creating_cacheCollision_le` to
the potential `∑_{i < m} i/|X|` of a cache with `m` filled inputs, by VCVio's potential bound
`prEvent_and_le_of_potential` (`prEvent_romImpl_cacheCollision_le_sum`).

## Main results

* `PRPScheme.simulateQ_lazyPermImpl_run'_evalDistEq`: the uniform permutation is the lazy
  permutation.
* `PRPScheme.measureETVDist_prfIdealExperiment_prpIdealExp_le`: the two ideal games differ by at
  most `collisionProb B`.
* `PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb`: the collision form.
* `OracleComp.prEvent_romImpl_cacheCollision_le_sum`: the birthday sum from any cache without
  collision, counting only hash queries.
* `PRPScheme.collisionProb_le_birthday`: the birthday form.
* `PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_birthday`: the switching bound
  `n(n − 1)/(2|X|)`.

## Reference

* [BR06] Bellare and Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs*, EUROCRYPT 2006, <https://eprint.iacr.org/2004/331.pdf>.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp OracleComp.PermutationConditioning

namespace PRPScheme

variable {X : Type} [DecidableEq X] [Fintype X]

/-! ## The lazy permutation -/

open Classical in
/-- `unusedSample tr y` samples uniformly an output that no edge of the trace `tr` uses. It
returns `y` if every output is used. -/
noncomputable def unusedSample (tr : List (X × X)) (y : X) : ProbComp X :=
  if h : Nonempty (UnusedOutputs tr) then
    letI := h
    letI := SampleableType.ofFintype (UnusedOutputs tr)
    Subtype.val <$> ($ᵗ UnusedOutputs tr)
  else pure y

/-- One step of the lazy permutation at `x`: a cached input returns its recorded output. A new
input gets a uniform unused output, or `x` itself if the trace uses every output. The step
records the answer as the newest edge of the trace. -/
noncomputable def lazyPermStep (x : X) : StateT (List (X × X)) ProbComp X :=
  StateT.mk fun tr =>
    match tr.lookup x with
    | some y => pure (y, tr)
    | none => (fun y => (y, (x, y) :: tr)) <$> unusedSample tr x

/-- The lazily sampled random permutation: the state is the trace of answered queries, newest
first. -/
noncomputable def lazyPermImpl : QueryImpl (PRPOracleSpec X) (StateT (List (X × X)) ProbComp) :=
  ToVCVio.unifLiftStateT (List (X × X)) unifSpec +
    (fun x => lazyPermStep x : QueryImpl (X →ₒ X) (StateT (List (X × X)) ProbComp))

/-- The eagerly sampled permutation as a stateful handler: the state is the permutation. -/
private def eagerPermImpl : QueryImpl (PRPOracleSpec X) (StateT (Equiv.Perm X) ProbComp) :=
  ToVCVio.unifLiftStateT (Equiv.Perm X) unifSpec + (fun x => StateT.mk fun π => pure (π x, π) :
    QueryImpl (X →ₒ X) (StateT (Equiv.Perm X) ProbComp))

omit [DecidableEq X] [Fintype X] in
/-- Let `π` be a permutation. Then `eagerPermImpl` answers a function query at `x` with `π x`
and keeps `π`. -/
private theorem eagerPermImpl_inr_run (x : X) (π : Equiv.Perm X) :
    (eagerPermImpl (Sum.inr x)).run π = pure (π x, π) := rfl

omit [DecidableEq X] [Fintype X] in
/-- Let `π` be a permutation. Then running `oa` with `eagerPermImpl` from `π` is running `oa`
against the fixed permutation `π`, with `π` as the final state. -/
private theorem simulateQ_eagerPermImpl_run {α : Type} (oa : OracleComp (PRPOracleSpec X) α)
    (π : Equiv.Perm X) :
    (simulateQ eagerPermImpl oa).run π =
      (fun a => (a, π)) <$> simulateQ (prpQueryImpl fun x => π x) oa := by
  refine simulateQ_readOnly_run _ (fun π => prpQueryImpl fun x => π x) (fun t π => ?_) oa π
  rcases t with n | x
  · exact ToVCVio.liftTarget_unif_run n π
  · rfl

omit [Fintype X] in
/-- Let `tr.lookup x = some y`. Then `(x, y)` is an edge of `tr`. -/
private theorem mem_of_lookup_eq_some {tr : List (X × X)} {x y : X} (h : tr.lookup x = some y) :
    (x, y) ∈ tr := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

omit [Fintype X] in
/-- Let `tr.lookup x = none`. Then no edge of `tr` has input `x`. -/
private theorem ne_fst_of_lookup_eq_none {tr : List (X × X)} {x : X} (h : tr.lookup x = none) :
    ∀ e ∈ tr, x ≠ e.1 := fun e he => by
  simpa only [bne_iff_ne, ne_eq] using List.lookup_eq_none_iff.mp h e he

open Classical in
/-- The uniform permutation extending the trace `tr`, or the identity if no permutation
extends it. -/
private noncomputable def permKernel (tr : List (X × X)) : ProbComp (Equiv.Perm X) :=
  if h : Nonempty (Extensions tr) then uniformPermutations tr h else pure 1

/-- Let some permutation extend `tr`. Then `permKernel tr` is the uniform permutation extending
`tr`. -/
private theorem permKernel_of_nonempty (tr : List (X × X)) (h : Nonempty (Extensions tr)) :
    permKernel tr = uniformPermutations tr h := dite_eq_left h

/-- Let some permutation extend `tr` and let `x` be a new input. Then `unusedSample tr y` is the
uniform unused output of VCVio's `uniformUnusedOutputs`. -/
private theorem unusedSample_eq (tr : List (X × X)) (x : UnusedInputs tr)
    (h : Nonempty (Extensions tr)) (y : X) :
    unusedSample tr y = Subtype.val <$> uniformUnusedOutputs tr x h :=
  dite_eq_left (unusedOutputs_nonempty tr x h)

/-- Let some permutation extend `tr`, let `x` be a new input and `w` an unused output. Then
the uniform extension of `tr` that maps `x` to `w`, viewed as a permutation, is a uniform
permutation extending `tr` with the edge `(x, w)`. -/
private theorem val_map_uniformAnswerFiber (tr : List (X × X)) (x : UnusedInputs tr)
    (h : Nonempty (Extensions tr)) (w : UnusedOutputs tr) :
    Subtype.val <$> uniformAnswerFiber tr x h w =ᵈ
      uniformPermutations ((x.1, w.1) :: tr) (extensions_cons_nonempty tr x w h) := by
  have hid : Subtype.val <$> uniformAnswerFiber tr x h w =
      (fun q => q.1) <$> (programExtension tr x w <$> uniformAnswerFiber tr x h w) := by
    rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine bind_congr_of_forall_mem_support _ fun q hq => ?_
    have hqw : answer tr x q = w :=
      OracleComp.UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hq
    have hx : q.1 x.1 = w.1 := congrArg Subtype.val hqw
    change pure q.1 = pure (q.1.trans (Equiv.swap (q.1 x.1) w.1))
    rw [hx, Equiv.swap_self, Equiv.trans_refl]
  rw [hid]
  exact (evalDistEq_iff_evalDist_eq.mpr
    (map_programExtension_uniformAnswerFiber tr x h w w)).map _

/-- Let `p` be a possible uniform permutation extending `tr`. Then `p` satisfies every edge of
`tr`. -/
private theorem mem_support_uniformPermutations {tr : List (X × X)} {h : Nonempty (Extensions tr)}
    {p : Equiv.Perm X} (hp : p ∈ support (uniformPermutations tr h)) :
    ∀ e ∈ tr, p e.1 = e.2 := by
  rw [uniformPermutations, support_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact q.2

/-- Let some permutation extend `tr` and let `x` be a new input. Then answering `x` with a
uniform unused output `w` and drawing a uniform permutation that extends `tr` with `(x, w)` gives
the joint law of a uniform permutation `p` extending `tr` and its value `p x`. -/
private theorem lazyPerm_fresh_step (tr : List (X × X)) (x : UnusedInputs tr)
    (h : Nonempty (Extensions tr)) :
    (uniformUnusedOutputs tr x h >>= fun w =>
        uniformPermutations ((x.1, w.1) :: tr) (extensions_cons_nonempty tr x w h) >>=
          fun p => pure (w.1, p)) =ᵈ
      (uniformPermutations tr h >>= fun p => pure (p x.1, p)) := by
  have hR : (uniformPermutations tr h >>= fun p => pure (p x.1, p)) =
      (uniformExtensions tr h >>= fun q => pure (q.1 x.1, q.1)) := by
    rw [uniformPermutations, bind_map_left]
  rw [hR]
  refine EvalDistEq.symm ((((evalDistEq_iff_evalDist_eq.mpr
    (uniformExtensions_eq_bind_fibers tr x h)).bind_left _)).trans ?_)
  rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun w => ?_
  have hfib : (uniformAnswerFiber tr x h w >>= fun q => pure (q.1 x.1, q.1)) =
      (Subtype.val <$> uniformAnswerFiber tr x h w) >>= fun p => pure (w.1, p) := by
    rw [bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun q hq => ?_
    have hqw : answer tr x q = w :=
      OracleComp.UniformPreimage.mem_support_sampleUniformPreimage _ _ _ hq
    rw [show q.1 x.1 = w.1 from congrArg Subtype.val hqw]
  rw [hfib]
  exact (val_map_uniformAnswerFiber tr x h w).bind_left _

/-- Let `tr` be a trace. Then `lazyPermImpl` answers a function query at `x` by `lazyPermStep`. -/
private theorem lazyPermImpl_inr_run (x : X) (tr : List (X × X)) :
    (lazyPermImpl (Sum.inr x)).run tr =
      match tr.lookup x with
      | some y => pure (y, tr)
      | none => (fun y => (y, (x, y) :: tr)) <$> unusedSample tr x := rfl

/-- Let some permutation extend `tr`. Then one step of the lazy permutation from `tr`, followed
by a uniform permutation extending the new trace, has the joint law of a uniform permutation
extending `tr` followed by one step of that permutation. -/
private theorem lazyPermImpl_intertwine_step (t : (PRPOracleSpec X).Domain) (tr : List (X × X))
    (h : Nonempty (Extensions tr)) :
    ((lazyPermImpl t).run tr >>= fun z => permKernel z.2 >>= fun p => pure (z.1, p)) =ᵈ
      (permKernel tr >>= fun p => (eagerPermImpl t).run p) := by
  rcases t with n | x
  · simp only [lazyPermImpl, eagerPermImpl, QueryImpl.add_apply_inl, ToVCVio.unifLiftStateT,
      QueryImpl.liftTarget_apply_run, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
    exact OracleComp.EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _
  · simp only [eagerPermImpl_inr_run, permKernel_of_nonempty tr h, lazyPermImpl_inr_run]
    cases hl : tr.lookup x with
    | some y =>
      simp only [pure_bind, permKernel_of_nonempty tr h]
      rw [bind_congr_of_forall_mem_support (uniformPermutations tr h)
        (f := fun p => pure (p x, p)) (g := fun p => pure (y, p)) fun p hp => by
          have hpx := mem_support_uniformPermutations hp _ (mem_of_lookup_eq_some hl)
          dsimp only at hpx
          rw [hpx]]
    | none =>
      let xu : UnusedInputs tr := ⟨x, ne_fst_of_lookup_eq_none hl⟩
      simp only [unusedSample_eq tr xu h, bind_map_left]
      rw [bind_congr fun w => by
        rw [permKernel_of_nonempty _ (extensions_cons_nonempty tr xu w h)]]
      exact lazyPerm_fresh_step tr xu h

/-- Let some permutation extend `tr`. Then after every step of the lazy permutation from `tr`,
some permutation extends the new trace. -/
private theorem lazyPermImpl_preservesInv :
    QueryImpl.PreservesInv (lazyPermImpl (X := X)) fun tr => Nonempty (Extensions tr) := by
  intro t tr h z hz
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact h
  · rw [lazyPermImpl_inr_run] at hz
    cases hl : tr.lookup x with
    | some y =>
      rw [hl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact h
    | none =>
      let xu : UnusedInputs tr := ⟨x, ne_fst_of_lookup_eq_none hl⟩
      rw [hl, unusedSample_eq tr xu h, Functor.map_map, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact extensions_cons_nonempty tr xu w h

/-- Let `oa` be an oracle computation with uniform randomness and a function oracle on a finite
type `X`. Then running `oa` with the lazily sampled permutation from the empty trace has the
output distribution of running it with a uniformly random permutation of `X`. -/
theorem simulateQ_lazyPermImpl_run'_evalDistEq [SampleableType (Equiv.Perm X)] {α : Type}
    (oa : OracleComp (PRPOracleSpec X) α) :
    (simulateQ lazyPermImpl oa).run' [] =ᵈ
      (do let π ← $ᵗ (Equiv.Perm X); simulateQ (prpQueryImpl fun x => π x) oa) := by
  have hnil : Nonempty (Extensions ([] : List (X × X))) :=
    ⟨⟨1, fun _ he => absurd he List.not_mem_nil⟩⟩
  let : MeasurableSpace α := ⊤
  have key := (QueryImpl.IntertwinesOn.of_evalDistEq (inv := fun tr => Nonempty (Extensions tr))
      (fill := permKernel) (impl₁ := lazyPermImpl) (impl₂ := eagerPermImpl)
      fun t tr h => lazyPermImpl_intertwine_step t tr h).evalDist_simulateQ_run
    ?closed oa [] hnil fun a (_ : Equiv.Perm X) => (pure a : ProbComp α)
  case closed => exact lazyPermImpl_preservesInv
  have hL : (simulateQ lazyPermImpl oa).run' [] =ᵈ
      ((simulateQ lazyPermImpl oa).run [] >>= fun z =>
        permKernel z.2 >>= fun p => (fun a (_ : Equiv.Perm X) => (pure a : ProbComp α)) z.1 p) := by
    rw [StateT.run'_eq, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_right _ fun z => (OracleComp.EvalDistEq.bind_const _ _).symm
  refine hL.trans ((EvalDistEq.of_evalDist_eq key).trans ?_)
  simp only [simulateQ_eagerPermImpl_run, bind_map_left, bind_pure, permKernel_of_nonempty _ hnil]
  have hbij : Function.Bijective
      (Subtype.val : Extensions ([] : List (X × X)) → Equiv.Perm X) :=
    ⟨Subtype.val_injective, fun p => ⟨⟨p, fun _ he => absurd he List.not_mem_nil⟩, rfl⟩⟩
  let _ := hnil
  let _ := SampleableType.ofFintype (Extensions ([] : List (X × X)))
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).bind_left _

/-! ## Resampling a used output -/

/-- Let `p` mark the outputs that the trace `tr` uses. Then drawing a uniform output, and
replacing it by `unusedSample tr x` when `p` holds, gives the law of `unusedSample tr x`. The
replacement is a uniform unused output, or `x` itself if the trace uses every output. -/
private theorem uniformSample_bind_ite_unusedSample [SampleableType X] (tr : List (X × X)) (x : X)
    (p : X → Prop) [DecidablePred p] (hp : ∀ y, p y ↔ ¬∀ e ∈ tr, y ≠ e.2) :
    ($ᵗ X >>= fun y => if p y then unusedSample tr x else pure y) =ᵈ unusedSample tr x := by
  by_cases hU : Nonempty (UnusedOutputs tr)
  · let _ : SampleableType (UnusedOutputs tr) := SampleableType.ofFintype (UnusedOutputs tr)
    have hS : unusedSample tr x = Subtype.val <$> ($ᵗ UnusedOutputs tr) := dite_eq_left hU
    set m := Fintype.card (UnusedOutputs tr) with hm_def
    have hr : ∀ v, Pr{let z ← unusedSample tr x}[z = v] =
        if p v then 0 else (m : ℝ≥0∞)⁻¹ := by
      intro v
      rw [hS, prEvent_map]
      split_ifs with hv
      · exact prEvent_eq_zero_of_forall_mem_support _ _ fun u _ huv =>
          (hp v).mp hv (huv ▸ u.2)
      · have hv' : ∀ e ∈ tr, v ≠ e.2 := by
          by_contra h
          exact hv ((hp v).mpr h)
        rw [← SampleableType.prEvent_uniformSample_eq_singleton (⟨v, hv'⟩ : UnusedOutputs tr)]
        exact prEvent_congr _ _ _ fun u => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hstep : ∀ y v, Pr{let z ← (if p y then unusedSample tr x else pure y)}[z = v] =
        if p y then (if p v then 0 else (m : ℝ≥0∞)⁻¹) else (if y = v then 1 else 0) := by
      intro y v
      by_cases hy : p y <;> simp only [hy, ↓reduceIte, hr v, prEvent_pure]
    have hcard : (Finset.univ.filter p).card + m = Fintype.card X := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
      rw [Finset.card_univ] at h1
      rw [hm_def, Fintype.card_subtype, ← h1]
      congr 2
      exact Finset.filter_congr fun y _ => by rw [hp y, not_not]
    have hmpos : 0 < m := Fintype.card_pos_iff.mpr hU
    refine evalDistEq_of_forall_prEvent_eq_output fun v => ?_
    rw [prEvent_bind_eq_tsum, tsum_fintype]
    simp only [SampleableType.prEvent_uniformSample_eq_singleton, hstep]
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hr v,
      Finset.sum_ite_eq']
    by_cases hv : p v
    · simp only [hv, ↓reduceIte, mul_zero, Finset.mem_filter, Finset.mem_univ, not_true_eq_false,
        and_false, add_zero]
    · simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, not_false_eq_true, and_self]
      set k := (Finset.univ.filter p).card
      have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmpos.ne'
      have hkm0 : (k : ℝ≥0∞) + m ≠ 0 := fun h => hm0 (add_eq_zero.mp h).2
      have hkmt : (k : ℝ≥0∞) + m ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.natCast_ne_top m⟩
      rw [← hcard, Nat.cast_add, ← ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m),
        ← add_mul, ← mul_assoc, ENNReal.inv_mul_cancel hkm0 hkmt, one_mul]
  · have hall : ∀ y, p y := fun y => (hp y).mpr fun hy => hU ⟨⟨y, hy⟩⟩
    rw [bind_congr fun y => ite_eq_left (hall y)]
    exact OracleComp.EvalDistEq.bind_const _ _

/-! ## Two flagged handlers, identical until a collision -/

/-- The cache of a trace: each input maps to its newest recorded output. -/
private def traceCache (tr : List (X × X)) : (X →ₒ X).QueryCache :=
  QueryCache.ofFn fun x => tr.lookup x

omit [Fintype X] in
/-- Let `tr` be a trace. Then `traceCache tr x` is the newest output of `x` in `tr`. -/
private theorem traceCache_apply (tr : List (X × X)) (x : X) : traceCache tr x = tr.lookup x := rfl

omit [Fintype X] in
/-- Let the trace be empty. Then its cache is the empty cache. -/
private theorem traceCache_nil : traceCache ([] : List (X × X)) = ∅ := rfl

omit [Fintype X] in
/-- Let `tr` be a trace. Then adding the newest edge `(x, y)` caches `y` at `x`. -/
private theorem traceCache_cons (tr : List (X × X)) (x y : X) :
    traceCache ((x, y) :: tr) = (traceCache tr).cacheQuery x y := by
  ext x'
  by_cases hx : x' = x
  · subst hx
    simp only [traceCache, QueryCache.ofFn_apply, List.lookup_cons_self,
      QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    simp only [traceCache, QueryCache.ofFn_apply, List.lookup_cons, beq_false_of_ne hx]

/-- The lazy random function with a passive flag: a new input gets a uniform output. -/
private noncomputable def funFlagStep [SampleableType X] (x : X) :
    StateT (List (X × X) × Bool) ProbComp X :=
  StateT.mk fun s =>
    match s.1.lookup x with
    | some y => pure (y, s)
    | none => (fun y => (y, ((x, y) :: s.1, s.2))) <$> ($ᵗ X)

/-- The lazy permutation with a flag: a new input gets a uniform output. If the cache already
contains that output, the step sets the flag and redraws the output among the unused outputs. -/
private noncomputable def permFlagStep [SampleableType X] (x : X) :
    StateT (List (X × X) × Bool) ProbComp X :=
  StateT.mk fun s =>
    match s.1.lookup x with
    | some y => pure (y, s)
    | none => $ᵗ X >>= fun y =>
      if ∃ x', s.1.lookup x' = some y then
        (fun y' => (y', ((x, y') :: s.1, true))) <$> unusedSample s.1 x
      else pure (y, ((x, y) :: s.1, s.2))

/-- The handler of the lazy random function with a passive flag. -/
private noncomputable def funFlagImpl [SampleableType X] :
    QueryImpl (PRPOracleSpec X) (StateT (List (X × X) × Bool) ProbComp) :=
  ToVCVio.unifLiftStateT (List (X × X) × Bool) unifSpec +
    (fun x => funFlagStep x : QueryImpl (X →ₒ X) (StateT (List (X × X) × Bool) ProbComp))

/-- The handler of the lazy permutation with a collision flag. -/
private noncomputable def permFlagImpl [SampleableType X] :
    QueryImpl (PRPOracleSpec X) (StateT (List (X × X) × Bool) ProbComp) :=
  ToVCVio.unifLiftStateT (List (X × X) × Bool) unifSpec +
    (fun x => permFlagStep x : QueryImpl (X →ₒ X) (StateT (List (X × X) × Bool) ProbComp))

/-- The bad states: the flag is set or the cache of the trace has a collision. -/
private def switchBad (s : List (X × X) × Bool) : Prop :=
  s.2 = true ∨ CacheHasCollision (traceCache s.1)

variable [SampleableType X]

omit [Fintype X] in
/-- Let `s` be a state. Then `funFlagImpl` answers a function query at `x` by `funFlagStep`. -/
private theorem funFlagImpl_inr_run (x : X) (s : List (X × X) × Bool) :
    (funFlagImpl (Sum.inr x)).run s =
      match s.1.lookup x with
      | some y => pure (y, s)
      | none => (fun y => (y, ((x, y) :: s.1, s.2))) <$> ($ᵗ X) := rfl

/-- Let `s` be a state. Then `permFlagImpl` answers a function query at `x` by `permFlagStep`. -/
private theorem permFlagImpl_inr_run (x : X) (s : List (X × X) × Bool) :
    (permFlagImpl (Sum.inr x)).run s =
      match s.1.lookup x with
      | some y => pure (y, s)
      | none => $ᵗ X >>= fun y =>
        if ∃ x', s.1.lookup x' = some y then
          (fun y' => (y', ((x, y') :: s.1, true))) <$> unusedSample s.1 x
        else pure (y, ((x, y) :: s.1, s.2)) := rfl

omit [Fintype X] in
/-- Let `s` be a state. Then a step of `funFlagImpl` from `s`, with its state mapped to the
cache of the trace, is a step of the random oracle from the cache of `s`. -/
private theorem funFlagImpl_map_run (t : (PRPOracleSpec X).Domain) (s : List (X × X) × Bool) :
    Prod.map id (fun s : List (X × X) × Bool => traceCache s.1) <$> (funFlagImpl t).run s =
      ((X →ₒ X).romImpl t).run (traceCache s.1) := by
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, Functor.map_map]
    rfl
  · rw [funFlagImpl_inr_run, OracleSpec.romImpl_apply_inr, randomOracle.run_eq,
      traceCache_apply]
    cases s.1.lookup x with
    | some y => rfl
    | none =>
      simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id, bind_assoc, pure_bind,
        traceCache_cons]
      rfl

omit [Fintype X] in
/-- Let the flag be unset at the start. Then the run of `oa` with `funFlagImpl` ends with the
flag unset. -/
private theorem snd_eq_false_of_mem_support_funFlagImpl {α : Type}
    (oa : OracleComp (PRPOracleSpec X) α) (tr : List (X × X)) :
    ∀ z ∈ support ((simulateQ funFlagImpl oa).run (tr, false)), z.2.2 = false := by
  refine simulateQ_run_preserves_inv_of_query funFlagImpl (fun s => s.2 = false)
    (fun t s hs z hz => ?_) oa (tr, false) rfl
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · rw [funFlagImpl_inr_run] at hz
    cases hl : s.1.lookup x with
    | some y =>
      rw [hl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    | none =>
      rw [hl, support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact hs

omit [Fintype X] in
/-- Let `oa` run with `funFlagImpl` from the empty trace with the flag unset. Then it ends in a
bad state with the probability that its run with the random oracle ends with a cache collision. -/
private theorem prEvent_funFlagImpl_switchBad {α : Type} (oa : OracleComp (PRPOracleSpec X) α) :
    Pr{let z ← (simulateQ funFlagImpl oa).run ([], false)}[switchBad z.2] =
      Pr{let z ← (simulateQ (X →ₒ X).romImpl oa).run ∅}[CacheHasCollision z.2] := by
  rw [prEvent_congr_of_support _ _ (fun z => CacheHasCollision (traceCache z.2.1))
    fun z hz => by
      simp only [switchBad, snd_eq_false_of_mem_support_funFlagImpl oa [] z hz,
        Bool.false_eq_true, false_or]]
  rw [show (∅ : (X →ₒ X).QueryCache) = traceCache (([] : List (X × X)), false).1 from rfl,
    ← map_run_simulateQ_eq_of_query_map_eq _ _ _ funFlagImpl_map_run oa ([], false),
    prEvent_map]
  rfl

omit [Fintype X] [SampleableType X] in
/-- Let `x` be a new input of `tr` and `y` an output that the cache of `tr` already contains.
Then adding the edge `(x, y)` gives a cache with a collision. -/
private theorem cacheHasCollision_traceCache_cons {tr : List (X × X)} {x y : X}
    (hx : tr.lookup x = none) (hy : ∃ x', tr.lookup x' = some y) :
    CacheHasCollision (traceCache ((x, y) :: tr)) := by
  obtain ⟨x', hx'⟩ := hy
  have hne : x' ≠ x := fun h => by
    subst h
    rw [hx] at hx'
    cases hx'
  refine ⟨x', x, y, y, hne, ?_, ?_, HEq.rfl⟩
  · rw [traceCache_cons, QueryCache.cacheQuery_of_ne _ _ hne]
    exact hx'
  · rw [traceCache_cons, QueryCache.cacheQuery_self]

/-- Let `s` be a state that is not bad. Then the steps of `funFlagImpl` and `permFlagImpl` from
`s` give every event the same probability jointly with a final state that is not bad. -/
private theorem funFlagImpl_agree (t : (PRPOracleSpec X).Domain) (s : List (X × X) × Bool)
    (_hs : ¬switchBad s) (q : (PRPOracleSpec X).Range t × (List (X × X) × Bool) → Prop) :
    Pr{let z ← (funFlagImpl t).run s}[q z ∧ ¬switchBad z.2] =
      Pr{let z ← (permFlagImpl t).run s}[q z ∧ ¬switchBad z.2] := by
  rcases t with n | x
  · rfl
  · rw [funFlagImpl_inr_run, permFlagImpl_inr_run]
    cases hl : s.1.lookup x with
    | some y => rfl
    | none =>
      dsimp only
      nth_rw 2 [map_eq_bind_pure_comp]
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      refine tsum_congr fun y => ?_
      congr 1
      split_ifs with hy
      · have hbad := cacheHasCollision_traceCache_cons (y := y) hl hy
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => ?_,
          prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => ?_]
        · rw [support_map] at hz
          obtain ⟨y', -, rfl⟩ := hz
          exact hq.2 (Or.inl rfl)
        · rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hq.2 (Or.inr hbad)
      · rfl

omit [Fintype X] in
/-- Let `s` be a bad state. Then every step of `funFlagImpl` from `s` ends in a bad state. -/
private theorem funFlagImpl_mono (t : (PRPOracleSpec X).Domain) (s : List (X × X) × Bool)
    (hs : switchBad s) : ∀ z ∈ support ((funFlagImpl t).run s), switchBad z.2 := by
  intro z hz
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · rw [funFlagImpl_inr_run] at hz
    cases hl : s.1.lookup x with
    | some y =>
      rw [hl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    | none =>
      rw [hl, support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      rcases hs with hb | hc
      · exact Or.inl hb
      · exact Or.inr (traceCache_cons s.1 x y ▸
   CacheHasCollision.mono (QueryCache.le_cacheQuery _ hl) hc)

/-- Let `s` be a bad state. Then every step of `permFlagImpl` from `s` ends in a bad state. -/
private theorem permFlagImpl_mono (t : (PRPOracleSpec X).Domain) (s : List (X × X) × Bool)
    (hs : switchBad s) : ∀ z ∈ support ((permFlagImpl t).run s), switchBad z.2 := by
  intro z hz
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · rw [permFlagImpl_inr_run] at hz
    cases hl : s.1.lookup x with
    | some y =>
      rw [hl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    | none =>
      rw [hl, mem_support_bind_iff] at hz
      obtain ⟨y, -, hz⟩ := hz
      split_ifs at hz with hy
      · rw [support_map] at hz
        obtain ⟨y', -, rfl⟩ := hz
        exact Or.inl rfl
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rcases hs with hb | hc
        · exact Or.inl hb
        · exact Or.inr (traceCache_cons s.1 x y ▸
   CacheHasCollision.mono (QueryCache.le_cacheQuery _ hl) hc)

omit [Fintype X] [SampleableType X] in
/-- Let the inputs of `tr` be pairwise distinct and `(a, b)` an edge of `tr`. Then
`tr.lookup a = some b`. -/
private theorem lookup_eq_some_of_mem {tr : List (X × X)} (hnd : (tr.map Prod.fst).Nodup) {a b : X}
    (h : (a, b) ∈ tr) : tr.lookup a = some b := by
  induction tr with
  | nil => cases h
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with he | hmem
    · subst he
      exact List.lookup_cons_self
    · have hne : a ≠ e.1 := fun hae => hnd.1 (hae ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
      obtain ⟨e₁, e₂⟩ := e
      rw [List.lookup_cons, beq_false_of_ne hne]
      exact ih hnd.2 hmem

omit [Fintype X] [SampleableType X] in
/-- Let the inputs of `tr` be pairwise distinct. Then the cache of `tr` contains `y` exactly when
some edge of `tr` has output `y`. -/
private theorem exists_lookup_eq_some_iff {tr : List (X × X)} (hnd : (tr.map Prod.fst).Nodup) (y : X) :
    (∃ x', tr.lookup x' = some y) ↔ ¬∀ e ∈ tr, y ≠ e.2 := by
  constructor
  · rintro ⟨x', h⟩ hall
    exact hall _ (mem_of_lookup_eq_some h) rfl
  · intro h
    push Not at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨e.1, lookup_eq_some_of_mem hnd he⟩

/-- Let the inputs of the trace of `s` be pairwise distinct. Then a step of `permFlagImpl` from
`s`, with the flag dropped, is equal in distribution to a step of the lazy permutation. -/
private theorem permFlagImpl_step_evalDistEq (t : (PRPOracleSpec X).Domain)
    (s : List (X × X) × Bool) (hnd : (s.1.map Prod.fst).Nodup) :
    ((permFlagImpl t).run s >>= fun z => pure z.2.1 >>= fun s' => pure (z.1, s')) =ᵈ
      (pure s.1 >>= fun s' => (lazyPermImpl t).run s') := by
  simp only [pure_bind]
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, ToVCVio.liftTarget_unif_run, bind_map_left,
      map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  · rw [permFlagImpl_inr_run, lazyPermImpl_inr_run]
    cases hl : s.1.lookup x with
    | some y =>
      rw [pure_bind]
    | none =>
      dsimp only
      have hL : (($ᵗ X >>= fun y =>
            if ∃ x', s.1.lookup x' = some y then
              (fun y' => (y', ((x, y') :: s.1, true))) <$> unusedSample s.1 x
            else pure (y, ((x, y) :: s.1, s.2))) >>= fun z => pure (z.1, z.2.1)) =
          (fun y => (y, (x, y) :: s.1)) <$> ($ᵗ X >>= fun y =>
            if ∃ x', s.1.lookup x' = some y then unusedSample s.1 x else pure y) := by
        rw [bind_assoc, map_bind]
        refine bind_congr fun y => ?_
        split_ifs
        · rw [bind_map_left, map_eq_bind_pure_comp]
          rfl
        · rw [pure_bind, map_pure]
      erw [hL]
      exact (uniformSample_bind_ite_unusedSample s.1 x _
        (exists_lookup_eq_some_iff hnd)).map _

/-- Let the inputs of the trace be pairwise distinct. Then they stay pairwise distinct after
every step of `permFlagImpl`. -/
private theorem permFlagImpl_preservesInv :
    QueryImpl.PreservesInv (permFlagImpl (X := X)) fun s => (s.1.map Prod.fst).Nodup := by
  intro t s hs z hz
  rcases t with n | x
  · erw [ToVCVio.liftTarget_unif_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · rw [permFlagImpl_inr_run] at hz
    cases hl : s.1.lookup x with
    | some y =>
      rw [hl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    | none =>
      have hcons : ∀ y : X, (((x, y) :: s.1).map Prod.fst).Nodup := fun y => by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hx => ?_, hs⟩
        obtain ⟨e, he, hex⟩ := List.mem_map.mp hx
        exact ne_fst_of_lookup_eq_none hl e he hex.symm
      rw [hl, mem_support_bind_iff] at hz
      obtain ⟨y, -, hz⟩ := hz
      split_ifs at hz
      · rw [support_map] at hz
        obtain ⟨y', -, rfl⟩ := hz
        exact hcons y'
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hcons y

/-- Let `oa` be an oracle computation. Then running `oa` with `permFlagImpl` from the empty
trace has the output distribution of running it with the lazy permutation. -/
private theorem simulateQ_permFlagImpl_run'_evalDistEq {α : Type}
    (oa : OracleComp (PRPOracleSpec X) α) :
    (simulateQ permFlagImpl oa).run' ([], false) =ᵈ (simulateQ lazyPermImpl oa).run' [] := by
  let : MeasurableSpace α := ⊤
  have key := (QueryImpl.IntertwinesOn.of_evalDistEq
      (inv := fun s : List (X × X) × Bool => (s.1.map Prod.fst).Nodup)
      (fill := fun s => (pure s.1 : ProbComp (List (X × X))))
      (impl₁ := permFlagImpl) (impl₂ := lazyPermImpl)
      fun t s h => permFlagImpl_step_evalDistEq t s h).evalDist_simulateQ_run
    permFlagImpl_preservesInv oa ([], false) List.nodup_nil
      fun a (_ : List (X × X)) => (pure a : ProbComp α)
  simp only [pure_bind] at key
  rw [StateT.run'_eq, StateT.run'_eq, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact EvalDistEq.of_evalDist_eq key

/-! ## The collision form -/

/-- The collision probability of a PRP adversary `B`: the probability that, in the run of `B`
with the lazily sampled random function (the PRF ideal game), two distinct inputs of the
function oracle get the same answer. -/
-- ANCHOR: collisionProb
noncomputable def collisionProb (B : PRPAdversary X) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X)) B).run ∅}[
    CacheHasCollision z.2]
-- ANCHOR_END: collisionProb

omit [Fintype X] in
/-- Let `B` be a PRP adversary on a finite type `X`. Then the PRF ideal game and the PRP ideal
game of `B` differ in total variation by at most `collisionProb B`. -/
theorem measureETVDist_prfIdealExperiment_prpIdealExp_le [SampleableType (Equiv.Perm X)]
    (B : PRPAdversary X) :
    measureETVDist (PRFScheme.prfIdealExperiment B) (prpIdealExp B) ≤ collisionProb B := by
  let _ : Fintype X := Fintype.ofFinite X
  have hF : PRFScheme.prfIdealExperiment B = (simulateQ funFlagImpl B).run' ([], false) := by
    rw [run'_simulateQ_eq_of_query_map_eq _ _ _ funFlagImpl_map_run B ([], false)]
    rfl
  have hP : prpIdealExp B =ᵈ (simulateQ permFlagImpl B).run' ([], false) :=
    ((simulateQ_permFlagImpl_run'_evalDistEq B).trans
      (simulateQ_lazyPermImpl_run'_evalDistEq B)).symm
  rw [hF, measureETVDist, hP.evalDist_eq, ← measureETVDist]
  calc measureETVDist ((simulateQ funFlagImpl B).run' ([], false))
        ((simulateQ permFlagImpl B).run' ([], false))
      ≤ Pr{let z ← (simulateQ funFlagImpl B).run ([], false)}[switchBad z.2] :=
        ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad _ _ _
          funFlagImpl_agree funFlagImpl_mono permFlagImpl_mono B ([], false)
    _ = collisionProb B := prEvent_funFlagImpl_switchBad B

omit [Fintype X] in
/-- Collision form of PRP/PRF switching, after Lemma 1 of [BR06]. Let `prp` be a PRP
scheme on a finite type `X` and `B` a PRP adversary. Then the PRF advantage and the PRP
advantage of `B` differ by at most `collisionProb B`, the probability that two distinct
function-oracle inputs of `B` get the same answer in the PRF ideal game. -/
-- ANCHOR: abs_prfAdvantage_sub_prpAdvantage_le_collisionProb
theorem abs_prfAdvantage_sub_prpAdvantage_le_collisionProb {K : Type}
    [SampleableType (Equiv.Perm X)] (prp : PRPScheme K X) (B : PRPAdversary X) :
    |(PRFScheme.prfAdvantage prp.toPRFScheme B).toReal - (prpAdvantage prp B).toReal| ≤
      (collisionProb B).toReal
-- ANCHOR_END: abs_prfAdvantage_sub_prpAdvantage_le_collisionProb
    := by
  rw [PRFScheme.toReal_prfAdvantage, toReal_prpAdvantage]
  unfold prpRealExp
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show ∀ r i j : ℝ, r - i - (r - j) = j - i from fun _ _ _ => by ring]
  refine (abs_prEvent_toReal_sub_le_measureTVDist _ _ (· = true) Measurable.of_discrete).trans ?_
  rw [measureTVDist_comm, measureTVDist_eq_toReal_measureETVDist]
  exact ENNReal.toReal_mono (prEvent_ne_top _) (measureETVDist_prfIdealExperiment_prpIdealExp_le B)

end PRPScheme

/-! ## The birthday form -/

namespace OracleComp

variable {D R : Type} [DecidableEq D] [SampleableType R] [Fintype R]

omit [Fintype R] in
/-- Let `c` be a cache. Then a step of the random oracle model from `c` caches only the point of
its query: a uniform query leaves the filled inputs unchanged, and a hash query at `x` adds at most
`x`. -/
private theorem romImpl_cachesOnlyQueryPoint :
    QueryImpl.CachesOnlyQueryPoint (D →ₒ R).romImpl (fun c => {t | (c t).isSome})
      (Sum.elim (fun _ => none) some) := by
  rintro (m | x) c w hw t ht
  · rw [unifFwdImpl.snd_eq_of_mem_support_run m c hw] at ht
    exact Or.inl ht
  · exact ((QueryImpl.withCaching_run_isSome_apply_iff _ hw t).1 ht).imp id fun h => by
      subst h
      rfl

omit [Fintype R] in
/-- Cache growth in the random oracle model. Let `oa` make at most `n` hash queries on every
path, and let the filled inputs of the start cache lie in a set `S`. Then the filled inputs of every
final cache lie in a set of size at most `|S| + n`. -/
theorem exists_finset_cache_of_mem_support_romImpl {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => t.isRight = true) n) (cache₀ : (D →ₒ R).QueryCache)
    (S : Finset D) (hS : ∀ t, cache₀ t ≠ none → t ∈ S)
    {z : α × (D →ₒ R).QueryCache} (hz : z ∈ support ((simulateQ (D →ₒ R).romImpl oa).run cache₀)) :
    ∃ S' : Finset D, S'.card ≤ S.card + n ∧ ∀ t, z.2 t ≠ none → t ∈ S' := by
  have h := romImpl_cachesOnlyQueryPoint.encard_inter_le_add_of_mem_support_simulateQ
    (D := Set.univ) (p := fun t => t.isRight = true) (fun t k hk _ => by
      rcases t with m | x
      · cases hk
      · rfl) hn hz
  rw [Set.univ_inter, Set.univ_inter] at h
  have h₁ : {t | (z.2 t).isSome}.encard ≤ (S.card + n : ℕ) := by
    refine h.trans ?_
    push_cast
    gcongr
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun t ht => hS t (Option.ne_none_iff_isSome.2 ht)
  have hfin := Set.finite_of_encard_le_coe h₁
  refine ⟨hfin.toFinset, ?_, fun t ht => hfin.mem_toFinset.2 (Option.ne_none_iff_isSome.1 ht)⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact_mod_cast hfin.cast_ncard_eq.trans_le h₁

/-- Birthday bound in the random oracle model that counts only hash queries. Let `oa` make at
most `n` hash queries for every sequence of answers to its uniform and hash queries. Uniform
queries do not count. Let the start cache have no
collision and its filled inputs lie in a set of size at most `k`. Then the final cache has a
collision with probability at most `∑_{j < n} (k + j)/|R|`. -/
theorem prEvent_romImpl_cacheCollision_le_sum {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (n k : ℕ)
    (hn : oa.IsQueryBoundP (fun t => t.isRight = true) n) (cache₀ : (D →ₒ R).QueryCache)
    (hnocoll : ¬CacheHasCollision cache₀)
    (hbnd : ∃ S : Finset D, S.card ≤ k ∧ ∀ t, cache₀ t ≠ none → t ∈ S) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run cache₀}[CacheHasCollision z.2] ≤
      ∑ j ∈ Finset.range n, ((k + j : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  classical
  set C := (Fintype.card R : ℝ≥0∞)
  -- The potential of a cache with `m` filled inputs is `∑_{i < m} i/|R|`; a fresh answer from a
  -- finite cache without collision pays `m/|R|`, which bounds its collision probability.
  let F : (D →ₒ R).QueryCache → Set D := fun c => {t | (c t).isSome}
  let Φ : (D →ₒ R).QueryCache → ℝ≥0∞ := fun c =>
    ∑ i ∈ Finset.range (F c).ncard, (i : ℝ≥0∞) * C⁻¹
  let P : (D →ₒ R).QueryCache → Prop := fun c => CacheHasCollision c ∨ (F c).Infinite
  have hins (c : (D →ₒ R).QueryCache) (x : D) (u : R) :
      F (c.cacheQuery x u) = insert x (F c) := Set.ext fun t => by
    rw [Set.mem_insert_iff]
    exact QueryCache.isSome_cacheQuery_apply_iff (cache := c) u
  have hmono : ∀ t c, ∀ z ∈ support (((D →ₒ R).romImpl t).run c), Φ c ≤ Φ z.2 := by
    rintro (m | x) c z hz
    · rw [unifFwdImpl.snd_eq_of_mem_support_run m c hz]
    · have hF : F z.2 = insert x (F c) := Set.ext fun t => by
        rw [Set.mem_insert_iff, or_comm]
        exact QueryImpl.withCaching_run_isSome_apply_iff _ hz t
      exact Finset.sum_le_sum_of_subset (Finset.range_mono
        ((Set.ncard_le_ncard_insert x _).trans_eq (congrArg Set.ncard hF.symm)))
  obtain ⟨S, hScard, hS⟩ := hbnd
  have hfin₀ : (F cache₀).Finite :=
    S.finite_toSet.subset fun t ht => hS t (Option.ne_none_iff_isSome.2 ht)
  have key := prEvent_and_le_of_potential _ P Φ hmono (fun t c hc => ?_) oa
    (∑ i ∈ Finset.range ((F cache₀).ncard + n), (i : ℝ≥0∞) * C⁻¹)
    (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top i)
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))) cache₀
    (fun h => h.elim hnocoll (· hfin₀))
  · refine (prEvent_mono_of_support _ _ _ fun z hz hcoll => ⟨Or.inl hcoll, ?_⟩).trans
      (key.trans ?_)
    · rw [tsub_le_iff_left, Finset.sum_range_add]
      gcongr with j
      exact (Set.ncard_le_ncard (fun t ht => hS t (Option.ne_none_iff_isSome.2 ht))
        S.finite_toSet).trans ((Set.ncard_coe_finset S).trans_le hScard)
    · obtain ⟨S', hS'card, hS'⟩ := exists_finset_cache_of_mem_support_romImpl oa n hn cache₀
        hfin₀.toFinset (fun t ht => hfin₀.mem_toFinset.2 (Option.ne_none_iff_isSome.1 ht)) hz
      refine Finset.sum_le_sum_of_subset (Finset.range_mono ?_)
      rw [Set.ncard_eq_toFinset_card _ hfin₀]
      refine (Set.ncard_le_ncard (fun t ht => hS' t (Option.ne_none_iff_isSome.2 ht))
        S'.finite_toSet).trans ((Set.ncard_coe_finset S').trans_le hS'card)
  rcases t with m | x
  · obtain ⟨samp, hsamp⟩ := exists_run_unifFwdImpl_add_randomOracle_inl (spec := D →ₒ R) m c
    exact Or.inr ⟨samp, fun _ => c, 0, hsamp,
      (prEvent_eq_zero_of_forall_not _ _ fun _ => hc).le, fun _ => by rw [zero_add]⟩
  cases hx : c x with
  | some v => exact Or.inl ⟨v, c, QueryImpl.withCaching_run_some _ hx, hc⟩
  | none =>
    have hfin : (F c).Finite := Set.not_infinite.1 fun h => hc (Or.inr h)
    refine Or.inr ⟨$ᵗ R, c.cacheQuery x, ((F c).ncard : ℝ≥0∞) * C⁻¹,
      QueryImpl.withCaching_run_none _ hx, ?_, fun u => ?_⟩
    · refine (prEvent_mono_of_support _ _ (fun u => CacheHasCollision (c.cacheQuery x u))
        fun u _ hu => hu.resolve_right ?_).trans ?_
      · let _ := UniformAnswerMeasure.ofFiniteNonempty (D →ₒ R)
        have h := QueryCache.updateProb_cacheHasCollision_le (fun h => hc (Or.inl h))
          (fun t ht => hfin.mem_toFinset.2 (Option.ne_none_iff_isSome.1 ht)) x
        rw [QueryCache.updateProb_eq_card_div, ← Set.ncard_eq_toFinset_card _ hfin] at h
        rw [SampleableType.prEvent_uniformSample, mul_comm, ← ENNReal.div_eq_inv_mul]
        exact h
      rw [hins]
      exact Set.not_infinite.2 (hfin.insert x)
    · have hxF : x ∉ F c := by simp only [F, Set.mem_ofPred_eq, hx, Option.isSome_none,
        Bool.false_eq_true, not_false_eq_true]
      simp only [Φ, hins, Set.ncard_insert_of_notMem hxF hfin, Finset.sum_range_succ]
      rw [add_comm]

/-- Let `c` be a cache, and let `T` be a set of at most one element that contains every input with
an answer in `c`. Then `c` has no collision. -/
theorem not_cacheHasCollision_of_card_le_one {X : Type} {c : (X →ₒ X).QueryCache} {T : Finset X}
    (hT : T.card ≤ 1) (hc : ∀ x, c x ≠ none → x ∈ T) : ¬CacheHasCollision c := by
  rintro ⟨t₁, t₂, u₁, u₂, hne, h₁, h₂, -⟩
  exact hne (Finset.card_le_one.mp hT t₁ (hc t₁ (by rw [h₁]; exact Option.some_ne_none _)) t₂
    (hc t₂ (by rw [h₂]; exact Option.some_ne_none _)))

end OracleComp

namespace PRPScheme

variable {X : Type} [DecidableEq X] [Fintype X] [SampleableType X]

/-- Birthday form of PRP/PRF switching, after Lemma 1 of [BR06]. Let `B` be a PRP adversary on
a finite type `X` that makes at most `n` function-oracle queries for every choice of its internal
randomness (the uniform-oracle answers) and every sequence of function-oracle answers. Queries
to the uniform oracle do not count. Then `collisionProb B ≤ n(n − 1)/(2|X|)`. -/
theorem collisionProb_le_birthday (B : PRPAdversary X) (n : ℕ)
    (hB : B.IsQueryBoundP (fun t => t.isRight = true) n) :
    collisionProb B ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card X) := by
  calc collisionProb B
      ≤ ∑ j ∈ Finset.range n, ((0 + j : ℕ) : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ :=
        OracleComp.prEvent_romImpl_cacheCollision_le_sum B n 0 hB ∅
          (fun ⟨_, _, _, _, _, h₁, _, _⟩ => by cases h₁)
          ⟨∅, le_rfl, fun t ht => absurd rfl ht⟩
    _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card X) := by
        simp only [zero_add]
        exact ENNReal.gauss_sum_inv_eq n _

/-- PRP/PRF switching, Lemma 1 of [BR06] for adaptive adversaries. Let `prp` be a PRP
scheme on a finite type `X` and `B` a PRP adversary that makes at most `n` function-oracle
queries for every choice of its internal randomness (the uniform-oracle answers) and every
sequence of function-oracle answers. Queries to the uniform oracle do not count. Then the PRF
advantage and the PRP advantage of `B` differ by at most `n(n − 1)/(2|X|)`. -/
-- ANCHOR: abs_prfAdvantage_sub_prpAdvantage_le_birthday
theorem abs_prfAdvantage_sub_prpAdvantage_le_birthday {K : Type}
    [SampleableType (Equiv.Perm X)] (prp : PRPScheme K X) (B : PRPAdversary X) (n : ℕ)
    (hB : B.IsQueryBoundP (fun t => t.isRight = true) n) :
    |(PRFScheme.prfAdvantage prp.toPRFScheme B).toReal - (prpAdvantage prp B).toReal| ≤
      (n * (n - 1) : ℝ) / (2 * Fintype.card X)
-- ANCHOR_END: abs_prfAdvantage_sub_prpAdvantage_le_birthday
    := by
  refine (abs_prfAdvantage_sub_prpAdvantage_le_collisionProb prp B).trans ?_
  have hX : (2 * Fintype.card X : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hX)
    (collisionProb_le_birthday B n hB)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
  · rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

end PRPScheme
