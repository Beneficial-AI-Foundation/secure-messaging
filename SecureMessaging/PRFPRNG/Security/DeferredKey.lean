/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.Hybrids
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine
public import ToVCVio.OracleComp.Constructions.SampleableType

/-!
# PRF-PRNG security of `fromPRPPRG` — Fact A, the deferred key

The lazy hybrid (`hybImpl` with `lazy = true`) stores `none` for the state after an update at level
`uniformPair` and starts from `none`, and draws the state at its first use: a `corr` call, an
update at level `real`, or a cache miss with the evaluator `Π_σ`. The eager hybrid draws these
states when it creates them. Fact A: over `ProbComp`, the two hybrids have the same output
distribution, for every level function, evaluator hook and world (`hybExp_lazy_evalDistEq`).

The proof maps a lazy hybrid state to an eager one by drawing the state if it is not drawn yet
(`fillState`), and shows that each oracle commutes with this map (`hybImpl_lazy_step`). Each draw
that the lazy hybrid defers is a uniform draw that no answer depends on before its first use.

`consumeLazy` (`ToVCVio.OracleComp.QueryTracking.LazySampling`) does not apply: it defers one
sample, drawn before the run, to the first query that a predicate on the query selects. The hybrid
draws a new state at every update at level `uniformPair`, and the first use of a state depends on
the game state, for example on `corr`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R]

/-- The hybrid state `h` with `σ` drawn if it is not drawn yet. -/
def fillState (h : HybState S X R) : ProbComp (HybState S X R) :=
  (fun s => { h with game := { h.game with σ := some s } }) <$> drawState h.game.σ

variable (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → ProbComp X)

/-- Let `ℓ` be a level, `σ` a state slot and `I` an input. Then the lazy update followed by a draw
of the new state has the distribution of a draw of `σ` followed by the eager update. -/
theorem updateWork_lazy_fill (ℓ : WorkLevel S R) (σ : Option S) (i : Option X) {γ : Type}
    (k : Option S → R → ProbComp γ) :
    (do
      let p ← updateWork prp prg ev true ℓ σ i
      let s ← drawState p.1
      k (some s) p.2) =ᵈ
    (do
      let s₀ ← drawState σ
      let p ← updateWork prp prg ev false ℓ (some s₀) i
      k p.1 p.2) := by
  cases ℓ with
  | real => cases σ <;> simp only [updateWork, drawState, Option.elim_none, seedPair,
        bind_pure_comp, monadLift_self, bind_assoc, bind_map_left, Option.elim_some, pure_bind,
        EvalDistEq.refl]
  | uniformSeed =>
    simp only [updateWork, monadLift_self, drawState, bind_map_left, seedPair, Option.elim_some,
        pure_bind]
    exact (EvalDistEq.bind_const _ _).symm
  | uniformPair =>
    simp only [updateWork, ↓reduceIte, monadLift_self, drawState, bind_map_left, Option.elim_none,
        Bool.false_eq_true]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const _ _).symm
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact ToVCVio.uniformSample_prod_replace_fst fun u => k (some u.1) u.2
  | oracle =>
    cases i with
    | none =>
      simp only [updateWork, monadLift_self, drawState, bind_map_left, seedPair, Option.elim_some,
        pure_bind]
      exact (EvalDistEq.bind_const _ _).symm
    | some x =>
      simp only [updateWork, drawState, bind_map_left, seedPair, Option.elim_some, pure_bind]
      exact (EvalDistEq.bind_const _ _).symm
  | given y =>
    simp only [updateWork, drawState, pure_bind, Option.elim_some]
    exact (EvalDistEq.bind_const _ _).symm

/-- Let `ℓ` be a level, `mode` the mode of the evaluator, `σ` the terminal state slot and `I`
an input. Then the cache miss followed by a draw of the terminal state has the distribution of a
draw of `σ` followed by the cache miss. -/
theorem missWork_fill (ℓ : WorkLevel S R) (mode : EvalMode) (σ : Option S) (i : X) {γ : Type}
    (k : S × R → Option S → ProbComp γ) :
    (do
      let w ← missWork prp prg ev ℓ mode σ i
      let s ← drawState w.2
      k w.1 (some s)) =ᵈ
    (do
      let s₀ ← drawState σ
      let w ← missWork prp prg ev ℓ mode (some s₀) i
      k w.1 w.2) := by
  cases ℓ <;> cases mode <;> simp only [missWork, drawState, monadLift_self, bind_map_left,
      Option.elim_some, pure_bind, map_pure, EvalDistEq.refl] <;>
    exact EvalDistEq.bind_bind_swap _ _ _

/-- Let `ℓ` be a level, `σ` the terminal state slot, `i` an input, `m` a computation on the output
and `k` a continuation. Then the lazy update followed by `m` and a draw of the new state has the
distribution of a draw of `σ` followed by the update and `m`, as in `updateWork_lazy_fill`. -/
theorem updateWork_lazy_fill_bind (ℓ : WorkLevel S R) (σ : Option S) (i : Option X) {β γ : Type}
    (m : R → ProbComp β) (k : Option S → β → ProbComp γ) :
    (do
      let p ← updateWork prp prg ev true ℓ σ i
      let r ← m p.2
      let s ← drawState p.1
      k (some s) r) =ᵈ
    (do
      let s₀ ← drawState σ
      let p ← updateWork prp prg ev false ℓ (some s₀) i
      let r ← m p.2
      k p.1 r) :=
  (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _).trans
    (updateWork_lazy_fill prp prg ev ℓ σ i fun o r₀ => m r₀ >>= k o)

variable [DecidableEq X] (lvl : ℕ → WorkLevel S R)

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `process(I)` of the lazy hybrid from `h` followed by
`fillState` has the law of `fillState h` followed by `process(I)` of the eager hybrid. -/
theorem hybProcess_lazy_step (i : Option X) (h : HybState S X R) :
    (hybProcess prp prg ev true lvl i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybProcess prp prg ev false lvl i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  cases pf
  · have hU := updateWork_lazy_fill prp prg ev (if i.isSome && c then .real else lvl clk) σ i
      (fun o r => pure (some r,
        (⟨⟨o, i.isSome && c, false, pg⟩, clk + 1, ei, cache⟩ : HybState S X R)))
    simp only [Bool.and_eq_true, bind_pure_comp, hybProcess_run, Bool.false_eq_true, ↓reduceIte,
        HybState.tick, fillState, Functor.map_map, bind_map_left] at hU ⊢
    exact hU
  · simp only [hybProcess_run, ↓reduceIte, HybState.tick, fillState, bind_pure_comp,
        Functor.map_map, pure_bind, Bool.and_eq_true, bind_map_left, EvalDistEq.refl]


omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then the uniform oracle from `h` commutes with `fillState`. -/
theorem hybUnif_lazy_step (n : ℕ) (h : HybState S X R) :
    (hybUnif n : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybUnif n : StateT (HybState S X R) ProbComp _).run s := by
  simp only [hybUnif_run, monadLift_self, QueryImpl.ofLift_apply, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply,
    pure_bind]
  exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `chall-prng(I)` of the lazy hybrid from `h` followed by
`fillState` has the law of `fillState h` followed by `chall-prng(I)` of the eager hybrid. -/
theorem hybChallPrng_lazy_step (b : Bool) (i : Option X) (h : HybState S X R) :
    (hybChallPrng prp prg ev true lvl b i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybChallPrng prp prg ev false lvl b i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  cases pf
  · cases c
    · have hU := updateWork_lazy_fill_bind prp prg ev (lvl clk) σ i
        (fun r₀ => if b then monadLift ($ᵗ R : ProbComp R) else pure r₀)
        (fun o r => pure (some r, (⟨⟨o, false, false, true⟩, clk + 1, ei, cache⟩ : HybState S X R)))
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_pure_comp, pure_bind, map_pure,
          hybChallPrng_run, Bool.and_false, Bool.or_self, HybState.tick, fillState, Functor.map_map,
          bind_map_left, Bool.or_eq_true, Bool.and_eq_true, and_false, or_self, monadLift_self,
          bind_assoc] at hU ⊢ <;> exact hU
    · cases i
      · have hU := updateWork_lazy_fill_bind prp prg ev (lvl clk) σ none
          (fun r₀ => if b then monadLift ($ᵗ R : ProbComp R) else pure r₀)
          (fun o r => pure (some r,
            (⟨⟨o, false, false, true⟩, clk + 1, ei, cache⟩ : HybState S X R)))
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_pure_comp, pure_bind, map_pure,
            hybChallPrng_run, Option.isSome_none, Bool.and_true, Bool.or_self, HybState.tick,
            fillState, Functor.map_map, bind_map_left, Bool.false_and, Bool.false_or,
            monadLift_self, bind_assoc] at hU ⊢ <;> exact hU
      · simp only [hybChallPrng_run, Option.isSome_some, Bool.and_self, Bool.or_false, ↓reduceIte,
            HybState.tick, fillState, bind_pure_comp, Functor.map_map, pure_bind, Bool.true_and,
            Bool.or_eq_true, monadLift_self, map_pure, bind_map_left, Bool.false_eq_true, or_false,
            EvalDistEq.refl]
  · simp only [hybChallPrng_run, Bool.or_true, ↓reduceIte, HybState.tick, fillState, bind_pure_comp,
        Functor.map_map, pure_bind, Bool.or_eq_true, Bool.and_eq_true, monadLift_self, map_pure,
        bind_map_left, or_true, EvalDistEq.refl]

/-- Let `h` be a hybrid state. Then `chall-prf(I)` from `h` followed by `fillState` has the law
of `fillState h` followed by `chall-prf(I)`. -/
theorem hybChallPrf_lazy_step (b : Bool) (F : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg ev lvl b F i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybChallPrf prp prg ev lvl b F i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  cases c
  · cases pg
    · cases hk : cache i
      · have hM := missWork_fill prp prg ev (lvl clk) (if pf then ei else (lvl clk).entryMode) σ i
          (fun p o => pure (some (p.1, if b then F i else p.2),
            (⟨⟨o, false, true, false⟩, clk + 1, if pf then ei else (lvl clk).entryMode,
              Function.update cache i (some p)⟩ : HybState S X R)))
        simp only [bind_pure_comp, hybChallPrf_run, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hk, HybState.tick, fillState, Functor.map_map, bind_map_left, Bool.or_eq_true,
            or_self] at hM ⊢
        exact hM
      · simp only [hybChallPrf_run, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hk, HybState.tick,
            fillState, bind_pure_comp, Functor.map_map, pure_bind, Bool.or_eq_true, bind_map_left,
            or_self, EvalDistEq.refl]
    · simp only [hybChallPrf_run, Bool.or_true, ↓reduceIte, HybState.tick, fillState,
          bind_pure_comp, Functor.map_map, pure_bind, Bool.or_eq_true, bind_map_left,
          Bool.false_eq_true, or_true, EvalDistEq.refl]
  · simp only [hybChallPrf_run, Bool.true_or, ↓reduceIte, HybState.tick, fillState, bind_pure_comp,
        Functor.map_map, pure_bind, Bool.or_eq_true, bind_map_left, true_or, EvalDistEq.refl]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `corr` from `h` followed by `fillState` has the law of
`fillState h` followed by `corr`. -/
theorem hybCorr_lazy_step (h : HybState S X R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybCorr () : StateT (HybState S X R) ProbComp _).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, clk, ei, cache⟩ := h
  cases pf <;> simp only [hybCorr_run, Bool.false_eq_true, ↓reduceIte, drawState, monadLift_self,
      bind_pure_comp, fillState, Functor.map_map, bind_map_left, Option.elim_some, map_pure,
      EvalDistEq.refl, pure_bind]


/-- Let `lvl` be a level function, `b` a world and `F` a function. Then every oracle of the lazy
hybrid followed by `fillState` has the distribution of `fillState` followed by the oracle of the
eager hybrid. -/
theorem hybImpl_lazy_step (b : Bool) (F : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImpl prp prg ev true lvl b F t).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybImpl prp prg ev false lvl b F t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact hybUnif_lazy_step n h
  · exact hybProcess_lazy_step prp prg ev lvl i h
  · exact hybChallPrf_lazy_step prp prg ev lvl b F i h
  · exact hybChallPrng_lazy_step prp prg ev lvl b i h
  · exact hybCorr_lazy_step h

/-- Fact A, the deferred key. Let `A` be a PRF-PRNG adversary, `lvl` a level function, `ev` an
evaluator hook and `b` a world. Then the lazy hybrid and the eager hybrid with `lvl` and `ev` have
the same output distribution. -/
theorem hybExp_lazy_evalDistEq [SampleableType (X → R)] (b : Bool)
    (adversary : PPPAdversary S X R) :
    hybExp prp prg ev true lvl b adversary =ᵈ hybExp prp prg ev false lvl b adversary := by
  have hrun : ∀ F : X → R,
      (simulateQ (hybImpl prp prg ev true lvl b F) adversary).run' (HybState.init none) =ᵈ
        (do
          let k ← ($ᵗ S : ProbComp S)
          (simulateQ (hybImpl prp prg ev false lvl b F) adversary).run'
            (HybState.init (some k))) := by
    intro F
    refine (simulateQ_run'_evalDistEq_of_intertwine (hybImpl prp prg ev true lvl b F)
      (hybImpl prp prg ev false lvl b F) fillState (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun t s _ => hybImpl_lazy_step prp prg ev lvl b F t s) adversary (HybState.init none)
      trivial).trans ?_
    simp only [fillState, bind_map_left]
    exact EvalDistEq.refl _
  simp only [hybExp, ↓reduceIte, pure_bind, Bool.false_eq_true, bind_map_left]
  refine (EvalDistEq.bind_right _ hrun).trans ?_
  exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _


end PRFPRNGScheme
