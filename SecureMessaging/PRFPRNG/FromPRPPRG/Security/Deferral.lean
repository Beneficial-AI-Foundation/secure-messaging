/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Hybrids
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine
public import ToVCVio.OracleComp.Constructions.SampleableType

/-!
# The deferred hybrid and the eager hybrid have the same output distribution

This module proves that the hybrid experiment `hybExp` of `Security.Hybrids` has the same output
distribution with `defer = true` and with `defer = false`.

**Setting.** `Security.Hybrids` defines the hybrid oracles `hybImpl`, the hybrid state and the
terms rule, rule function, cache-miss mode, seed evaluator, cache miss and world. In this module the
seed evaluator is a computation `evalSeed : X → ProbComp X`.
- The current state `σ` of a hybrid state is an `Option S`. The value `none` stands for a uniform
  state that is not drawn yet. A `corr` call, an update with rule `real` and a cache miss that
  computes `G(Π_σ(I))` draw `σ` first if it is not drawn yet.
- The *eager hybrid* (`defer = false`) draws the initial state `σ₀ ←$ S` before the run, and an
  update with rule `uniformPair` stores its new state.
- The *deferred hybrid* (`defer = true`) starts from `none`, and an update with rule `uniformPair`
  stores `none` in place of its new state.
- `fillState h` is the hybrid state `h` with `σ` drawn if it is not drawn yet.

**Main result.** Let `rules` be a rule function, `evalSeed : X → ProbComp X` a seed evaluator, `b` a
world and `A` a PRF-PRNG adversary. Then (`hybExp_defer_evalDistEq`):
```text
Pr[hybExp(evalSeed, defer = true, rules, b)(A) = 1]
  = Pr[hybExp(evalSeed, defer = false, rules, b)(A) = 1]
```

**Proof.**
1. Every query of the deferred hybrid from a state `h`, followed by `fillState`, has the
   distribution of `fillState h` followed by the query of the eager hybrid
   (`hybImpl_defer_step`).
2. `simulateQ_run'_evalDistEq_of_intertwine` extends item 1 to the run of the adversary.
   `fillState` of the initial state of the deferred hybrid is the initial draw `σ₀ ←$ S` of the
   eager hybrid.

`Security.Reduction.PRFIdeal` uses the result with the rule function
`hybRuleAt j uniformSeed`, to reach the eager hybrid `H_j^Π`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R]

/-- The hybrid state `h` with the current state `σ` drawn: if `σ` is not drawn yet, it draws
`σ ←$ S` and stores it. -/
def fillState (h : HybState S X R) : ProbComp (HybState S X R) :=
  (fun s => { h with game := { h.game with σ := some s } }) <$> drawState h.game.σ

variable (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → ProbComp X)

/-- Let `ℓ` be a rule, `σ` a current state, drawn or not, and `I` an input. The update of the
deferred hybrid on `(σ, I)`, followed by a draw of its new state if that state is not drawn yet,
has the distribution of a draw of `σ` if it is not drawn yet, followed by the update of the eager
hybrid. The equality holds under every continuation `k` on the new state and the output. -/
private theorem hybUp_defer_fill (ℓ : UpdateRule S R) (σ : Option S) (i : Option X) {γ : Type}
    (k : Option S → R → ProbComp γ) :
    (do
      let p ← hybUp prp prg evalSeed true ℓ σ i
      let s ← drawState p.1
      k (some s) p.2) =ᵈ
    (do
      let s₀ ← drawState σ
      let p ← hybUp prp prg evalSeed false ℓ (some s₀) i
      k p.1 p.2) := by
  cases ℓ with
  | real => cases σ <;> simp only [hybUp, drawState, Option.elim_none, prgUp,
        bind_pure_comp, monadLift_self, bind_assoc, bind_map_left, Option.elim_some, pure_bind,
        EvalDistEq.refl]
  | uniformSeed =>
    simp only [hybUp, monadLift_self, drawState, bind_map_left, prgUp, Option.elim_some,
        pure_bind]
    exact (EvalDistEq.bind_const _ _).symm
  | uniformPair =>
    simp only [hybUp, ↓reduceIte, monadLift_self, drawState, bind_map_left, Option.elim_none,
        Bool.false_eq_true]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const _ _).symm
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact ToVCVio.uniformSample_prod_replace_fst fun u => k (some u.1) u.2
  | oracle =>
    cases i with
    | none =>
      simp only [hybUp, monadLift_self, drawState, bind_map_left, prgUp, Option.elim_some,
        pure_bind]
      exact (EvalDistEq.bind_const _ _).symm
    | some x =>
      simp only [hybUp, drawState, bind_map_left, prgUp, Option.elim_some, pure_bind]
      exact (EvalDistEq.bind_const _ _).symm
  | given y =>
    simp only [hybUp, drawState, pure_bind, Option.elim_some]
    exact (EvalDistEq.bind_const _ _).symm

/-- Let `ℓ` be a rule, `mode` a cache-miss mode, `σ` a fixed PRF state, drawn or not, and `I` an
input. The cache miss on `(σ, I)`, followed by a draw of the fixed PRF state if it is not drawn yet,
has the distribution of a draw of `σ` if it is not drawn yet, followed by the cache miss. The
equality holds under every continuation `k` on the pair and the fixed PRF state. -/
private theorem hybUpMiss_fill (ℓ : UpdateRule S R) (mode : EvalMode) (σ : Option S) (i : X)
    {γ : Type} (k : S × R → Option S → ProbComp γ) :
    (do
      let w ← hybUpMiss prp prg evalSeed ℓ mode σ i
      let s ← drawState w.2
      k w.1 (some s)) =ᵈ
    (do
      let s₀ ← drawState σ
      let w ← hybUpMiss prp prg evalSeed ℓ mode (some s₀) i
      k w.1 w.2) := by
  cases ℓ <;> cases mode <;> simp only [hybUpMiss, drawState, monadLift_self, bind_map_left,
      Option.elim_some, pure_bind, map_pure, EvalDistEq.refl] <;>
    exact EvalDistEq.bind_bind_swap _ _ _

/-- Let `ℓ` be a rule, `σ` a current state, drawn or not, `I` an input, and `m` a computation on
the output of the update. The update of the deferred hybrid on `(σ, I)`, followed by `m` and by a
draw of the new state if that state is not drawn yet, has the distribution of a draw of `σ` if it
is not drawn yet, followed by the update of the eager hybrid and by `m`. The equality holds under
every continuation `k` on the new state and the result of `m`. -/
private theorem hybUp_defer_fill_bind (ℓ : UpdateRule S R) (σ : Option S) (i : Option X)
    {β γ : Type} (m : R → ProbComp β) (k : Option S → β → ProbComp γ) :
    (do
      let p ← hybUp prp prg evalSeed true ℓ σ i
      let r ← m p.2
      let s ← drawState p.1
      k (some s) r) =ᵈ
    (do
      let s₀ ← drawState σ
      let p ← hybUp prp prg evalSeed false ℓ (some s₀) i
      let r ← m p.2
      k p.1 r) :=
  (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _).trans
    (hybUp_defer_fill prp prg evalSeed ℓ σ i fun o r₀ => m r₀ >>= k o)

variable [DecidableEq X] (rules : ℕ → UpdateRule S R)

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `process(I)` of the deferred hybrid from `h` followed by
`fillState` has the distribution of `fillState h` followed by `process(I)` of the eager hybrid. -/
private theorem hybProcess_defer_step (i : Option X) (h : HybState S X R) :
    (hybProcess prp prg evalSeed true rules i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybProcess prp prg evalSeed false rules i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  cases pf
  · have hU := hybUp_defer_fill prp prg evalSeed (if i.isSome && c then .real else rules qc) σ i
      (fun o r => pure (some r,
        (⟨⟨o, i.isSome && c, false, pg⟩, qc + 1, ei, cache⟩ : HybState S X R)))
    simp only [Bool.and_eq_true, bind_pure_comp, hybProcess_run, Bool.false_eq_true, ↓reduceIte,
        HybState.tick, fillState, Functor.map_map, bind_map_left] at hU ⊢
    exact hU
  · simp only [hybProcess_run, ↓reduceIte, HybState.tick, fillState, bind_pure_comp,
        Functor.map_map, pure_bind, Bool.and_eq_true, bind_map_left, EvalDistEq.refl]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then a query of the uniform oracle from `h` followed by `fillState`
has the distribution of `fillState h` followed by the query. -/
private theorem hybUnif_defer_step (n : ℕ) (h : HybState S X R) :
    (hybUnif n : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybUnif n : StateT (HybState S X R) ProbComp _).run s := by
  simp only [hybUnif_run, monadLift_self, QueryImpl.ofLift_apply, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply,
    pure_bind]
  exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `chall-prng(I)` of the deferred hybrid from `h` followed by
`fillState` has the distribution of `fillState h` followed by `chall-prng(I)` of the eager
hybrid. -/
private theorem hybChallPrng_defer_step (b : Bool) (i : Option X) (h : HybState S X R) :
    (hybChallPrng prp prg evalSeed true rules b i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybChallPrng prp prg evalSeed false rules b i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  cases pf
  · cases c
    · have hU := hybUp_defer_fill_bind prp prg evalSeed (rules qc) σ i
        (fun r₀ => if b then monadLift ($ᵗ R : ProbComp R) else pure r₀)
        (fun o r => pure (some r, (⟨⟨o, false, false, true⟩, qc + 1, ei, cache⟩ : HybState S X R)))
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_pure_comp, pure_bind, map_pure,
          hybChallPrng_run, Bool.and_false, Bool.or_self, HybState.tick, fillState, Functor.map_map,
          bind_map_left, Bool.or_eq_true, Bool.and_eq_true, and_false, or_self, monadLift_self,
          bind_assoc] at hU ⊢ <;> exact hU
    · cases i
      · have hU := hybUp_defer_fill_bind prp prg evalSeed (rules qc) σ none
          (fun r₀ => if b then monadLift ($ᵗ R : ProbComp R) else pure r₀)
          (fun o r => pure (some r,
            (⟨⟨o, false, false, true⟩, qc + 1, ei, cache⟩ : HybState S X R)))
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

/-- Let `h` be a hybrid state. Then `chall-prf(I)` from `h` followed by `fillState` has the
distribution of `fillState h` followed by `chall-prf(I)`. The oracle `chall-prf` is the same in
the deferred hybrid and in the eager hybrid. -/
private theorem hybChallPrf_defer_step (b : Bool) (F : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg evalSeed rules b F i).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybChallPrf prp prg evalSeed rules b F i).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  cases c
  · cases pg
    · cases hk : cache i
      · have hM := hybUpMiss_fill prp prg evalSeed (rules qc)
          (if pf then ei else (rules qc).entryMode) σ i
          (fun p o => pure (some (p.1, if b then F i else p.2),
            (⟨⟨o, false, true, false⟩, qc + 1, if pf then ei else (rules qc).entryMode,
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
/-- Let `h` be a hybrid state. Then `corr` from `h` followed by `fillState` has the distribution
of `fillState h` followed by `corr`. The oracle `corr` is the same in the deferred hybrid and in
the eager hybrid. -/
private theorem hybCorr_defer_step (h : HybState S X R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybCorr () : StateT (HybState S X R) ProbComp _).run s := by
  obtain ⟨⟨σ, c, pf, pg⟩, qc, ei, cache⟩ := h
  cases pf <;> simp only [hybCorr_run, Bool.false_eq_true, ↓reduceIte, drawState, monadLift_self,
      bind_pure_comp, fillState, Functor.map_map, bind_map_left, Option.elim_some, map_pure,
      EvalDistEq.refl, pure_bind]

/-- Let `rules` be a rule function, `b` a world, `F` a function and `h` a hybrid state. Then every
query `t` of the deferred hybrid from `h` followed by `fillState` has the distribution of
`fillState h` followed by the query `t` of the eager hybrid. -/
private theorem hybImpl_defer_step (b : Bool) (F : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImpl prp prg evalSeed true rules b F t).run h >>=
        (fun z => fillState z.2 >>= fun s => pure (z.1, s)) =ᵈ
      fillState h >>= fun s => (hybImpl prp prg evalSeed false rules b F t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact hybUnif_defer_step n h
  · exact hybProcess_defer_step prp prg evalSeed rules i h
  · exact hybChallPrf_defer_step prp prg evalSeed rules b F i h
  · exact hybChallPrng_defer_step prp prg evalSeed rules b i h
  · exact hybCorr_defer_step h

/-- **The deferred hybrid and the eager hybrid have the same output distribution.** Let
`evalSeed : X → ProbComp X` be a seed evaluator, `rules` a rule function, `b` a world and `A` a
PRF-PRNG adversary. Then the hybrid experiment `hybExp` with `evalSeed`, `rules`, `b` and `A` has
the same output distribution for `defer = true` and for `defer = false`. -/
theorem hybExp_defer_evalDistEq [SampleableType (X → R)] (b : Bool)
    (adversary : PPPAdversary S X R) :
    hybExp prp prg evalSeed true rules b adversary =ᵈ hybExp prp prg evalSeed false rules b
        adversary := by
  have hrun : ∀ F : X → R,
      (simulateQ (hybImpl prp prg evalSeed true rules b F) adversary).run' (HybState.init none) =ᵈ
        (do
          let k ← ($ᵗ S : ProbComp S)
          (simulateQ (hybImpl prp prg evalSeed false rules b F) adversary).run'
            (HybState.init (some k))) := by
    intro F
    refine (simulateQ_run'_evalDistEq_of_intertwine (hybImpl prp prg evalSeed true rules b F)
      (hybImpl prp prg evalSeed false rules b F) fillState (fun _ => True)
      (fun _ _ _ _ _ => trivial)
      (fun t s _ => hybImpl_defer_step prp prg evalSeed rules b F t s) adversary
      (HybState.init none)
      trivial).trans ?_
    simp only [fillState, bind_map_left]
    exact EvalDistEq.refl _
  simp only [hybExp, ↓reduceIte, pure_bind, Bool.false_eq_true, bind_map_left]
  refine (EvalDistEq.bind_right _ hrun).trans ?_
  exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _

end PRFPRNGScheme
