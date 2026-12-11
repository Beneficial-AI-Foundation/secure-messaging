/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.HybridSupport

/-!
# PRF-PRNG security of `fromPRPPRG` — the PRF reduction

The PRF reduction `B_{b,j}` (`prfRed`) runs the lazy hybrid with level `oracle` at position `j`,
with the function oracle of the PRF game as the evaluator hook. A PRF game answers the function
oracle with a handler `outer`. Running `B_{b,j}` under `outer` is the lazy hybrid over the base
monad of `outer`, with the hook `I ↦ outer(I)` (`simulateQ_prfRed`).

The flattened hybrid over `StateT τ ProbComp` runs a step that does not call the hook as the hybrid
over `ProbComp`, and keeps the state `τ` (`flattenStateT_hybImpl_run_of_congr`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-- The PRF reduction `B_{b,j}` for world `b` and position `j`, with an eager random function. It
draws `F ←$ (X → R)` and runs the lazy hybrid with level `oracle` at position `j`, with the
function oracle as the evaluator hook, from the state `none`. The hops use this form. The security
theorems use `prfRedLazy`, which draws `F(I)` at the first query of `I` and has the same PRF and
PRP advantages. -/
def prfRed (adversary : PPPAdversary S X R) : OracleComp (PRFScheme.PRFOracleSpec X X) Bool := do
  let F ← (liftM ($ᵗ (X → R) : ProbComp (X → R)) :
    OracleComp (PRFScheme.PRFOracleSpec X X) (X → R))
  (simulateQ (hybImpl prp prg PRFScheme.functionQuery true (hybLevelAt j .oracle) b F)
    adversary).run' (HybState.init none)

/-! ## Steps that do not call the evaluator hook -/

section HookFree

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `ℓ` not be `oracle`. Then the update at level `ℓ` does not call the evaluator hook. -/
theorem updateWork_hook_congr (ev₁ ev₂ : X → m X) (lazy : Bool) {ℓ : WorkLevel S R}
    (hℓ : ℓ ≠ .oracle) (σ : Option S) (i : Option X) :
    updateWork prp prg ev₁ lazy ℓ σ i = updateWork prp prg ev₂ lazy ℓ σ i := by
  cases ℓ <;> first | rfl | exact absurd rfl hℓ

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `mode` not be `oracle`. Then the cache miss with the evaluator `mode` does not call the
evaluator hook. -/
theorem missWork_hook_congr (ev₁ ev₂ : X → m X) (ℓ : WorkLevel S R) {mode : EvalMode}
    (hm : mode ≠ .oracle) (σ : Option S) (i : X) :
    missWork prp prg ev₁ ℓ mode σ i = missWork prp prg ev₂ ℓ mode σ i := by
  cases ℓ <;> cases mode <;> first | rfl | exact absurd rfl hm

omit [SampleableType (X → R)] in
/-- Let the level at the clock of `h` not be `oracle`, and let the evaluator of `h` not be `oracle`
after the PRF entry. Then no oracle of the hybrid calls the evaluator hook from `h`. -/
theorem hybImpl_run_hook_congr (ev₁ ev₂ : X → m X) (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    (F : X → R) (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (hl : lvl h.clock ≠ .oracle) (hm : h.game.prf = true → h.mode ≠ .oracle) :
    (hybImpl prp prg ev₁ lazy lvl b F t).run h = (hybImpl prp prg ev₂ lazy lvl b F t).run h := by
  have hl' : ∀ c : Bool, (if c = true then WorkLevel.real else lvl h.clock) ≠ .oracle := by
    intro c
    cases c
    · exact hl
    · simp only [↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  rcases t with ((((q | i) | i) | i) | u)
  · rfl
  · change (hybProcess prp prg ev₁ lazy lvl i).run h = (hybProcess prp prg ev₂ lazy lvl i).run h
    rw [hybProcess_run, hybProcess_run]
    simp only [updateWork_hook_congr prp prg ev₁ ev₂ lazy (hl' (i.isSome && h.game.corr))]
  · change (hybChallPrf prp prg ev₁ lvl b F i).run h = (hybChallPrf prp prg ev₂ lvl b F i).run h
    have hm' : (if h.game.prf = true then h.mode else (lvl h.clock).entryMode) ≠ .oracle := by
      by_cases hp : h.game.prf = true
      · simp only [hp, ↓reduceIte]
        exact hm hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases hlv : lvl h.clock <;> simp only [WorkLevel.entryMode, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact absurd hlv hl
    rw [hybChallPrf_run, hybChallPrf_run]
    simp only [missWork_hook_congr prp prg ev₁ ev₂ _ hm']
  · change (hybChallPrng prp prg ev₁ lazy lvl b i).run h =
      (hybChallPrng prp prg ev₂ lazy lvl b i).run h
    rw [hybChallPrng_run, hybChallPrng_run]
    simp only [updateWork_hook_congr prp prg ev₁ ev₂ lazy hl]
  · rfl

end HookFree

/-! ## Running the reduction under a PRF handler -/

section Natural

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n]
  (outer : QueryImpl spec' n)
  (hlift : ∀ {α : Type} (p : ProbComp α),
    simulateQ outer (liftM p : OracleComp spec' α) = (liftM p : n α))
include hlift

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `outer` answer lifted `ProbComp` computations by their lift. Then `outer` maps the update of
the hybrid with the hook `ev` to the update with the hook `I ↦ outer(ev(I))`. -/
theorem simulateQ_updateWork (ev : X → OracleComp spec' X) (lazy : Bool)
    (ℓ : WorkLevel S R) (σ : Option S) (i : Option X) :
    simulateQ outer (updateWork prp prg ev lazy ℓ σ i) =
      updateWork prp prg (fun x => simulateQ outer (ev x)) lazy ℓ σ i := by
  cases ℓ with
  | oracle => cases i with
    | none => exact hlift _
    | some x => simp only [updateWork, simulateQ_map]
  | given y => simp only [updateWork, simulateQ_pure]
  | _ => exact hlift _

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `outer` answer lifted `ProbComp` computations by their lift. Then `outer` maps the cache
miss of the hybrid with the hook `ev` to the cache miss with the hook `I ↦ outer(ev(I))`. -/
theorem simulateQ_missWork (ev : X → OracleComp spec' X)
    (ℓ : WorkLevel S R) (mode : EvalMode) (σ : Option S) (i : X) :
    simulateQ outer (missWork prp prg ev ℓ mode σ i) =
      missWork prp prg (fun x => simulateQ outer (ev x)) ℓ mode σ i := by
  cases ℓ <;> cases mode <;>
    first
    | exact hlift _
    | simp only [missWork, simulateQ_map, simulateQ_pure]

omit [SampleableType (X → R)] in
/-- Let `outer` answer lifted `ProbComp` computations by their lift. Then pushing `outer` through
the base monad of the hybrid with the hook `ev` gives the hybrid with the hook
`I ↦ outer(ev(I))`. -/
theorem mapStateTBase_hybImpl (ev : X → OracleComp spec' X) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R) :
    outer.mapStateTBase (hybImpl prp prg ev lazy lvl b F) =
      hybImpl prp prg (fun x => simulateQ outer (ev x)) lazy lvl b F := by
  funext t
  refine StateT.ext fun h => ?_
  rw [QueryImpl.mapStateTBase, StateT.run_mk]
  rcases t with ((((q | i) | i) | i) | u)
  · change simulateQ outer ((hybUnif q : StateT (HybState S X R) _ _).run h) =
      (hybUnif q : StateT (HybState S X R) n _).run h
    simp only [hybUnif_run, simulateQ_map]
    rw [hlift]
  · change simulateQ outer ((hybProcess prp prg ev lazy lvl i).run h) =
      (hybProcess prp prg _ lazy lvl i).run h
    rw [hybProcess_run, hybProcess_run]
    split_ifs <;> simp only [simulateQ_bind, simulateQ_pure,
      simulateQ_updateWork prp prg outer hlift]
  · change simulateQ outer ((hybChallPrf prp prg ev lvl b F i).run h) =
      (hybChallPrf prp prg _ lvl b F i).run h
    rw [hybChallPrf_run, hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, simulateQ_pure]
    · cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_pure, simulateQ_missWork prp prg outer hlift]
  · change simulateQ outer ((hybChallPrng prp prg ev lazy lvl b i).run h) =
      (hybChallPrng prp prg _ lazy lvl b i).run h
    rw [hybChallPrng_run, hybChallPrng_run]
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte, simulateQ_pure]
    · cases b <;> simp only [hc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte,
        simulateQ_updateWork prp prg outer hlift, hlift, pure_bind]
  · change simulateQ outer ((hybCorr () : StateT (HybState S X R) _ _).run h) =
      (hybCorr () : StateT (HybState S X R) n _).run h
    rw [hybCorr_run, hybCorr_run]
    split_ifs
    · simp only [simulateQ_pure]
    · simp only [simulateQ_bind, simulateQ_pure, hlift]

end Natural

omit [SampleableType (X → R)] in
/-- Let `τ` be a state type and `ev` a hook over `ProbComp`. Then the hybrid over
`StateT τ ProbComp` with the lifted hook `I ↦ ev(I)` runs every oracle as the lift of the hybrid
over `ProbComp`. -/
theorem hybImpl_liftM_run {τ : Type} (ev : X → ProbComp X) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImpl (m := StateT τ ProbComp) prp prg (fun x => liftM (ev x)) lazy lvl b F t).run h =
      liftM ((hybImpl prp prg ev lazy lvl b F t).run h) := by
  have hlift : ∀ {α : Type} (p : ProbComp α),
      simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp)) (liftM p) =
        (liftM p : StateT τ ProbComp α) := fun p => by
    rw [simulateQ_liftTarget]
    exact congrArg liftM (simulateQ_ofLift_eq_self p)
  have h := congrArg (fun impl => (impl t).run h) (mapStateTBase_hybImpl prp prg
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp)) hlift ev lazy lvl b F)
  simp only [QueryImpl.mapStateTBase, StateT.run_mk, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self] at h
  exact h.symm

omit [SampleableType (X → R)] in
/-- Let the oracle `t` of the hybrid with the hook `ev` over `StateT τ ProbComp` run from `h` as the
oracle with the lifted hook `I ↦ I`. Then the flattened hybrid runs `t` from `(h, c)` as the hybrid
over `ProbComp` from `h`, and keeps `c`. -/
theorem flattenStateT_hybImpl_run_of_congr {τ : Type} (ev : X → StateT τ ProbComp X)
    (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (c : τ)
    (hc : (hybImpl prp prg ev lazy lvl b F t).run h =
      (hybImpl prp prg (fun x => liftM (pure x : ProbComp X)) lazy lvl b F t).run h) :
    ((hybImpl prp prg ev lazy lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure lazy lvl b F t).run h := by
  rw [QueryImpl.flattenStateT, StateT.run_mk]
  dsimp only
  rw [hc, hybImpl_liftM_run]
  simp only [liftM, StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map]

omit [SampleableType (X → R)] in
/-- Let the level at the clock of `h` not be `oracle`, and let the evaluator of `h` not be `oracle`
after the PRF entry. Then the flattened hybrid over `StateT τ ProbComp` runs every oracle from
`(h, c)` as the hybrid over `ProbComp` from `h`, and keeps `c`. -/
theorem flattenStateT_hybImpl_run_hookFree {τ : Type} (ev : X → StateT τ ProbComp X)
    (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (c : τ)
    (hl : lvl h.clock ≠ .oracle) (hm : h.game.prf = true → h.mode ≠ .oracle) :
    ((hybImpl prp prg ev lazy lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure lazy lvl b F t).run h :=
  flattenStateT_hybImpl_run_of_congr prp prg ev lazy lvl b F t h c
    (hybImpl_run_hook_congr prp prg b ev _ lazy lvl F t h hl hm)

omit [SampleableType (X → R)] in
/-- Let `t` be no attempt. Then the flattened hybrid over `StateT τ ProbComp` runs `t` from `(h, c)`
as the hybrid over `ProbComp` from `h`, and keeps `c`. -/
theorem flattenStateT_hybImpl_run_of_not_attempt {τ : Type} (ev : X → StateT τ ProbComp X)
    (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false) (h : HybState S X R) (c : τ) :
    ((hybImpl prp prg ev lazy lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure lazy lvl b F t).run h := by
  refine flattenStateT_hybImpl_run_of_congr prp prg ev lazy lvl b F t h c ?_
  obtain ⟨q, rfl⟩ | ⟨u, rfl⟩ := eq_unif_or_corr_of_not_attempt ht
  · rfl
  · rfl

omit [SampleableType (X → R)] in
/-- Let `outer` answer lifted `ProbComp` computations by their lift. Then running the PRF reduction
under `outer` draws `F` and runs the lazy hybrid over the base monad of `outer`, with the hook
`I ↦ outer(I)`. -/
theorem simulateQ_prfRed {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n]
    (outer : QueryImpl (PRFScheme.PRFOracleSpec X X) n)
    (hlift : ∀ {α : Type} (p : ProbComp α),
      simulateQ outer (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) α) = (liftM p : n α))
    [SampleableType (X → R)] (adversary : PPPAdversary S X R) :
    simulateQ outer (prfRed prp prg j b adversary) =
      (do
        let F ← (liftM ($ᵗ (X → R) : ProbComp (X → R)) : n (X → R))
        (simulateQ (hybImpl prp prg (fun x => simulateQ outer (PRFScheme.functionQuery x)) true
          (hybLevelAt j .oracle) b F) adversary).run' (HybState.init none)) := by
  simp only [prfRed, simulateQ_bind, hlift, QueryImpl.simulateQ_mapStateTBase_run',
    mapStateTBase_hybImpl prp prg outer hlift]

end PRFPRNGScheme
