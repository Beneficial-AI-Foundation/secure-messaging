/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Invariant

/-!
# The PRF reduction of the PRF-PRNG proof

This module defines the PRF reduction `prfRed`, a PRF adversary that runs a PRF-PRNG adversary on
a hybrid whose evaluator hook is the function oracle of the PRF game. It proves that a handler of
the PRF oracles moves into the evaluator hook, and that the hybrid oracles do not depend on the
evaluator hook in the states from which they do not call it.

**Setting.** `Π` is a PRP with key space `S` on the block space `X` (`prp`), and `G : X → S × R`
is a PRG (`prg`). The hybrid oracles `hybImpl`, the deferred hybrid, and the terms counted query,
clock, position, level, level function, PRF entry, cache miss, evaluator and evaluator hook are
those of `Security.Hybrids`.

- The *PRF reduction* `prfRed prp prg j b A`, for a PRF-PRNG adversary `A`, a world `b` and a
  position `j`, is a PRF adversary with a function oracle on `X`. It draws `F ←$ (X → R)` and runs
  `A` on the deferred hybrid in world `b` with level `oracle` at position `j`
  (`hybLevelAt j oracle`), with its function oracle as the evaluator hook.
- The hook is *live* at a hybrid state `h` if `prf` is set in `h`, which records that the PRF
  entry has occurred, and the evaluator of `h` is the evaluator hook
  (`h.game.prf = true ∧ h.mode = .hook`). The hook is *not live* at `h` in every other case
  (`h.game.prf = true → h.mode ≠ .hook`).
- A *handler* `outer : QueryImpl spec' n` answers the queries of a computation in a monad `n`.
  For a computation `c`, `outer(c)` is `c` with its queries answered by `outer`
  (`simulateQ outer c`). The handler `outer` *respects lifts* (hypothesis `hlift`) if it maps the
  lift of every computation `p : ProbComp α` to the lift of `p` into `n`.
- The *flattened hybrid*. Let the evaluator hook have a state of type `τ`:
  `ev : X → StateT τ ProbComp X`. The hybrid oracles then run in
  `StateT (HybState S X R) (StateT τ ProbComp)`. The flattened hybrid
  (`(hybImpl …).flattenStateT`) is the same oracles over `ProbComp` with the two states joined
  into one state `(h, c)`, where `h` is the hybrid state and `c : τ` is the state of the hook.

**Main results.**

- Let `outer` be a handler of the PRF oracles that respects lifts. Then `outer(prfRed)` draws
  `F ←$ (X → R)` and runs `A` on the deferred hybrid over `n` with level `oracle` at position `j`
  and with the evaluator hook `I ↦ outer(fn(I))`, where `fn` is the function oracle
  (`simulateQ_prfRed`, from `mapStateTBase_hybImpl`).
- Let `t` be a query and `(h, c)` a state of the flattened hybrid. Assume that `t` is not a counted
  query, or that the level at the clock of `h` is not `oracle` and the hook is not live at `h`. Then
  the flattened hybrid runs `t` from `(h, c)` as the hybrid over `ProbComp` with the hook `I ↦ I`
  runs `t` from `h`, and keeps `c` (`flattenStateT_hybImpl_run_of_not_countedQuery`,
  `flattenStateT_hybImpl_run_hookFree`).

`Reduction.PRFReal` and `Reduction.PRFIdeal` apply these results to the real and the ideal PRF
experiment of `prfRed`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  [SampleableType (X → R)] (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-- The *PRF reduction* for the world `b` and the position `j`, a PRF adversary with a function
oracle on `X`. It draws `F ←$ (X → R)` and runs the adversary on the deferred hybrid with level
`oracle` at position `j`, with its function oracle as the evaluator hook. The hybrid starts from
the initial state whose current state is not drawn. `prfRedLazy` is the same adversary with a
lazy random function `F`. -/
def prfRed (adversary : PPPAdversary S X R) : OracleComp (PRFScheme.PRFOracleSpec X X) Bool := do
  let F ← (liftM ($ᵗ (X → R) : ProbComp (X → R)) :
    OracleComp (PRFScheme.PRFOracleSpec X X) (X → R))
  (simulateQ (hybImpl prp prg PRFScheme.functionQuery true (hybLevelAt j .oracle) b F)
    adversary).run' (HybState.init none)

/-! ## Steps that do not call the evaluator hook -/

section HookFree

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `ℓ` be a level other than `oracle`. Then the update at level `ℓ` is the same computation
for every two evaluator hooks `ev₁` and `ev₂`. -/
private theorem hybUp_hook_congr (ev₁ ev₂ : X → m X) (defer : Bool) {ℓ : UpLevel S R}
    (hℓ : ℓ ≠ .oracle) (σ : Option S) (i : Option X) :
    hybUp prp prg ev₁ defer ℓ σ i = hybUp prp prg ev₂ defer ℓ σ i := by
  cases ℓ <;> first | rfl | exact absurd rfl hℓ

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `mode` be an evaluator other than the evaluator hook. Then the cache miss with the
evaluator `mode` is the same computation for every two evaluator hooks `ev₁` and `ev₂`. -/
private theorem hybUpMiss_hook_congr (ev₁ ev₂ : X → m X) (ℓ : UpLevel S R) {mode : EvalMode}
    (hm : mode ≠ .hook) (σ : Option S) (i : X) :
    hybUpMiss prp prg ev₁ ℓ mode σ i = hybUpMiss prp prg ev₂ ℓ mode σ i := by
  cases ℓ <;> cases mode <;> first | rfl | exact absurd rfl hm

omit [SampleableType (X → R)] in
/-- Let `h` be a hybrid state. Let the level at the clock of `h` not be `oracle`, and let the hook
not be live at `h`. Then every oracle of the hybrid runs from `h` in the same way for every two
evaluator hooks `ev₁` and `ev₂`. -/
private theorem hybImpl_run_hook_congr (ev₁ ev₂ : X → m X) (defer : Bool) (lvl : ℕ → UpLevel S R)
    (F : X → R) (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (hl : lvl h.clock ≠ .oracle) (hm : h.game.prf = true → h.mode ≠ .hook) :
    (hybImpl prp prg ev₁ defer lvl b F t).run h = (hybImpl prp prg ev₂ defer lvl b F t).run h := by
  have hl' : ∀ c : Bool, (if c = true then UpLevel.real else lvl h.clock) ≠ .oracle := by
    intro c
    cases c
    · exact hl
    · simp only [↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  rcases t with ((((q | i) | i) | i) | u)
  · rfl
  · change (hybProcess prp prg ev₁ defer lvl i).run h = (hybProcess prp prg ev₂ defer lvl i).run h
    rw [hybProcess_run, hybProcess_run]
    simp only [hybUp_hook_congr prp prg ev₁ ev₂ defer (hl' (i.isSome && h.game.corr))]
  · change (hybChallPrf prp prg ev₁ lvl b F i).run h = (hybChallPrf prp prg ev₂ lvl b F i).run h
    have hm' : (if h.game.prf = true then h.mode else (lvl h.clock).entryMode) ≠ .hook := by
      by_cases hp : h.game.prf = true
      · simp only [hp, ↓reduceIte]
        exact hm hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases hlv : lvl h.clock <;> simp only [UpLevel.entryMode, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact absurd hlv hl
    rw [hybChallPrf_run, hybChallPrf_run]
    simp only [hybUpMiss_hook_congr prp prg ev₁ ev₂ _ hm']
  · change (hybChallPrng prp prg ev₁ defer lvl b i).run h =
      (hybChallPrng prp prg ev₂ defer lvl b i).run h
    rw [hybChallPrng_run, hybChallPrng_run]
    simp only [hybUp_hook_congr prp prg ev₁ ev₂ defer hl]
  · rfl

end HookFree

/-! ## A handler that respects lifts moves into the evaluator hook -/

section RespectsLifts

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n]
  (outer : QueryImpl spec' n)
  (hlift : ∀ {α : Type} (p : ProbComp α),
    simulateQ outer (liftM p : OracleComp spec' α) = (liftM p : n α))
include hlift

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `outer` be a handler that respects lifts. Then `outer` maps the update with the evaluator
hook `ev` to the update with the evaluator hook `I ↦ outer(ev(I))`. -/
private theorem simulateQ_hybUp (ev : X → OracleComp spec' X) (defer : Bool)
    (ℓ : UpLevel S R) (σ : Option S) (i : Option X) :
    simulateQ outer (hybUp prp prg ev defer ℓ σ i) =
      hybUp prp prg (fun x => simulateQ outer (ev x)) defer ℓ σ i := by
  cases ℓ with
  | oracle => cases i with
    | none => exact hlift _
    | some x => simp only [hybUp, simulateQ_map]
  | given y => simp only [hybUp, simulateQ_pure]
  | _ => exact hlift _

omit [DecidableEq X] [SampleableType (X → R)] in
/-- Let `outer` be a handler that respects lifts. Then `outer` maps the cache miss with the
evaluator hook `ev` to the cache miss with the evaluator hook `I ↦ outer(ev(I))`. -/
private theorem simulateQ_hybUpMiss (ev : X → OracleComp spec' X)
    (ℓ : UpLevel S R) (mode : EvalMode) (σ : Option S) (i : X) :
    simulateQ outer (hybUpMiss prp prg ev ℓ mode σ i) =
      hybUpMiss prp prg (fun x => simulateQ outer (ev x)) ℓ mode σ i := by
  cases ℓ <;> cases mode <;>
    first
    | exact hlift _
    | simp only [hybUpMiss, simulateQ_map, simulateQ_pure]

omit [SampleableType (X → R)] in
/-- Let `outer` be a handler into a monad `n` that respects lifts, and let `ev` be an evaluator
hook over `OracleComp spec'`. Then the hybrid oracles with the hook `ev`, with `outer` applied to
the run of each oracle (`outer.mapStateTBase`), are the hybrid oracles over `n` with the evaluator
hook `I ↦ outer(ev(I))`. -/
theorem mapStateTBase_hybImpl (ev : X → OracleComp spec' X) (defer : Bool)
    (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R) :
    outer.mapStateTBase (hybImpl prp prg ev defer lvl b F) =
      hybImpl prp prg (fun x => simulateQ outer (ev x)) defer lvl b F := by
  funext t
  refine StateT.ext fun h => ?_
  rw [QueryImpl.mapStateTBase, StateT.run_mk]
  rcases t with ((((q | i) | i) | i) | u)
  · change simulateQ outer ((hybUnif q : StateT (HybState S X R) _ _).run h) =
      (hybUnif q : StateT (HybState S X R) n _).run h
    simp only [hybUnif_run, simulateQ_map]
    rw [hlift]
  · change simulateQ outer ((hybProcess prp prg ev defer lvl i).run h) =
      (hybProcess prp prg _ defer lvl i).run h
    rw [hybProcess_run, hybProcess_run]
    split_ifs <;> simp only [simulateQ_bind, simulateQ_pure,
      simulateQ_hybUp prp prg outer hlift]
  · change simulateQ outer ((hybChallPrf prp prg ev lvl b F i).run h) =
      (hybChallPrf prp prg _ lvl b F i).run h
    rw [hybChallPrf_run, hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, simulateQ_pure]
    · cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_pure, simulateQ_hybUpMiss prp prg outer hlift]
  · change simulateQ outer ((hybChallPrng prp prg ev defer lvl b i).run h) =
      (hybChallPrng prp prg _ defer lvl b i).run h
    rw [hybChallPrng_run, hybChallPrng_run]
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte, simulateQ_pure]
    · cases b <;> simp only [hc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte,
        simulateQ_hybUp prp prg outer hlift, hlift, pure_bind]
  · change simulateQ outer ((hybCorr () : StateT (HybState S X R) _ _).run h) =
      (hybCorr () : StateT (HybState S X R) n _).run h
    rw [hybCorr_run, hybCorr_run]
    split_ifs
    · simp only [simulateQ_pure]
    · simp only [simulateQ_bind, simulateQ_pure, hlift]

end RespectsLifts

/-! ## The flattened hybrid -/

omit [SampleableType (X → R)] in
/-- Let `ev` be an evaluator hook over `ProbComp`. Then every oracle of the hybrid over
`StateT τ ProbComp` with the lift of `ev` as the evaluator hook runs from `h` as the lift of the
same oracle of the hybrid over `ProbComp` with the hook `ev`. -/
private theorem hybImpl_liftM_run {τ : Type} (ev : X → ProbComp X) (defer : Bool)
    (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R) (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) :
    (hybImpl (m := StateT τ ProbComp) prp prg (fun x => liftM (ev x)) defer lvl b F t).run h =
      liftM ((hybImpl prp prg ev defer lvl b F t).run h) := by
  have hlift : ∀ {α : Type} (p : ProbComp α),
      simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp)) (liftM p) =
        (liftM p : StateT τ ProbComp α) := fun p => by
    rw [simulateQ_liftTarget]
    exact congrArg liftM (simulateQ_ofLift_eq_self p)
  have h := congrArg (fun impl => (impl t).run h) (mapStateTBase_hybImpl prp prg
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp)) hlift ev defer lvl b F)
  simp only [QueryImpl.mapStateTBase, StateT.run_mk, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self] at h
  exact h.symm

omit [SampleableType (X → R)] in
/-- Let `ev` be an evaluator hook over `StateT τ ProbComp`, `t` a query, `h` a hybrid state and
`c : τ`. Assume that the oracle `t` of the hybrid with the hook `ev` runs from `h` as the oracle
`t` of the hybrid with the lifted hook `I ↦ I`. Then the flattened hybrid with `ev` runs `t` from
`(h, c)` as the hybrid over `ProbComp` with the hook `I ↦ I` runs `t` from `h`, and keeps `c`. -/
private theorem flattenStateT_hybImpl_run_of_congr {τ : Type} (ev : X → StateT τ ProbComp X)
    (defer : Bool) (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (c : τ)
    (hc : (hybImpl prp prg ev defer lvl b F t).run h =
      (hybImpl prp prg (fun x => liftM (pure x : ProbComp X)) defer lvl b F t).run h) :
    ((hybImpl prp prg ev defer lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure defer lvl b F t).run h := by
  rw [QueryImpl.flattenStateT, StateT.run_mk]
  dsimp only
  rw [hc, hybImpl_liftM_run]
  simp only [liftM, StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map]

omit [SampleableType (X → R)] in
/-- Let `ev` be an evaluator hook over `StateT τ ProbComp`, `h` a hybrid state and `c : τ`. Let the
level at the clock of `h` not be `oracle`, and let the hook not be live at `h`. Then the flattened
hybrid with `ev` runs every oracle `t` from `(h, c)` as the hybrid over `ProbComp` with the hook
`I ↦ I` runs `t` from `h`, and keeps `c`. -/
theorem flattenStateT_hybImpl_run_hookFree {τ : Type} (ev : X → StateT τ ProbComp X)
    (defer : Bool) (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (c : τ)
    (hl : lvl h.clock ≠ .oracle) (hm : h.game.prf = true → h.mode ≠ .hook) :
    ((hybImpl prp prg ev defer lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure defer lvl b F t).run h :=
  flattenStateT_hybImpl_run_of_congr prp prg ev defer lvl b F t h c
    (hybImpl_run_hook_congr prp prg b ev _ defer lvl F t h hl hm)

omit [SampleableType (X → R)] in
/-- Let `ev` be an evaluator hook over `StateT τ ProbComp`, and let `t` be a query that is not
counted. Then the flattened hybrid with `ev` runs `t` from `(h, c)` as the hybrid over `ProbComp`
with the hook `I ↦ I` runs `t` from `h`, and keeps `c`. -/
theorem flattenStateT_hybImpl_run_of_not_countedQuery {τ : Type} (ev : X → StateT τ ProbComp X)
    (defer : Bool) (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isCountedQuery t = false) (h : HybState S X R)
    (c : τ) :
    ((hybImpl prp prg ev defer lvl b F).flattenStateT t).run (h, c) =
      (fun z => (z.1, (z.2, c))) <$> (hybImpl prp prg pure defer lvl b F t).run h := by
  refine flattenStateT_hybImpl_run_of_congr prp prg ev defer lvl b F t h c ?_
  obtain ⟨q, rfl⟩ | rfl := eq_unif_or_corr_of_not_countedQuery ht
  · rfl
  · rfl

/-! ## The PRF reduction under a handler -/

omit [SampleableType (X → R)] in
/-- Let `outer` be a handler of the PRF oracles into a lawful monad `n` that respects lifts, and
let `A` be a PRF-PRNG adversary. Then `outer(prfRed prp prg j b A)` draws `F ←$ (X → R)` and runs
`A` on the deferred hybrid over `n` with level `oracle` at position `j` and with the evaluator
hook `I ↦ outer(fn(I))`, where `fn` is the function oracle. The hybrid starts from the initial
state whose current state is not drawn. -/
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
