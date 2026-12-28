/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Hybrids
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# The first hybrid of the PRF-PRNG proof

This module proves that the hybrid `H_0` of the security proof of `fromPRPPRG prp prg` has the
output distribution of the PRF-PRNG game `Exp_b`. Its first part is about the game of every
PRF-PRNG scheme.

**Setting.**

- The *game* `Exp_b` is the PRF-PRNG game of [ACD19, Figure 7] (`pppExp`,
  `SecureMessaging.PRFPRNG.Defs`). Its oracles (`pppSecurityImpl`) are `process`, `chall-prng`,
  `chall-prf`, `corr` and the uniform oracle. A *game state* (`GameState`) holds the state `σ`
  and the flags `corr`, `prf` and `prng`. The *world* `b` is the challenge bit.
- The *guard-first variant* `chall-prng'` of `chall-prng` (`oracleChallPrngGuardFirst`) tests its
  guard before it draws the input of a call on `⊥`. The oracle `chall-prng` draws the input
  first, and a refused `chall-prng(⊥)` discards the input. `pppSecurityImplGuardFirst` is the
  oracles of the game with `chall-prng'` in place of `chall-prng`.
- `Π` (`prp`), `G` (`prg`), the rules, the eager hybrid and the hybrid `H_j` (`hybGame`) are
  those of `Security.Hybrids`. `H_0` is the eager hybrid with rule `real` at every position.
- `hybToGame` maps a hybrid state to its game state: it drops the query counter, the cache-miss mode
  and the cache.

**Main results.** Let `A` be a PRF-PRNG adversary and `b` a world.

- The runs of `A` with the oracles of the game and with `pppSecurityImplGuardFirst`, from the
  same game state, have the same distribution of output and final state
  (`simulateQ_pppSecurityImpl_run_evalDistEq`). This result holds for every PRF-PRNG scheme.
- Every oracle of the eager hybrid with rule `real` at every position, followed by `hybToGame`,
  has the distribution of `hybToGame` followed by the oracle of `pppSecurityImplGuardFirst`
  (`hybImpl_real_step`). The states that this hybrid reaches satisfy `HybState.RuleRealInv`.
- `H_0` in world `b` and `Exp_b(A)` of `fromPRPPRG prp prg` have the same output distribution
  (`hybGame_zero_evalDistEq`).

`SecureMessaging.PRFPRNG.FromPRPPRG.Security` starts the chain of hybrids of each world from
`hybGame_zero_evalDistEq`.

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — Figure 7.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {K Sigma I R : Type}

/-! ## One-step equations of the oracles of the game -/

/-- Let `s` be a game state. Then `process(I)` from `s` refuses and keeps `s` if `prf`.
Otherwise, if `I = ⊥`, it draws a uniform input `I` and clears `corr`. It returns `R` and moves to
`σ'`, where `(σ', R) = P-Up(σ, I)`. -/
private theorem oracleProcess_run [SampleableType I] (ppp : PRFPRNGScheme K Sigma I R)
    (i : Option I) (s : GameState Sigma I R) :
    (oracleProcess ppp i).run s =
      if s.prf then pure (none, s) else
        (fun x => (some (ppp.up s.σ x).2,
          { s with σ := (ppp.up s.σ x).1, corr := i.isSome && s.corr })) <$>
          i.elim ($ᵗ I) pure := by
  cases h : s.prf <;> cases i
  · simp only [oracleProcess, sampleIfNecessary, bind_pure_comp, bind_assoc, bind_map_left,
      StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ↓reduceIte,
      StateT.run_monadLift, monadLift_self, StateT.run_modify, StateT.run_map, StateT.run_set,
      map_pure, Functor.map_map, Option.isSome_none, Bool.false_and, Option.elim_none]
  · simp only [oracleProcess, sampleIfNecessary, bind_pure_comp, pure_bind, StateT.run_bind,
      StateT.run_get, h, Bool.false_eq_true, ↓reduceIte, StateT.run_map, StateT.run_set, map_pure,
      Option.isSome_some, Bool.true_and, Option.elim_some]
  · simp only [oracleProcess, sampleIfNecessary, bind_pure_comp, bind_assoc, bind_map_left,
      StateT.run_bind, StateT.run_get, pure_bind, h, ↓reduceIte, StateT.run_pure]
  · simp only [oracleProcess, sampleIfNecessary, bind_pure_comp, pure_bind, StateT.run_bind,
      StateT.run_get, h, ↓reduceIte, StateT.run_pure]

/-- Let `s` be a game state. Then `chall-prf(I)` from `s` refuses and keeps `s` if `corr` or
`prng`. Otherwise it sets `prf`, keeps `σ` and returns `(σ', R)`, where `(σ', R') = P-Up(σ, I)`,
`R = R'` in world 0 and `R = F(I)` in world 1. -/
private theorem oracleChallPrf_run (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) (i : I)
    (s : GameState Sigma I R) :
    (oracleChallPrf b F ppp i).run s =
      if s.corr || s.prng then pure (none, s) else
        pure (some ((ppp.up s.σ i).1, if b then F i else (ppp.up s.σ i).2),
          { s with prf := true }) := by
  simp only [oracleChallPrf, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_pure]
  · simp only [bind_pure_comp, StateT.run_map, StateT.run_set, map_pure]
  · simp only [Prod.mk.eta, bind_pure_comp, StateT.run_map, StateT.run_set, map_pure]

/-- Let `s` be a game state. Then `corr` from `s` refuses and keeps `s` if `prf`. Otherwise it
returns `σ` and sets `corr`. -/
private theorem oracleCorr_run (s : GameState Sigma I R) :
    (oracleCorr Sigma I R ()).run s =
      if s.prf then pure (none, s) else pure (some s.σ, { s with corr := true }) := by
  simp only [oracleCorr, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_pure]
  · simp only [bind_pure_comp, StateT.run_map, StateT.run_set, map_pure]

/-! ## `chall-prng` with the guard first -/

/-- The *guard-first variant* `chall-prng'` of `chall-prng`: it tests the guard before
`sam-if-nec`, and a refused call draws nothing. `sam-if-nec(⊥)` clears `corr`. Thus the guard
`¬corr ∧ ¬prf` that `chall-prng` tests after `sam-if-nec(I)` is the guard `¬(I ≠ ⊥ ∧ corr) ∧ ¬prf`
before `sam-if-nec(I)`.
```text
chall-prng'(I):
  req ¬(I ≠ ⊥ and corr) and ¬prf
  I ← sam-if-nec(I)
  prng ← true
  (σ, R) ← P-Up(σ, I)
  if b = 1: R ←$ R
  return R
``` -/
def oracleChallPrngGuardFirst [SampleableType I] [SampleableType R] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (Option I →ₒ Option R) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    let s₀ ← get
    if (i.isSome && s₀.corr) || s₀.prf then return none
    let i ← sampleIfNecessary i
    let s ← get
    let (σ, r) := ppp.up s.σ i
    set ({ s with σ, prng := true } : GameState Sigma I R)
    if b then return some (← ($ᵗ R : ProbComp R)) else return some r

/-- The oracles of the PRF-PRNG game (`pppSecurityImpl`) with `chall-prng'`
(`oracleChallPrngGuardFirst`) in place of `chall-prng`. -/
def pppSecurityImplGuardFirst [SampleableType I] [SampleableType R]
    (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (pppSecuritySpec Sigma I R) (StateT (GameState Sigma I R) ProbComp) :=
  oracleUnif Sigma I R
    + oracleProcess ppp
    + oracleChallPrf b F ppp
    + oracleChallPrngGuardFirst b ppp
    + oracleCorr Sigma I R

/-- Let `s` be a game state. Then `chall-prng'(I)` from `s` refuses and keeps `s` if `I ≠ ⊥ ∧ corr`
or `prf`. Otherwise, if `I = ⊥`, it draws a uniform input `I`. It moves to `σ'`, sets `prng`,
clears `corr` and returns `R'`, where `(σ', R) = P-Up(σ, I)`, `R' = R` in world 0 and `R' ←$ R`
in world 1. -/
private theorem oracleChallPrngGuardFirst_run [SampleableType I] [SampleableType R] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) (i : Option I) (s : GameState Sigma I R) :
    (oracleChallPrngGuardFirst b ppp i).run s =
      if (i.isSome && s.corr) || s.prf then pure (none, s) else (do
        let x ← i.elim ($ᵗ I) pure
        let r ← if b then $ᵗ R else pure (ppp.up s.σ x).2
        pure (some r, { s with σ := (ppp.up s.σ x).1, corr := false, prng := true })) := by
  cases i <;> cases b <;> cases hp : s.prf <;> cases hc : s.corr <;>
    simp only [oracleChallPrngGuardFirst, sampleIfNecessary, hp, hc, Option.isSome_none,
      Option.isSome_some, Option.elim_none, Option.elim_some, Bool.false_and, Bool.true_and,
      Bool.and_true, Bool.and_false, Bool.and_self, Bool.false_or, Bool.or_false, Bool.or_true,
      Bool.or_self, Bool.or_eq_true, Bool.false_eq_true, or_self, or_false, or_true, ↓reduceIte,
      bind_pure_comp, bind_assoc, bind_map_left, pure_bind, map_pure, Functor.map_map,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_map, StateT.run_pure,
      StateT.run_modify, StateT.run_monadLift, monadLift_self]

/-- Let `s` be a game state. Then `chall-prng(I)` and `chall-prng'(I)` from `s` have the same
distribution of answer and next state. -/
private theorem oracleChallPrng_run_evalDistEq [SampleableType I] [SampleableType R] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) (i : Option I) (s : GameState Sigma I R) :
    (oracleChallPrng b ppp i).run s =ᵈ (oracleChallPrngGuardFirst b ppp i).run s := by
  cases i <;> cases b <;> cases hp : s.prf <;> cases hc : s.corr <;>
    simp only [oracleChallPrng, oracleChallPrngGuardFirst, sampleIfNecessary, hp, hc,
      Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and, Bool.false_or,
      Bool.or_eq_true, Bool.false_eq_true, false_or, or_self, or_false, or_true, ↓reduceIte,
      bind_pure_comp, bind_assoc, bind_map_left, pure_bind, map_pure, Functor.map_map,
      LawfulMonadStateOf.get_bind_get_bind, StateT.run_bind, StateT.run_get, StateT.run_set,
      StateT.run_map, StateT.run_pure, StateT.run_modify, StateT.run_monadLift, monadLift_self,
      EvalDistEq.refl] <;>
    let : MeasurableSpace (Option R × GameState Sigma I R) := ⊤ <;>
    exact .of_evalDist_eq (by rw [OracleComp.evalDist_map_const, evalDist_pure])

/-- Let `s` be a game state and `t` a query. Then `pppSecurityImpl` and
`pppSecurityImplGuardFirst` answer `t` from `s` with the same distribution of answer and next
state. -/
private theorem pppSecurityImpl_run_evalDistEq [SampleableType I] [SampleableType R] (b : Bool)
    (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) (t : (pppSecuritySpec Sigma I R).Domain)
    (s : GameState Sigma I R) :
    (pppSecurityImpl b F ppp t).run s =ᵈ (pppSecurityImplGuardFirst b F ppp t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact .rfl
  · exact .rfl
  · exact .rfl
  · exact oracleChallPrng_run_evalDistEq b ppp i s
  · exact .rfl

/-- Let `A` be an oracle computation and `s` a game state. Then the runs of `A` from `s` with
`pppSecurityImpl` and with `pppSecurityImplGuardFirst` have the same distribution of output and
final state. -/
private theorem simulateQ_pppSecurityImpl_run_evalDistEq [SampleableType I] [SampleableType R]
    {α : Type} (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R)
    (A : OracleComp (pppSecuritySpec Sigma I R) α) (s : GameState Sigma I R) :
    (simulateQ (pppSecurityImpl b F ppp) A).run s =ᵈ
      (simulateQ (pppSecurityImplGuardFirst b F ppp) A).run s :=
  evalDistEq_simulateQ_run _ _ (pppSecurityImpl_run_evalDistEq b F ppp) A s

end PRFPRNGScheme

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R]

/-! ## `H_0` has the output distribution of the game -/

section GameEquivalence

variable [DecidableEq X]

/-- The game state with the state `σ` and the flags `corr`, `prf` and `prng` of the hybrid state
`h`. -/
def HybState.toGame (h : HybState S X R) (σ : S) : GameState S X R :=
  { σ, corr := h.game.corr, prf := h.game.prf, prng := h.game.prng }

/-- The game state of a hybrid state `h`: `h.toGame σ` for the state `σ` of `h`, which is drawn
uniformly if `h` has not drawn it yet. -/
def hybToGame (h : HybState S X R) : ProbComp (GameState S X R) :=
  h.toGame <$> drawState h.game.σ

/-- The invariant of the eager hybrid with rule `real` at every position: `σ` is drawn, the
cache-miss mode is `Π_σ` (`perm`), and if the cache holds a pair `p` at `I`, then `prf` holds and
`p = G(Π_σ(I))`. -/
def HybState.RuleRealInv (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (h : HybState S X R) :
    Prop :=
  ∃ σ, h.game.σ = some σ ∧ h.mode = .perm ∧
    ∀ i p, h.cache i = some p → h.game.prf = true ∧ p = prg.gen (prp.perm σ i)

variable (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → ProbComp X)
  {rules : ℕ → UpdateRule S R}

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the hybrid state `h` hold the drawn state `σ`. Then `hybToGame h` returns `h.toGame σ`. -/
private theorem hybToGame_of_eq {σ : S} {h : HybState S X R} (hh : h.game.σ = some σ) :
    hybToGame h = pure (h.toGame σ) := by
  simp only [hybToGame, hh, drawState, Option.elim_some, map_pure]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` satisfy `RuleRealInv`. Then the uniform oracle of the hybrid from `h` followed by
`hybToGame` has the distribution of `hybToGame h` followed by the uniform oracle of the game. -/
private theorem hybUnif_real_step (n : ℕ) (h : HybState S X R) (hinv : h.RuleRealInv prp prg) :
    (hybUnif n : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleUnif S X R n).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleUnif, ToVCVio.unifLiftStateT,
    ToVCVio.liftTarget_unif_run]
  simp only [hybUnif_run, QueryImpl.ofLift_apply, monadLift_self, bind_pure_comp,
    bind_map_left, hybToGame_of_eq hσ, map_pure, EvalDistEq.refl]

omit [DecidableEq X] in
/-- Let `rules` be `real` at every position and `h` satisfy `RuleRealInv`. Then `process(I)` of the
eager hybrid from `h` followed by `hybToGame` has the distribution of `hybToGame h` followed by
`process(I)` of the game of `fromPRPPRG prp prg`. -/
private theorem hybProcess_real_step (hlvl : ∀ k, rules k = .real) (i : Option X)
    (h : HybState S X R)
    (hinv : h.RuleRealInv prp prg) :
    (hybProcess prp prg evalSeed false rules i).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleProcess (fromPRPPRG prp prg) i).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleProcess_run, hybProcess_run]
  cases hp : h.game.prf <;> cases i <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hybUp, Option.isSome_none, Bool.false_and, hlvl,
        drawState, hσ, Option.elim_some, Option.elim_none, prgUp, bind_pure_comp, pure_bind,
        monadLift_self, hp, HybState.tick, Functor.map_map, bind_map_left, Option.some.injEq,
        hybToGame_of_eq, HybState.toGame, map_pure, fromPRPPRG, EvalDistEq.refl, Option.isSome_some,
        Bool.true_and, ite_self]

omit [DecidableEq X] in
/-- Let `rules` be `real` at every position and `h` satisfy `RuleRealInv`. Then `chall-prng(I)` of
the eager hybrid from `h` followed by `hybToGame` has the distribution of `hybToGame h` followed by
the guard-first variant `chall-prng'(I)` for `fromPRPPRG prp prg`. -/
private theorem hybChallPrng_real_step (hlvl : ∀ k, rules k = .real) (b : Bool) (i : Option X)
    (h : HybState S X R) (hinv : h.RuleRealInv prp prg) :
    (hybChallPrng prp prg evalSeed false rules b i).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleChallPrngGuardFirst b (fromPRPPRG prp prg) i).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleChallPrngGuardFirst_run, hybChallPrng_run]
  cases hp : h.game.prf <;> cases hc : h.game.corr <;> cases i <;> cases b <;>
    simp only [Option.isSome_none, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hybUp, hlvl, drawState, hσ, Option.elim_some, Option.elim_none, prgUp,
        bind_pure_comp, pure_bind, monadLift_self, hp, HybState.tick, map_pure, Functor.map_map,
        bind_map_left, Option.some.injEq, hybToGame_of_eq, HybState.toGame, hc, fromPRPPRG,
        EvalDistEq.refl, bind_assoc, Option.isSome_some, Bool.and_false, Bool.and_true,
        Bool.or_false, Bool.or_true]

/-- Let `rules` be `real` at every position and `h` satisfy `RuleRealInv`. Then `chall-prf(I)` of
the hybrid from `h` followed by `hybToGame` has the distribution of `hybToGame h` followed by
`chall-prf(I)` of the game of `fromPRPPRG prp prg`. -/
private theorem hybChallPrf_real_step (hlvl : ∀ k, rules k = .real) (b : Bool) (F : X → R) (i : X)
    (h : HybState S X R) (hinv : h.RuleRealInv prp prg) :
    (hybChallPrf prp prg evalSeed rules b F i).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleChallPrf b F (fromPRPPRG prp prg) i).run g := by
  obtain ⟨σ, hσ, hei, hcache⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleChallPrf_run, hybChallPrf_run]
  cases hk : h.cache i with
  | some p =>
    obtain ⟨-, rfl⟩ := hcache i p hk
    cases hp : h.game.prf <;> cases hc : (h.game.corr || h.game.prng) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hσ, HybState.tick, hei, bind_pure_comp, pure_bind,
          Option.some.injEq, hybToGame_of_eq, HybState.toGame, map_pure, hp, hc, fromPRPPRG,
          EvalDistEq.refl]
  | none =>
    cases hp : h.game.prf <;> cases hc : (h.game.corr || h.game.prng) <;>
      simp only
          [Bool.false_eq_true, ↓reduceIte, hybUpMiss, hlvl, UpdateRule.entryMode, drawState, hσ,
          Option.elim_some, map_pure, monadLift_self, HybState.tick, hei, bind_pure_comp, pure_bind,
          Option.some.injEq, hybToGame_of_eq, HybState.toGame, hp, hc, fromPRPPRG, EvalDistEq.refl]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` satisfy `RuleRealInv`. Then `corr` of the hybrid from `h` followed by `hybToGame` has
the distribution of `hybToGame h` followed by `corr` of the game. -/
private theorem hybCorr_real_step (h : HybState S X R) (hinv : h.RuleRealInv prp prg) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleCorr S X R ()).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleCorr_run, hybCorr_run]
  cases hp : h.game.prf <;>
    simp only [Bool.false_eq_true, ↓reduceIte, drawState, hσ, Option.elim_some, monadLift_self, hp,
        bind_pure_comp, map_pure, pure_bind, Option.some.injEq, hybToGame_of_eq, HybState.toGame,
        EvalDistEq.refl]

/-- Let `rules` be `real` at every position. Then every oracle of the eager hybrid preserves
`RuleRealInv`. -/
private theorem hybImpl_real_preservesInv (hlvl : ∀ k, rules k = .real) (b : Bool) (F : X → R) :
    QueryImpl.PreservesInv (hybImpl prp prg evalSeed false rules b F)
        (HybState.RuleRealInv prp prg) := by
  intro t h hinv z hz
  obtain ⟨σ, hσ, hei, hcache⟩ := hinv
  obtain ⟨⟨σ', c, pf, pg⟩, qc, ei, cache⟩ := h
  simp only at hσ hei hcache
  subst hσ hei
  rcases t with ((((n | i) | i) | i) | u)
  · change z ∈ support ((hybUnif n : StateT (HybState S X R) ProbComp _).run _) at hz
    simp only [hybUnif_run, monadLift_self, MonadAttach.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact ⟨σ, rfl, rfl, hcache⟩
  · change z ∈ support ((hybProcess prp prg evalSeed false rules i).run _) at hz
    rw [hybProcess_run] at hz
    cases pf <;> cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, hybUp,
        Option.isSome_none, Bool.false_and, hlvl, drawState, Option.elim_some, Option.elim_none,
        prgUp, bind_pure_comp, pure_bind, monadLift_self, HybState.tick, Functor.map_map,
        MonadAttach.support_map, support_uniformSample, Set.image_univ, Option.isSome_some,
        Bool.true_and, ite_self, map_pure, MonadAttach.support_pure] at hz <;>
      obtain ⟨x, rfl⟩ := hz
    all_goals exact ⟨_, rfl, rfl, fun i p hk => by simpa using hcache i p hk⟩
  · change z ∈ support ((hybChallPrf prp prg evalSeed rules b F i).run _) at hz
    rw [hybChallPrf_run] at hz
    cases hk : cache i <;> cases pf <;> cases hc : (c || pg) <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, hybUpMiss, hlvl, UpdateRule.entryMode,
          drawState, Option.elim_some, map_pure, monadLift_self, HybState.tick, bind_pure_comp,
          MonadAttach.support_pure] at hz <;>
      obtain ⟨x, rfl⟩ := hz
    all_goals
      refine ⟨_, rfl, rfl, fun j p hj => ?_⟩
      simp only [Function.update_apply] at hj
      try split_ifs at hj with hji
      all_goals
        first
        | simpa using hcache j p hj
        | (subst hji; simp only [Option.some.injEq] at hj; simp only [← hj, and_self])
  · change z ∈ support ((hybChallPrng prp prg evalSeed false rules b i).run _) at hz
    rw [hybChallPrng_run] at hz
    cases pf <;> cases c <;> cases i <;> cases b <;>
      simp only [Option.isSome_none, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hybUp, hlvl, drawState, Option.elim_some, Option.elim_none, prgUp, bind_pure_comp,
          pure_bind, monadLift_self, HybState.tick, map_pure, Functor.map_map,
          MonadAttach.support_map, support_uniformSample, Set.image_univ, bind_map_left,
          MonadAttach.support_bind, Set.mem_univ, Set.iUnion_true, Option.isSome_some,
          Bool.and_false, MonadAttach.support_pure, Bool.and_true, Bool.or_false,
          Bool.or_true] at hz <;>
      obtain ⟨_, ⟨x, rfl⟩, y, rfl⟩ := hz
    all_goals exact ⟨_, rfl, rfl, fun i p hk => by simpa using hcache i p hk⟩
  · change z ∈ support ((hybCorr () : StateT (HybState S X R) ProbComp _).run _) at hz
    rw [hybCorr_run] at hz
    cases pf <;> simp only [Bool.false_eq_true, ↓reduceIte, drawState, Option.elim_some,
        monadLift_self, bind_pure_comp, map_pure, MonadAttach.support_pure] at hz <;> subst hz
    all_goals exact ⟨_, rfl, rfl, fun i p hk => by simpa using hcache i p hk⟩

/-- Let `rules` be `real` at every position and `h` satisfy `RuleRealInv`. Then every oracle of the
eager hybrid from `h` followed by `hybToGame` has the distribution of `hybToGame h` followed by
the same oracle of `pppSecurityImplGuardFirst` for `fromPRPPRG prp prg`. -/
private theorem hybImpl_real_step (hlvl : ∀ k, rules k = .real) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (hinv : h.RuleRealInv prp prg) :
    (hybImpl prp prg evalSeed false rules b F t).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg) t).run g := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact hybUnif_real_step prp prg n h hinv
  · exact hybProcess_real_step prp prg evalSeed hlvl i h hinv
  · exact hybChallPrf_real_step prp prg evalSeed hlvl b F i h hinv
  · exact hybChallPrng_real_step prp prg evalSeed hlvl b i h hinv
  · exact hybCorr_real_step prp prg h hinv

/-- Let `rules` be `real` at every position, let `A` be a PRF-PRNG adversary and `k` a key. Then
the run of `A` in the eager hybrid from the initial state with `σ = k` and the run of `A` with
`pppSecurityImplGuardFirst` for `fromPRPPRG prp prg` from the initial game state of `k` have the
same output distribution. -/
private theorem simulateQ_hybImpl_real_run'_evalDistEq (hlvl : ∀ k, rules k = .real) (b : Bool)
    (F : X → R) (adversary : PPPAdversary S X R) (k : S) :
    (simulateQ (hybImpl prp prg evalSeed false rules b F) adversary).run'
    (HybState.init (some k)) =ᵈ
      (simulateQ (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg)) adversary).run'
        (initGameState k) := by
  have hinit : (HybState.init (some k) : HybState S X R).RuleRealInv prp prg :=
    ⟨k, rfl, rfl, fun _ _ h => by simp only [HybState.init, reduceCtorEq] at h⟩
  refine (simulateQ_run'_evalDistEq_of_intertwine (hybImpl prp prg evalSeed false rules b F)
    (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg)) hybToGame (HybState.RuleRealInv prp prg)
    (hybImpl_real_preservesInv prp prg evalSeed hlvl b F)
    (hybImpl_real_step prp prg evalSeed hlvl b F)
    adversary _ hinit).trans ?_
  rw [hybToGame_of_eq rfl, pure_bind]
  exact EvalDistEq.refl _

/-- **`H_0` is the game.** Let `Π` be a PRP on `X` with the key space `S` (`prp`), let
`G : X → S × R` be a PRG (`prg`), let `A` be a PRF-PRNG adversary and `b` a world. Then the hybrid
`H_0` in world `b` (`hybGame prp prg 0 b A`) and the game `Exp_b(A)` of `fromPRPPRG prp prg` have
the same output distribution. -/
theorem hybGame_zero_evalDistEq [SampleableType (X → R)] (b : Bool)
    (adversary : PPPAdversary S X R) :
    hybGame prp prg 0 b adversary =ᵈ pppExp b (fromPRPPRG prp prg) adversary := by
  have hlvl : ∀ k, (hybRule 0 k : UpdateRule S R) = .real := fun k => by
    simp only [hybRule, Nat.not_lt_zero, ↓reduceIte]
  simp only [hybGame, hybExp, pppExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun F => ?_
  refine (simulateQ_hybImpl_real_run'_evalDistEq prp prg pure hlvl b F adversary k).trans ?_
  exact ((simulateQ_pppSecurityImpl_run_evalDistEq b F (fromPRPPRG prp prg) adversary
      (initGameState k)).map Prod.fst).symm

end GameEquivalence

end PRFPRNGScheme
