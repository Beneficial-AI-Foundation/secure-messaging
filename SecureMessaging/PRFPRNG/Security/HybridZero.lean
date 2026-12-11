/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.Hybrids
public import ToVCVio.OracleComp.SimSemantics.StateT.Intertwine

/-!
# PRF-PRNG security of `fromPRPPRG` — `H_0` is the game

The hybrid `H_0` (`hybGame prp prg 0 b`) has the output distribution of the game `Exp_b` of
`fromPRPPRG prp prg` (`hybGame_zero_evalDistEq`).

At level `real` everywhere, the eager hybrid keeps `σ` drawn, never switches the evaluator, and
caches `G(Π_σ(I))` for each cache miss after the PRF entry (`HybState.RealInv`). The map
`hybToGame` drops the clock, the evaluator and the cache from a hybrid state. Each oracle of the
hybrid commutes with this map and the oracle of `pppSecurityImplGuardFirst`
(`hybImpl_real_step`). Fact D (`simulateQ_pppSecurityImpl_run_evalDistEq`) replaces
`pppSecurityImplGuardFirst` with the game.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R]

/-! ## `H_0` is the game -/

section HybridZero

variable [DecidableEq X]

/-- The game state with current state `σ` and the flags of the hybrid state `h`. -/
def HybState.toGame (h : HybState S X R) (σ : S) : GameState S X R :=
  { σ, corr := h.game.corr, prf := h.game.prf, prng := h.game.prng }

/-- The game state of a hybrid state `h`, with `σ` drawn if it is not drawn yet. -/
def hybToGame (h : HybState S X R) : ProbComp (GameState S X R) :=
  h.toGame <$> drawState h.game.σ

/-- The invariant of a hybrid at level `real` everywhere: `σ` is drawn, the evaluator is `Π_σ`,
and if the cache holds a pair `p` at `I`, then `prf` holds and `p = G(Π_σ(I))`. -/
def HybState.RealInv (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (h : HybState S X R) :
    Prop :=
  ∃ σ, h.game.σ = some σ ∧ h.mode = .pi ∧
    ∀ i p, h.cache i = some p → h.game.prf = true ∧ p = prg.gen (prp.perm σ i)

variable (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → ProbComp X)
  {lvl : ℕ → WorkLevel S R}

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `σ` be drawn in `h`. Then `hybToGame h` is the game state with `σ`. -/
theorem hybToGame_of_eq {σ : S} {h : HybState S X R} (hh : h.game.σ = some σ) :
    hybToGame h = pure (h.toGame σ) := by
  simp only [hybToGame, hh, drawState, Option.elim_some, map_pure]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` satisfy `RealInv`. Then the uniform oracle of the hybrid from `h` followed by
`hybToGame` has the law of `hybToGame h` followed by the uniform oracle of the game. -/
theorem hybUnif_real_step (n : ℕ) (h : HybState S X R) (hinv : h.RealInv prp prg) :
    (hybUnif n : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleUnif S X R n).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleUnif, ToVCVio.unifLiftStateT,
    ToVCVio.liftTarget_unif_run]
  simp only [hybUnif_run, QueryImpl.ofLift_apply, monadLift_self, bind_pure_comp,
    bind_map_left, hybToGame_of_eq hσ, map_pure, EvalDistEq.refl]

omit [DecidableEq X] in
/-- Let `lvl` be `real` everywhere and `h` satisfy `RealInv`. Then `process(I)` of the hybrid
from `h` followed by `hybToGame` has the law of `hybToGame h` followed by `process(I)` of the
game. -/
theorem hybProcess_real_step (hlvl : ∀ k, lvl k = .real) (i : Option X) (h : HybState S X R)
    (hinv : h.RealInv prp prg) :
    (hybProcess prp prg ev false lvl i).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleProcess (fromPRPPRG prp prg) i).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleProcess_run, hybProcess_run]
  cases hp : h.game.prf <;> cases i <;>
    simp only [Bool.false_eq_true, ↓reduceIte, updateWork, Option.isSome_none, Bool.false_and, hlvl,
        drawState, hσ, Option.elim_some, Option.elim_none, seedPair, bind_pure_comp, pure_bind,
        monadLift_self, hp, HybState.tick, Functor.map_map, bind_map_left, Option.some.injEq,
        hybToGame_of_eq, HybState.toGame, map_pure, fromPRPPRG, EvalDistEq.refl, Option.isSome_some,
        Bool.true_and, ite_self]

omit [DecidableEq X] in
/-- Let `lvl` be `real` everywhere and `h` satisfy `RealInv`. Then `chall-prng(I)` of the
hybrid from `h` followed by `hybToGame` has the law of `hybToGame h` followed by `chall-prng'(I)` of
the game. -/
theorem hybChallPrng_real_step (hlvl : ∀ k, lvl k = .real) (b : Bool) (i : Option X)
    (h : HybState S X R) (hinv : h.RealInv prp prg) :
    (hybChallPrng prp prg ev false lvl b i).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleChallPrngGuardFirst b (fromPRPPRG prp prg) i).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleChallPrngGuardFirst_run, hybChallPrng_run]
  cases hp : h.game.prf <;> cases hc : h.game.corr <;> cases i <;> cases b <;>
    simp only [Option.isSome_none, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        updateWork, hlvl, drawState, hσ, Option.elim_some, Option.elim_none, seedPair,
        bind_pure_comp, pure_bind, monadLift_self, hp, HybState.tick, map_pure, Functor.map_map,
        bind_map_left, Option.some.injEq, hybToGame_of_eq, HybState.toGame, hc, fromPRPPRG,
        EvalDistEq.refl, bind_assoc, Option.isSome_some, Bool.and_false, Bool.and_true,
        Bool.or_false, Bool.or_true]

/-- Let `lvl` be `real` everywhere and `h` satisfy `RealInv`. Then `chall-prf(I)` of the
hybrid from `h` followed by `hybToGame` has the law of `hybToGame h` followed by `chall-prf(I)` of
the game. -/
theorem hybChallPrf_real_step (hlvl : ∀ k, lvl k = .real) (b : Bool) (F : X → R) (i : X)
    (h : HybState S X R) (hinv : h.RealInv prp prg) :
    (hybChallPrf prp prg ev lvl b F i).run h >>=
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
      simp only [Bool.false_eq_true, ↓reduceIte, missWork, hlvl, WorkLevel.entryMode, drawState, hσ,
          Option.elim_some, map_pure, monadLift_self, HybState.tick, hei, bind_pure_comp, pure_bind,
          Option.some.injEq, hybToGame_of_eq, HybState.toGame, hp, hc, fromPRPPRG, EvalDistEq.refl]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` satisfy `RealInv`. Then `corr` of the hybrid from `h` followed by `hybToGame` has the
law of `hybToGame h` followed by `corr` of the game. -/
theorem hybCorr_real_step (h : HybState S X R) (hinv : h.RealInv prp prg) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (oracleCorr S X R ()).run g := by
  obtain ⟨σ, hσ, -, -⟩ := hinv
  rw [hybToGame_of_eq hσ, pure_bind, oracleCorr_run, hybCorr_run]
  cases hp : h.game.prf <;>
    simp only [Bool.false_eq_true, ↓reduceIte, drawState, hσ, Option.elim_some, monadLift_self, hp,
        bind_pure_comp, map_pure, pure_bind, Option.some.injEq, hybToGame_of_eq, HybState.toGame,
        EvalDistEq.refl]

/-- Let `lvl` be `real` everywhere. Then every oracle of the eager hybrid preserves
`RealInv`. -/
theorem hybImpl_real_preservesInv (hlvl : ∀ k, lvl k = .real) (b : Bool) (F : X → R) :
    QueryImpl.PreservesInv (hybImpl prp prg ev false lvl b F) (HybState.RealInv prp prg) := by
  intro t h hinv z hz
  obtain ⟨σ, hσ, hei, hcache⟩ := hinv
  obtain ⟨⟨σ', c, pf, pg⟩, clk, ei, cache⟩ := h
  simp only at hσ hei hcache
  subst hσ hei
  rcases t with ((((n | i) | i) | i) | u)
  · change z ∈ support ((hybUnif n : StateT (HybState S X R) ProbComp _).run _) at hz
    simp only [hybUnif_run, monadLift_self, MonadAttach.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact ⟨σ, rfl, rfl, hcache⟩
  · change z ∈ support ((hybProcess prp prg ev false lvl i).run _) at hz
    rw [hybProcess_run] at hz
    cases pf <;> cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, updateWork,
        Option.isSome_none, Bool.false_and, hlvl, drawState, Option.elim_some, Option.elim_none,
        seedPair, bind_pure_comp, pure_bind, monadLift_self, HybState.tick, Functor.map_map,
        MonadAttach.support_map, support_uniformSample, Set.image_univ, Option.isSome_some,
        Bool.true_and, ite_self, map_pure, MonadAttach.support_pure] at hz <;>
      obtain ⟨x, rfl⟩ := hz
    all_goals exact ⟨_, rfl, rfl, fun i p hk => by simpa using hcache i p hk⟩
  · change z ∈ support ((hybChallPrf prp prg ev lvl b F i).run _) at hz
    rw [hybChallPrf_run] at hz
    cases hk : cache i <;> cases pf <;> cases hc : (c || pg) <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, missWork, hlvl, WorkLevel.entryMode,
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
  · change z ∈ support ((hybChallPrng prp prg ev false lvl b i).run _) at hz
    rw [hybChallPrng_run] at hz
    cases pf <;> cases c <;> cases i <;> cases b <;>
      simp only [Option.isSome_none, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          updateWork, hlvl, drawState, Option.elim_some, Option.elim_none, seedPair, bind_pure_comp,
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

/-- Let `lvl` be `real` everywhere and `h` satisfy `RealInv`. Then every oracle of the eager
hybrid from `h` followed by `hybToGame` has the law of `hybToGame h` followed by the oracle of the
game with `chall-prng'`. -/
theorem hybImpl_real_step (hlvl : ∀ k, lvl k = .real) (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (hinv : h.RealInv prp prg) :
    (hybImpl prp prg ev false lvl b F t).run h >>=
        (fun z => hybToGame z.2 >>= fun g => pure (z.1, g)) =ᵈ
      hybToGame h >>= fun g => (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg) t).run g := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact hybUnif_real_step prp prg n h hinv
  · exact hybProcess_real_step prp prg ev hlvl i h hinv
  · exact hybChallPrf_real_step prp prg ev hlvl b F i h hinv
  · exact hybChallPrng_real_step prp prg ev hlvl b i h hinv
  · exact hybCorr_real_step prp prg h hinv

/-- Let `lvl` be `real` at every position. Then the eager hybrid with `lvl` from the key `k` has the
output distribution of the game with `chall-prng'` from `P-Init(k) = k`. -/
theorem simulateQ_hybImpl_real_run'_evalDistEq (hlvl : ∀ k, lvl k = .real) (b : Bool)
    (F : X → R) (adversary : PPPAdversary S X R) (k : S) :
    (simulateQ (hybImpl prp prg ev false lvl b F) adversary).run' (HybState.init (some k)) =ᵈ
      (simulateQ (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg)) adversary).run'
        (initGameState k) := by
  have hinit : (HybState.init (some k) : HybState S X R).RealInv prp prg :=
    ⟨k, rfl, rfl, fun _ _ h => by simp only [HybState.init, reduceCtorEq] at h⟩
  refine (simulateQ_run'_evalDistEq_of_intertwine (hybImpl prp prg ev false lvl b F)
    (pppSecurityImplGuardFirst b F (fromPRPPRG prp prg)) hybToGame (HybState.RealInv prp prg)
    (hybImpl_real_preservesInv prp prg ev hlvl b F) (hybImpl_real_step prp prg ev hlvl b F)
    adversary _ hinit).trans ?_
  rw [hybToGame_of_eq rfl, pure_bind]
  exact EvalDistEq.refl _

/-- `H_0` is the game. Let `A` be a PRF-PRNG adversary and `b` a world. Then the eager hybrid
`H_0` of `fromPRPPRG prp prg` and the game `Exp_b(A)` have the same output distribution. -/
theorem hybGame_zero_evalDistEq [SampleableType (X → R)] (b : Bool)
    (adversary : PPPAdversary S X R) :
    hybGame prp prg 0 b adversary =ᵈ pppExp b (fromPRPPRG prp prg) adversary := by
  have hlvl : ∀ k, (hybLevel 0 k : WorkLevel S R) = .real := fun k => by
    simp only [hybLevel, Nat.not_lt_zero, ↓reduceIte]
  simp only [hybGame, hybExp, pppExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun F => ?_
  refine (simulateQ_hybImpl_real_run'_evalDistEq prp prg pure hlvl b F adversary k).trans ?_
  exact ((simulateQ_pppSecurityImpl_run_evalDistEq b F (fromPRPPRG prp prg) adversary
      (initGameState k)).map Prod.fst).symm

end HybridZero

end PRFPRNGScheme
