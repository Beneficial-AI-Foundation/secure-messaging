/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.PRFIdeal
public import ToVCVio.CryptoFoundations.PRF
public import ToVCVio.OracleComp.QueryTracking.LazySampling

/-!
# PRF-PRNG security of `fromPRPPRG` — the real run of the PRF reduction and the `Π` step

The real PRF game draws a key `k ← Π.keygen` and answers the function oracle with `Π_k`. Let
`Π.keygen` have the uniform distribution. Then the real run of `B_{b,j}` has the output
distribution of `H_j` (`prfRealExperiment_prfRed_evalDistEq`). With the ideal run
(`prfIdealExperiment_prfRed_evalDistEq`), this gives the `Π` step of the hop `H_j → H_{j+1}`
(`hybGame_sub_hybGamePi_le_prfAdvantage`).

[DEFERRAL]
`consumeLazy` (`ToVCVio.OracleComp.QueryTracking.LazySampling`) defers the key to the first
function query of `B_{b,j}`, the first call of the hook (`realHook`). The hybrid calls the hook
first at clock `j`.

[SIMULATION]
The reduction runs as the flattened hybrid on the hybrid state and the key slot. The map `keyState`
relates it to the lazy `H_j`: after a PRF entry at `j`, it writes the evaluator `Π_σ` in place of
the hook and the key slot as the terminal state `σ`. The invariant `RealInv j` holds that up to
clock `j` the key slot is empty and the current state `σ` is not drawn while `corr` is unset. At
clock `j` the key is a fresh draw, as the state that the lazy `H_j` draws for its work at level
`real`. On input `⊥`, the update at level `oracle` draws a seed `x ←$ X`, and the update at level
`real` computes `Π_σ(x)` for `x ←$ X`. Fact C (`updateWork_real_none_evalDistEq`) equates the two
for every `σ`.
-/

@[expose] public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-- The real PRF handler with key `k`, over `StateT Unit ProbComp`. -/
abbrev realFam (k : S) : QueryImpl (PRFScheme.PRFOracleSpec X X) (StateT Unit ProbComp) :=
  (prp.toPRFScheme.prfRealQueryImpl k).liftTarget (StateT Unit ProbComp)

/-- The real PRF handler with the key drawn at the first function query. -/
noncomputable abbrev realLazy [Inhabited S] :
    QueryImpl (PRFScheme.PRFOracleSpec X X) (StateT (Unit × Option S) ProbComp) :=
  consumeLazy (realFam prp) Sum.isRight

/-- The hook of the PRF reduction under `realLazy`: `I ↦ Π_k(I)`, with the key `k` drawn at the
first call. -/
def realHook (x : X) : StateT (Unit × Option S) ProbComp X :=
  StateT.mk fun p => (fun k => (prp.perm k x, ((), some k))) <$> drawState p.2

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `n` be a uniform query. Then `realLazy` answers it as the lifted uniform oracle. -/
theorem realLazy_inl [Inhabited S] (n : ℕ) :
    realLazy prp (Sum.inl n) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Unit × Option S) ProbComp) n := by
  refine StateT.ext fun p => ?_
  obtain ⟨u, o⟩ := p
  simp only [realLazy, consumeLazy, StateT.run, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte,
    realFam, QueryImpl.liftTarget_apply, PRFScheme.prfRealQueryImpl]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift,
    bind_assoc, pure_bind]
  rfl

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `p` be a `ProbComp` computation. Then `realLazy` runs the lift of `p` as the lift of `p`. -/
theorem simulateQ_realLazy_liftM [Inhabited S] {α : Type} (p : ProbComp α) :
    simulateQ (realLazy prp) (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) α) =
      (liftM p : StateT (Unit × Option S) ProbComp α) := by
  rw [← OracleComp.liftComp_eq_liftM,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (realLazy_inl prp), simulateQ_liftTarget]
  exact congrArg liftM (simulateQ_ofLift_eq_self p)

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `I` be an input. Then `realLazy` answers the function query at `I` as `realHook` at `I`. -/
theorem simulateQ_realLazy_functionQuery [Inhabited S] (x : X) :
    simulateQ (realLazy prp) (PRFScheme.functionQuery x) = realHook prp x := by
  rw [PRFScheme.functionQuery, simulateQ_spec_query]
  refine StateT.ext fun p => ?_
  obtain ⟨u, o⟩ := p
  simp only [realLazy, consumeLazy, StateT.run, Sum.isRight_inr, ↓reduceIte, realFam,
    QueryImpl.liftTarget_apply, PRFScheme.prfRealQueryImpl, realHook, StateT.mk]
  have hq : ∀ k : S, (unifSpec.passthrough + fun d => (pure (prp.perm k d) : ProbComp X))
      (Sum.inr x) = pure (prp.perm k x) := fun k => rfl
  cases o <;> simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, pure_bind,
    drawState, Option.elim_none, Option.elim_some, map_eq_bind_pure_comp, Function.comp_def,
    PRPScheme.toPRFScheme, hq]

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `t` be a uniform query. Then the real PRF handler with key `k₁` answers `t` as the handler
with key `k₂`. -/
theorem realFam_indep (t : (PRFScheme.PRFOracleSpec X X).Domain) (u : Unit) (k₁ k₂ : S)
    (ht : t.isRight = false) : (realFam prp k₁ t).run u = (realFam prp k₂ t).run u := by
  rcases t with n | x
  · rfl
  · simp only [Sum.isRight_inr, Bool.true_eq_false] at ht

/-- Let `Π` have keys with the uniform distribution, and let `A` be a PRF-PRNG adversary. Then the
real PRF run of `B_{b,j}` has the output distribution of a draw `F ←$ (X → R)` followed by the
flattened hybrid with the hook `realHook` from the initial state and the empty key slot. -/
theorem prfRealExperiment_prfRed_evalDistEq_flat [SampleableType (X → R)] [Inhabited S]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    prp.toPRFScheme.prfRealExperiment (prfRed prp prg j b adversary) =ᵈ
      (do
        let F ← ($ᵗ (X → R) : ProbComp (X → R))
        (simulateQ (hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT
          adversary).run' (HybState.init none, ((), none))) := by
  have h2 : ∀ k : S, simulateQ (prp.toPRFScheme.prfRealQueryImpl k) (prfRed prp prg j b adversary)
      = (simulateQ (realFam prp k) (prfRed prp prg j b adversary)).run' () := fun k => by
    rw [simulateQ_liftTarget, StateT.run'_eq]
    simp only [liftM, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_pure]
  have hhook : (fun x => simulateQ (realLazy prp) (PRFScheme.functionQuery x)) = realHook prp :=
    funext fun x => simulateQ_realLazy_functionQuery prp x
  rw [PRFScheme.prfRealExperiment]
  refine ((hkey.bind_left _).trans ?_)
  simp only [h2]
  refine (evalDistEq_simulateQ_consumeLazy_run'_eq (realFam prp) Sum.isRight
    (fun t u k₁ k₂ ht => realFam_indep prp t u k₁ k₂ ht) _ ()).trans ?_
  rw [simulateQ_prfRed prp prg j b (realLazy prp) (fun p => simulateQ_realLazy_liftM prp p)
    adversary, hhook]
  simp only [StateT.run'_eq, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self,
    bind_assoc, map_bind, pure_bind]
  refine EvalDistEq.bind_right _ fun F => ?_
  rw [← StateT.run'_eq, ← simulateQ_flattenStateT_run']
  exact EvalDistEq.refl _

/-! ## The real run of `B_{b,j}` and `H_j` -/

/-- The hybrid state `h` with `Π_k` in place of the hook after the PRF entry, for the key slot `o`
of `realHook`: the evaluator `Π_σ` with the terminal state `σ = o`. -/
def keyState (h : HybState S X R) (o : Option S) : HybState S X R :=
  match h.game.prf, h.mode with
  | true, .oracle => { h with mode := .pi, game := { h.game with σ := o } }
  | _, _ => h

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the evaluator of `h` not be the hook after the PRF entry. Then `keyState h o = h`. -/
theorem keyState_eq_self {h : HybState S X R} (o : Option S)
    (hm : h.game.prf = true → h.mode ≠ .oracle) : keyState h o = h := by
  unfold keyState
  cases hp : h.game.prf
  · rfl
  · have hm' := hm hp
    cases hmo : h.mode <;> simp only [hmo, ne_eq, not_true_eq_false] at hm' <;> rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the evaluator of `h` be the hook after the PRF entry. Then `keyState h o` sets the evaluator
`Π_σ` and the terminal state `o`. -/
theorem keyState_of_oracle {h : HybState S X R} (o : Option S) (hp : h.game.prf = true)
    (hmo : h.mode = .oracle) :
    keyState h o = { h with mode := .pi, game := { h.game with σ := o } } := by
  unfold keyState
  rw [hp, hmo]

/-- The invariant of the real run of `B_{b,j}`, on the hybrid state `h` and the key slot `o`: up
to clock `j` the key slot is empty and the current state is not drawn while `corr` is unset, and
if the evaluator is the hook after the PRF entry, then the clock of `h` is past `j`. -/
def RealInv (s : HybState S X R × (Unit × Option S)) : Prop :=
  (s.1.clock ≤ j → s.2.2 = none) ∧ (s.1.clock ≤ j → s.1.game.corr = false → s.1.game.σ = none) ∧
    (s.1.game.prf = true → s.1.mode = .oracle → j < s.1.clock)

variable (F : X → R)

/-- Let the attempts from `h` run at level `uniformPair`, and let the current state of `h` not be
drawn while `corr` is unset. Then every state that an oracle of the lazy hybrid reaches from `h`
has the same property. -/
theorem hybImpl_sigma_none (ev : X → ProbComp X) (lvl : ℕ → WorkLevel S R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (hl : isAttempt t = true → lvl h.clock = .uniformPair)
    (hσ : h.game.corr = false → h.game.σ = none)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg ev true lvl b F t).run h)) :
    z.2.game.corr = false → z.2.game.σ = none := by
  have hs : z.2 ∈ support (Prod.snd <$> (hybImpl prp prg ev true lvl b F t).run h) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  clear hz
  generalize z.2 = s at hs
  rcases t with ((((n | i) | i) | i) | u)
  · change s ∈ support (Prod.snd <$> (hybUnif n : StateT (HybState S X R) ProbComp _).run h) at hs
    simp only [hybUnif_run, monadLift_self, Functor.map_map, support_map,
      Set.mem_image] at hs
    obtain ⟨a, -, rfl⟩ := hs
    exact hσ
  · have hlu : lvl h.clock = .uniformPair := hl rfl
    change s ∈ support (Prod.snd <$> (hybProcess prp prg ev true lvl i).run h) at hs
    rw [hybProcess_run] at hs
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact hσ
    · by_cases hc : (i.isSome && h.game.corr) = true
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, support_bind,
          support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hs
        obtain ⟨p, -, rfl⟩ := hs
        intro h'
        simp only [Bool.true_eq_false] at h'
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, hlu, updateWork, monadLift_self,
          map_bind, map_pure, support_bind, support_map, support_pure, Set.mem_iUnion,
          Set.mem_image, Set.mem_singleton_iff, exists_prop] at hs
        obtain ⟨p, ⟨q, -, rfl⟩, rfl⟩ := hs
        exact fun _ => rfl
  · change s ∈ support (Prod.snd <$> (hybChallPrf prp prg ev lvl b F i).run h) at hs
    rw [hybChallPrf_run] at hs
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact hσ
    · have hlu : lvl h.clock = .uniformPair := hl rfl
      have hcorr : h.game.corr = false := by
        cases hcf : h.game.corr
        · rfl
        · simp only [hcf, Bool.true_or, not_true_eq_false] at hc
      cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, hlu, missWork,
        monadLift_self, map_bind, map_pure, support_bind, support_map, support_pure,
        Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, exists_prop] at hs
      · obtain ⟨w, ⟨q, -, rfl⟩, rfl⟩ := hs
        exact fun _ => hσ hcorr
      · subst hs
        exact fun _ => hσ hcorr
  · change s ∈ support (Prod.snd <$> (hybChallPrng prp prg ev true lvl b i).run h) at hs
    rw [hybChallPrng_run] at hs
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact hσ
    · have hlu : lvl h.clock = .uniformPair := hl rfl
      cases b <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hlu, updateWork, monadLift_self,
        map_bind, map_pure, pure_bind, support_bind, support_map, support_pure, Set.mem_iUnion,
        Set.mem_image, Set.mem_singleton_iff, exists_prop] at hs
      · obtain ⟨p, ⟨q, -, rfl⟩, rfl⟩ := hs
        exact fun _ => rfl
      · obtain ⟨p, ⟨q, -, rfl⟩, r, -, rfl⟩ := hs
        exact fun _ => rfl
  · change s ∈ support (Prod.snd <$> (hybCorr () : StateT (HybState S X R) ProbComp _).run h) at hs
    rw [hybCorr_run] at hs
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact hσ
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hs
      obtain ⟨σ, -, rfl⟩ := hs
      exact fun h' => absurd h' (by simp only [Bool.true_eq_false, not_false_eq_true])

/-- Let `t` be an attempt. Then every state that the flattened hybrid with a hook over
`StateT τ ProbComp` reaches with `t` from `(h, c)` has the clock of `h` plus one. -/
theorem flattenStateT_hybImpl_clock {τ : Type} (ev : X → StateT τ ProbComp X) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = true)
    (h : HybState S X R) (c : τ) {z : (pppSecuritySpec S X R).Range t × (HybState S X R × τ)}
    (hz : z ∈ support (((hybImpl prp prg ev lazy lvl b F).flattenStateT t).run (h, c))) :
    z.2.1.clock = h.clock + 1 := by
  have hz' := flattenStateT_support_snd _ t h c hz
  clear hz
  generalize z.2 = s at hz'
  rcases t with ((((n | i) | i) | i) | u)
  · simp only [isAttempt, Bool.false_eq_true] at ht
  · change s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybProcess prp prg ev lazy lvl i).run h).run c) at hz'
    rw [hybProcess_run] at hz'
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, map_bind,
        map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hz'
      obtain ⟨w, -, rfl⟩ := hz'
      rfl
  · change s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrf prp prg ev lvl b F i).run h).run c) at hz'
    rw [hybChallPrf_run] at hz'
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      rfl
    · cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hk,
        StateT.run_bind, StateT.run_pure, map_bind, map_pure, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz'
      · obtain ⟨w, -, rfl⟩ := hz'
        rfl
      · subst hz'
        rfl
  · change s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrng prp prg ev lazy lvl b i).run h).run c) at hz'
    rw [hybChallPrng_run] at hz'
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      rfl
    · cases b <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_pure, StateT.run_monadLift, map_bind, map_pure, bind_assoc, pure_bind,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz'
      · obtain ⟨w, -, rfl⟩ := hz'
        rfl
      · obtain ⟨w, -, r, -, rfl⟩ := hz'
        rfl
  · simp only [isAttempt, Bool.false_eq_true] at ht

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state and `o` a key slot. Then `corr` of the hybrid from `h` followed by
`keyState` is `corr` from `keyState h o`. -/
theorem hybCorr_run_keyState (h : HybState S X R) (o : Option S) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z : Option S × HybState S X R => pure (z.1, keyState z.2 o)) =
      (hybCorr () : StateT (HybState S X R) ProbComp _).run (keyState h o) := by
  rw [hybCorr_run, hybCorr_run]
  cases hp : h.game.prf
  · simp only [keyState, hp, Bool.false_eq_true, ↓reduceIte, monadLift_self, bind_assoc,
      pure_bind]
  · cases hmo : h.mode <;> simp only [keyState, hp, hmo, ↓reduceIte, pure_bind]

/-- Let `t` be no attempt. Then the oracle `t` of the hybrid over `ProbComp` commutes with
`keyState`. -/
theorem hybImpl_run_keyState_of_not_attempt (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false) (h : HybState S X R)
    (o : Option S) :
    (hybImpl prp prg (pure : X → ProbComp X) lazy lvl b F t).run h >>=
        (fun z => pure (z.1, keyState z.2 o)) =
      (hybImpl prp prg (pure : X → ProbComp X) lazy lvl b F t).run (keyState h o) := by
  obtain ⟨q, rfl⟩ | ⟨u, rfl⟩ := eq_unif_or_corr_of_not_attempt ht
  · exact (bind_pure_comp _ _).trans (QueryImpl.run_liftTarget_map_eq
      (QueryImpl.ofLift unifSpec ProbComp) (fun s => keyState s o) q h)
  · exact hybCorr_run_keyState h o

/-- Let the clock of `h` not be `j`, and let the evaluator of `h` not be the hook after the PRF
entry. Then the oracle `t` in the real run of `B_{b,j}` from `(h, (u, o))`, followed by `keyState`,
has the law of `t` in the lazy `H_j` from `keyState h o`. -/
theorem realStep_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (u : Unit)
    (o : Option S) (hj : h.clock ≠ j) (hm : h.game.prf = true → h.mode ≠ .oracle) :
    ((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT t).run
        (h, (u, o)) >>= (fun z => pure (z.1, keyState z.2.1 z.2.2.2)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F t).run
        (keyState h o) := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h (u, o)
      (hybLevelAt_ne_oracle j _ hj) hm, keyState_eq_self o hm,
    hybImpl_run_congr_lvl prp prg (pure : X → ProbComp X) true b F t h
      (hybLevelAt_of_ne j .real .oracle hj)]
  simp only [bind_map_left]
  refine (EvalDistEq.bind_congr_of_support _ fun z hz => ?_).trans
    (by rw [bind_pure])
  obtain ⟨-, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz
  rw [keyState_eq_self o fun hp' => ?_]
  rcases hp hp' with ⟨hp0, hmo⟩ | ⟨hmo, -⟩
  · rw [hmo]
    exact hm hp0
  · rw [hmo]
    exact hybLevelAt_entryMode_ne_oracle j _ hj

/-- Let `(h, (u, o))` satisfy `RealInv j`, let the clock of `h` not be `j`, and let the evaluator of
`h` not be the hook after the PRF entry. Then every state that the real run of `B_{b,j}` reaches
from `(h, (u, o))` satisfies `RealInv j`. -/
theorem realInv_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (u : Unit)
    (o : Option S) (hinv : RealInv j (h, (u, o))) (hj : h.clock ≠ j)
    (hm : h.game.prf = true → h.mode ≠ .oracle)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S))}
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run (h, (u, o)))) : RealInv j z.2 := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h (u, o)
      (hybLevelAt_ne_oracle j _ hj) hm, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨hcl, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz'
  have hle : h.clock ≤ z'.2.clock := by rw [hcl]; exact Nat.le_add_right _ _
  refine ⟨fun hle' => hinv.1 (le_trans hle hle'), fun hle' => ?_, fun hp' hmo => absurd hmo ?_⟩
  · have hlt : h.clock < j := lt_of_le_of_ne (le_trans hle hle') hj
    exact hybImpl_sigma_none prp prg b F pure _ t h (fun _ => by
      simp only [hybLevelAt, Function.update_apply, Nat.ne_of_lt hlt, ↓reduceIte, hybLevel, hlt])
      (hinv.2.1 hlt.le) hz'
  · rcases hp hp' with ⟨hp0, hmo'⟩ | ⟨hmo', -⟩
    · rw [hmo']
      exact hm hp0
    · rw [hmo']
      exact hybLevelAt_entryMode_ne_oracle j _ hj

/-- Let `t` be no attempt. Then `t` in the real run of `B_{b,j}` from `(h, (u, o))`, followed by
`keyState`, has the law of `t` in the lazy `H_j` from `keyState h o`. -/
theorem realStep_of_not_attempt {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false)
    (h : HybState S X R) (u : Unit) (o : Option S) :
    ((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT t).run
        (h, (u, o)) >>= (fun z => pure (z.1, keyState z.2.1 z.2.2.2)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F t).run
        (keyState h o) := by
  rw [flattenStateT_hybImpl_run_of_not_attempt prp prg _ true _ b F ht h (u, o),
    hybImpl_run_of_not_attempt prp prg b F (pure : X → ProbComp X) true (hybLevelAt j .oracle)
      (hybLevelAt j .real) ht h]
  simp only [bind_map_left]
  rw [hybImpl_run_keyState_of_not_attempt prp prg b F true _ ht h o]

/-- Let `(h, (u, o))` satisfy `RealInv j`, and let `t` be no attempt. Then every state that the
real run of `B_{b,j}` reaches from `(h, (u, o))` with `t` satisfies `RealInv j`. -/
theorem realInv_of_not_attempt {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false)
    (h : HybState S X R) (u : Unit) (o : Option S) (hinv : RealInv j (h, (u, o)))
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S))}
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run (h, (u, o)))) : RealInv j z.2 := by
  rw [flattenStateT_hybImpl_run_of_not_attempt prp prg _ true _ b F ht h (u, o),
    support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨hcl, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz'
  simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcl
  refine ⟨fun hle => hinv.1 (hcl ▸ hle), fun hle => hybImpl_sigma_none prp prg b F pure _ t h
    (fun h' => absurd h' (by simp only [ht, Bool.false_eq_true, not_false_eq_true]))
    (hinv.2.1 (hcl ▸ hle)) hz', fun hp' hmo => ?_⟩
  rcases hp hp' with ⟨hp0, hmo'⟩ | ⟨-, hcl'⟩
  · exact hcl ▸ hinv.2.2 hp0 (hmo' ▸ hmo)
  · omega

/-! ## Steps that may call the hook -/

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, (u, o))` satisfy `RealInv j`, and let the clock of `h` be `j`. Then the evaluator of
`h` is not the hook after the PRF entry, the key slot is empty, and the current state is not drawn
while `corr` is unset. -/
theorem realInv_at_j {h : HybState S X R} {u : Unit} {o : Option S}
    (hinv : RealInv j (h, (u, o))) (hj : h.clock = j) :
    (h.game.prf = true → h.mode ≠ .oracle) ∧ o = none ∧
      (h.game.corr = false → h.game.σ = none) :=
  ⟨fun hp hmo => absurd (hinv.2.2 hp hmo) (by dsimp only; omega), hinv.1 hj.le, hinv.2.1 hj.le⟩

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `o` be a key slot. Then `realHook` at `I` from `o` draws the key `k` if `o` is empty,
returns `Π_k(I)` and stores `k`. -/
theorem realHook_run (x : X) (u : Unit) (o : Option S) :
    (realHook prp x).run (u, o) = (fun k => (prp.perm k x, ((), some k))) <$> drawState o :=
  rfl

omit [DecidableEq X] in
/-- Let `ev` be an evaluator hook. Then the update at level `oracle` on input `⊥` is the lift of
the update at level `uniformSeed`. -/
theorem updateWork_oracle_none {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ev : X → m X) (lazy : Bool) (σ : Option S) :
    updateWork prp prg ev lazy .oracle σ none =
      monadLift (updateWork prp prg (pure : X → ProbComp X) lazy .uniformSeed σ none) := by
  simp only [updateWork, monadLift_self]

omit [DecidableEq X] in
/-- Let `(h, (u, o))` satisfy `RealInv j`, and let the clock of `h` be `j` or the evaluator of `h`
be the hook after the PRF entry. Then `process(I)` in the real run of `B_{b,j}` from `(h, (u, o))`,
followed by `keyState`, has the law of `process(I)` in the lazy `H_j` from `keyState h o`. -/
theorem realStep_process (i : Option X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, keyState x.1.2 x.2.2)) <$>
        ((hybProcess prp prg (realHook prp) true (hybLevelAt j .oracle) i).run h).run (u, o) =ᵈ
      (hybProcess prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) i).run
        (keyState h o) := by
  rw [hybProcess_run, hybProcess_run]
  by_cases hp : h.game.prf = true
  · cases hmo : h.mode <;> simp only [keyState, hp, hmo, ↓reduceIte, StateT.run_pure, map_pure,
      HybState.tick, EvalDistEq.refl]
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl, hσ⟩ := realInv_at_j j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [keyState_eq_self none hm]
    have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlR : hybLevelAt j (.real : WorkLevel S R) h.clock = .real := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
        updateWork, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc,
        pure_bind, keyState, HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlR, updateWork_oracle_none,
          StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, map_bind,
          map_pure, bind_assoc, pure_bind, keyState, HybState.tick]
        exact (updateWork_real_none_evalDistEq prp prg pure true h.game.σ _).symm
      | some x =>
        have hcorr : h.game.corr = false := by
          cases hcf : h.game.corr
          · rfl
          · simp only [hcf, Option.isSome_some, Bool.and_self, not_true_eq_false] at hc
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlR, hσ hcorr, updateWork,
          StateT.run_bind, StateT.run_pure, realHook_run, drawState,
          Option.elim_none, Option.elim_some, monadLift_self, map_bind,
          map_pure, bind_assoc, pure_bind, bind_map_left, keyState, HybState.tick]
        exact EvalDistEq.refl _

omit [DecidableEq X] in
/-- Let `(h, (u, o))` satisfy `RealInv j`, and let the clock of `h` be `j` or the evaluator of `h`
be the hook after the PRF entry. Then `chall-prng(I)` in the real run of `B_{b,j}` from
`(h, (u, o))`, followed by `keyState`, has the law of `chall-prng(I)` in the lazy
`H_j` from `keyState h o`. -/
theorem realStep_challPrng (i : Option X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, keyState x.1.2 x.2.2)) <$>
        ((hybChallPrng prp prg (realHook prp) true (hybLevelAt j .oracle) b i).run h).run
          (u, o) =ᵈ
      (hybChallPrng prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b i).run
        (keyState h o) := by
  rw [hybChallPrng_run, hybChallPrng_run]
  by_cases hp : h.game.prf = true
  · cases hmo : h.mode <;> simp only [keyState, hp, hmo, ↓reduceIte, Bool.or_true,
      StateT.run_pure, map_pure, HybState.tick, EvalDistEq.refl]
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl, hσ⟩ := realInv_at_j j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [keyState_eq_self none hm]
    have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlR : hybLevelAt j (.real : WorkLevel S R) h.clock = .real := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.or_false, ↓reduceIte, StateT.run_pure, map_pure, keyState,
        HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlR,
          updateWork_oracle_none, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
          monadLift_self, map_bind, map_pure, bind_assoc, pure_bind, keyState, HybState.tick] <;>
          exact (updateWork_real_none_evalDistEq prp prg pure true h.game.σ _).symm
      | some x =>
        have hcorr : h.game.corr = false := by
          cases hcf : h.game.corr
          · rfl
          · simp only [hcf, Option.isSome_some, Bool.and_self, not_true_eq_false] at hc
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlR,
          hσ hcorr, updateWork, StateT.run_bind, StateT.run_pure, realHook_run,
          drawState, Option.elim_none, Option.elim_some, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, bind_map_left, keyState, HybState.tick] <;>
          exact EvalDistEq.refl _

/-- Let `(h, (u, o))` satisfy `RealInv j`, and let the clock of `h` be `j` or the evaluator of `h`
be the hook after the PRF entry. Then `chall-prf(I)` in the real run of `B_{b,j}` from
`(h, (u, o))`, followed by `keyState`, has the law of `chall-prf(I)` in the lazy
`H_j` from `keyState h o`. -/
theorem realStep_challPrf (i : X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, keyState x.1.2 x.2.2)) <$>
        ((hybChallPrf prp prg (realHook prp) (hybLevelAt j .oracle) b F i).run h).run (u, o) =ᵈ
      (hybChallPrf prp prg (pure : X → ProbComp X) (hybLevelAt j .real) b F i).run
        (keyState h o) := by
  rw [hybChallPrf_run, hybChallPrf_run]
  by_cases hc : (h.game.corr || h.game.prng) = true
  · cases hp : h.game.prf <;> cases hmo : h.mode <;> simp only [keyState, hp, hmo, hc,
      ↓reduceIte, StateT.run_pure, map_pure, HybState.tick, EvalDistEq.refl]
  · have hc' : (h.game.corr || h.game.prng) = false := by simpa only [Bool.not_eq_true] using hc
    by_cases hp : h.game.prf = true
    · by_cases hmo : h.mode = .oracle
      · have hcl : j < h.clock := hinv.2.2 hp hmo
        have hl : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        have hl' : hybLevelAt j (.real : WorkLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        rw [keyState_of_oracle o hp hmo]
        simp only [hp, hmo, hl, hl', hc', Bool.false_eq_true, ↓reduceIte]
        cases hk : h.cache i with
        | some p =>
          simp only [StateT.run_pure, map_pure, keyState, HybState.tick, EvalDistEq.refl]
        | none =>
          simp only [StateT.run_bind, StateT.run_pure, missWork, realHook_run,
            map_bind, map_pure, bind_map_left, monadLift_self, keyState,
            HybState.tick]
          exact EvalDistEq.refl _
      · have hj : h.clock = j := hjC.resolve_right fun h' => hmo h'.2
        obtain ⟨hm, rfl, -⟩ := realInv_at_j j hinv hj
        have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        have hlR : hybLevelAt j (.real : WorkLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        rw [keyState_eq_self none hm]
        cases hk : h.cache i <;> cases hmo' : h.mode <;>
          simp only [hmo', not_true_eq_false, not_false_eq_true, reduceCtorEq] at hmo <;>
          simp only [hp, hc', hlO, hlR, hmo', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, missWork, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
            bind_assoc, pure_bind, keyState, HybState.tick, EvalDistEq.refl]
    · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
      obtain ⟨-, rfl, hσ⟩ := realInv_at_j j hinv hj
      have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
      have hcorr : h.game.corr = false := by
        cases hcf : h.game.corr
        · rfl
        · simp only [hcf, Bool.true_or, not_true_eq_false] at hc
      have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      have hlR : hybLevelAt j (.real : WorkLevel S R) h.clock = .real := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      rw [keyState_eq_self none fun h' => absurd h' hp]
      cases hk : h.cache i with
      | some p =>
        simp only [hp', hc', hlO, hlR, Bool.false_eq_true, ↓reduceIte, WorkLevel.entryMode,
          StateT.run_pure, map_pure, keyState, HybState.tick, hσ hcorr, EvalDistEq.refl]
      | none =>
        simp only [hp', hc', hlO, hlR, Bool.false_eq_true, ↓reduceIte, WorkLevel.entryMode,
          hσ hcorr, StateT.run_bind, StateT.run_pure, missWork, realHook_run,
          monadLift_self, map_bind, map_pure,
          bind_map_left, keyState, HybState.tick]
        exact EvalDistEq.refl _

/-! ## The real run of `B_{b,j}` -/

/-- Let `s` satisfy `RealInv j`. Then every state that an oracle of the real run of `B_{b,j}`
reaches from `s` satisfies `RealInv j`. -/
theorem realInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (Unit × Option S)) (hinv : RealInv j s)
    (z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S)))
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run s)) : RealInv j z.2 := by
  obtain ⟨h, u, o⟩ := s
  cases ht : isAttempt t
  · exact realInv_of_not_attempt prp prg j b F ht h u o hinv hz
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)
  · have hcl := flattenStateT_hybImpl_clock prp prg b F _ true _ ht h (u, o) hz
    have hle : j ≤ h.clock := by
      rcases hjC with hj | ⟨hp, hmo⟩
      · exact hj.ge
      · exact (hinv.2.2 hp hmo).le
    exact ⟨fun hle' => absurd hle' (by omega), fun hle' => absurd hle' (by omega),
      fun _ _ => by omega⟩
  · rw [not_or, not_and] at hjC
    exact realInv_hookFree prp prg j b F t h u o hinv hjC.1 hjC.2 hz

/-- Let `s` satisfy `RealInv j`. Then every oracle of the real run of `B_{b,j}` from `s`, followed
by `keyState`, has the law of the oracle of the lazy `H_j` from `keyState s.1 s.2.2`. -/
theorem realStep (t : (pppSecuritySpec S X R).Domain) (s : HybState S X R × (Unit × Option S))
    (hinv : RealInv j s) :
    ((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT t).run s >>=
        (fun z => (pure (keyState z.2.1 z.2.2.2) : ProbComp (HybState S X R)) >>=
          fun v => pure (z.1, v)) =ᵈ
      (pure (keyState s.1 s.2.2) : ProbComp (HybState S X R)) >>=
        fun v => (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F t).run
          v := by
  obtain ⟨h, u, o⟩ := s
  simp only [pure_bind]
  cases ht : isAttempt t
  · exact realStep_of_not_attempt prp prg j b F ht h u o
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)
  · rw [flattenStateT_run_bind_pure _ t
      (fun s : HybState S X R × (Unit × Option S) => keyState s.1 s.2.2)]
    rcases t with ((((q | i) | i) | i) | v)
    · simp only [isAttempt, Bool.false_eq_true] at ht
    · exact realStep_process prp prg j i h u o hinv hjC
    · exact realStep_challPrf prp prg j b F i h u o hinv hjC
    · exact realStep_challPrng prp prg j b i h u o hinv hjC
    · simp only [isAttempt, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact realStep_hookFree prp prg j b F t h u o hjC.1 hjC.2

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `j` be a position. Then the initial state with the empty key slot satisfies
`RealInv j`. -/
theorem realInv_init :
    RealInv j (HybState.init (X := X) (R := R) (none : Option S), ((), (none : Option S))) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun hp => absurd hp (by simp only [HybState.init,
    initGameState, Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `A` be a PRF-PRNG adversary. Then the run of `B_{b,j}` with the hook `realHook` from the
initial state and the empty key slot has the output distribution of the lazy `H_j`. -/
theorem realRun_evalDistEq (adversary : PPPAdversary S X R) :
    (simulateQ (hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT
        adversary).run' (HybState.init none, ((), none)) =ᵈ
      (simulateQ (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F)
        adversary).run' (HybState.init none) := by
  have hinit : keyState (HybState.init (X := X) (R := R) (none : Option S)) none =
      HybState.init none := keyState_eq_self none fun hp => absurd hp (by
    simp only [HybState.init, initGameState, Bool.false_eq_true, not_false_eq_true])
  refine (simulateQ_run'_evalDistEq_of_intertwine
    (hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT
    (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F)
    (fun s => (pure (keyState s.1 s.2.2) : ProbComp (HybState S X R))) (RealInv j)
    (fun t s hs z hz => realInv_step prp prg j b F t s hs z hz)
    (fun t s hs => realStep prp prg j b F t s hs) adversary _ (realInv_init j)).trans ?_
  rw [pure_bind, hinit]

omit F in
/-- Let `Π` have keys with the uniform distribution, and let `A` be a PRF-PRNG adversary. Then the
real PRF run of `B_{b,j}` has the output distribution of `H_j`. -/
theorem prfRealExperiment_prfRed_evalDistEq [SampleableType (X → R)]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    prp.toPRFScheme.prfRealExperiment (prfRed prp prg j b adversary) =ᵈ
      hybGame prp prg j b adversary := by
  have : Inhabited S := ⟨(support_uniformSample_nonempty (α := S)).some⟩
  refine (prfRealExperiment_prfRed_evalDistEq_flat prp prg j b hkey adversary).trans ?_
  rw [hybGame, ← hybLevelAt_real j]
  refine EvalDistEq.trans ?_ (hybExp_lazy_evalDistEq prp prg pure (hybLevelAt j .real) b
    adversary)
  simp only [hybExp, ↓reduceIte, pure_bind]
  exact EvalDistEq.bind_right _ fun F => realRun_evalDistEq prp prg j b F adversary

omit F in
/-- The `Π` step of the hop `H_j → H_{j+1}`. Let `Π` have keys with the uniform distribution, let
`A` be a PRF-PRNG adversary, `b` a world and `j` a position. Then
`|Pr[H_j = 1] - Pr[H_j^Π = 1]| ≤ Adv^prf(B_{b,j})`. -/
theorem hybGame_sub_hybGamePi_le_prfAdvantage [SampleableType (X → R)]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal| ≤
      (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal := by
  rw [PRFScheme.toReal_prfAdvantage,
    ← (prfRealExperiment_prfRed_evalDistEq prp prg j b hkey adversary).prEvent_eq,
    ← (prfIdealExperiment_prfRed_evalDistEq prp prg j b adversary).prEvent_eq]

end PRFPRNGScheme
