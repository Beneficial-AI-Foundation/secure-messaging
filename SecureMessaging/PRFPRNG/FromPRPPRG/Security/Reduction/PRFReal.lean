/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFIdeal
public import ToVCVio.CryptoFoundations.PRF
public import ToVCVio.OracleComp.Constructions.SampleableType
public import ToVCVio.OracleComp.QueryTracking.LazySampling

/-!
# The real PRF experiment of the PRF reduction and the `Π` step

This module proves that the real PRF experiment of the PRF reduction `prfRed` has the output
distribution of the hybrid `H_j`. With the result of `Reduction.PRFIdeal` for the ideal PRF
experiment, it bounds the distance between `H_j` and `H_j^Π` by the PRF advantage of `prfRed`.

**Setting.** `Π` is a PRP with key space `S` on the block space `X` (`prp`), `G : X → S × R` is a
PRG (`prg`), `A` is a PRF-PRNG adversary, `b` is a world and `j` is a position. The hybrid oracles
`hybImpl`, the deferred hybrid, and the terms counted query, clock, position, level, PRF entry,
terminal state, cache miss, evaluator and evaluator hook are those of `Security.Hybrids`. The PRF
reduction `prfRed prp prg j b A`, the flattened hybrid, and the phrase "the hook is live at `h`"
(`h.game.prf = true ∧ h.mode = .hook`) are those of `Reduction.PRF`.

- The hybrid `H_j` (`hybGame`) is the eager hybrid with level `uniformPair` below position `j` and
  `real` from `j` on. The hybrid `H_j^Π` (`hybGamePi`) is `H_j` with level `uniformSeed` at
  position `j`.
- The *real PRF experiment* of `prfRed` (`prfRealExperiment`) draws a key `k ← Π.keygen` and runs
  `prfRed` with `I ↦ Π_k(I)` as the function oracle.
- The current state `σ` of a hybrid state `h` is *not drawn* if it is `none`. It then stands for
  a uniform state that the hybrid draws at the next use.
- The *key slot* `o : Option S` is the state of the evaluator hook `realHook`, which is
  `I ↦ Π_k(I)`. A call with the empty slot draws `k ←$ S` and stores it.
- The *real run* on a function `F : X → R` is the flattened deferred hybrid with level `oracle`
  at position `j`, with the evaluator hook `realHook` and with `F`. Its state is `(h, (u, o))`
  for a hybrid state `h`, `u : Unit` and a key slot `o`.
- The *deferred `H_j`* on `F` is the deferred hybrid over `ProbComp` with the level function of
  `H_j`, with the hook `I ↦ I` and with `F`.
- An oracle of the real run *followed by `keyState`* is the oracle with its final state
  `(h', (u', o'))` replaced by the hybrid state `keyState h' o'`.

The declarations after `prfRealExperiment_prfRed_evalDistEq_flat` fix `F`: their real run and
their deferred `H_j` are on `F`.

**Main results.** Let `Π.keygen` have the uniform distribution on `S`. Then the real PRF
experiment of `prfRed` has the output distribution of `H_j`
(`prfRealExperiment_prfRed_evalDistEq`). With `prfIdealExperiment_prfRed_evalDistEq` of
`Reduction.PRFIdeal`, this result gives the `Π` step of one hybrid hop
(`hybGame_sub_hybGamePi_le_prfAdvantage`):

```text
|Pr[H_j = 1] − Pr[H_j^Π = 1]| ≤ Adv^prf_Π(prfRed prp prg j b A)
```

**Proof sketch.**

1. The key of the real PRF experiment is uniform, and its draw moves to the first function query
   (`consumeLazy`). The experiment then has the output distribution of a draw `F ←$ (X → R)`
   followed by `A` on the real run on `F` (`prfRealExperiment_prfRed_evalDistEq_flat`).
2. `keyState h o` is the state of the deferred `H_j` that corresponds to the state `(h, (u, o))`
   of the real run: the key slot `o` becomes the terminal state when the hook is live at `h`.
   `RealRunInv j` is an invariant of the real run (`realRunInv_init`, `realRunInv_step`).
3. From a state that satisfies `RealRunInv j`, every oracle of the real run followed by `keyState`
   has the distribution of the same oracle of the deferred `H_j` (`realStep`). The key that
   `realHook` draws corresponds to the current state that the deferred `H_j` draws. An update at
   position `j` on the input `⊥` does not call the hook. It computes `G(x)` for `x ←$ X` in the
   real run and `G(Π_σ(x))` in the deferred `H_j`, and the two have the same distribution
   (`hybUp_real_none_evalDistEq`).
4. Items 2 and 3 give that, for every `F`, `A` on the real run has the output distribution of `A`
   on the deferred `H_j` (`realRun_evalDistEq`).
5. The deferred `H_j` has the output distribution of `H_j` (`hybExp_defer_evalDistEq` of
   `Security.Deferral`).

`FromPRPPRG.Security` uses the bound in each hybrid hop.
-/

@[expose] public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational

namespace PRFPRNGScheme

section BotUpdate

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R]

/-- Let `σ` be a current state, drawn or not, and let `k` be a continuation. Then the update at
level `real` on the input `⊥` followed by `k` has the distribution of the update at level
`uniformSeed` followed by `k`. The first computes `G(Π_σ(x))` and the second `G(x)` for `x ←$ X`,
and `Π_σ` is a bijection of `X`. -/
private theorem hybUp_real_none_evalDistEq (prp : PRPScheme S X) (prg : PRGScheme X (S × R))
    (ev : X → ProbComp X) (defer : Bool) (σ : Option S) {γ : Type}
    (k : Option S × R → ProbComp γ) :
    (hybUp prp prg ev defer .real σ none >>= k) =ᵈ
      (hybUp prp prg ev defer .uniformSeed σ none >>= k) := by
  simp only [hybUp, monadLift_self, Option.elim_none, bind_assoc, pure_bind, bind_map_left]
  refine (EvalDistEq.bind_right _ fun s =>
    ToVCVio.bind_uniformSample_evalDistEq_of_bijective (prp.toBlockCipher.perm_bijective s)
      fun y => k (prgUp prg y)).trans ?_
  exact EvalDistEq.bind_const _ _

end BotUpdate

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-- The handler of the real PRF experiment with the key `k`, lifted to `StateT Unit ProbComp`. It
answers the function query at `I` with `Π_k(I)`. -/
abbrev realRunImpl (k : S) : QueryImpl (PRFScheme.PRFOracleSpec X X) (StateT Unit ProbComp) :=
  (prp.toPRFScheme.prfRealQueryImpl k).liftTarget (StateT Unit ProbComp)

/-- The handler of the real PRF experiment that draws the key `k ←$ S` at the first function query
and stores it (`consumeLazy` on `realRunImpl`). -/
noncomputable abbrev realDeferImpl [Inhabited S] :
    QueryImpl (PRFScheme.PRFOracleSpec X X) (StateT (Unit × Option S) ProbComp) :=
  consumeLazy (realRunImpl prp) Sum.isRight

/-- The evaluator hook of the real run: `I ↦ Π_k(I)`. Its state holds the *key slot* `o : Option S`.
A call with the empty slot draws `k ←$ S`, and a call with a stored key uses that key. Each call
stores `k`. -/
def realHook (x : X) : StateT (Unit × Option S) ProbComp X :=
  StateT.mk fun p => (fun k => (prp.perm k x, ((), some k))) <$> drawState p.2

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- `realDeferImpl` answers a uniform query `n` as the uniform oracle lifted to
`StateT (Unit × Option S) ProbComp`. -/
private theorem realDeferImpl_inl [Inhabited S] (n : ℕ) :
    realDeferImpl prp (Sum.inl n) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Unit × Option S) ProbComp) n := by
  refine StateT.ext fun p => ?_
  obtain ⟨u, o⟩ := p
  simp only [realDeferImpl, consumeLazy, StateT.run, Sum.isRight_inl, Bool.false_eq_true,
    ↓reduceIte, realRunImpl, QueryImpl.liftTarget_apply, PRFScheme.prfRealQueryImpl]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift,
    bind_assoc, pure_bind]
  rfl

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- `realDeferImpl` respects lifts: it maps the lift of a `ProbComp` computation `p` to the lift of
`p`. -/
private theorem simulateQ_realDeferImpl_liftM [Inhabited S] {α : Type} (p : ProbComp α) :
    simulateQ (realDeferImpl prp) (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) α) =
      (liftM p : StateT (Unit × Option S) ProbComp α) := by
  rw [← OracleComp.liftComp_eq_liftM,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (realDeferImpl_inl prp), simulateQ_liftTarget]
  exact congrArg liftM (simulateQ_ofLift_eq_self p)

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- `realDeferImpl` answers the function query at `I` as `realHook` at `I`. -/
private theorem simulateQ_realDeferImpl_functionQuery [Inhabited S] (x : X) :
    simulateQ (realDeferImpl prp) (PRFScheme.functionQuery x) = realHook prp x := by
  rw [PRFScheme.functionQuery, simulateQ_spec_query]
  refine StateT.ext fun p => ?_
  obtain ⟨u, o⟩ := p
  simp only [realDeferImpl, consumeLazy, StateT.run, Sum.isRight_inr, ↓reduceIte, realRunImpl,
    QueryImpl.liftTarget_apply, PRFScheme.prfRealQueryImpl, realHook, StateT.mk]
  have hq : ∀ k : S, (unifSpec.passthrough + fun d => (pure (prp.perm k d) : ProbComp X))
      (Sum.inr x) = pure (prp.perm k x) := fun k => rfl
  cases o <;> simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, pure_bind,
    drawState, Option.elim_none, Option.elim_some, map_eq_bind_pure_comp, Function.comp_def,
    PRPScheme.toPRFScheme, hq]

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `t` be a uniform query. Then `realRunImpl` runs `t` in the same way for every two keys `k₁`
and `k₂`. -/
private theorem realRunImpl_indep (t : (PRFScheme.PRFOracleSpec X X).Domain) (u : Unit) (k₁ k₂ : S)
    (ht : t.isRight = false) : (realRunImpl prp k₁ t).run u = (realRunImpl prp k₂ t).run u := by
  rcases t with n | x
  · rfl
  · simp only [Sum.isRight_inr, Bool.true_eq_false] at ht

/-- Let `Π.keygen` have the uniform distribution on `S`, and let `A` be a PRF-PRNG adversary. Then
the real PRF experiment of `prfRed prp prg j b A` has the output distribution of a draw
`F ←$ (X → R)` followed by `A` on the real run on `F`. The real run starts from the initial hybrid
state with the current state not drawn, and from the empty key slot. -/
private theorem prfRealExperiment_prfRed_evalDistEq_flat [SampleableType (X → R)] [Inhabited S]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    prp.toPRFScheme.prfRealExperiment (prfRed prp prg j b adversary) =ᵈ
      (do
        let F ← ($ᵗ (X → R) : ProbComp (X → R))
        (simulateQ (hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT
          adversary).run' (HybState.init none, ((), none))) := by
  have h2 : ∀ k : S, simulateQ (prp.toPRFScheme.prfRealQueryImpl k) (prfRed prp prg j b adversary)
      = (simulateQ (realRunImpl prp k) (prfRed prp prg j b adversary)).run' () := fun k => by
    rw [simulateQ_liftTarget, StateT.run'_eq]
    simp only [liftM, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_pure]
  have hhook :
      (fun x => simulateQ (realDeferImpl prp) (PRFScheme.functionQuery x)) = realHook prp :=
    funext fun x => simulateQ_realDeferImpl_functionQuery prp x
  rw [PRFScheme.prfRealExperiment]
  refine ((hkey.bind_left _).trans ?_)
  simp only [h2]
  refine (evalDistEq_simulateQ_consumeLazy_run'_eq (realRunImpl prp) Sum.isRight
    (fun t u k₁ k₂ ht => realRunImpl_indep prp t u k₁ k₂ ht) _ ()).trans ?_
  rw [simulateQ_prfRed prp prg j b (realDeferImpl prp)
    (fun p => simulateQ_realDeferImpl_liftM prp p) adversary, hhook]
  simp only [StateT.run'_eq, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self,
    bind_assoc, map_bind, pure_bind]
  refine EvalDistEq.bind_right _ fun F => ?_
  rw [← StateT.run'_eq, ← simulateQ_flattenStateT_run']
  exact EvalDistEq.refl _

/-! ## The state map `keyState` and the invariant `RealRunInv` -/

/-- The state of the deferred `H_j` that corresponds to the hybrid state `h` and the key slot `o`
of the real run. If the hook is live at `h`, it is `h` with the evaluator `Π_σ` and with `o` as
the terminal state `σ`. If not, it is `h`. -/
def keyState (h : HybState S X R) (o : Option S) : HybState S X R :=
  match h.game.prf, h.mode with
  | true, .hook => { h with mode := .perm, game := { h.game with σ := o } }
  | _, _ => h

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the hook not be live at `h`. Then `keyState h o = h`. -/
private theorem keyState_eq_self {h : HybState S X R} (o : Option S)
    (hm : h.game.prf = true → h.mode ≠ .hook) : keyState h o = h := by
  unfold keyState
  cases hp : h.game.prf
  · rfl
  · have hm' := hm hp
    cases hmo : h.mode <;> simp only [hmo, ne_eq, not_true_eq_false] at hm' <;> rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the hook be live at `h`. Then `keyState h o` is `h` with the evaluator `Π_σ` and with `o`
as the terminal state `σ`. -/
private theorem keyState_of_oracle {h : HybState S X R} (o : Option S) (hp : h.game.prf = true)
    (hmo : h.mode = .hook) :
    keyState h o = { h with mode := .perm, game := { h.game with σ := o } } := by
  unfold keyState
  rw [hp, hmo]

/-- The invariant of the real run, on a hybrid state `h` and a key slot `o`. If the clock of `h` is
at most `j`, then the key slot is empty, and the current state of `h` is not drawn if `corr` is
unset. If the hook is live at `h`, then the clock of `h` is past `j`. -/
def RealRunInv (s : HybState S X R × (Unit × Option S)) : Prop :=
  (s.1.clock ≤ j → s.2.2 = none) ∧ (s.1.clock ≤ j → s.1.game.corr = false → s.1.game.σ = none) ∧
    (s.1.game.prf = true → s.1.mode = .hook → j < s.1.clock)

variable (F : X → R)

/-- Let `h` be a hybrid state whose current state is not drawn if `corr` is unset. Let `t` be a
query that is not counted, or let the level `lvl` at the clock of `h` be `uniformPair`. Then in
every state that the oracle `t` of the deferred hybrid over `ProbComp` reaches from `h`, the
current state is not drawn if `corr` is unset. -/
private theorem hybImpl_sigma_none (ev : X → ProbComp X) (lvl : ℕ → UpLevel S R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (hl : isCountedQuery t = true → lvl h.clock = .uniformPair)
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
      · simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, hlu, hybUp, monadLift_self,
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
      cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, hlu, hybUpMiss,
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
      cases b <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hlu, hybUp, monadLift_self,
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

/-- Let `t` be a counted query. Then in every state `(h', c')` that the oracle `t` of the flattened
hybrid reaches from `(h, c)`, the clock of `h'` is the clock of `h` plus one. -/
private theorem flattenStateT_hybImpl_clock {τ : Type} (ev : X → StateT τ ProbComp X) (defer : Bool)
    (lvl : ℕ → UpLevel S R) {t : (pppSecuritySpec S X R).Domain} (ht : isCountedQuery t = true)
    (h : HybState S X R) (c : τ) {z : (pppSecuritySpec S X R).Range t × (HybState S X R × τ)}
    (hz : z ∈ support (((hybImpl prp prg ev defer lvl b F).flattenStateT t).run (h, c))) :
    z.2.1.clock = h.clock + 1 := by
  have hz' := flattenStateT_support_snd _ t h c hz
  clear hz
  generalize z.2 = s at hz'
  rcases t with ((((n | i) | i) | i) | u)
  · simp only [isCountedQuery, Bool.false_eq_true] at ht
  · change s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybProcess prp prg ev defer lvl i).run h).run c) at hz'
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
      ((hybChallPrng prp prg ev defer lvl b i).run h).run c) at hz'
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
  · simp only [isCountedQuery, Bool.false_eq_true] at ht

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state and `o` a key slot. Then `corr` of the hybrid over `ProbComp` from
`h`, with its final state `h'` replaced by `keyState h' o`, is `corr` from `keyState h o`. -/
private theorem hybCorr_run_keyState (h : HybState S X R) (o : Option S) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z : Option S × HybState S X R => pure (z.1, keyState z.2 o)) =
      (hybCorr () : StateT (HybState S X R) ProbComp _).run (keyState h o) := by
  rw [hybCorr_run, hybCorr_run]
  cases hp : h.game.prf
  · simp only [keyState, hp, Bool.false_eq_true, ↓reduceIte, monadLift_self, bind_assoc,
      pure_bind]
  · cases hmo : h.mode <;> simp only [keyState, hp, hmo, ↓reduceIte, pure_bind]

/-- Let `t` be a query that is not counted, `h` a hybrid state and `o` a key slot. Then the oracle
`t` of the hybrid over `ProbComp` with the hook `I ↦ I` from `h`, with its final state `h'`
replaced by `keyState h' o`, is the oracle `t` from `keyState h o`. -/
private theorem hybImpl_run_keyState_of_not_countedQuery (defer : Bool) (lvl : ℕ → UpLevel S R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isCountedQuery t = false) (h : HybState S X R)
    (o : Option S) :
    (hybImpl prp prg (pure : X → ProbComp X) defer lvl b F t).run h >>=
        (fun z => pure (z.1, keyState z.2 o)) =
      (hybImpl prp prg (pure : X → ProbComp X) defer lvl b F t).run (keyState h o) := by
  obtain ⟨q, rfl⟩ | rfl := eq_unif_or_corr_of_not_countedQuery ht
  · exact (bind_pure_comp _ _).trans (QueryImpl.run_liftTarget_map_eq
      (QueryImpl.ofLift unifSpec ProbComp) (fun s => keyState s o) q h)
  · exact hybCorr_run_keyState h o

/-! ## Steps that do not call the hook -/

/-- Let the clock of `h` not be `j`, and let the hook not be live at `h`. Then the oracle `t` of the
real run from `(h, (u, o))`, followed by `keyState`, has the distribution of the oracle `t` of
the deferred `H_j` from `keyState h o`. -/
private theorem realStep_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (u : Unit) (o : Option S) (hj : h.clock ≠ j) (hm : h.game.prf = true → h.mode ≠ .hook) :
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

/-- Let `(h, (u, o))` satisfy `RealRunInv j`, let the clock of `h` not be `j`, and let the hook not
be live at `h`. Then every state that the oracle `t` of the real run reaches from `(h, (u, o))`
satisfies `RealRunInv j`. -/
private theorem realRunInv_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (u : Unit) (o : Option S) (hinv : RealRunInv j (h, (u, o))) (hj : h.clock ≠ j)
    (hm : h.game.prf = true → h.mode ≠ .hook)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S))}
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run (h, (u, o)))) : RealRunInv j z.2 := by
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

/-- Let `t` be a query that is not counted. Then the oracle `t` of the real run from `(h, (u, o))`,
followed by `keyState`, has the distribution of the oracle `t` of the deferred `H_j` from
`keyState h o`. -/
private theorem realStep_of_not_countedQuery {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false) (h : HybState S X R) (u : Unit) (o : Option S) :
    ((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT t).run
        (h, (u, o)) >>= (fun z => pure (z.1, keyState z.2.1 z.2.2.2)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F t).run
        (keyState h o) := by
  rw [flattenStateT_hybImpl_run_of_not_countedQuery prp prg _ true _ b F ht h (u, o),
    hybImpl_run_of_not_countedQuery prp prg b F (pure : X → ProbComp X) true (hybLevelAt j .oracle)
      (hybLevelAt j .real) ht h]
  simp only [bind_map_left]
  rw [hybImpl_run_keyState_of_not_countedQuery prp prg b F true _ ht h o]

/-- Let `(h, (u, o))` satisfy `RealRunInv j`, and let `t` be a query that is not counted. Then every
state that the oracle `t` of the real run reaches from `(h, (u, o))` satisfies `RealRunInv j`. -/
private theorem realRunInv_of_not_countedQuery {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false)
    (h : HybState S X R) (u : Unit) (o : Option S) (hinv : RealRunInv j (h, (u, o)))
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S))}
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run (h, (u, o)))) : RealRunInv j z.2 := by
  rw [flattenStateT_hybImpl_run_of_not_countedQuery prp prg _ true _ b F ht h (u, o),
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
/-- Let `(h, (u, o))` satisfy `RealRunInv j`, and let the clock of `h` be `j`. Then the hook is not
live at `h`, the key slot `o` is empty, and the current state of `h` is not drawn if `corr` is
unset. -/
private theorem realRunInv_of_clock_eq {h : HybState S X R} {u : Unit} {o : Option S}
    (hinv : RealRunInv j (h, (u, o))) (hj : h.clock = j) :
    (h.game.prf = true → h.mode ≠ .hook) ∧ o = none ∧
      (h.game.corr = false → h.game.σ = none) :=
  ⟨fun hp hmo => absurd (hinv.2.2 hp hmo) (by dsimp only; omega), hinv.1 hj.le, hinv.2.1 hj.le⟩

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- `realHook` at `I` from the key slot `o` takes the key `k` of `o`, or draws `k ←$ S` if `o` is
empty. It returns `Π_k(I)` and stores `k`. -/
private theorem realHook_run (x : X) (u : Unit) (o : Option S) :
    (realHook prp x).run (u, o) = (fun k => (prp.perm k x, ((), some k))) <$> drawState o :=
  rfl

omit [DecidableEq X] in
/-- For every evaluator hook `ev`, the update at level `oracle` on the input `⊥` is the lift of the
update at level `uniformSeed` on the input `⊥`. -/
private theorem hybUp_oracle_none {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ev : X → m X) (defer : Bool) (σ : Option S) :
    hybUp prp prg ev defer .oracle σ none =
      monadLift (hybUp prp prg (pure : X → ProbComp X) defer .uniformSeed σ none) := by
  simp only [hybUp, monadLift_self]

omit [DecidableEq X] in
/-- Let `(h, (u, o))` satisfy `RealRunInv j`, and let the clock of `h` be `j` or the hook be live at
`h`. Then `process(I)` of the real run from `(h, (u, o))`, followed by `keyState`, has the
distribution of `process(I)` of the deferred `H_j` from `keyState h o`. -/
private theorem realStep_process (i : Option X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealRunInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
    (fun x => (x.1.1, keyState x.1.2 x.2.2)) <$>
        ((hybProcess prp prg (realHook prp) true (hybLevelAt j .oracle) i).run h).run (u, o) =ᵈ
      (hybProcess prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) i).run
        (keyState h o) := by
  rw [hybProcess_run, hybProcess_run]
  by_cases hp : h.game.prf = true
  · cases hmo : h.mode <;> simp only [keyState, hp, hmo, ↓reduceIte, StateT.run_pure, map_pure,
      HybState.tick, EvalDistEq.refl]
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl, hσ⟩ := realRunInv_of_clock_eq j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [keyState_eq_self none hm]
    have hlO : hybLevelAt j (.oracle : UpLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlR : hybLevelAt j (.real : UpLevel S R) h.clock = .real := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
        hybUp, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc,
        pure_bind, keyState, HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlR, hybUp_oracle_none,
          StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, map_bind,
          map_pure, bind_assoc, pure_bind, keyState, HybState.tick]
        exact (hybUp_real_none_evalDistEq prp prg pure true h.game.σ _).symm
      | some x =>
        have hcorr : h.game.corr = false := by
          cases hcf : h.game.corr
          · rfl
          · simp only [hcf, Option.isSome_some, Bool.and_self, not_true_eq_false] at hc
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlR, hσ hcorr, hybUp,
          StateT.run_bind, StateT.run_pure, realHook_run, drawState,
          Option.elim_none, Option.elim_some, monadLift_self, map_bind,
          map_pure, bind_assoc, pure_bind, bind_map_left, keyState, HybState.tick]
        exact EvalDistEq.refl _

omit [DecidableEq X] in
/-- Let `(h, (u, o))` satisfy `RealRunInv j`, and let the clock of `h` be `j` or the hook be live at
`h`. Then `chall-prng(I)` of the real run from `(h, (u, o))`, followed by `keyState`, has the
distribution of `chall-prng(I)` of the deferred `H_j` from `keyState h o`. -/
private theorem realStep_challPrng (i : Option X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealRunInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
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
    obtain ⟨hm, rfl, hσ⟩ := realRunInv_of_clock_eq j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [keyState_eq_self none hm]
    have hlO : hybLevelAt j (.oracle : UpLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlR : hybLevelAt j (.real : UpLevel S R) h.clock = .real := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.or_false, ↓reduceIte, StateT.run_pure, map_pure, keyState,
        HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlR,
          hybUp_oracle_none, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
          monadLift_self, map_bind, map_pure, bind_assoc, pure_bind, keyState, HybState.tick] <;>
          exact (hybUp_real_none_evalDistEq prp prg pure true h.game.σ _).symm
      | some x =>
        have hcorr : h.game.corr = false := by
          cases hcf : h.game.corr
          · rfl
          · simp only [hcf, Option.isSome_some, Bool.and_self, not_true_eq_false] at hc
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlR,
          hσ hcorr, hybUp, StateT.run_bind, StateT.run_pure, realHook_run,
          drawState, Option.elim_none, Option.elim_some, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, bind_map_left, keyState, HybState.tick] <;>
          exact EvalDistEq.refl _

/-- Let `(h, (u, o))` satisfy `RealRunInv j`, and let the clock of `h` be `j` or the hook be live at
`h`. Then `chall-prf(I)` of the real run from `(h, (u, o))`, followed by `keyState`, has the
distribution of `chall-prf(I)` of the deferred `H_j` from `keyState h o`. -/
private theorem realStep_challPrf (i : X) (h : HybState S X R) (u : Unit) (o : Option S)
    (hinv : RealRunInv j (h, (u, o)))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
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
    · by_cases hmo : h.mode = .hook
      · have hcl : j < h.clock := hinv.2.2 hp hmo
        have hl : hybLevelAt j (.oracle : UpLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        have hl' : hybLevelAt j (.real : UpLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        rw [keyState_of_oracle o hp hmo]
        simp only [hp, hmo, hl, hl', hc', Bool.false_eq_true, ↓reduceIte]
        cases hk : h.cache i with
        | some p =>
          simp only [StateT.run_pure, map_pure, keyState, HybState.tick, EvalDistEq.refl]
        | none =>
          simp only [StateT.run_bind, StateT.run_pure, hybUpMiss, realHook_run,
            map_bind, map_pure, bind_map_left, monadLift_self, keyState,
            HybState.tick]
          exact EvalDistEq.refl _
      · have hj : h.clock = j := hjC.resolve_right fun h' => hmo h'.2
        obtain ⟨hm, rfl, -⟩ := realRunInv_of_clock_eq j hinv hj
        have hlO : hybLevelAt j (.oracle : UpLevel S R) h.clock = .oracle := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        have hlR : hybLevelAt j (.real : UpLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        rw [keyState_eq_self none hm]
        cases hk : h.cache i <;> cases hmo' : h.mode <;>
          simp only [hmo', not_true_eq_false, not_false_eq_true, reduceCtorEq] at hmo <;>
          simp only [hp, hc', hlO, hlR, hmo', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, hybUpMiss, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
            bind_assoc, pure_bind, keyState, HybState.tick, EvalDistEq.refl]
    · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
      obtain ⟨-, rfl, hσ⟩ := realRunInv_of_clock_eq j hinv hj
      have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
      have hcorr : h.game.corr = false := by
        cases hcf : h.game.corr
        · rfl
        · simp only [hcf, Bool.true_or, not_true_eq_false] at hc
      have hlO : hybLevelAt j (.oracle : UpLevel S R) h.clock = .oracle := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      have hlR : hybLevelAt j (.real : UpLevel S R) h.clock = .real := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      rw [keyState_eq_self none fun h' => absurd h' hp]
      cases hk : h.cache i with
      | some p =>
        simp only [hp', hc', hlO, hlR, Bool.false_eq_true, ↓reduceIte, UpLevel.entryMode,
          StateT.run_pure, map_pure, keyState, HybState.tick, hσ hcorr, EvalDistEq.refl]
      | none =>
        simp only [hp', hc', hlO, hlR, Bool.false_eq_true, ↓reduceIte, UpLevel.entryMode,
          hσ hcorr, StateT.run_bind, StateT.run_pure, hybUpMiss, realHook_run,
          monadLift_self, map_bind, map_pure,
          bind_map_left, keyState, HybState.tick]
        exact EvalDistEq.refl _

/-! ## The real run and the real PRF experiment -/

/-- Let `s` satisfy `RealRunInv j`. Then every state that an oracle `t` of the real run reaches from
`s` satisfies `RealRunInv j`. -/
private theorem realRunInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (Unit × Option S)) (hinv : RealRunInv j s)
    (z : (pppSecuritySpec S X R).Range t × (HybState S X R × (Unit × Option S)))
    (hz : z ∈ support (((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b
      F).flattenStateT t).run s)) : RealRunInv j z.2 := by
  obtain ⟨h, u, o⟩ := s
  cases ht : isCountedQuery t
  · exact realRunInv_of_not_countedQuery prp prg j b F ht h u o hinv hz
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .hook)
  · have hcl := flattenStateT_hybImpl_clock prp prg b F _ true _ ht h (u, o) hz
    have hle : j ≤ h.clock := by
      rcases hjC with hj | ⟨hp, hmo⟩
      · exact hj.ge
      · exact (hinv.2.2 hp hmo).le
    exact ⟨fun hle' => absurd hle' (by omega), fun hle' => absurd hle' (by omega),
      fun _ _ => by omega⟩
  · rw [not_or, not_and] at hjC
    exact realRunInv_hookFree prp prg j b F t h u o hinv hjC.1 hjC.2 hz

/-- Let `s = (h, (u, o))` satisfy `RealRunInv j`. Then every oracle `t` of the real run from `s`,
followed by `keyState`, has the distribution of the oracle `t` of the deferred `H_j` from
`keyState h o`. -/
private theorem realStep (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (Unit × Option S)) (hinv : RealRunInv j s) :
    ((hybImpl prp prg (realHook prp) true (hybLevelAt j .oracle) b F).flattenStateT t).run s >>=
        (fun z => (pure (keyState z.2.1 z.2.2.2) : ProbComp (HybState S X R)) >>=
          fun v => pure (z.1, v)) =ᵈ
      (pure (keyState s.1 s.2.2) : ProbComp (HybState S X R)) >>=
        fun v => (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .real) b F t).run
          v := by
  obtain ⟨h, u, o⟩ := s
  simp only [pure_bind]
  cases ht : isCountedQuery t
  · exact realStep_of_not_countedQuery prp prg j b F ht h u o
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .hook)
  · rw [flattenStateT_run_bind_pure _ t
      (fun s : HybState S X R × (Unit × Option S) => keyState s.1 s.2.2)]
    rcases t with ((((q | i) | i) | i) | v)
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
    · exact realStep_process prp prg j i h u o hinv hjC
    · exact realStep_challPrf prp prg j b F i h u o hinv hjC
    · exact realStep_challPrng prp prg j b i h u o hinv hjC
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact realStep_hookFree prp prg j b F t h u o hjC.1 hjC.2

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The initial hybrid state with the current state not drawn, together with the empty key slot,
satisfies `RealRunInv j`. -/
private theorem realRunInv_init :
    RealRunInv j (HybState.init (X := X) (R := R) (none : Option S), ((), (none : Option S))) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun hp => absurd hp (by simp only [HybState.init,
    initGameState, Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `A` be a PRF-PRNG adversary and `F : X → R` a function. Then `A` on the real run on `F`,
from the initial hybrid state and the empty key slot, has the output distribution of `A` on the
deferred `H_j` on `F`, from the initial hybrid state. In both initial hybrid states the current
state is not drawn. -/
private theorem realRun_evalDistEq (adversary : PPPAdversary S X R) :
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
    (fun s => (pure (keyState s.1 s.2.2) : ProbComp (HybState S X R))) (RealRunInv j)
    (fun t s hs z hz => realRunInv_step prp prg j b F t s hs z hz)
    (fun t s hs => realStep prp prg j b F t s hs) adversary _ (realRunInv_init j)).trans ?_
  rw [pure_bind, hinit]

omit F in
/-- Let `Π.keygen` have the uniform distribution on `S`, and let `A` be a PRF-PRNG adversary. Then
the real PRF experiment of `prfRed prp prg j b A` has the output distribution of `H_j`. -/
private theorem prfRealExperiment_prfRed_evalDistEq [SampleableType (X → R)]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    prp.toPRFScheme.prfRealExperiment (prfRed prp prg j b adversary) =ᵈ
      hybGame prp prg j b adversary := by
  have : Inhabited S := ⟨(support_uniformSample_nonempty (α := S)).some⟩
  refine (prfRealExperiment_prfRed_evalDistEq_flat prp prg j b hkey adversary).trans ?_
  rw [hybGame, ← hybLevelAt_real j]
  refine EvalDistEq.trans ?_ (hybExp_defer_evalDistEq prp prg pure (hybLevelAt j .real) b
    adversary)
  simp only [hybExp, ↓reduceIte, pure_bind]
  exact EvalDistEq.bind_right _ fun F => realRun_evalDistEq prp prg j b F adversary

omit F in
/-- The `Π` step of one hybrid hop. Let `Π.keygen` have the uniform distribution on `S`, let `A`
be a PRF-PRNG adversary, `b` a world and `j` a position. Then
```text
|Pr[H_j = 1] − Pr[H_j^Π = 1]| ≤ Adv^prf_Π(prfRed prp prg j b A)
```
where `Adv^prf_Π` is the PRF advantage against `Π` (`prfAdvantage`). -/
theorem hybGame_sub_hybGamePi_le_prfAdvantage [SampleableType (X → R)]
    (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (adversary : PPPAdversary S X R) :
    |(Pr{let x ← hybGame prp prg j b adversary}[x = true]).toReal -
        (Pr{let x ← hybGamePi prp prg j b adversary}[x = true]).toReal| ≤
      (prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary)).toReal := by
  rw [PRFScheme.toReal_prfAdvantage,
    ← (prfRealExperiment_prfRed_evalDistEq prp prg j b hkey adversary).prEvent_eq,
    ← (prfIdealExperiment_prfRed_evalDistEq prp prg j b adversary).prEvent_eq]

end PRFPRNGScheme
