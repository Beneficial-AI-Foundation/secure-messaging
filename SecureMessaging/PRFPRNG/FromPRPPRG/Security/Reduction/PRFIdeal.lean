/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Deferral
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRF
public import ToVCVio.OracleComp.SimSemantics.StateT.MapStateTBase

/-!
# The ideal PRF experiment of the PRF reduction

This module proves that the ideal PRF experiment of the PRF reduction `prfRed` has the output
distribution of the hybrid `H_j^Π`.

**Setting.** `Π` is a PRP with key space `S` on the block space `X` (`prp`), `G : X → S × R` is a
PRG (`prg`), `A` is a PRF-PRNG adversary, `b` is a world and `j` is a position. The hybrid oracles
`hybImpl`, the deferred hybrid, and the terms counted query, query counter, position, rule, PRF
entry, cache miss, cache-miss mode and seed evaluator are those of `Security.Hybrids`. The PRF
reduction `prfRed prp prg j b A`, the flattened hybrid, and the phrase "the hook is live at `h`"
(`h.game.prf = true ∧ h.mode = .hook`) are those of `Reduction.PRF`.

- The hybrid `H_j^Π` (`hybGamePi`) is the eager hybrid with rule `uniformPair` below position `j`,
  `uniformSeed` at `j` and `real` after `j`. A PRF entry at position `j` selects the fresh-seed
  cache-miss mode (`freshSeed`), which answers every cache miss with a fresh draw `x ←$ X`.
- The *ideal PRF experiment* of `prfRed` (`prfIdealExperiment`) runs `prfRed` with the random
  oracle of the PRF game as the function oracle. This random oracle is lazy: the first query at
  a point `I` draws `x ←$ X` and caches it, and a later query at `I` returns the cached value.
- The *random-oracle cache* `c` is the state of the seed evaluator `roHook`, which is the random
  oracle of the PRF game. The *hybrid cache* of a hybrid state `h` is the cache of `chall-prf`
  in `h`.
- The *ideal run* on a function `F : X → R` is the flattened deferred hybrid with rule `oracle`
  at position `j`, with the seed evaluator `roHook` and with `F`. Its state is `(h, c)` for a
  hybrid state `h` and a random-oracle cache `c`.
- The *deferred `H_j^Π`* on `F` is the deferred hybrid over `ProbComp` with the rule function of
  `H_j^Π`, with the hook `I ↦ I` and with `F`.
- An oracle of the ideal run *followed by `freshSeedMode`* is the oracle with its final state `(h',
  c')` replaced by the hybrid state `freshSeedMode h'`.

The declarations fix `F`: their ideal run and their deferred `H_j^Π` are on `F`.

**Main result.** The ideal PRF experiment of `prfRed` has the output distribution of `H_j^Π`
(`prfIdealExperiment_prfRed_evalDistEq`):

```text
Pr[Ideal^prf(prfRed prp prg j b A) = 1] = Pr[H_j^Π = 1]
```

**Proof sketch.**

1. The ideal PRF experiment is a draw `F ←$ (X → R)` followed by `A` on the ideal run on `F`
   (`simulateQ_prfRed` of `Reduction.PRF`).
2. `freshSeedMode h` is the state of the deferred `H_j^Π` that corresponds to the state `(h, c)` of
   the ideal run: it has the fresh-seed cache-miss mode when the hook is live at `h`.
   `IdealRunInv j` is an invariant of the ideal run (`idealRunInv_init`, `idealRunInv_step`).
3. From a state that satisfies `IdealRunInv j`, every oracle of the ideal run followed by
   `freshSeedMode` has the distribution of the same oracle of the deferred `H_j^Π` (`idealStep`). By
   `IdealRunInv j`, every call of the hook is at a point that is not in the random-oracle cache: the
   cache is empty at position `j`, and after `j` a cache miss at `I` finds `I` outside the cache.
   The hook thus returns a fresh `x ←$ X`, as rule `uniformSeed` and the fresh-seed cache-miss mode
   do in `H_j^Π`.
4. Items 2 and 3 give that, for every `F`, `A` on the ideal run has the output distribution of
   `A` on the deferred `H_j^Π` (`idealRun_evalDistEq`).
5. The deferred `H_j^Π` has the output distribution of `H_j^Π` (`hybExp_defer_evalDistEq` of
   `Security.Deferral`).

`Reduction.PRFReal` combines this result with the real PRF experiment. `Switching.Entry` and
`Switching.Collision` use the invariant `IdealRunInv j`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

/-- The cache-miss mode `mode` with the fresh-seed cache-miss mode (`freshSeed`) in place of the
seed evaluator (`hook`). -/
def EvalMode.toFreshSeed : EvalMode → EvalMode
  | .hook => .freshSeed
  | m => m

/-- The state of the deferred `H_j^Π` that corresponds to the hybrid state `h` of the ideal run. If
the hook is live at `h`, it is `h` with the fresh-seed cache-miss mode. If not, it is `h`. -/
def freshSeedMode (h : HybState S X R) : HybState S X R :=
  if h.game.prf then { h with mode := h.mode.toFreshSeed } else h

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the hook not be live at `h`. Then `freshSeedMode h = h`. -/
private theorem freshSeedMode_eq_self {h : HybState S X R}
    (hm : h.game.prf = true → h.mode ≠ .hook) : freshSeedMode h = h := by
  unfold freshSeedMode
  cases hp : h.game.prf
  · rfl
  · have hm' := hm hp
    cases hmo : h.mode <;> simp only [hmo, ne_eq, not_true_eq_false] at hm' <;>
      simp only [↓reduceIte, EvalMode.toFreshSeed, ← hmo]

/-- The seed evaluator of the ideal run: the lazy random oracle on `X` of the ideal PRF experiment.
Its state is the *random-oracle cache* `c`. A call at a point of `c` returns the cached value. A
call at a new point draws `x ←$ X` and caches it. -/
abbrev roHook : X → StateT ((X →ₒ X).QueryCache) ProbComp X :=
  fun x => (X →ₒ X).randomOracle x

/-- The invariant of the ideal run, on a hybrid state `h` and a random-oracle cache `c`. If the
queryCount of `h` is at most `j`, then `c` is empty. If the hook is live at `h`, then the query
counter of `h` is past `j` and every point of `c` is a key of the hybrid cache of `h`. -/
def IdealRunInv (s : HybState S X R × (X →ₒ X).QueryCache) : Prop :=
  (s.1.queryCount ≤ j → s.2 = ∅) ∧ (s.1.game.prf = true → s.1.mode = .hook →
    j < s.1.queryCount ∧ ∀ x, s.2 x ≠ none → s.1.cache x ≠ none)

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `corr` of the hybrid over `ProbComp` from `h`, with its final
state `h'` replaced by `freshSeedMode h'`, is `corr` from `freshSeedMode h`. -/
private theorem hybCorr_run_freshSeedMode (h : HybState S X R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z : Option S × HybState S X R => pure (z.1, freshSeedMode z.2)) =
      (hybCorr () : StateT (HybState S X R) ProbComp _).run (freshSeedMode h) := by
  rw [hybCorr_run, hybCorr_run]
  cases hp : h.game.prf
  · simp only [freshSeedMode, hp, Bool.false_eq_true, ↓reduceIte, monadLift_self, bind_assoc,
      pure_bind]
  · simp only [freshSeedMode, hp, ↓reduceIte, pure_bind]

/-- Let `t` be a query that is not counted, and `h` a hybrid state. Then the oracle `t` of the
hybrid over `ProbComp` with the hook `I ↦ I` from `h`, with its final state `h'` replaced by
`freshSeedMode h'`, is the oracle `t` from `freshSeedMode h`. -/
private theorem hybImpl_run_freshSeedMode_of_not_countedQuery (defer : Bool)
    (rules : ℕ → UpdateRule S R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isCountedQuery t = false) (h : HybState S X R) :
    (hybImpl prp prg (pure : X → ProbComp X) defer rules b F t).run h >>=
        (fun z => pure (z.1, freshSeedMode z.2)) =
      (hybImpl prp prg (pure : X → ProbComp X) defer rules b F t).run (freshSeedMode h) := by
  obtain ⟨q, rfl⟩ | rfl := eq_unif_or_corr_of_not_countedQuery ht
  · exact (bind_pure_comp _ _).trans (QueryImpl.run_liftTarget_map_eq
      (QueryImpl.ofLift unifSpec ProbComp) (fun s => freshSeedMode s) q h)
  · exact hybCorr_run_freshSeedMode h

/-! ## Steps that do not call the hook -/

/-- Let the query counter of `h` not be `j`, and let the hook not be live at `h`. Then the oracle
`t` of the ideal run from `(h, c)`, followed by `freshSeedMode`, has the distribution of the oracle
`t` of the deferred `H_j^Π` from `freshSeedMode h`. -/
private theorem idealStep_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache) (hj : h.queryCount ≠ j) (hm : h.game.prf = true → h.mode ≠ .hook) :
    ((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT t).run (h, c) >>=
        (fun z => pure (z.1, freshSeedMode z.2.1)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b F t).run
        (freshSeedMode h) := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
      (hybRuleAt_ne_oracle j _ hj) hm, freshSeedMode_eq_self hm,
    hybImpl_run_congr_lvl prp prg (pure : X → ProbComp X) true b F t h
      (hybRuleAt_of_ne j .uniformSeed .oracle hj)]
  simp only [bind_map_left]
  refine (EvalDistEq.bind_congr_of_support _ fun z hz => ?_).trans
    (by rw [bind_pure])
  obtain ⟨-, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz
  rw [freshSeedMode_eq_self fun hp' => ?_]
  rcases hp hp' with ⟨hp0, hmo⟩ | ⟨hmo, -⟩
  · rw [hmo]
    exact hm hp0
  · rw [hmo]
    exact hybRuleAt_entryMode_ne_oracle j _ hj

/-- Let `(h, c)` satisfy `IdealRunInv j`, let the query counter of `h` not be `j`, and let the hook
not be live at `h`. Then every state that the oracle `t` of the ideal run reaches from `(h, c)`
satisfies `IdealRunInv j`. -/
private theorem idealRunInv_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache) (hinv : IdealRunInv j (h, c)) (hj : h.queryCount ≠ j)
    (hm : h.game.prf = true → h.mode ≠ .hook)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
      t).run (h, c))) : IdealRunInv j z.2 := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
      (hybRuleAt_ne_oracle j _ hj) hm, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨hcl, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz'
  refine ⟨fun hle => hinv.1 (le_trans (by rw [hcl]; exact Nat.le_add_right _ _) hle),
    fun hp' hmo => absurd hmo ?_⟩
  rcases hp hp' with ⟨hp0, hmo'⟩ | ⟨hmo', -⟩
  · rw [hmo']
    exact hm hp0
  · rw [hmo']
    exact hybRuleAt_entryMode_ne_oracle j _ hj

/-- Let `t` be a query that is not counted. Then the oracle `t` of the ideal run from `(h, c)`,
followed by `freshSeedMode`, has the distribution of the oracle `t` of the deferred `H_j^Π` from
`freshSeedMode h`. -/
private theorem idealStep_of_not_countedQuery {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false) (h : HybState S X R) (c : (X →ₒ X).QueryCache) :
    ((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT t).run (h, c) >>=
        (fun z => pure (z.1, freshSeedMode z.2.1)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b F t).run
        (freshSeedMode h) := by
  rw [flattenStateT_hybImpl_run_of_not_countedQuery prp prg _ true _ b F ht h c,
    hybImpl_run_of_not_countedQuery prp prg b F (pure : X → ProbComp X) true (hybRuleAt j .oracle)
      (hybRuleAt j .uniformSeed) ht h]
  simp only [bind_map_left]
  rw [hybImpl_run_freshSeedMode_of_not_countedQuery prp prg b F true _ ht h]

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let `t` be a query that is not counted. Then every
state that the oracle `t` of the ideal run reaches from `(h, c)` satisfies `IdealRunInv j`. -/
private theorem idealRunInv_of_not_countedQuery {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false)
    (h : HybState S X R) (c : (X →ₒ X).QueryCache) (hinv : IdealRunInv j (h, c))
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
      t).run (h, c))) : IdealRunInv j z.2 := by
  rw [flattenStateT_hybImpl_run_of_not_countedQuery prp prg _ true _ b F ht h c, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨hcl, hca, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz'
  simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcl
  refine ⟨fun hle => hinv.1 (hcl ▸ hle), fun hp' hmo => ?_⟩
  rcases hp hp' with ⟨hp0, hmo'⟩ | ⟨-, hcl'⟩
  · obtain ⟨hj, hsub⟩ := hinv.2 hp0 (hmo' ▸ hmo)
    exact ⟨hcl ▸ hj, fun x hx => hca x (hsub x hx)⟩
  · omega

/-! ## Steps that may call the hook -/

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j`. Then the hook is
not live at `h`, and the random-oracle cache `c` is empty. -/
private theorem idealRunInv_of_clock_eq {h : HybState S X R} {c : (X →ₒ X).QueryCache}
    (hinv : IdealRunInv j (h, c))
    (hj : h.queryCount = j) : (h.game.prf = true → h.mode ≠ .hook) ∧ c = ∅ :=
  ⟨fun hp hmo => absurd (hinv.2 hp hmo).1 (by dsimp only; omega), hinv.1 hj.le⟩

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then `process(I)` of the ideal run from `(h, c)`, followed by `freshSeedMode`, has the
distribution of `process(I)` of the deferred `H_j^Π` from `freshSeedMode h`. -/
private theorem idealStep_process (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
    (fun x => (x.1.1, freshSeedMode x.1.2)) <$>
        ((hybProcess prp prg roHook true (hybRuleAt j .oracle) i).run h).run c =ᵈ
      (hybProcess prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) i).run
        (freshSeedMode h) := by
  rw [hybProcess_run, hybProcess_run]
  by_cases hp : h.game.prf = true
  · simp only [freshSeedMode, hp, ↓reduceIte, StateT.run_pure, map_pure, HybState.tick,
      EvalDistEq.refl]
  · have hj : h.queryCount = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl⟩ := idealRunInv_of_clock_eq j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [freshSeedMode_eq_self hm]
    have hlO : hybRuleAt j (.oracle : UpdateRule S R) h.queryCount = .oracle := by
      simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
    have hlU : hybRuleAt j (.uniformSeed : UpdateRule S R) h.queryCount = .uniformSeed := by
      simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
        hybUp, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc,
        pure_bind, freshSeedMode, HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlU, StateT.run_bind,
          StateT.run_pure, hybUp, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
          bind_assoc, pure_bind, freshSeedMode, HybState.tick, EvalDistEq.refl]
      | some x =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlU, StateT.run_bind,
          StateT.run_pure, hybUp, roHook, randomOracle.run_eq,
          QueryCache.empty_apply, monadLift_self, map_bind, map_pure, bind_assoc, pure_bind,
          freshSeedMode, HybState.tick, bind_map_left]
        exact EvalDistEq.refl _

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, c)` satisfy `IdealRunInv j`. Then `(h.tick, c)`, with the query counter of `h` advanced
by one, satisfies `IdealRunInv j`. -/
private theorem idealRunInv_tick {h : HybState S X R} {c : (X →ₒ X).QueryCache}
    (hinv : IdealRunInv j (h, c)) : IdealRunInv j (h.tick, c) :=
  ⟨fun hle => hinv.1 (show h.queryCount ≤ j by dsimp only [HybState.tick] at hle; omega),
    fun hp hmo => by
      obtain ⟨hj, hsub⟩ := hinv.2 hp hmo
      exact ⟨by dsimp only [HybState.tick] at hj ⊢; omega, hsub⟩⟩

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `s = (h, c)` be a hybrid state and a random-oracle cache, with the query counter of `h` past
`j`. If the hook is live at `h`, let every point of `c` be a key of the hybrid cache of `h`. Then
`s` satisfies `IdealRunInv j`. -/
private theorem idealRunInv_of_lt {s : HybState S X R × (X →ₒ X).QueryCache}
    (hcl : j < s.1.queryCount)
    (hsub : s.1.game.prf = true → s.1.mode = .hook → ∀ x, s.2 x ≠ none → s.1.cache x ≠ none) :
    IdealRunInv j s :=
  ⟨fun hle => absurd hle (by omega), fun hp hmo => ⟨hcl, hsub hp hmo⟩⟩

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then every point of the random-oracle cache `c` is a key of the hybrid cache of `h`,
and the queryCount of `h` is at least `j`. -/
private theorem idealRunInv_cache_subset {h : HybState S X R} {c : (X →ₒ X).QueryCache}
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
    (∀ x, c x ≠ none → h.cache x ≠ none) ∧ j ≤ h.queryCount := by
  rcases hjC with hj | ⟨hp, hmo⟩
  · refine ⟨fun x hx => absurd ?_ hx, hj.ge⟩
    rw [(idealRunInv_of_clock_eq j hinv hj).2]
    rfl
  · obtain ⟨hj, hsub⟩ := hinv.2 hp hmo
    exact ⟨hsub, hj.le⟩

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then every state that `process(I)` of the ideal run reaches from `(h, c)` satisfies
`IdealRunInv j`. -/
private theorem idealRunInv_process (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybProcess prp prg roHook true (hybRuleAt j .oracle) i).run h).run c)) :
    IdealRunInv j s := by
  rw [hybProcess_run] at hs
  by_cases hp : h.game.prf = true
  · simp only [hp, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealRunInv_tick j hinv
  · have hj : h.queryCount = j := hjC.resolve_right fun h' => hp h'.1
    simp only [hp, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, map_bind,
      map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hs
    obtain ⟨w, -, rfl⟩ := hs
    exact idealRunInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
      absurd hp' Bool.false_ne_true

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then `chall-prng(I)` of the ideal run from `(h, c)`, followed by `freshSeedMode`, has
the distribution of `chall-prng(I)` of the deferred `H_j^Π` from `freshSeedMode h`. -/
private theorem idealStep_challPrng (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
    (fun x => (x.1.1, freshSeedMode x.1.2)) <$>
        ((hybChallPrng prp prg roHook true (hybRuleAt j .oracle) b i).run h).run c =ᵈ
      (hybChallPrng prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b i).run
        (freshSeedMode h) := by
  rw [hybChallPrng_run, hybChallPrng_run]
  by_cases hp : h.game.prf = true
  · simp only [freshSeedMode, hp, ↓reduceIte, Bool.or_true, StateT.run_pure, map_pure,
      HybState.tick, EvalDistEq.refl]
  · have hj : h.queryCount = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl⟩ := idealRunInv_of_clock_eq j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [freshSeedMode_eq_self hm]
    have hlO : hybRuleAt j (.oracle : UpdateRule S R) h.queryCount = .oracle := by
      simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
    have hlU : hybRuleAt j (.uniformSeed : UpdateRule S R) h.queryCount = .uniformSeed := by
      simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.or_false, ↓reduceIte, StateT.run_pure, map_pure, freshSeedMode,
        HybState.tick, Bool.false_eq_true, EvalDistEq.refl]
    · cases i with
      | none =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlU,
          StateT.run_bind, StateT.run_pure, hybUp, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, freshSeedMode, HybState.tick, EvalDistEq.refl]
      | some x =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlU,
          StateT.run_bind, StateT.run_pure, hybUp, roHook,
          randomOracle.run_eq, QueryCache.empty_apply, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, freshSeedMode, HybState.tick,
          bind_map_left] <;>
          exact EvalDistEq.refl _

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then every state that `chall-prng(I)` of the ideal run reaches from `(h, c)` satisfies
`IdealRunInv j`. -/
private theorem idealRunInv_challPrng (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrng prp prg roHook true (hybRuleAt j .oracle) b i).run h).run c)) :
    IdealRunInv j s := by
  rw [hybChallPrng_run] at hs
  by_cases hr : ((i.isSome && h.game.corr) || h.game.prf) = true
  · simp only [hr, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealRunInv_tick j hinv
  · have hp : h.game.prf = false := by
      cases hpf : h.game.prf
      · rfl
      · simp only [hpf, Bool.or_true, not_true_eq_false] at hr
    have hj : h.queryCount = j := hjC.resolve_right fun h' => absurd h'.1 (by simp only [hp,
      Bool.false_eq_true, not_false_eq_true])
    cases b <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
      StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc, pure_bind,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hs
    · obtain ⟨w, -, rfl⟩ := hs
      exact idealRunInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
        absurd hp' (by simp only [hp, Bool.false_eq_true, not_false_eq_true])
    · obtain ⟨w, -, r, -, rfl⟩ := hs
      exact idealRunInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
        absurd hp' (by simp only [hp, Bool.false_eq_true, not_false_eq_true])

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then `chall-prf(I)` of the ideal run from `(h, c)`, followed by `freshSeedMode`, has
the distribution of `chall-prf(I)` of the deferred `H_j^Π` from `freshSeedMode h`. -/
private theorem idealStep_challPrf (i : X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)) :
    (fun x => (x.1.1, freshSeedMode x.1.2)) <$>
        ((hybChallPrf prp prg roHook (hybRuleAt j .oracle) b F i).run h).run c =ᵈ
      (hybChallPrf prp prg (pure : X → ProbComp X) (hybRuleAt j .uniformSeed) b F i).run
        (freshSeedMode h) := by
  rw [hybChallPrf_run, hybChallPrf_run]
  by_cases hc : (h.game.corr || h.game.prng) = true
  · cases hp : h.game.prf <;> simp only [freshSeedMode, hp, hc, ↓reduceIte, Bool.false_eq_true,
      StateT.run_pure, map_pure, HybState.tick, EvalDistEq.refl]
  · have hc' : (h.game.corr || h.game.prng) = false := by simpa only [Bool.not_eq_true] using hc
    obtain ⟨hsub, -⟩ := idealRunInv_cache_subset j hinv hjC
    by_cases hp : h.game.prf = true
    · by_cases hmo : h.mode = .hook
      · have hcl : j < h.queryCount := (hinv.2 hp hmo).1
        have hl : hybRuleAt j (.oracle : UpdateRule S R) h.queryCount = .real := by
          simp only [hybRuleAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybRule,
              Nat.not_lt_of_gt hcl]
        have hl' : hybRuleAt j (.uniformSeed : UpdateRule S R) h.queryCount = .real := by
          simp only [hybRuleAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybRule,
              Nat.not_lt_of_gt hcl]
        have hr : freshSeedMode h = { h with mode := .freshSeed } := by
          simp only [freshSeedMode, hp, hmo, ↓reduceIte, EvalMode.toFreshSeed]
        simp only [hr, hp, hmo, hl, hl', hc', Bool.false_eq_true, ↓reduceIte]
        cases hk : h.cache i with
        | some p =>
          simp only [StateT.run_pure, map_pure, freshSeedMode, HybState.tick, EvalMode.toFreshSeed,
            ↓reduceIte, EvalDistEq.refl]
        | none =>
          have hci : c i = none := by
            by_contra hne
            exact hsub i hne hk
          simp only [StateT.run_bind, StateT.run_pure, hybUpMiss, roHook, randomOracle.run_eq, hci,
            map_bind, map_pure, bind_assoc, pure_bind, bind_map_left, freshSeedMode,
            HybState.tick, EvalMode.toFreshSeed, ↓reduceIte, monadLift_self]
          exact EvalDistEq.refl _
      · have hj : h.queryCount = j := hjC.resolve_right fun h' => hmo h'.2
        obtain ⟨hm, rfl⟩ := idealRunInv_of_clock_eq j hinv hj
        have hlO : hybRuleAt j (.oracle : UpdateRule S R) h.queryCount = .oracle := by
          simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
        have hlU : hybRuleAt j (.uniformSeed : UpdateRule S R) h.queryCount = .uniformSeed := by
          simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
        rw [freshSeedMode_eq_self hm]
        cases hk : h.cache i <;> cases hmo' : h.mode <;>
          simp only [hmo', not_true_eq_false, not_false_eq_true, reduceCtorEq] at hmo <;>
          simp only [hp, hc', hlO, hlU, hmo', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, hybUpMiss, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
            bind_assoc, pure_bind, freshSeedMode, HybState.tick, EvalMode.toFreshSeed,
            EvalDistEq.refl]
    · have hj : h.queryCount = j := hjC.resolve_right fun h' => hp h'.1
      obtain ⟨-, rfl⟩ := idealRunInv_of_clock_eq j hinv hj
      have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
      have hlO : hybRuleAt j (.oracle : UpdateRule S R) h.queryCount = .oracle := by
        simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
      have hlU : hybRuleAt j (.uniformSeed : UpdateRule S R) h.queryCount = .uniformSeed := by
        simp only [hybRuleAt, Function.update_apply, hj, ↓reduceIte]
      rw [freshSeedMode_eq_self fun h' => absurd h' hp]
      cases hk : h.cache i with
      | some p =>
        simp only [hp', hc', hlO, hlU, Bool.false_eq_true, ↓reduceIte, UpdateRule.entryMode,
          StateT.run_pure, map_pure, freshSeedMode, HybState.tick, EvalMode.toFreshSeed,
          EvalDistEq.refl]
      | none =>
        simp only [hp', hc', hlO, hlU, Bool.false_eq_true, ↓reduceIte, UpdateRule.entryMode,
          StateT.run_bind, StateT.run_pure, hybUpMiss, roHook, randomOracle.run_eq,
          QueryCache.empty_apply, monadLift_self, map_bind, map_pure,
          bind_assoc, pure_bind, bind_map_left, freshSeedMode, HybState.tick,
          EvalMode.toFreshSeed]
        exact EvalDistEq.refl _

/-- Let `w` be a possible result of the cache miss at the input `I`, at any rule and with any
cache-miss mode, with the seed evaluator `roHook` from the random-oracle cache `c`. Let `x ≠ I`.
Then the random-oracle cache of `w` agrees with `c` at `x`. -/
private theorem hybUpMiss_roHook_cache (ℓ : UpdateRule S R) (mode : EvalMode) (σ : Option S) (i : X)
    (c : (X →ₒ X).QueryCache) {w : ((S × R) × Option S) × (X →ₒ X).QueryCache}
    (hw : w ∈ support ((hybUpMiss prp prg roHook ℓ mode σ i).run c)) {x : X} (hx : x ≠ i) :
    w.2 x = c x := by
  have hlift : ∀ {α : Type} (p : ProbComp α) {v : α × (X →ₒ X).QueryCache},
      v ∈ support ((monadLift p : StateT ((X →ₒ X).QueryCache) ProbComp α).run c) → v.2 = c := by
    intro α p v hv
    simp only [StateT.run_monadLift, monadLift_self, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hv
    obtain ⟨a, -, rfl⟩ := hv
    rfl
  cases ℓ <;> cases mode
  all_goals first
    | (simp only [hybUpMiss, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
       subst hw
       rfl)
    | (simp only [hybUpMiss, StateT.run_map, roHook, randomOracle.run_eq, support_map,
         Set.mem_image] at hw
       obtain ⟨v, hv, rfl⟩ := hw
       cases hci : c i <;> simp only [hci, support_bind, support_pure, Set.mem_iUnion,
         Set.mem_singleton_iff, exists_prop] at hv
       · obtain ⟨u, -, rfl⟩ := hv
         exact QueryCache.cacheQuery_of_ne _ _ hx
       · subst hv
         rfl)
    | rw [hlift _ hw]

/-- Let `(h, c)` satisfy `IdealRunInv j`, and let the query counter of `h` be `j` or the hook be
live at `h`. Then every state that `chall-prf(I)` of the ideal run reaches from `(h, c)` satisfies
`IdealRunInv j`. -/
private theorem idealRunInv_challPrf (i : X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealRunInv j (h, c)) (hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrf prp prg roHook (hybRuleAt j .oracle) b F i).run h).run c)) :
    IdealRunInv j s := by
  rw [hybChallPrf_run] at hs
  by_cases hc : (h.game.corr || h.game.prng) = true
  · simp only [hc, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealRunInv_tick j hinv
  · obtain ⟨hsub, hjle⟩ := idealRunInv_cache_subset j hinv hjC
    cases hk : h.cache i with
    | some p =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, StateT.run_pure, map_pure,
        support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact idealRunInv_of_lt j (by dsimp only [HybState.tick]; omega) fun _ _ => hsub
    | none =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, StateT.run_bind, StateT.run_pure,
        map_bind, map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hs
      obtain ⟨w, hw, rfl⟩ := hs
      refine idealRunInv_of_lt j (by dsimp only [HybState.tick]; omega) fun _ _ x hx => ?_
      dsimp only at hx ⊢
      by_cases hxi : x = i
      · subst hxi
        simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
      · rw [Function.update_of_ne hxi]
        rw [hybUpMiss_roHook_cache prp prg _ _ _ i c hw hxi] at hx
        exact hsub x hx

/-! ## The ideal run and the ideal PRF experiment -/

/-- Let `s` satisfy `IdealRunInv j`. Then every state that an oracle `t` of the ideal run reaches
from `s` satisfies `IdealRunInv j`. -/
theorem idealRunInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (X →ₒ X).QueryCache) (hinv : IdealRunInv j s)
    (z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache))
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
      t).run s)) : IdealRunInv j z.2 := by
  obtain ⟨h, c⟩ := s
  cases ht : isCountedQuery t
  · exact idealRunInv_of_not_countedQuery prp prg j b F ht h c hinv hz
  by_cases hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)
  · have hz' := flattenStateT_support_snd _ t h c hz
    rcases t with ((((q | i) | i) | i) | u)
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
    · exact idealRunInv_process prp prg j i h c hinv hjC hz'
    · exact idealRunInv_challPrf prp prg j b F i h c hinv hjC hz'
    · exact idealRunInv_challPrng prp prg j b i h c hinv hjC hz'
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact idealRunInv_hookFree prp prg j b F t h c hinv hjC.1 hjC.2 hz

/-- Let `s = (h, c)` satisfy `IdealRunInv j`. Then every oracle `t` of the ideal run from `s`,
followed by `freshSeedMode`, has the distribution of the oracle `t` of the deferred `H_j^Π` from
`freshSeedMode h`. -/
private theorem idealStep (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (X →ₒ X).QueryCache) (hinv : IdealRunInv j s) :
    ((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT t).run s >>=
        (fun z => (pure (freshSeedMode z.2.1) : ProbComp (HybState S X R)) >>=
          fun u => pure (z.1, u)) =ᵈ
      (pure (freshSeedMode s.1) : ProbComp (HybState S X R)) >>=
        fun u => (hybImpl prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b F
          t).run u := by
  obtain ⟨h, c⟩ := s
  simp only [pure_bind]
  cases ht : isCountedQuery t
  · exact idealStep_of_not_countedQuery prp prg j b F ht h c
  by_cases hjC : h.queryCount = j ∨ (h.game.prf = true ∧ h.mode = .hook)
  · rw [flattenStateT_run_bind_pure _ t (fun s => freshSeedMode s.1)]
    rcases t with ((((q | i) | i) | i) | u)
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
    · exact idealStep_process prp prg j i h c hinv hjC
    · exact idealStep_challPrf prp prg j b F i h c hinv hjC
    · exact idealStep_challPrng prp prg j b i h c hinv hjC
    · simp only [isCountedQuery, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact idealStep_hookFree prp prg j b F t h c hjC.1 hjC.2

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `σ₀` be a current state, drawn or not. Then the initial hybrid state on `σ₀`, together with
the empty random-oracle cache, satisfies `IdealRunInv j`. -/
theorem idealRunInv_init (σ₀ : Option S) :
    IdealRunInv j (HybState.init (X := X) (R := R) σ₀, (∅ : (X →ₒ X).QueryCache)) :=
  ⟨fun _ => rfl, fun hp => absurd hp (by simp only [HybState.init, initGameState,
    Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `A` be a PRF-PRNG adversary and `F : X → R` a function. Then `A` on the ideal run on `F`,
from the initial hybrid state and the empty random-oracle cache, has the output distribution of
`A` on the deferred `H_j^Π` on `F`, from the initial hybrid state. In both initial hybrid states
the current state is not drawn. -/
private theorem idealRun_evalDistEq (adversary : PPPAdversary S X R) :
    (simulateQ (hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
        adversary).run' (HybState.init none, ∅) =ᵈ
      (simulateQ (hybImpl prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b F)
        adversary).run' (HybState.init none) := by
  have hinit : freshSeedMode (HybState.init (X := X) (R := R) (none : Option S)) =
      HybState.init none := freshSeedMode_eq_self fun hp => absurd hp (by
    simp only [HybState.init, initGameState, Bool.false_eq_true, not_false_eq_true])
  refine (simulateQ_run'_evalDistEq_of_intertwine
    (hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
    (hybImpl prp prg (pure : X → ProbComp X) true (hybRuleAt j .uniformSeed) b F)
    (fun s => (pure (freshSeedMode s.1) : ProbComp (HybState S X R))) (IdealRunInv j)
    (fun t s hs z hz => idealRunInv_step prp prg j b F t s hs z hz)
    (fun t s hs => idealStep prp prg j b F t s hs) adversary _ (idealRunInv_init j none)).trans ?_
  rw [pure_bind, hinit]

/-- Let `A` be a PRF-PRNG adversary, `b` a world and `j` a position. Then the ideal PRF experiment
of `prfRed prp prg j b A` has the output distribution of `H_j^Π`. -/
theorem prfIdealExperiment_prfRed_evalDistEq [SampleableType (X → R)]
    (adversary : PPPAdversary S X R) :
    PRFScheme.prfIdealExperiment (prfRed prp prg j b adversary) =ᵈ
      hybGamePi prp prg j b adversary := by
  have hhook : (fun x => simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
      (PRFScheme.functionQuery x)) = (roHook : X → StateT ((X →ₒ X).QueryCache) ProbComp X) :=
    funext fun x => PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery x
  rw [PRFScheme.prfIdealExperiment, simulateQ_prfRed prp prg j b _
    (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) adversary, hhook]
  refine EvalDistEq.trans ?_ (hybExp_defer_evalDistEq prp prg pure (hybRuleAt j .uniformSeed) b
    adversary)
  simp only [hybExp, ↓reduceIte, pure_bind, StateT.run'_eq, StateT.run_bind, liftM,
    StateT.run_monadLift, monadLift_self, bind_assoc, map_bind]
  refine EvalDistEq.bind_right _ fun F => ?_
  rw [← StateT.run'_eq, ← simulateQ_flattenStateT_run']
  exact idealRun_evalDistEq prp prg j b F adversary

end PRFPRNGScheme
