/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Hybrids

/-!
# One step of the hybrid oracles, and the cache-miss mode invariant

This module states what one query of the hybrid oracles changes in the query counter, the cache, the
flag `prf` and the cache-miss mode of the hybrid state. It proves that one query preserves the
cache-miss mode invariant `ModeInv j`.

**Setting.** The hybrid oracles `hybImpl`, with a rule function `rules` and a seed evaluator
`evalSeed`, are those of `Security.Hybrids`. That module defines the terms counted query
(`isCountedQuery`), query counter, cache, cache-miss mode, PRF entry, rule and position. In this
module the hook runs in `OracleComp spec'` for an oracle specification `spec'` with a lift from
`ProbComp`.
- `HybStep rules t h s` relates a hybrid state `h` to a state `s` after the query `t`:
  1. The query counter of `s` is the query counter of `h` plus one if `t` is a counted query, and
     the query counter of `h` if not.
  2. Every input that has a pair in the cache of `h` has a pair in the cache of `s`.
  3. If `prf` is set in `s`, then either `prf` is set in `h` and `s` has the cache-miss mode of `h`,
     or the cache-miss mode of `s` is the one that a PRF entry with rule `rules k` sets, for the
     query counter `k` of `h`, and the query counter of `s` is `k + 1`.
- `prfAfter h t` is the value of the flag `prf` after the query `t` from `h`: `prf` is set if it
  is set in `h`, or if `t` is an accepted `chall-prf`.
- `ModeInv j h` is the *cache-miss mode invariant* below position `j`: if `prf` is set in `h` and
  the queryCount of `h` is at most `j`, then the cache-miss mode of `h` is `freshSeed`.

**Main results.** Let `z` be a possible result of the query `t` from the hybrid state `h`, and let
`s` be the state of `z`.
- `HybStep rules t h s` holds (`hybImpl_support`).
- In addition, the flag `prf` of `s` is `prfAfter h t`, and `s` has the cache-miss mode of `h` if
  `prf` is set in `h` (`hybImpl_support_full`).
- Assume that a PRF entry at every position `k < j` sets the cache-miss mode to `freshSeed`. Then
  `ModeInv j h` gives `ModeInv j s` (`hybImpl_modeInv`). The rule functions `hybRuleAt j ℓ` satisfy
  the assumption (`hybRuleAt_entryMode_of_lt`).
- A query that is not counted is a query of the uniform oracle or of `corr`
  (`eq_unif_or_corr_of_not_countedQuery`), and its run does not depend on the rule function
  (`hybImpl_run_of_not_countedQuery`).

`Security.LastHybrid`, the modules of `Security.Reduction` and `Security.Switching.Entry` use
these results.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) {ι' : Type} {spec' : OracleSpec ι'}
  [MonadLiftT ProbComp (OracleComp spec')] (evalSeed : X → OracleComp spec' X) (defer : Bool)
  (rules : ℕ → UpdateRule S R) (b : Bool) (F : X → R)

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `t` be a query that is not counted. Then `t` is a query of the uniform oracle or of
`corr`. -/
theorem eq_unif_or_corr_of_not_countedQuery {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false) :
    (∃ n, t = pppSecuritySpec.OUnif n) ∨ t = pppSecuritySpec.OCorr := by
  rcases t with ((((n | i) | i) | i) | ⟨⟩)
  · exact .inl ⟨n, rfl⟩
  · simp only [isCountedQuery, Bool.true_eq_false] at ht
  · simp only [isCountedQuery, Bool.true_eq_false] at ht
  · simp only [isCountedQuery, Bool.true_eq_false] at ht
  · exact .inr rfl

omit [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let `t` be a query that is not counted, `h` a hybrid state, and `rules₁` and `rules₂` rule
functions. Then `t` has the same run from `h` in the hybrid with `rules₁` and in the hybrid with
`rules₂`. The hybrid oracles run over any monad `m` with a lift from `ProbComp`. -/
theorem hybImpl_run_of_not_countedQuery {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (evalSeed : X → m X) (defer : Bool)
    (rules₁ rules₂ : ℕ → UpdateRule S R) {t : (pppSecuritySpec S X R).Domain}
    (ht : isCountedQuery t = false) (h : HybState S X R) :
    (hybImpl prp prg evalSeed defer rules₁ b F t).run h =
    (hybImpl prp prg evalSeed defer rules₂ b F t).run h := by
  rcases eq_unif_or_corr_of_not_countedQuery ht with ⟨n, rfl⟩ | rfl <;> rfl

/-- The relation between a hybrid state `h` and a state `s` after the query `t`, with the rule
function `rules`. It is the conjunction of three properties.
1. The query counter of `s` is the query counter of `h` plus one if `t` is a counted query, and the
   query counter of `h` if not.
2. Every input that has a pair in the cache of `h` has a pair in the cache of `s`.
3. If `prf` is set in `s`, then either `prf` is set in `h` and `s` has the cache-miss mode of `h`,
   or the cache-miss mode of `s` is `(rules k).entryMode` for the query counter `k` of `h`, and the
   query counter of `s` is `k + 1`. -/
def HybStep (rules : ℕ → UpdateRule S R) (t : (pppSecuritySpec S X R).Domain)
    (h s : HybState S X R) : Prop :=
  s.queryCount = h.queryCount + (if isCountedQuery t then 1 else 0) ∧
    (∀ x, h.cache x ≠ none → s.cache x ≠ none) ∧ (s.game.prf = true →
    (h.game.prf = true ∧ s.mode = h.mode) ∨
      (s.mode = (rules h.queryCount).entryMode ∧ s.queryCount = h.queryCount + 1))

/-- The flag `prf` after the query `t` from the hybrid state `h`. It is set if `prf` is set in
`h`, or if `t` is a `chall-prf` query and neither `corr` nor `prng` is set in `h`. -/
def prfAfter (h : HybState S X R) : (pppSecuritySpec S X R).Domain → Bool
  | pppSecuritySpec.OChallPrf _ => h.game.prf || !(h.game.corr || h.game.prng)
  | _ => h.game.prf

/-- Let `z` be a possible result of the query `t` of the hybrid from the hybrid state `h`, and
let `s` be the state of `z`. Then `HybStep rules t h s` holds, the flag `prf` of `s` is
`prfAfter h t`, and `s` has the cache-miss mode of `h` if `prf` is set in `h`. -/
theorem hybImpl_support_full (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg evalSeed defer rules b F t).run h)) :
    HybStep rules t h z.2 ∧ z.2.game.prf = prfAfter h t ∧
      (h.game.prf = true → z.2.mode = h.mode) := by
  have hs : z.2 ∈ support (Prod.snd <$> (hybImpl prp prg evalSeed defer rules b F t).run h) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  clear hz
  generalize z.2 = s at hs
  rcases t with ((((n | i) | i) | i) | u)
  · change s ∈ support (Prod.snd <$> (hybUnif n : StateT (HybState S X R) _ _).run h) at hs
    simp only [hybUnif_run, Functor.map_map, support_map, Set.mem_image] at hs
    obtain ⟨a, -, rfl⟩ := hs
    exact ⟨⟨rfl, fun _ hx => hx, fun hp => Or.inl ⟨hp, rfl⟩⟩, rfl, fun _ => rfl⟩
  · change s ∈ support (Prod.snd <$> (hybProcess prp prg evalSeed defer rules i).run h) at hs
    rw [hybProcess_run] at hs
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨⟨rfl, fun _ hx => hx, fun _ => Or.inl ⟨hp, rfl⟩⟩, rfl, fun _ => rfl⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hs
      obtain ⟨p, -, rfl⟩ := hs
      exact ⟨⟨rfl, fun _ hx => hx, fun h' => absurd h' Bool.false_ne_true⟩,
        (Bool.eq_false_iff.mpr hp).symm, fun _ => rfl⟩
  · change s ∈ support (Prod.snd <$> (hybChallPrf prp prg evalSeed rules b F i).run h) at hs
    rw [hybChallPrf_run] at hs
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨⟨rfl, fun _ hx => hx, fun h' => Or.inl ⟨h', rfl⟩⟩, ?_, fun _ => rfl⟩
      simp only [prfAfter, HybState.tick, hc, Bool.not_true, Bool.or_false]
    · have hmode : ∀ s' : HybState S X R, s'.queryCount = h.queryCount + 1 →
          (∀ x, h.cache x ≠ none → s'.cache x ≠ none) →
          s'.mode = (if h.game.prf = true then h.mode else (rules h.queryCount).entryMode) →
          s'.game.prf = true →
          HybStep rules (Sum.inl (Sum.inl (Sum.inr i))) h s' ∧
            s'.game.prf = prfAfter h (Sum.inl (Sum.inl (Sum.inr i))) ∧
            (h.game.prf = true → s'.mode = h.mode) := by
        intro s' hcl hca hm hp'
        refine ⟨⟨hcl, hca, fun _ => ?_⟩, ?_, fun hp => ?_⟩
        · by_cases hp : h.game.prf = true
          · simp only [hp, ↓reduceIte] at hm
            exact Or.inl ⟨hp, hm⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm
            exact Or.inr ⟨hm, hcl⟩
        · simp only [prfAfter, hp', Bool.eq_false_iff.mpr hc, Bool.not_false, Bool.or_true]
        · simpa only [hp, ↓reduceIte] using hm
      cases hk : h.cache i <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, map_bind,
        map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hs
      · obtain ⟨w, -, rfl⟩ := hs
        refine hmode _ rfl (fun x hx => ?_) rfl rfl
        by_cases hxi : x = i
        · subst hxi
          simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
        · simpa only [Function.update_of_ne hxi] using hx
      · subst hs
        exact hmode _ rfl (fun _ hx => hx) rfl rfl
  · change s ∈ support (Prod.snd <$> (hybChallPrng prp prg evalSeed defer rules b i).run h) at hs
    rw [hybChallPrng_run] at hs
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨⟨rfl, fun _ hx => hx, fun h' => Or.inl ⟨h', rfl⟩⟩, rfl, fun _ => rfl⟩
    · have hp : h.game.prf = false := by
        cases hpf : h.game.prf
        · rfl
        · simp only [hpf, Bool.or_true, not_true_eq_false] at hc
      cases b <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, pure_bind,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hs
      · obtain ⟨p, -, rfl⟩ := hs
        exact ⟨⟨rfl, fun _ hx => hx, fun h' => absurd h' (by simp only [hp, Bool.false_eq_true,
          not_false_eq_true])⟩, rfl, fun _ => rfl⟩
      · obtain ⟨p, -, r, -, rfl⟩ := hs
        exact ⟨⟨rfl, fun _ hx => hx, fun h' => absurd h' (by simp only [hp, Bool.false_eq_true,
          not_false_eq_true])⟩, rfl, fun _ => rfl⟩
  · change s ∈ support (Prod.snd <$> (hybCorr () : StateT (HybState S X R) _ _).run h) at hs
    rw [hybCorr_run] at hs
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨⟨rfl, fun _ hx => hx, fun h' => Or.inl ⟨h', rfl⟩⟩, rfl, fun _ => rfl⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hs
      obtain ⟨σ, -, rfl⟩ := hs
      exact ⟨⟨rfl, fun _ hx => hx, fun h' => absurd h' Bool.false_ne_true⟩,
        (Bool.eq_false_iff.mpr hp).symm, fun _ => rfl⟩

/-- Let `z` be a possible result of the query `t` of the hybrid from the hybrid state `h`, and
let `s` be the state of `z`. Then `HybStep rules t h s` holds. -/
theorem hybImpl_support (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg evalSeed defer rules b F t).run h)) : HybStep
        rules t h z.2 :=
  (hybImpl_support_full prp prg evalSeed defer rules b F t h hz).1

/-- The *cache-miss mode invariant* below position `j`: if `prf` is set in the hybrid state `h` and
the queryCount of `h` is at most `j`, then the cache-miss mode of `h` is `freshSeed`. -/
def ModeInv (j : ℕ) (h : HybState S X R) : Prop :=
  h.game.prf = true → h.queryCount ≤ j → h.mode = .freshSeed

/-- Let `rules` be a rule function such that a PRF entry at every position `k < j` sets the
cache-miss mode to `freshSeed`, and let the hybrid state `h` satisfy `ModeInv j`. Let `z` be a
possible result of the query `t` of the hybrid with `rules` from `h`. Then the state of `z`
satisfies `ModeInv j`. -/
theorem hybImpl_modeInv {j : ℕ} (hl : ∀ k < j, (rules k).entryMode = .freshSeed)
    (t : (pppSecuritySpec S X R).Domain) {h : HybState S X R} (hh : ModeInv j h)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg evalSeed defer rules b F t).run h)) : ModeInv j z.2 := by
  obtain ⟨hcl, -, hm⟩ := hybImpl_support prp prg evalSeed defer rules b F t h hz
  intro hp hj
  rcases hm hp with ⟨hp', hmode⟩ | ⟨hmode, hcl'⟩
  · rw [hmode]
    exact hh hp' (le_trans (by rw [hcl]; exact Nat.le_add_right _ _) hj)
  · rw [hmode]
    exact hl _ (by omega)

end PRFPRNGScheme
