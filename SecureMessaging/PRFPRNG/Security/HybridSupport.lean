/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.FactC

/-!
# PRF-PRNG security of `fromPRPPRG` — reachable hybrid states

Facts about the states that one oracle of the hybrid can reach from a state `h`
(`hybImpl_support`): the clock ticks exactly on an attempt, the cache keeps its entries, and the
evaluator changes only at a PRF entry, which ticks the clock. The flag `prf` after the step is
`prfAfter h t`, and the evaluator stays once `prf` holds (`hybImpl_support_full`). The evaluator
hook may run in any oracle computation that lifts `ProbComp`, for example with the function oracle
of the PRF game.

`ModeInv j` says that a PRF entry before position `j` sets the evaluator `ρ`. Every hybrid whose
levels below `j` select `ρ` at a PRF entry preserves it (`hybImpl_modeInv`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) {ι' : Type} {spec' : OracleSpec ι'}
  [MonadLiftT ProbComp (OracleComp spec')] (ev : X → OracleComp spec' X) (lazy : Bool)
  (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R)

/-- Whether a query is an attempt: a call of `process`, `chall-prf` or `chall-prng`. -/
def isAttempt : (pppSecuritySpec S X R).Domain → Bool
  | .inl (.inl (.inl (.inl _))) => false
  | .inr _ => false
  | _ => true

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `t` be no attempt. Then `t` is a query of the uniform oracle or of `corr`. -/
theorem eq_unif_or_corr_of_not_attempt {t : (pppSecuritySpec S X R).Domain}
    (ht : isAttempt t = false) :
    (∃ n, t = .inl (.inl (.inl (.inl n)))) ∨ ∃ u, t = .inr u := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact .inl ⟨n, rfl⟩
  · simp only [isAttempt, Bool.true_eq_false] at ht
  · simp only [isAttempt, Bool.true_eq_false] at ht
  · simp only [isAttempt, Bool.true_eq_false] at ht
  · exact .inr ⟨u, rfl⟩

omit [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let `t` be no attempt. Then the oracle `t` of the hybrid does not read the level function. -/
theorem hybImpl_run_of_not_attempt {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    [SampleableType S] [SampleableType X] [SampleableType R] (ev : X → m X) (lazy : Bool)
    (lvl₁ lvl₂ : ℕ → WorkLevel S R) {t : (pppSecuritySpec S X R).Domain}
    (ht : isAttempt t = false) (h : HybState S X R) :
    (hybImpl prp prg ev lazy lvl₁ b F t).run h = (hybImpl prp prg ev lazy lvl₂ b F t).run h := by
  rcases eq_unif_or_corr_of_not_attempt ht with ⟨n, rfl⟩ | ⟨u, rfl⟩ <;> rfl

/-- The properties of a state `s` that the query `t` reaches from `h`: the clock ticks exactly on an
attempt, every key of the cache of `h` is a key of the cache of `s`, and if `prf` holds at `s`, then
either `prf` held at `h` and the evaluator is unchanged, or the evaluator of `s` is the entry mode
of the level `lvl` at the clock of `h` and the clock ticks. -/
def HybStep (lvl : ℕ → WorkLevel S R) (t : (pppSecuritySpec S X R).Domain)
    (h s : HybState S X R) : Prop :=
  s.clock = h.clock + (if isAttempt t then 1 else 0) ∧
    (∀ x, h.cache x ≠ none → s.cache x ≠ none) ∧ (s.game.prf = true →
    (h.game.prf = true ∧ s.mode = h.mode) ∨
      (s.mode = (lvl h.clock).entryMode ∧ s.clock = h.clock + 1))

/-- The flag `prf` after the query `t` from `h`: an accepted `chall-prf` sets it, and every other
call keeps it. -/
def prfAfter (h : HybState S X R) : (pppSecuritySpec S X R).Domain → Bool
  | .inl (.inl (.inr _)) => h.game.prf || !(h.game.corr || h.game.prng)
  | _ => h.game.prf

/-- Let `z` be a possible result of an oracle of the hybrid from the state `h`. Then `z.2` is
reached from `h` in one step (`HybStep`), the flag `prf` at `z.2` is `prfAfter h t`, and the
evaluator is unchanged if `prf` holds at `h`. -/
theorem hybImpl_support_full (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg ev lazy lvl b F t).run h)) :
    HybStep lvl t h z.2 ∧ z.2.game.prf = prfAfter h t ∧
      (h.game.prf = true → z.2.mode = h.mode) := by
  have hs : z.2 ∈ support (Prod.snd <$> (hybImpl prp prg ev lazy lvl b F t).run h) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  clear hz
  generalize z.2 = s at hs
  rcases t with ((((n | i) | i) | i) | u)
  · change s ∈ support (Prod.snd <$> (hybUnif n : StateT (HybState S X R) _ _).run h) at hs
    simp only [hybUnif_run, Functor.map_map, support_map, Set.mem_image] at hs
    obtain ⟨a, -, rfl⟩ := hs
    exact ⟨⟨rfl, fun _ hx => hx, fun hp => Or.inl ⟨hp, rfl⟩⟩, rfl, fun _ => rfl⟩
  · change s ∈ support (Prod.snd <$> (hybProcess prp prg ev lazy lvl i).run h) at hs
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
  · change s ∈ support (Prod.snd <$> (hybChallPrf prp prg ev lvl b F i).run h) at hs
    rw [hybChallPrf_run] at hs
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨⟨rfl, fun _ hx => hx, fun h' => Or.inl ⟨h', rfl⟩⟩, ?_, fun _ => rfl⟩
      simp only [prfAfter, HybState.tick, hc, Bool.not_true, Bool.or_false]
    · have hmode : ∀ s' : HybState S X R, s'.clock = h.clock + 1 →
          (∀ x, h.cache x ≠ none → s'.cache x ≠ none) →
          s'.mode = (if h.game.prf = true then h.mode else (lvl h.clock).entryMode) →
          s'.game.prf = true →
          HybStep lvl (Sum.inl (Sum.inl (Sum.inr i))) h s' ∧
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
  · change s ∈ support (Prod.snd <$> (hybChallPrng prp prg ev lazy lvl b i).run h) at hs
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

/-- Let `z` be a possible result of an oracle of the hybrid from the state `h`. Then `z.2` is
reached from `h` in one step (`HybStep`). -/
theorem hybImpl_support (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg ev lazy lvl b F t).run h)) : HybStep lvl t h z.2 :=
  (hybImpl_support_full prp prg ev lazy lvl b F t h hz).1



/-- The evaluator invariant below position `j`: if `prf` holds and the clock is at most `j`, the
evaluator is `ρ`. -/
def ModeInv (j : ℕ) (h : HybState S X R) : Prop :=
  h.game.prf = true → h.clock ≤ j → h.mode = .rho

/-- Let `lvl` select `ρ` at a PRF entry below position `j`, and let `h` satisfy `ModeInv j`. Then
every state that an oracle of the hybrid with `lvl` reaches from `h` satisfies `ModeInv j`. -/
theorem hybImpl_modeInv {j : ℕ} (hl : ∀ k < j, (lvl k).entryMode = .rho)
    (t : (pppSecuritySpec S X R).Domain) {h : HybState S X R} (hh : ModeInv j h)
    {z : (pppSecuritySpec S X R).Range t × HybState S X R}
    (hz : z ∈ support ((hybImpl prp prg ev lazy lvl b F t).run h)) : ModeInv j z.2 := by
  obtain ⟨hcl, -, hm⟩ := hybImpl_support prp prg ev lazy lvl b F t h hz
  intro hp hj
  rcases hm hp with ⟨hp', hmode⟩ | ⟨hmode, hcl'⟩
  · rw [hmode]
    exact hh hp' (le_trans (by rw [hcl]; exact Nat.le_add_right _ _) hj)
  · rw [hmode]
    exact hl _ (by omega)

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then every level function `hybLevelAt j ℓ` selects `ρ` at a PRF entry
below `j`. -/
theorem hybLevelAt_entryMode_of_lt {j k : ℕ} (ℓ : WorkLevel S R) (hk : k < j) :
    (hybLevelAt j ℓ k).entryMode = .rho := by
  simp only [hybLevelAt, Function.update_apply, Nat.ne_of_lt hk, ↓reduceIte, hybLevel, hk,
      WorkLevel.entryMode]

/-- The hybrid `H_j^Π` in world `b`: the eager hybrid with `hybLevel j` and level `uniformSeed` at
position `j`. It lies between `H_j` (level `real` at `j`) and `H_{j+1}` (level `uniformPair` at
`j`). -/
def hybGamePi [SampleableType (X → R)] (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybLevelAt j .uniformSeed) b adversary

end PRFPRNGScheme
