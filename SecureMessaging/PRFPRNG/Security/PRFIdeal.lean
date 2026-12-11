/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.DeferredKey
public import SecureMessaging.PRFPRNG.Security.PRFRed

/-!
# PRF-PRNG security of `fromPRPPRG` — the ideal run of the PRF reduction

The ideal PRF game answers the function oracle with a lazy random oracle `ρ` on `X` (`roHook`).
The ideal run of `B_{b,j}` has the output distribution of `H_j^Π`
(`prfIdealExperiment_prfRed_evalDistEq`).

The proof runs the reduction as the flattened hybrid on the hybrid state and the random-oracle
cache, and relates it to the lazy `H_j^Π` by the map `rhoMode`, which writes `ρ` in place of the
hook after the PRF entry. The invariant `IdealInv j` makes every call of the hook fresh:
- Up to clock `j` the cache of `ρ` is empty. The work at `j` calls the hook at most once.
- If the hook is the evaluator after the PRF entry, every point of the cache of `ρ` is a key of the
  hybrid cache. A cache miss of the hybrid is a new input of `ρ`.

A fresh call of `ρ` returns a uniform seed, the work of `H_j^Π` at level `uniformSeed` and with the
evaluator `ρ`. Fact A (`hybExp_lazy_evalDistEq`) turns the lazy `H_j^Π` into the eager one.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

/-- The evaluator `mode` with `ρ` in place of the hook. -/
def EvalMode.toRho : EvalMode → EvalMode
  | .oracle => .rho
  | m => m

/-- The hybrid state `h` with `ρ` in place of the hook after the PRF entry. -/
def rhoMode (h : HybState S X R) : HybState S X R :=
  if h.game.prf then { h with mode := h.mode.toRho } else h

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the evaluator of `h` not be the hook after the PRF entry. Then `rhoMode h = h`. -/
theorem rhoMode_eq_self {h : HybState S X R} (hm : h.game.prf = true → h.mode ≠ .oracle) :
    rhoMode h = h := by
  unfold rhoMode
  cases hp : h.game.prf
  · rfl
  · have hm' := hm hp
    cases hmo : h.mode <;> simp only [hmo, ne_eq, not_true_eq_false] at hm' <;>
      simp only [↓reduceIte, EvalMode.toRho, ← hmo]

/-- The hook of the PRF reduction under the ideal PRF handler: the lazy random oracle on `X`. -/
abbrev roHook : X → StateT ((X →ₒ X).QueryCache) ProbComp X :=
  fun x => (X →ₒ X).randomOracle x

/-- The invariant of the ideal run of `B_{b,j}`, on the hybrid state `h` and the random-oracle
cache `c`: `c` is empty up to clock `j`, and if the evaluator is the hook after the PRF entry, then
the clock of `h` is past `j` and every point of `c` is a key of the cache of `h`. -/
def IdealInv (s : HybState S X R × (X →ₒ X).QueryCache) : Prop :=
  (s.1.clock ≤ j → s.2 = ∅) ∧ (s.1.game.prf = true → s.1.mode = .oracle →
    j < s.1.clock ∧ ∀ x, s.2 x ≠ none → s.1.cache x ≠ none)

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j`. Then the level of `hybLevelAt j ℓ` at `k` does not select the hook. -/
theorem hybLevelAt_entryMode_ne_oracle {k : ℕ} (ℓ : WorkLevel S R) (hk : k ≠ j) :
    (hybLevelAt j ℓ k).entryMode ≠ .oracle := by
  by_cases hlt : k < j <;>
    simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte, hybLevel, hlt,
      WorkLevel.entryMode, ne_eq, reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j`. Then the level of `hybLevelAt j ℓ` at `k` is not `oracle`. -/
theorem hybLevelAt_ne_oracle {k : ℕ} (ℓ : WorkLevel S R) (hk : k ≠ j) :
    hybLevelAt j ℓ k ≠ .oracle := by
  by_cases hlt : k < j <;>
    simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte, hybLevel, hlt, ne_eq,
        reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j`. Then `hybLevelAt j ℓ₁` and `hybLevelAt j ℓ₂` agree at `k`. -/
theorem hybLevelAt_of_ne {k : ℕ} (ℓ₁ ℓ₂ : WorkLevel S R) (hk : k ≠ j) :
    hybLevelAt j ℓ₁ k = hybLevelAt j ℓ₂ k := by
  simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte]

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `corr` of the hybrid from `h` followed by `rhoMode` is `corr`
from `rhoMode h`. -/
theorem hybCorr_run_rhoMode (h : HybState S X R) :
    (hybCorr () : StateT (HybState S X R) ProbComp _).run h >>=
        (fun z : Option S × HybState S X R => pure (z.1, rhoMode z.2)) =
      (hybCorr () : StateT (HybState S X R) ProbComp _).run (rhoMode h) := by
  rw [hybCorr_run, hybCorr_run]
  cases hp : h.game.prf
  · simp only [rhoMode, hp, Bool.false_eq_true, ↓reduceIte, monadLift_self, bind_assoc,
      pure_bind]
  · simp only [rhoMode, hp, ↓reduceIte, pure_bind]

/-- Let `t` be no attempt. Then the oracle `t` of the hybrid over `ProbComp` commutes with
`rhoMode`. -/
theorem hybImpl_run_rhoMode_of_not_attempt (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false) (h : HybState S X R) :
    (hybImpl prp prg (pure : X → ProbComp X) lazy lvl b F t).run h >>=
        (fun z => pure (z.1, rhoMode z.2)) =
      (hybImpl prp prg (pure : X → ProbComp X) lazy lvl b F t).run (rhoMode h) := by
  obtain ⟨q, rfl⟩ | ⟨u, rfl⟩ := eq_unif_or_corr_of_not_attempt ht
  · exact (bind_pure_comp _ _).trans (QueryImpl.run_liftTarget_map_eq
      (QueryImpl.ofLift unifSpec ProbComp) (fun s => rhoMode s) q h)
  · exact hybCorr_run_rhoMode h

/-! ## Steps that do not call the hook -/

/-- Let the clock of `h` not be `j`, and let the evaluator of `h` not be the hook after the PRF
entry. Then the oracle `t` in the ideal run of `B_{b,j}` from `(h, c)`, followed by `rhoMode`, has
the law of `t` in the lazy `H_j^Π` from `rhoMode h`. -/
theorem idealStep_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache) (hj : h.clock ≠ j) (hm : h.game.prf = true → h.mode ≠ .oracle) :
    ((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT t).run (h, c) >>=
        (fun z => pure (z.1, rhoMode z.2.1)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b F t).run
        (rhoMode h) := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
      (hybLevelAt_ne_oracle j _ hj) hm, rhoMode_eq_self hm,
    hybImpl_run_congr_lvl prp prg (pure : X → ProbComp X) true b F t h
      (hybLevelAt_of_ne j .uniformSeed .oracle hj)]
  simp only [bind_map_left]
  refine (EvalDistEq.bind_congr_of_support _ fun z hz => ?_).trans
    (by rw [bind_pure])
  obtain ⟨-, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz
  rw [rhoMode_eq_self fun hp' => ?_]
  rcases hp hp' with ⟨hp0, hmo⟩ | ⟨hmo, -⟩
  · rw [hmo]
    exact hm hp0
  · rw [hmo]
    exact hybLevelAt_entryMode_ne_oracle j _ hj

/-- Let `(h, c)` satisfy `IdealInv j`, let the clock of `h` not be `j`, and let the evaluator of `h`
not be the hook after the PRF entry. Then every state that the ideal run of `B_{b,j}` reaches from
`(h, c)` satisfies `IdealInv j`. -/
theorem idealInv_hookFree (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache) (hinv : IdealInv j (h, c)) (hj : h.clock ≠ j)
    (hm : h.game.prf = true → h.mode ≠ .oracle)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
      t).run (h, c))) : IdealInv j z.2 := by
  rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
      (hybLevelAt_ne_oracle j _ hj) hm, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨hcl, -, hp⟩ := hybImpl_support prp prg pure true _ b F t h hz'
  refine ⟨fun hle => hinv.1 (le_trans (by rw [hcl]; exact Nat.le_add_right _ _) hle),
    fun hp' hmo => absurd hmo ?_⟩
  rcases hp hp' with ⟨hp0, hmo'⟩ | ⟨hmo', -⟩
  · rw [hmo']
    exact hm hp0
  · rw [hmo']
    exact hybLevelAt_entryMode_ne_oracle j _ hj

/-- Let `t` be no attempt. Then `t` in the ideal run of `B_{b,j}` from `(h, c)`, followed by
`rhoMode`, has the law of `t` in the lazy `H_j^Π` from `rhoMode h`. -/
theorem idealStep_of_not_attempt {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false)
    (h : HybState S X R) (c : (X →ₒ X).QueryCache) :
    ((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT t).run (h, c) >>=
        (fun z => pure (z.1, rhoMode z.2.1)) =ᵈ
      (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b F t).run
        (rhoMode h) := by
  rw [flattenStateT_hybImpl_run_of_not_attempt prp prg _ true _ b F ht h c,
    hybImpl_run_of_not_attempt prp prg b F (pure : X → ProbComp X) true (hybLevelAt j .oracle)
      (hybLevelAt j .uniformSeed) ht h]
  simp only [bind_map_left]
  rw [hybImpl_run_rhoMode_of_not_attempt prp prg b F true _ ht h]

/-- Let `(h, c)` satisfy `IdealInv j`, and let `t` be no attempt. Then every state that the ideal
run of `B_{b,j}` reaches from `(h, c)` with `t` satisfies `IdealInv j`. -/
theorem idealInv_of_not_attempt {t : (pppSecuritySpec S X R).Domain} (ht : isAttempt t = false)
    (h : HybState S X R) (c : (X →ₒ X).QueryCache) (hinv : IdealInv j (h, c))
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
      t).run (h, c))) : IdealInv j z.2 := by
  rw [flattenStateT_hybImpl_run_of_not_attempt prp prg _ true _ b F ht h c, support_map] at hz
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
/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j`. Then the evaluator of `h`
is not the hook after the PRF entry, and `c` is empty. -/
theorem idealInv_at_j {h : HybState S X R} {c : (X →ₒ X).QueryCache} (hinv : IdealInv j (h, c))
    (hj : h.clock = j) : (h.game.prf = true → h.mode ≠ .oracle) ∧ c = ∅ :=
  ⟨fun hp hmo => absurd (hinv.2 hp hmo).1 (by dsimp only; omega), hinv.1 hj.le⟩

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then `process(I)` in the ideal run of `B_{b,j}` from `(h, c)`,
followed by `rhoMode`, has the law of `process(I)` in the lazy `H_j^Π` from `rhoMode h`. -/
theorem idealStep_process (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, rhoMode x.1.2)) <$>
        ((hybProcess prp prg roHook true (hybLevelAt j .oracle) i).run h).run c =ᵈ
      (hybProcess prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) i).run
        (rhoMode h) := by
  rw [hybProcess_run, hybProcess_run]
  by_cases hp : h.game.prf = true
  · simp only [rhoMode, hp, ↓reduceIte, StateT.run_pure, map_pure, HybState.tick, EvalDistEq.refl]
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl⟩ := idealInv_at_j j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [rhoMode_eq_self hm]
    have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlU : hybLevelAt j (.uniformSeed : WorkLevel S R) h.clock = .uniformSeed := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
        updateWork, StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc,
        pure_bind, rhoMode, HybState.tick, EvalDistEq.refl]
    · cases i with
      | none =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlU, StateT.run_bind,
          StateT.run_pure, updateWork, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
          bind_assoc, pure_bind, rhoMode, HybState.tick, EvalDistEq.refl]
      | some x =>
        simp only [hp', hc, Bool.false_eq_true, ↓reduceIte, hlO, hlU, StateT.run_bind,
          StateT.run_pure, updateWork, roHook, randomOracle.run_eq,
          QueryCache.empty_apply, monadLift_self, map_bind, map_pure, bind_assoc, pure_bind,
          rhoMode, HybState.tick, bind_map_left]
        exact EvalDistEq.refl _

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, c)` satisfy `IdealInv j`. Then `(h.tick, c)` satisfies `IdealInv j`. -/
theorem idealInv_tick {h : HybState S X R} {c : (X →ₒ X).QueryCache}
    (hinv : IdealInv j (h, c)) : IdealInv j (h.tick, c) :=
  ⟨fun hle => hinv.1 (show h.clock ≤ j by dsimp only [HybState.tick] at hle; omega),
    fun hp hmo => by
      obtain ⟨hj, hsub⟩ := hinv.2 hp hmo
      exact ⟨by dsimp only [HybState.tick] at hj ⊢; omega, hsub⟩⟩

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let the clock of `s` be past `j`, and let every point of the cache of `s` be a key of the
hybrid cache if the evaluator is the hook after the PRF entry. Then `s` satisfies `IdealInv j`. -/
theorem idealInv_of_lt {s : HybState S X R × (X →ₒ X).QueryCache} (hcl : j < s.1.clock)
    (hsub : s.1.game.prf = true → s.1.mode = .oracle → ∀ x, s.2 x ≠ none → s.1.cache x ≠ none) :
    IdealInv j s :=
  ⟨fun hle => absurd hle (by omega), fun hp hmo => ⟨hcl, hsub hp hmo⟩⟩

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then every point of `c` is a key of the cache of `h`, and `j` is at
most the clock of `h`. -/
theorem idealInv_sub {h : HybState S X R} {c : (X →ₒ X).QueryCache} (hinv : IdealInv j (h, c))
    (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (∀ x, c x ≠ none → h.cache x ≠ none) ∧ j ≤ h.clock := by
  rcases hjC with hj | ⟨hp, hmo⟩
  · refine ⟨fun x hx => absurd ?_ hx, hj.ge⟩
    rw [(idealInv_at_j j hinv hj).2]
    rfl
  · obtain ⟨hj, hsub⟩ := hinv.2 hp hmo
    exact ⟨hsub, hj.le⟩

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then every state that `process(I)` in the ideal run of `B_{b,j}`
reaches from `(h, c)` satisfies `IdealInv j`. -/
theorem idealInv_process (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybProcess prp prg roHook true (hybLevelAt j .oracle) i).run h).run c)) :
    IdealInv j s := by
  rw [hybProcess_run] at hs
  by_cases hp : h.game.prf = true
  · simp only [hp, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealInv_tick j hinv
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    simp only [hp, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, map_bind,
      map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hs
    obtain ⟨w, -, rfl⟩ := hs
    exact idealInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
      absurd hp' Bool.false_ne_true

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then `chall-prng(I)` in the ideal run of `B_{b,j}` from `(h, c)`,
followed by `rhoMode`, has the law of `chall-prng(I)` in the lazy `H_j^Π` from
`rhoMode h`. -/
theorem idealStep_challPrng (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, rhoMode x.1.2)) <$>
        ((hybChallPrng prp prg roHook true (hybLevelAt j .oracle) b i).run h).run c =ᵈ
      (hybChallPrng prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b i).run
        (rhoMode h) := by
  rw [hybChallPrng_run, hybChallPrng_run]
  by_cases hp : h.game.prf = true
  · simp only [rhoMode, hp, ↓reduceIte, Bool.or_true, StateT.run_pure, map_pure, HybState.tick,
      EvalDistEq.refl]
  · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
    obtain ⟨hm, rfl⟩ := idealInv_at_j j hinv hj
    have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
    rw [rhoMode_eq_self hm]
    have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    have hlU : hybLevelAt j (.uniformSeed : WorkLevel S R) h.clock = .uniformSeed := by
      simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
    by_cases hc : (i.isSome && h.game.corr) = true
    · simp only [hp', hc, Bool.or_false, ↓reduceIte, StateT.run_pure, map_pure, rhoMode,
        HybState.tick, Bool.false_eq_true, EvalDistEq.refl]
    · cases i with
      | none =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlU,
          StateT.run_bind, StateT.run_pure, updateWork, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, rhoMode, HybState.tick, EvalDistEq.refl]
      | some x =>
        cases b <;> simp only [hp', hc, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlO, hlU,
          StateT.run_bind, StateT.run_pure, updateWork, roHook,
          randomOracle.run_eq, QueryCache.empty_apply, StateT.run_monadLift, monadLift_self,
          map_bind, map_pure, bind_assoc, pure_bind, rhoMode, HybState.tick, bind_map_left] <;>
          exact EvalDistEq.refl _

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then every state that `chall-prng(I)` in the ideal run of `B_{b,j}`
reaches from `(h, c)` satisfies `IdealInv j`. -/
theorem idealInv_challPrng (i : Option X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrng prp prg roHook true (hybLevelAt j .oracle) b i).run h).run c)) :
    IdealInv j s := by
  rw [hybChallPrng_run] at hs
  by_cases hr : ((i.isSome && h.game.corr) || h.game.prf) = true
  · simp only [hr, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealInv_tick j hinv
  · have hp : h.game.prf = false := by
      cases hpf : h.game.prf
      · rfl
      · simp only [hpf, Bool.or_true, not_true_eq_false] at hr
    have hj : h.clock = j := hjC.resolve_right fun h' => absurd h'.1 (by simp only [hp,
      Bool.false_eq_true, not_false_eq_true])
    cases b <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
      StateT.run_monadLift, monadLift_self, map_bind, map_pure, bind_assoc, pure_bind,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hs
    · obtain ⟨w, -, rfl⟩ := hs
      exact idealInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
        absurd hp' (by simp only [hp, Bool.false_eq_true, not_false_eq_true])
    · obtain ⟨w, -, r, -, rfl⟩ := hs
      exact idealInv_of_lt j (by dsimp only [HybState.tick]; omega) fun hp' =>
        absurd hp' (by simp only [hp, Bool.false_eq_true, not_false_eq_true])

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then `chall-prf(I)` in the ideal run of `B_{b,j}` from `(h, c)`,
followed by `rhoMode`, has the law of `chall-prf(I)` in the lazy `H_j^Π` from
`rhoMode h`. -/
theorem idealStep_challPrf (i : X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)) :
    (fun x => (x.1.1, rhoMode x.1.2)) <$>
        ((hybChallPrf prp prg roHook (hybLevelAt j .oracle) b F i).run h).run c =ᵈ
      (hybChallPrf prp prg (pure : X → ProbComp X) (hybLevelAt j .uniformSeed) b F i).run
        (rhoMode h) := by
  rw [hybChallPrf_run, hybChallPrf_run]
  by_cases hc : (h.game.corr || h.game.prng) = true
  · cases hp : h.game.prf <;> simp only [rhoMode, hp, hc, ↓reduceIte, Bool.false_eq_true,
      StateT.run_pure, map_pure, HybState.tick, EvalDistEq.refl]
  · have hc' : (h.game.corr || h.game.prng) = false := by simpa only [Bool.not_eq_true] using hc
    obtain ⟨hsub, -⟩ := idealInv_sub j hinv hjC
    by_cases hp : h.game.prf = true
    · by_cases hmo : h.mode = .oracle
      · have hcl : j < h.clock := (hinv.2 hp hmo).1
        have hl : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        have hl' : hybLevelAt j (.uniformSeed : WorkLevel S R) h.clock = .real := by
          simp only [hybLevelAt, Function.update_apply, Nat.ne_of_gt hcl, ↓reduceIte, hybLevel,
              Nat.not_lt_of_gt hcl]
        have hr : rhoMode h = { h with mode := .rho } := by
          simp only [rhoMode, hp, hmo, ↓reduceIte, EvalMode.toRho]
        simp only [hr, hp, hmo, hl, hl', hc', Bool.false_eq_true, ↓reduceIte]
        cases hk : h.cache i with
        | some p =>
          simp only [StateT.run_pure, map_pure, rhoMode, HybState.tick, EvalMode.toRho,
            ↓reduceIte, EvalDistEq.refl]
        | none =>
          have hci : c i = none := by
            by_contra hne
            exact hsub i hne hk
          simp only [StateT.run_bind, StateT.run_pure, missWork, roHook, randomOracle.run_eq, hci,
            map_bind, map_pure, bind_assoc, pure_bind, bind_map_left, rhoMode,
            HybState.tick, EvalMode.toRho, ↓reduceIte, monadLift_self]
          exact EvalDistEq.refl _
      · have hj : h.clock = j := hjC.resolve_right fun h' => hmo h'.2
        obtain ⟨hm, rfl⟩ := idealInv_at_j j hinv hj
        have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        have hlU : hybLevelAt j (.uniformSeed : WorkLevel S R) h.clock = .uniformSeed := by
          simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
        rw [rhoMode_eq_self hm]
        cases hk : h.cache i <;> cases hmo' : h.mode <;>
          simp only [hmo', not_true_eq_false, not_false_eq_true, reduceCtorEq] at hmo <;>
          simp only [hp, hc', hlO, hlU, hmo', Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, missWork, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
            bind_assoc, pure_bind, rhoMode, HybState.tick, EvalMode.toRho, EvalDistEq.refl]
    · have hj : h.clock = j := hjC.resolve_right fun h' => hp h'.1
      obtain ⟨-, rfl⟩ := idealInv_at_j j hinv hj
      have hp' : h.game.prf = false := by simpa only [Bool.not_eq_true] using hp
      have hlO : hybLevelAt j (.oracle : WorkLevel S R) h.clock = .oracle := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      have hlU : hybLevelAt j (.uniformSeed : WorkLevel S R) h.clock = .uniformSeed := by
        simp only [hybLevelAt, Function.update_apply, hj, ↓reduceIte]
      rw [rhoMode_eq_self fun h' => absurd h' hp]
      cases hk : h.cache i with
      | some p =>
        simp only [hp', hc', hlO, hlU, Bool.false_eq_true, ↓reduceIte, WorkLevel.entryMode,
          StateT.run_pure, map_pure, rhoMode, HybState.tick, EvalMode.toRho, EvalDistEq.refl]
      | none =>
        simp only [hp', hc', hlO, hlU, Bool.false_eq_true, ↓reduceIte, WorkLevel.entryMode,
          StateT.run_bind, StateT.run_pure, missWork, roHook, randomOracle.run_eq,
          QueryCache.empty_apply, monadLift_self, map_bind, map_pure,
          bind_assoc, pure_bind, bind_map_left, rhoMode, HybState.tick,
          EvalMode.toRho]
        exact EvalDistEq.refl _

/-- Let `w` be a result of the cache miss at `I` with the random-oracle hook from the cache `c`,
and let `x ≠ I`. Then the new cache agrees with `c` at `x`. -/
theorem missWork_roHook_cache (ℓ : WorkLevel S R) (mode : EvalMode) (σ : Option S) (i : X)
    (c : (X →ₒ X).QueryCache) {w : ((S × R) × Option S) × (X →ₒ X).QueryCache}
    (hw : w ∈ support ((missWork prp prg roHook ℓ mode σ i).run c)) {x : X} (hx : x ≠ i) :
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
    | (simp only [missWork, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
       subst hw
       rfl)
    | (simp only [missWork, StateT.run_map, roHook, randomOracle.run_eq, support_map,
         Set.mem_image] at hw
       obtain ⟨v, hv, rfl⟩ := hw
       cases hci : c i <;> simp only [hci, support_bind, support_pure, Set.mem_iUnion,
         Set.mem_singleton_iff, exists_prop] at hv
       · obtain ⟨u, -, rfl⟩ := hv
         exact QueryCache.cacheQuery_of_ne _ _ hx
       · subst hv
         rfl)
    | rw [hlift _ hw]

/-- Let `(h, c)` satisfy `IdealInv j`, and let the clock of `h` be `j` or the evaluator of `h` be
the hook after the PRF entry. Then every state that `chall-prf(I)` in the ideal run of `B_{b,j}`
reaches from `(h, c)` satisfies `IdealInv j`. -/
theorem idealInv_challPrf (i : X) (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    (hinv : IdealInv j (h, c)) (hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle))
    {s : HybState S X R × (X →ₒ X).QueryCache}
    (hs : s ∈ support ((fun x => (x.1.2, x.2)) <$>
      ((hybChallPrf prp prg roHook (hybLevelAt j .oracle) b F i).run h).run c)) :
    IdealInv j s := by
  rw [hybChallPrf_run] at hs
  by_cases hc : (h.game.corr || h.game.prng) = true
  · simp only [hc, ↓reduceIte, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    exact idealInv_tick j hinv
  · obtain ⟨hsub, hjle⟩ := idealInv_sub j hinv hjC
    cases hk : h.cache i with
    | some p =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, StateT.run_pure, map_pure,
        support_pure, Set.mem_singleton_iff] at hs
      subst hs
      exact idealInv_of_lt j (by dsimp only [HybState.tick]; omega) fun _ _ => hsub
    | none =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hk, StateT.run_bind, StateT.run_pure,
        map_bind, map_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hs
      obtain ⟨w, hw, rfl⟩ := hs
      refine idealInv_of_lt j (by dsimp only [HybState.tick]; omega) fun _ _ x hx => ?_
      dsimp only at hx ⊢
      by_cases hxi : x = i
      · subst hxi
        simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
      · rw [Function.update_of_ne hxi]
        rw [missWork_roHook_cache prp prg _ _ _ i c hw hxi] at hx
        exact hsub x hx

/-! ## The ideal run of `B_{b,j}` -/

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `impl` be an oracle implementation over `StateT (HybState S X R) (StateT τ ProbComp)` and
`f` a map on the flattened state. Then the flattened run of an oracle followed by `f` is the nested
run followed by `f`. -/
theorem flattenStateT_run_bind_pure {ι : Type} {spec : OracleSpec ι} {τ : Type}
    (impl : QueryImpl spec (StateT (HybState S X R) (StateT τ ProbComp))) (t : spec.Domain)
    (f : HybState S X R × τ → HybState S X R) (h : HybState S X R) (c : τ) :
    (impl.flattenStateT t).run (h, c) >>= (fun z => pure (z.1, f z.2)) =
      (fun x => (x.1.1, f (x.1.2, x.2))) <$> ((impl t).run h).run c := by
  rw [QueryImpl.flattenStateT, StateT.run_mk]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `z` be a result of the flattened run of an oracle from `(h, c)`. Then the state of `z` is a
state that the nested run reaches from `h` and `c`. -/
theorem flattenStateT_support_snd {ι : Type} {spec : OracleSpec ι} {τ : Type}
    (impl : QueryImpl spec (StateT (HybState S X R) (StateT τ ProbComp))) (t : spec.Domain)
    (h : HybState S X R) (c : τ) {z : spec.Range t × (HybState S X R × τ)}
    (hz : z ∈ support ((impl.flattenStateT t).run (h, c))) :
    z.2 ∈ support ((fun x => (x.1.2, x.2)) <$> ((impl t).run h).run c) := by
  rw [QueryImpl.flattenStateT, StateT.run_mk, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [support_map]
  exact ⟨x, hx, rfl⟩

/-- Let `s` satisfy `IdealInv j`. Then every state that an oracle of the ideal run of `B_{b,j}`
reaches from `s` satisfies `IdealInv j`. -/
theorem idealInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : HybState S X R × (X →ₒ X).QueryCache) (hinv : IdealInv j s)
    (z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache))
    (hz : z ∈ support (((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
      t).run s)) : IdealInv j z.2 := by
  obtain ⟨h, c⟩ := s
  cases ht : isAttempt t
  · exact idealInv_of_not_attempt prp prg j b F ht h c hinv hz
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)
  · have hz' := flattenStateT_support_snd _ t h c hz
    rcases t with ((((q | i) | i) | i) | u)
    · simp only [isAttempt, Bool.false_eq_true] at ht
    · exact idealInv_process prp prg j i h c hinv hjC hz'
    · exact idealInv_challPrf prp prg j b F i h c hinv hjC hz'
    · exact idealInv_challPrng prp prg j b i h c hinv hjC hz'
    · simp only [isAttempt, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact idealInv_hookFree prp prg j b F t h c hinv hjC.1 hjC.2 hz

/-- Let `s` satisfy `IdealInv j`. Then every oracle of the ideal run of `B_{b,j}` from `s`, followed
by `rhoMode`, has the law of the oracle of the lazy `H_j^Π` from `rhoMode s.1`. -/
theorem idealStep (t : (pppSecuritySpec S X R).Domain) (s : HybState S X R × (X →ₒ X).QueryCache)
    (hinv : IdealInv j s) :
    ((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT t).run s >>=
        (fun z => (pure (rhoMode z.2.1) : ProbComp (HybState S X R)) >>= fun u => pure (z.1, u)) =ᵈ
      (pure (rhoMode s.1) : ProbComp (HybState S X R)) >>=
        fun u => (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b F
          t).run u := by
  obtain ⟨h, c⟩ := s
  simp only [pure_bind]
  cases ht : isAttempt t
  · exact idealStep_of_not_attempt prp prg j b F ht h c
  by_cases hjC : h.clock = j ∨ (h.game.prf = true ∧ h.mode = .oracle)
  · rw [flattenStateT_run_bind_pure _ t (fun s => rhoMode s.1)]
    rcases t with ((((q | i) | i) | i) | u)
    · simp only [isAttempt, Bool.false_eq_true] at ht
    · exact idealStep_process prp prg j i h c hinv hjC
    · exact idealStep_challPrf prp prg j b F i h c hinv hjC
    · exact idealStep_challPrng prp prg j b i h c hinv hjC
    · simp only [isAttempt, Bool.false_eq_true] at ht
  · rw [not_or, not_and] at hjC
    exact idealStep_hookFree prp prg j b F t h c hjC.1 hjC.2

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `σ₀` be an initial state slot. Then the initial state with the empty random-oracle cache
satisfies `IdealInv j`. -/
theorem idealInv_init (σ₀ : Option S) :
    IdealInv j (HybState.init (X := X) (R := R) σ₀, (∅ : (X →ₒ X).QueryCache)) :=
  ⟨fun _ => rfl, fun hp => absurd hp (by simp only [HybState.init, initGameState,
    Bool.false_eq_true, not_false_eq_true])⟩

/-- Let `A` be a PRF-PRNG adversary. Then the run of `B_{b,j}` with the random-oracle hook from the
initial state and the empty cache has the output distribution of the lazy `H_j^Π`. -/
theorem idealRun_evalDistEq (adversary : PPPAdversary S X R) :
    (simulateQ (hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
        adversary).run' (HybState.init none, ∅) =ᵈ
      (simulateQ (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b F)
        adversary).run' (HybState.init none) := by
  have hinit : rhoMode (HybState.init (X := X) (R := R) (none : Option S)) =
      HybState.init none := rhoMode_eq_self fun hp => absurd hp (by
    simp only [HybState.init, initGameState, Bool.false_eq_true, not_false_eq_true])
  refine (simulateQ_run'_evalDistEq_of_intertwine
    (hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
    (hybImpl prp prg (pure : X → ProbComp X) true (hybLevelAt j .uniformSeed) b F)
    (fun s => (pure (rhoMode s.1) : ProbComp (HybState S X R))) (IdealInv j)
    (fun t s hs z hz => idealInv_step prp prg j b F t s hs z hz)
    (fun t s hs => idealStep prp prg j b F t s hs) adversary _ (idealInv_init j none)).trans ?_
  rw [pure_bind, hinit]

/-- Let `A` be a PRF-PRNG adversary. Then the ideal PRF run of `B_{b,j}` has the output
distribution of `H_j^Π`. -/
theorem prfIdealExperiment_prfRed_evalDistEq [SampleableType (X → R)]
    (adversary : PPPAdversary S X R) :
    PRFScheme.prfIdealExperiment (prfRed prp prg j b adversary) =ᵈ
      hybGamePi prp prg j b adversary := by
  have hhook : (fun x => simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
      (PRFScheme.functionQuery x)) = (roHook : X → StateT ((X →ₒ X).QueryCache) ProbComp X) :=
    funext fun x => PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery x
  rw [PRFScheme.prfIdealExperiment, simulateQ_prfRed prp prg j b _
    (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) adversary, hhook]
  refine EvalDistEq.trans ?_ (hybExp_lazy_evalDistEq prp prg pure (hybLevelAt j .uniformSeed) b
    adversary)
  simp only [hybExp, ↓reduceIte, pure_bind, StateT.run'_eq, StateT.run_bind, liftM,
    StateT.run_monadLift, monadLift_self, bind_assoc, map_bind]
  refine EvalDistEq.bind_right _ fun F => ?_
  rw [← StateT.run'_eq, ← simulateQ_flattenStateT_run']
  exact idealRun_evalDistEq prp prg j b F adversary

end PRFPRNGScheme
