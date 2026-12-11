/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Defs
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# PRF-PRNG security — facts about the game

Facts about the oracles of the PRF-PRNG game (`SecureMessaging.PRFPRNG.Defs`, Figure 7 of
[ACD19]) for every scheme `ppp`. The hybrids of the security proof of `fromPRPPRG` use them.

- Run equations: one step of `process`, `chall-prf` and `corr` from a game state `s`, as a
  computation in `ProbComp`. An input `I` is drawn by `I.elim ($ᵗ I) pure`.
- Fact D (`oracleChallPrng_run_evalDistEq`, `simulateQ_pppSecurityImpl_run_evalDistEq`). A
  refused `chall-prng(⊥)` draws an input and discards it. `chall-prng` equals in distribution
  `oracleChallPrngGuardFirst`, which checks the guard before `sam-if-nec` and draws nothing on
  refusal.
- Guards (`oracleProcess_guard`, `oracleChallPrf_guard`, `oracleChallPrng_guard`,
  `oracleCorr_guard`). Each lemma gives the refusal condition of one oracle, shows that a refused
  query returns `none` and keeps the game state, and gives the flags after an accepted query.
  `chall-prf` changes only `prf`, and an accepted `chall-prf` sets it. An accepted `chall-prng`
  sets `prng` and leaves `corr = false`. An accepted `process(I)` leaves `corr` iff
  `I ≠ ⊥ ∧ corr`.
- Flags. `prf` and `prng` never return to `false` (`pppSecurityImpl_preservesInv_prf`,
  `pppSecurityImpl_preservesInv_prng`). After an accepted `chall-prf`, no oracle changes the game
  state (`pppSecurityImpl_frozen_of_prf`), and `process`, `chall-prng` and `corr` refuse. After an
  accepted `chall-prng`, `chall-prf` refuses.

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

/-! ## Run equations -/

/-- Let `s` be a game state. Then `sam-if-nec(I)` from `s` draws `I` if `I = ⊥`, and sets
`corr` to `false` if `I = ⊥`. -/
theorem sampleIfNecessary_run [SampleableType I] (i : Option I) (s : GameState Sigma I R) :
    (sampleIfNecessary i).run s =
      (fun x => (x, { s with corr := i.isSome && s.corr })) <$> i.elim ($ᵗ I) pure := by
  cases i
  · simp only [sampleIfNecessary, bind_pure_comp, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_map, StateT.run_modify, map_pure, Functor.map_map,
      Option.isSome_none, Bool.false_and, Option.elim_none]
  · simp only [sampleIfNecessary, StateT.run_pure, Option.isSome_some, Bool.true_and,
      Option.elim_some, map_pure]

/-- Let `s` be a game state. Then `process(I)` from `s` refuses if `prf`, and otherwise draws
`I` if `I = ⊥`, returns `R` and moves to `σ'`, where `(σ', R) = P-Up(σ, I)`. -/
theorem oracleProcess_run [SampleableType I] (ppp : PRFPRNGScheme K Sigma I R)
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

/-- Let `s` be a game state. Then `chall-prf(I)` from `s` refuses if `corr` or `prng`, and
otherwise returns `(σ', R)` with `(σ', R') = P-Up(σ, I)` and `R = R'` at `b = 0`, `R = F(I)` at
`b = 1`, and sets `prf`. -/
theorem oracleChallPrf_run (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) (i : I)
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

/-- Let `s` be a game state. Then `corr` from `s` refuses if `prf`, and otherwise returns `σ` and
sets `corr`. -/
theorem oracleCorr_run (s : GameState Sigma I R) :
    (oracleCorr Sigma I R ()).run s =
      if s.prf then pure (none, s) else pure (some s.σ, { s with corr := true }) := by
  simp only [oracleCorr, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_pure]
  · simp only [bind_pure_comp, StateT.run_map, StateT.run_set, map_pure]

/-! ## Fact D: `chall-prng` with the guard first -/

/-- `chall-prng(I)` with the guard before `sam-if-nec`. After `sam-if-nec(I)`, `corr` is `false`
if `I = ⊥`. The guard `¬corr ∧ ¬prf` of `chall-prng` after `sam-if-nec` is therefore the guard
`¬(I ≠ ⊥ ∧ corr) ∧ ¬prf` before it. A refused query draws nothing.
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

/-- The oracles of the PRF-PRNG game with `chall-prng` replaced by
`oracleChallPrngGuardFirst`. -/
def pppSecurityImplGuardFirst [SampleableType I] [SampleableType R]
    (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (pppSecuritySpec Sigma I R) (StateT (GameState Sigma I R) ProbComp) :=
  oracleUnif Sigma I R
    + oracleProcess ppp
    + oracleChallPrf b F ppp
    + oracleChallPrngGuardFirst b ppp
    + oracleCorr Sigma I R

/-- Let `s` be a game state. Then `chall-prng'(I)` from `s` refuses if `I ≠ ⊥ ∧ corr` or `prf`.
Otherwise it draws `I` if `I = ⊥`, returns `R'` with `(σ', R) = P-Up(σ, I)` and `R' = R` at
`b = 0`, `R' ←$ R` at `b = 1`, moves to `σ'`, and sets `prng` and clears `corr`. -/
theorem oracleChallPrngGuardFirst_run [SampleableType I] [SampleableType R] (b : Bool)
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

/-- Fact D, one query. Let `s` be a game state. Then `chall-prng(I)` and `chall-prng'(I)` from
`s` have the same distribution of answer and next state. -/
theorem oracleChallPrng_run_evalDistEq [SampleableType I] [SampleableType R] (b : Bool)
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

/-- Fact D, one query of any oracle. Let `s` be a game state. Then `pppSecurityImpl` and
`pppSecurityImplGuardFirst` answer every query from `s` with the same distribution of answer and
next state. -/
theorem pppSecurityImpl_run_evalDistEq [SampleableType I] [SampleableType R] (b : Bool)
    (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) (t : (pppSecuritySpec Sigma I R).Domain)
    (s : GameState Sigma I R) :
    (pppSecurityImpl b F ppp t).run s =ᵈ (pppSecurityImplGuardFirst b F ppp t).run s := by
  rcases t with ((((n | i) | i) | i) | u)
  · exact .rfl
  · exact .rfl
  · exact .rfl
  · exact oracleChallPrng_run_evalDistEq b ppp i s
  · exact .rfl

/-- Fact D, a whole run. Let `A` be an oracle computation and `s` a game state. Then the runs of
`A` from `s` with `pppSecurityImpl` and with `pppSecurityImplGuardFirst` have the same
distribution of output and final state. -/
theorem simulateQ_pppSecurityImpl_run_evalDistEq [SampleableType I] [SampleableType R]
    {α : Type} (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R)
    (A : OracleComp (pppSecuritySpec Sigma I R) α) (s : GameState Sigma I R) :
    (simulateQ (pppSecurityImpl b F ppp) A).run s =ᵈ
      (simulateQ (pppSecurityImplGuardFirst b F ppp) A).run s :=
  evalDistEq_simulateQ_run _ _ (pppSecurityImpl_run_evalDistEq b F ppp) A s

/-! ## Guards -/

/-- Let `z` be a possible result of `process(I)` from `s`. Then `process(I)` refuses iff `prf`,
a refused `process(I)` keeps the game state, `process(I)` keeps `prf` and `prng`, and an accepted
`process(I)` leaves `corr` iff `I ≠ ⊥ ∧ corr`. -/
theorem oracleProcess_guard [SampleableType I] (ppp : PRFPRNGScheme K Sigma I R)
    {i : Option I} {s : GameState Sigma I R} {z : Option R × GameState Sigma I R}
    (hz : z ∈ support ((oracleProcess ppp i).run s)) :
    (z.1 = none ↔ s.prf = true) ∧ (z.1 = none → z.2 = s) ∧ z.2.prf = s.prf ∧
      z.2.prng = s.prng ∧ (z.1.isSome → z.2.corr = (i.isSome && s.corr)) := by
  rw [oracleProcess_run] at hz
  split_ifs at hz with h
  · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [h, imp_self, Option.isSome_none, Bool.false_eq_true, Bool.eq_and_self,
      IsEmpty.forall_iff, and_self]
  · simp only [MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support] at hz
    obtain ⟨x, -, rfl⟩ := hz
    simp only [reduceCtorEq, h, Bool.false_eq_true, IsEmpty.forall_iff, Option.isSome_some,
      imp_self, and_self]

/-- Let `z` be a possible result of `chall-prf(I)` from `s`. Then `chall-prf(I)` refuses iff
`corr ∨ prng`, a refused `chall-prf(I)` keeps the game state, `chall-prf(I)` changes only `prf`,
and an accepted `chall-prf(I)` sets `prf`. -/
theorem oracleChallPrf_guard (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R)
    {i : I} {s : GameState Sigma I R} {z : Option (Sigma × R) × GameState Sigma I R}
    (hz : z ∈ support ((oracleChallPrf b F ppp i).run s)) :
    (z.1 = none ↔ (s.corr || s.prng) = true) ∧ (z.1 = none → z.2 = s) ∧
      z.2 = { s with prf := z.2.prf } ∧ (z.1.isSome → z.2.prf = true) := by
  rw [oracleChallPrf_run] at hz
  cases h : (s.corr || s.prng) <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, MonadAttach.support_pure,
      Set.mem_singleton_iff] at hz <;>
    subst hz
  · simp only [reduceCtorEq, Bool.false_eq_true, IsEmpty.forall_iff, Option.isSome_some,
      imp_self, and_self]
  · simp only [imp_self, Option.isSome_none, Bool.false_eq_true, IsEmpty.forall_iff, and_self]

/-- Let `z` be a possible result of `chall-prng(I)` from `s`. Then `chall-prng(I)` refuses iff
`(I ≠ ⊥ ∧ corr) ∨ prf`, and a refused `chall-prng(I)` keeps the game state. An accepted
`chall-prng(I)` leaves `prng`, `¬corr` and `¬prf`. -/
theorem oracleChallPrng_guard [SampleableType I] [SampleableType R] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R)
    {i : Option I} {s : GameState Sigma I R} {z : Option R × GameState Sigma I R}
    (hz : z ∈ support ((oracleChallPrng b ppp i).run s)) :
    (z.1 = none ↔ (i.isSome && s.corr || s.prf) = true) ∧ (z.1 = none → z.2 = s) ∧
      (z.1.isSome → z.2.prng = true ∧ z.2.corr = false ∧ z.2.prf = false) := by
  rw [support_eq_of_evalDistEq (oracleChallPrng_run_evalDistEq b ppp i s),
    oracleChallPrngGuardFirst_run] at hz
  cases h : (i.isSome && s.corr || s.prf)
  · simp only [Bool.or_eq_false_iff] at h
    cases b
    · simp only [h, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, map_pure,
        MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support] at hz
      obtain ⟨x, -, rfl⟩ := hz
      simp only [reduceCtorEq, Bool.false_eq_true, IsEmpty.forall_iff, Option.isSome_some,
        and_self, imp_self]
    · simp only [h, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind_pure_comp,
        MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map,
        support_uniformSample, Set.image_univ, Set.mem_iUnion, Set.mem_range, exists_prop] at hz
      obtain ⟨x, -, y, rfl⟩ := hz
      simp only [reduceCtorEq, Bool.false_eq_true, IsEmpty.forall_iff, Option.isSome_some,
        and_self, imp_self]
  · simp only [h, ↓reduceIte, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [imp_self, Option.isSome_none, Bool.false_eq_true, IsEmpty.forall_iff, and_self]

/-- Let `z` be a possible result of `corr` from `s`. Then `corr` refuses iff `prf`, a refused
`corr` keeps the game state, `corr` changes only the flag `corr`, and an accepted `corr` returns
`σ`. -/
theorem oracleCorr_guard {s : GameState Sigma I R} {z : Option Sigma × GameState Sigma I R}
    (hz : z ∈ support ((oracleCorr Sigma I R ()).run s)) :
    (z.1 = none ↔ s.prf = true) ∧ (z.1 = none → z.2 = s) ∧ z.2 = { s with corr := z.2.corr } ∧
      (z.1.isSome → z.1 = some s.σ) := by
  rw [oracleCorr_run] at hz
  split_ifs at hz with h
  · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨iff_of_true rfl h, fun _ => rfl, rfl, fun h' => absurd h' Bool.false_ne_true⟩
  · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [reduceCtorEq, h, Bool.false_eq_true, IsEmpty.forall_iff, Option.isSome_some,
      imp_self, and_self]

/-- Let `prf` hold in `s`. Then every oracle of the game keeps the game state `s`: after the PRF
entry, the game state never changes. -/
theorem pppSecurityImpl_frozen_of_prf [SampleableType I] [SampleableType R] (b : Bool)
    (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) (t : (pppSecuritySpec Sigma I R).Domain)
    {s : GameState Sigma I R} (hs : s.prf = true) {z}
    (hz : z ∈ support ((pppSecurityImpl b F ppp t).run s)) : z.2 = s := by
  rcases t with ((((n | i) | i) | i) | u)
  · change z ∈ support ((oracleUnif Sigma I R n).run s) at hz
    rw [oracleUnif, ToVCVio.support_unifLiftStateT_run] at hz
    obtain ⟨x, rfl⟩ := hz
    rfl
  · change z ∈ support ((oracleProcess ppp i).run s) at hz
    exact (oracleProcess_guard ppp hz).2.1 ((oracleProcess_guard ppp hz).1.2 hs)
  · change z ∈ support ((oracleChallPrf b F ppp i).run s) at hz
    obtain ⟨-, hnone, h, hprf⟩ := oracleChallPrf_guard b F ppp hz
    cases hz1 : z.1 with
    | none => exact hnone hz1
    | some _ =>
      rw [h, hprf (by simp only [hz1, Option.isSome_some])]
      cases s
      cases hs
      rfl
  · change z ∈ support ((oracleChallPrng b ppp i).run s) at hz
    have h := oracleChallPrng_guard b ppp hz
    exact h.2.1 (h.1.2 (by simp only [hs, Bool.or_true]))
  · change z ∈ support ((oracleCorr Sigma I R ()).run s) at hz
    exact (oracleCorr_guard hz).2.1 ((oracleCorr_guard hz).1.2 hs)

/-- Let `prf` hold in a game state. Then `prf` holds after every oracle step: `prf` never
returns to `false`. -/
theorem pppSecurityImpl_preservesInv_prf [SampleableType I] [SampleableType R] (b : Bool)
    (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl.PreservesInv (pppSecurityImpl b F ppp) fun s => s.prf = true :=
  fun t _ hs _ hz => (pppSecurityImpl_frozen_of_prf b F ppp t hs hz) ▸ hs

/-- Let `prng` hold in a game state. Then `prng` holds after every oracle step: `prng` never
returns to `false`. -/
theorem pppSecurityImpl_preservesInv_prng [SampleableType I] [SampleableType R] (b : Bool)
    (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl.PreservesInv (pppSecurityImpl b F ppp) fun s => s.prng = true := by
  intro t s hs z hz
  rcases t with ((((n | i) | i) | i) | u)
  · change z ∈ support ((oracleUnif Sigma I R n).run s) at hz
    rw [oracleUnif, ToVCVio.support_unifLiftStateT_run] at hz
    obtain ⟨x, rfl⟩ := hz
    exact hs
  · change z ∈ support ((oracleProcess ppp i).run s) at hz
    exact (oracleProcess_guard ppp hz).2.2.2.1.trans hs
  · change z ∈ support ((oracleChallPrf b F ppp i).run s) at hz
    rw [(oracleChallPrf_guard b F ppp hz).2.2.1]
    exact hs
  · change z ∈ support ((oracleChallPrng b ppp i).run s) at hz
    have h := oracleChallPrng_guard b ppp hz
    cases hz1 : z.1 with
    | none => exact (h.2.1 hz1) ▸ hs
    | some _ => exact (h.2.2 (by simp only [hz1, Option.isSome_some])).1
  · change z ∈ support ((oracleCorr Sigma I R ()).run s) at hz
    rw [(oracleCorr_guard hz).2.2.1]
    exact hs

end PRFPRNGScheme
