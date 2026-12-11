/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.PRFIdeal
public import ToVCVio.CryptoFoundations.PRPSwitching
public import ToVCVio.OracleComp.SimSemantics.StateT.AgreeUntilDone

/-!
# PRF-PRNG security of `fromPRPPRG` — the PRF entry of the PRF reduction

Facts about the run of the PRF reduction `B_{b,j}` in the ideal PRF game, where the function oracle
is the lazy random oracle `ρ` on `X`.

- One oracle of the hybrid with the function oracle as the hook makes at most one function query,
  and none if it is no attempt (`hybImpl_functionQuery_isQueryBoundP`). The run of `B_{b,j}` from
  any hybrid state after `n` attempts makes at most `n` function queries
  (`simulateQ_hybImpl_functionQuery_isQueryBoundP`).
- The run with the random-oracle hook is the run with the function oracle as the hook, followed by
  the random oracle (`hybImpl_roHook_flattenStateT_run`).
- `recordEntry` records the clock of the PRF entry next to the state of a hybrid. The probability
  of a PRF entry at clock `j` is the same in the ideal run of `B_{b,j}` and in the lazy hybrid
  with level `uniformPair` everywhere (`prEvent_entryAt_eq`). The two runs agree up to the guard
  check at clock `j`, which decides the entry.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-! ## Function queries of the PRF reduction -/

section QueryBound

omit [DecidableEq X] in
/-- Let `ℓ` be a level, `σ` a state slot and `i` an input. Then the update of the hybrid with the
function oracle as the hook makes at most one function query. -/
theorem updateWork_functionQuery_isQueryBoundP (lazy : Bool) (ℓ : WorkLevel S R) (σ : Option S)
    (i : Option X) :
    (updateWork prp prg PRFScheme.functionQuery lazy ℓ σ i).IsQueryBoundP
      (fun t => t.isRight = true) 1 := by
  cases ℓ with
  | oracle => cases i with
    | none => exact IsQueryBoundP.mono (isQueryBoundP_liftM_isRight _) zero_le_one
    | some x => exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff
        (spec := PRFScheme.PRFOracleSpec X X) _ (Sum.inr x) 1).2 fun _ => Nat.one_pos)
  | given y => exact isQueryBoundP_pure _ _ _
  | _ => exact IsQueryBoundP.mono (isQueryBoundP_liftM_isRight _) zero_le_one

omit [DecidableEq X] in
/-- Let `ℓ` be a level, `mode` an evaluator mode, `σ` a state slot and `i` an input. Then the cache
miss of the hybrid with the function oracle as the hook makes at most one function query. -/
theorem missWork_functionQuery_isQueryBoundP (ℓ : WorkLevel S R) (mode : EvalMode)
    (σ : Option S) (i : X) :
    (missWork prp prg PRFScheme.functionQuery ℓ mode σ i).IsQueryBoundP
      (fun t => t.isRight = true) 1 := by
  cases ℓ <;> cases mode <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff
        (spec := PRFScheme.PRFOracleSpec X X) _ (Sum.inr i) 1).2 fun _ => Nat.one_pos)
    | exact IsQueryBoundP.mono (isQueryBoundP_liftM_isRight _) zero_le_one

/-- Let `t` be a query and `h` a hybrid state. Then the oracle `t` of the hybrid with the function
oracle as the hook, run from `h`, makes at most one function query, and none if `t` is no
attempt. -/
theorem hybImpl_functionQuery_isQueryBoundP (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool)
    (F : X → R) (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) :
    ((hybImpl prp prg PRFScheme.functionQuery lazy lvl b F t).run h).IsQueryBoundP
      (fun t => t.isRight = true) (if isAttempt t = true then 1 else 0) := by
  have hpure : ∀ {α : Type} (a : α),
      (pure a : OracleComp (PRFScheme.PRFOracleSpec X X) α).IsQueryBoundP
        (fun t => t.isRight = true) 0 := fun a => isQueryBoundP_pure _ a 0
  let M := OracleComp (PRFScheme.PRFOracleSpec X X)
  rcases t with ((((n | i) | i) | i) | u)
  · change IsQueryBoundP ((hybUnif n : StateT (HybState S X R) M _).run h) _ 0
    rw [hybUnif_run]
    exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftM_isRight _)
  · change IsQueryBoundP ((hybProcess prp prg PRFScheme.functionQuery lazy lvl i).run h) _ 1
    rw [hybProcess_run]
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact isQueryBoundP_bind (updateWork_functionQuery_isQueryBoundP prp prg lazy _ _ _)
        fun _ _ => hpure _
  · change IsQueryBoundP ((hybChallPrf prp prg PRFScheme.functionQuery lvl b F i).run h) _ 1
    rw [hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · cases hk : h.cache i
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind (missWork_functionQuery_isQueryBoundP prp prg _ _ _ _)
          fun _ _ => hpure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact (hpure _).mono zero_le_one
  · change IsQueryBoundP ((hybChallPrng prp prg PRFScheme.functionQuery lazy lvl b i).run h) _ 1
    rw [hybChallPrng_run]
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · cases b
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact isQueryBoundP_bind (updateWork_functionQuery_isQueryBoundP prp prg lazy _ _ _)
          fun _ _ => hpure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind (m := 0)
          (updateWork_functionQuery_isQueryBoundP prp prg lazy _ _ _) fun _ _ =>
            isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftM_isRight _)
              fun _ _ => hpure _
  · change IsQueryBoundP ((hybCorr () : StateT (HybState S X R) M _).run h) _ 0
    rw [hybCorr_run]
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte]
      exact hpure _
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftM_isRight _)
        fun _ _ => hpure _

/-- Let the adversary `A` make at most `n` attempts on every path. Then the run of `A` against the
hybrid with the function oracle as the hook, from any hybrid state, makes at most `n` function
queries on every path. -/
theorem simulateQ_hybImpl_functionQuery_isQueryBoundP (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    (b : Bool) (F : X → R) {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) n)
    (h : HybState S X R) :
    ((simulateQ (hybImpl prp prg PRFScheme.functionQuery lazy lvl b F) oa).run h).IsQueryBoundP
      (fun t => t.isRight = true) n :=
  IsQueryBoundP.simulateQ_run_StateT_of_step hn
    (fun t h => hybImpl_functionQuery_isQueryBoundP prp prg lazy lvl b F t h) h

end QueryBound

end PRFPRNGScheme

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-! ## The random-oracle hook -/

section RandomOracle

variable (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R)

/-- Let `lvl` be a level function, `b` a world and `F` a function. Then the ideal PRF handler
pushed through the base monad of the hybrid with the function oracle as the hook is the hybrid with
the random-oracle hook. -/
theorem mapStateTBase_prfIdealQueryImpl_hybImpl :
    (PRFScheme.prfIdealQueryImpl (D := X) (R := X)).mapStateTBase
        (hybImpl prp prg PRFScheme.functionQuery lazy lvl b F) =
      hybImpl prp prg roHook lazy lvl b F := by
  rw [mapStateTBase_hybImpl prp prg _ (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p)]
  congr 1
  funext x
  exact PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery x

/-- Let `z` be a possible result of an oracle of the flattened hybrid with the random-oracle hook
from `(h, c)`. Then `z` is a possible result of the oracle with the function oracle as the hook from
`h`, followed by the random oracle from `c`. -/
theorem mem_support_hybImpl_roHook_flattenStateT (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook lazy lvl b F).flattenStateT t).run (h, c))) :
    ((z.1, z.2.1), z.2.2) ∈ support ((simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
      ((hybImpl prp prg PRFScheme.functionQuery lazy lvl b F t).run h)).run c) := by
  rw [← mapStateTBase_prfIdealQueryImpl_hybImpl, QueryImpl.flattenStateT, StateT.run_mk,
    support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact hx

/-- Let `z` be a possible result of an oracle of the flattened hybrid with the random-oracle hook
from `(h, c)`. Then the hybrid state of `z` is reached from `h` in one step, as in
`hybImpl_support_full`. -/
theorem hybImpl_roHook_support_full (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook lazy lvl b F).flattenStateT t).run (h, c))) :
    HybStep lvl t h z.2.1 ∧ z.2.1.game.prf = prfAfter h t ∧
      (h.game.prf = true → z.2.1.mode = h.mode) :=
  hybImpl_support_full prp prg PRFScheme.functionQuery lazy lvl b F t h
    (z := (z.1, z.2.1)) (mem_support_of_mem_support_simulateQ_run _ _ _
      (mem_support_hybImpl_roHook_flattenStateT prp prg lazy lvl b F t h c hz))

/-- Let `oa` be an oracle computation, `h` a hybrid state and `c` a cache. Then the run of `oa`
from `(h, c)` with the flattened hybrid with the random-oracle hook is the run of `oa` from `h` with
the hybrid with the function oracle as the hook, followed by the random oracle from `c`. -/
theorem simulateQ_hybImpl_roHook_flattenStateT_run {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (h : HybState S X R) (c : (X →ₒ X).QueryCache) :
    (simulateQ (hybImpl prp prg roHook lazy lvl b F).flattenStateT oa).run (h, c) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
          ((simulateQ (hybImpl prp prg PRFScheme.functionQuery lazy lvl b F) oa).run h)).run c := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, mapStateTBase_prfIdealQueryImpl_hybImpl,
    Functor.map_map]
  exact (id_map _).symm

end RandomOracle

/-! ## The clock of the PRF entry -/

section Entry

/-- The entry clock after a step that starts at the clock `k` and ends with the flag `prf` equal to
`p`, from the entry clock `e` before the step: `e` if the entry is past, and otherwise `k` if `prf`
holds after the step. -/
def entryNext (e : Option ℕ) (k : ℕ) (p : Bool) : Option ℕ :=
  match e with
  | some k' => some k'
  | none => if p then some k else none

omit [DecidableEq X] [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let the step start past the clock `j`. Then the entry clock after it is `j` exactly if it was
`j` before. -/
theorem entryNext_eq_some_iff_of_lt {j k : ℕ} (hjk : j < k) (e : Option ℕ) (p : Bool) :
    entryNext e k p = some j ↔ e = some j := by
  cases e with
  | some k' => rfl
  | none =>
    cases p
    · simp only [entryNext, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    · simp only [entryNext, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
      omega

/-- The handler `impl` with the clock of the PRF entry next to its state. The map `view` reads the
hybrid state. -/
def recordEntry {ι : Type} {spec : OracleSpec ι} {σ : Type} (view : σ → HybState S X R)
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Option ℕ) ProbComp) :=
  impl.extendState fun _ s _ s' e => entryNext e (view s).clock (view s').game.prf

variable (j : ℕ) (b : Bool) (F : X → R)

/-- The ideal run of `B_{b,j}` with the clock of the PRF entry. -/
def idealEntryImpl : QueryImpl (pppSecuritySpec S X R)
    (StateT ((HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) ProbComp) :=
  recordEntry Prod.fst (hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT

/-- The lazy hybrid with level `uniformPair` at every position, with the clock of the PRF entry. -/
def lazyEntryImpl : QueryImpl (pppSecuritySpec S X R)
    (StateT (HybState S X R × Option ℕ) ProbComp) :=
  recordEntry id (hybImpl prp prg pure true (fun _ => .uniformPair) b F)

/-- Let `s` satisfy `IdealInv j`, and let the clock of `s` be at most `j`. Then one oracle of the
ideal run of `B_{b,j}` and of the lazy hybrid with level `uniformPair` everywhere agree on the
answer and the state, up to the PRF entry at clock `j` of the states past clock `j`. -/
theorem idealEntryImpl_doneView (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hinv : IdealInv j s.1)
    (hd : ¬j < s.1.1.clock) :
    (fun z => doneView (fun u : HybState S X R × Option ℕ => j < u.1.clock)
        (fun u => decide (u.2 = some j)) (z.1, (z.2.1.1, z.2.2))) <$>
        (idealEntryImpl prp prg j b F t).run s =ᵈ
      doneView (fun u : HybState S X R × Option ℕ => j < u.1.clock)
        (fun u => decide (u.2 = some j)) <$> (lazyEntryImpl prp prg b F t).run (s.1.1, s.2) := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  dsimp only at hinv hd ⊢
  by_cases hcase : h.clock < j ∨ isAttempt t = false
  · have hflat : ((hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT t).run
        (h, c) = (fun z => (z.1, (z.2, c))) <$>
          (hybImpl prp prg pure true (fun _ => .uniformPair) b F t).run h := by
      rcases hcase with hlt | ht
      · rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
          (hybLevelAt_ne_oracle j _ (Nat.ne_of_lt hlt))
          (fun hp hmo => absurd (hinv.2 hp hmo).1 (by omega)),
          hybImpl_run_congr_lvl prp prg pure true (lvl₂ := fun _ => .uniformPair) b F t h (by
            simp only [hybLevelAt, Function.update_apply, Nat.ne_of_lt hlt, ↓reduceIte, hybLevel,
                hlt])]
      · rw [flattenStateT_hybImpl_run_of_not_attempt prp prg _ true _ b F ht h c,
          hybImpl_run_of_not_attempt prp prg b F pure true _ _ ht h]
    simp only [idealEntryImpl, lazyEntryImpl, recordEntry, QueryImpl.extendState_apply, hflat,
      map_bind, map_pure, bind_map_left, id]
    exact EvalDistEq.refl _
  · rw [not_or, Bool.not_eq_false] at hcase
    obtain ⟨hlt, ht⟩ := hcase
    have hj : h.clock = j := by omega
    have hval : ∀ (z : (pppSecuritySpec S X R).Range t × HybState S X R × Option ℕ),
        z.2.1.clock = h.clock + 1 → z.2.2 = entryNext e h.clock (prfAfter h t) →
        doneView (fun u : HybState S X R × Option ℕ => j < u.1.clock)
          (fun u => decide (u.2 = some j)) z =
          .inl (decide (entryNext e h.clock (prfAfter h t) = some j)) := by
      intro z hcl he
      simp only [doneView, hcl, hj, Nat.lt_succ_self, ↓reduceIte, he]
    let w : Bool ⊕ ((pppSecuritySpec S X R).Range t × HybState S X R × Option ℕ) :=
      .inl (decide (entryNext e h.clock (prfAfter h t) = some j))
    refine (map_evalDistEq_pure_of_forall_mem_support _ _ w fun z hz => ?_).trans
      (map_evalDistEq_pure_of_forall_mem_support _ _ w fun z hz => ?_).symm
    · rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      obtain ⟨hstep, hprf, -⟩ := hybImpl_roHook_support_full prp prg true _ b F t h c hz.1
      refine hval (z.1, (z.2.1.1, z.2.2)) ?_ ?_
      · simpa only [ht, ↓reduceIte] using hstep.1
      · simpa only [← hprf] using hz.2
    · rw [lazyEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      obtain ⟨hstep, hprf, -⟩ := hybImpl_support_full prp prg pure true _ b F t h hz.1
      refine hval z ?_ ?_
      · simpa only [ht, ↓reduceIte] using hstep.1
      · simpa only [id, ← hprf] using hz.2

/-- Let the clock of `s` be past `j`. Then every state that an oracle of the ideal run of `B_{b,j}`
with the entry clock reaches from `s` has its clock past `j`, and its entry clock is `j` exactly if
the entry clock of `s` is `j`. -/
theorem idealEntryImpl_frozen (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hd : j < s.1.1.clock)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ}
    (hz : z ∈ support ((idealEntryImpl prp prg j b F t).run s)) :
    j < z.2.1.1.clock ∧ (z.2.2 = some j ↔ s.2 = some j) := by
  rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
  have hcl := (hybImpl_roHook_support_full prp prg true _ b F t s.1.1 s.1.2 hz.1).1.1
  refine ⟨by dsimp only at hd hcl ⊢; omega, ?_⟩
  rw [hz.2]
  exact entryNext_eq_some_iff_of_lt hd _ _

/-- Let `A` be a PRF-PRNG adversary. Then the PRF entry happens at clock `j` with the same
probability in the ideal run of `B_{b,j}` and in the lazy hybrid with level `uniformPair`
everywhere. -/
theorem prEvent_entryAt_eq (adversary : PPPAdversary S X R) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) adversary).run ((HybState.init none, ∅),
        none)}[j < z.2.1.1.clock ∧ z.2.2 = some j] =
      Pr{let z ← (simulateQ (lazyEntryImpl prp prg b F) adversary).run (HybState.init none,
        none)}[j < z.2.1.clock ∧ z.2.2 = some j] := by
  have key := map_simulateQ_run_evalDistEq_of_agree_until_done (idealEntryImpl prp prg j b F)
    (lazyEntryImpl prp prg b F) (fun s => (s.1.1, s.2)) (fun s => IdealInv j s.1)
    (fun u : HybState S X R × Option ℕ => j < u.1.clock) (fun u => decide (u.2 = some j))
    (fun t s hs _ z hz => idealInv_step prp prg j b F t s.1 hs (z.1, z.2.1)
      (by rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
          exact hz.1))
    (fun t s hs hd => idealEntryImpl_doneView prp prg j b F t s hs hd)
    (fun t s hd z hz => ⟨(idealEntryImpl_frozen prp prg j b F t s hd hz).1,
      decide_eq_decide.mpr (idealEntryImpl_frozen prp prg j b F t s hd hz).2⟩)
    (fun t s hd z hz => by
      rw [lazyEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      have hcl := (hybImpl_support_full prp prg pure true _ b F t s.1 hz.1).1.1
      refine ⟨by dsimp only at hd hcl ⊢; omega, ?_⟩
      rw [hz.2]
      exact decide_eq_decide.mpr (entryNext_eq_some_iff_of_lt hd _ _))
    adversary ((HybState.init none, ∅), none) (idealInv_init j none)
  have h := key.prEvent_eq (fun x => x = true)
  simp only [prEvent_map, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

end Entry

end PRFPRNGScheme
