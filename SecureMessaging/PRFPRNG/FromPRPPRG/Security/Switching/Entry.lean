/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFIdeal
public import ToVCVio.CryptoFoundations.PRPSwitching
public import ToVCVio.OracleComp.SimSemantics.StateT.AgreeUntilDone

/-!
# The PRF entry in the ideal run of the PRF reduction

This module supports the PRP version of the PRF-PRNG security theorem of `fromPRPPRG prp prg`.
It shows that, in the ideal run of the PRF reduction `prfRed`, the PRF entry is at position `j`
with the same probability as in a hybrid that does not depend on `j`.

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`), `A` is a PRF-PRNG adversary,
`b ∈ {0, 1}` is a challenge bit, `j` is a position and `F : X → R` is a fixed function. The counted
queries, the query counter, the PRF entry, the rules, the seed evaluator and the deferred hybrid are
those of `Security.Hybrids`.

- A *function query* is a query to the function oracle of the PRF game. The reduction
  `prfRed prp prg j b A` draws `F` and runs `A` against the deferred hybrid with the rule function
  `hybRuleAt j .oracle`. Its seed evaluator is the function oracle.

- The *ideal run* of `prfRed` is its run in the ideal PRF game. In this game a lazy random
  function on `X`, the *random oracle* (`PRFScheme.prfIdealQueryImpl`), answers the function
  queries. Its state is the *random-oracle cache* `c`.

- The *random-oracle hook* `roHook` is the seed evaluator that calls the random oracle. The
  *flattened hybrid* with this hook (`QueryImpl.flattenStateT`) has as states the pairs `(h, c)`
  of a hybrid state and a random-oracle cache.

- The *PRF entry position* is `none` before the PRF entry and `some k` after a PRF entry at
  position `k`. `recordEntry` adds it to the state of a handler. The event *PRF entry at
  position `j`* holds at a state whose query counter is past `j` and whose PRF entry position is
  `j`.

- `idealEntryImpl` is the handler of the ideal run with the PRF entry position: the flattened
  deferred hybrid with the rule function `hybRuleAt j .oracle` and the random-oracle hook.

- `deferEntryImpl` is the deferred hybrid with the rule `uniformPair` at every position, with the
  PRF entry position. It does not depend on `j`.

**Main results.**

- `simulateQ_hybImpl_functionQuery_isQueryBoundP`: with the function oracle as seed evaluator, a
  computation with at most `n` counted queries makes at most `n` function queries.

- `simulateQ_hybImpl_roHook_flattenStateT_run`: the run of the flattened hybrid with the
  random-oracle hook from `(h, c)` is the run of the hybrid with the function oracle from `h`, in
  which the random oracle answers the function queries from `c`.

- `prEvent_entryAt_eq`: for the runs of `A` from the initial states,

  ```text
  Pr[PRF entry at position j : A against idealEntryImpl]
    = Pr[PRF entry at position j : A against deferEntryImpl]
  ```

**Proof sketch.** Before the counted query at position `j`, the two handlers give the same
distribution of the answer, the hybrid state and the PRF entry position. The counted query at
position `j` decides the event in both runs, and the later queries keep it.
`OracleComp.map_simulateQ_run_evalDistEq_of_agree_until_done` then gives the equality.
`Security.Switching.Collision` multiplies this probability by a birthday bound.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-! ## Queries of a hybrid with a counting seed evaluator -/

section QueryBound

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {p : ι' → Prop} [DecidablePred p]
  (hlift : ∀ {α : Type} (oa : ProbComp α), (liftM oa : OracleComp spec' α).IsQueryBoundP p 0)
  {evalSeed : X → OracleComp spec' X} (hev : ∀ x, (evalSeed x).IsQueryBoundP p 1)
include hlift hev

omit [DecidableEq X] in
/-- Let the lift of every `ProbComp` computation make no `p`-query, and let every call of the seed
evaluator make at most one. Then an update makes at most one `p`-query. -/
private theorem hybUp_isQueryBoundP (defer : Bool) (ℓ : UpdateRule S R) (σ : Option S)
    (i : Option X) : (hybUp prp prg evalSeed defer ℓ σ i).IsQueryBoundP p 1 := by
  cases ℓ with
  | oracle => cases i with
    | none => exact (hlift _).mono zero_le_one
    | some x => exact (isQueryBoundP_map_iff _ _ _).2 (hev x)
  | given y => exact isQueryBoundP_pure _ _ _
  | _ => exact (hlift _).mono zero_le_one

omit [DecidableEq X] in
/-- Let the lift of every `ProbComp` computation make no `p`-query, and let every call of the seed
evaluator make at most one. Then a cache miss makes at most one `p`-query. -/
private theorem hybUpMiss_isQueryBoundP (ℓ : UpdateRule S R) (mode : EvalMode) (σ : Option S)
    (i : X) : (hybUpMiss prp prg evalSeed ℓ mode σ i).IsQueryBoundP p 1 := by
  cases ℓ <;> cases mode <;>
    first
    | exact isQueryBoundP_pure _ _ _
    | exact (isQueryBoundP_map_iff _ _ _).2 (hev i)
    | exact (hlift _).mono zero_le_one

/-- Let the lift of every `ProbComp` computation make no `p`-query, and let every call of the seed
evaluator make at most one. Then one call of the query `t` of the hybrid makes at most one
`p`-query, and none if `t` is not a counted query. -/
theorem hybImpl_isQueryBoundP (defer : Bool) (rules : ℕ → UpdateRule S R) (b : Bool)
    (F : X → R) (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) :
    ((hybImpl prp prg evalSeed defer rules b F t).run h).IsQueryBoundP p
      (if isCountedQuery t = true then 1 else 0) := by
  have hpure : ∀ {α : Type} (a : α), (pure a : OracleComp spec' α).IsQueryBoundP p 0 :=
    fun a => isQueryBoundP_pure _ a 0
  let M := OracleComp spec'
  rcases t with ((((n | i) | i) | i) | u)
  · change IsQueryBoundP ((hybUnif n : StateT (HybState S X R) M _).run h) _ 0
    rw [hybUnif_run]
    exact (isQueryBoundP_map_iff _ _ _).2 (hlift _)
  · change IsQueryBoundP ((hybProcess prp prg evalSeed defer rules i).run h) _ 1
    rw [hybProcess_run]
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact isQueryBoundP_bind (hybUp_isQueryBoundP prp prg hlift hev defer _ _ _)
        fun _ _ => hpure _
  · change IsQueryBoundP ((hybChallPrf prp prg evalSeed rules b F i).run h) _ 1
    rw [hybChallPrf_run]
    by_cases hc : (h.game.corr || h.game.prng) = true
    · simp only [hc, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · cases hk : h.cache i
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind (hybUpMiss_isQueryBoundP prp prg hlift hev _ _ _ _)
          fun _ _ => hpure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact (hpure _).mono zero_le_one
  · change IsQueryBoundP ((hybChallPrng prp prg evalSeed defer rules b i).run h) _ 1
    rw [hybChallPrng_run]
    by_cases hc : ((i.isSome && h.game.corr) || h.game.prf) = true
    · simp only [hc, ↓reduceIte]
      exact (hpure _).mono zero_le_one
    · cases b
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact isQueryBoundP_bind (hybUp_isQueryBoundP prp prg hlift hev defer _ _ _)
          fun _ _ => hpure _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_bind (m := 0)
          (hybUp_isQueryBoundP prp prg hlift hev defer _ _ _) fun _ _ =>
            isQueryBoundP_bind (n := 0) (m := 0) (hlift _) fun _ _ => hpure _
  · change IsQueryBoundP ((hybCorr () : StateT (HybState S X R) M _).run h) _ 0
    rw [hybCorr_run]
    by_cases hp : h.game.prf = true
    · simp only [hp, ↓reduceIte]
      exact hpure _
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact isQueryBoundP_bind (n := 0) (m := 0) (hlift _) fun _ _ => hpure _

omit hlift hev [SampleableType X] [DecidableEq X] in
/-- The function oracle of the PRF game, as a seed evaluator, makes at most one function
query. -/
private theorem functionQuery_isQueryBoundP (x : X) :
    (PRFScheme.functionQuery x : OracleComp (PRFScheme.PRFOracleSpec X X) X).IsQueryBoundP
      (fun t => t.isRight = true) 1 :=
  (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff
    (spec := PRFScheme.PRFOracleSpec X X) _ (Sum.inr x) 1).2 fun _ => Nat.one_pos)

omit hlift hev in
/-- Let `t` be a query and `h` a hybrid state. Then the call of `t` from `h` in the hybrid whose
seed evaluator is the function oracle of the PRF game makes at most one function query, and none
if `t` is not a counted query. -/
theorem hybImpl_functionQuery_isQueryBoundP (defer : Bool) (rules : ℕ → UpdateRule S R)
    (b : Bool) (F : X → R) (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) :
    ((hybImpl prp prg PRFScheme.functionQuery defer rules b F t).run h).IsQueryBoundP
      (fun t => t.isRight = true) (if isCountedQuery t = true then 1 else 0) :=
  hybImpl_isQueryBoundP prp prg isQueryBoundP_liftM_isRight functionQuery_isQueryBoundP
    defer rules b F t h

omit hlift hev in
/-- Let the computation `oa` make at most `n` counted queries on every path, and let `h` be a hybrid
state. Then the run of `oa` from `h` against the hybrid whose seed evaluator is the function
oracle of the PRF game makes at most `n` function queries on every path. -/
theorem simulateQ_hybImpl_functionQuery_isQueryBoundP (defer : Bool) (rules : ℕ → UpdateRule S R)
    (b : Bool) (F : X → R) {α : Type} (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) n)
    (h : HybState S X R) :
    ((simulateQ (hybImpl prp prg PRFScheme.functionQuery defer rules b F) oa).run h).IsQueryBoundP
      (fun t => t.isRight = true) n :=
  IsQueryBoundP.simulateQ_run_StateT_of_step hn
    (fun t h => hybImpl_functionQuery_isQueryBoundP prp prg defer rules b F t h) h

end QueryBound

/-! ## The random-oracle hook -/

section RandomOracle

variable (defer : Bool) (rules : ℕ → UpdateRule S R) (b : Bool) (F : X → R)

/-- The hybrid with the function oracle as seed evaluator, with its PRF-game queries answered by
the ideal PRF game, is the hybrid with the random-oracle hook. -/
private theorem mapStateTBase_prfIdealQueryImpl_hybImpl :
    (PRFScheme.prfIdealQueryImpl (D := X) (R := X)).mapStateTBase
        (hybImpl prp prg PRFScheme.functionQuery defer rules b F) =
      hybImpl prp prg roHook defer rules b F := by
  rw [mapStateTBase_hybImpl prp prg _ (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p)]
  congr 1
  funext x
  exact PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery x

/-- Let `z` be a possible result of the call of `t` in the flattened hybrid with the
random-oracle hook, from the hybrid state `h` and the random-oracle cache `c`. Then `z` is a
possible result of the call of `t` from `h` in the hybrid whose seed evaluator is the function
oracle, in which the random oracle of the PRF game answers the function queries from `c`. -/
theorem mem_support_hybImpl_roHook_flattenStateT (t : (pppSecuritySpec S X R).Domain)
    (h : HybState S X R) (c : (X →ₒ X).QueryCache)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook defer rules b F).flattenStateT t).run (h, c))) :
    ((z.1, z.2.1), z.2.2) ∈ support ((simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
      ((hybImpl prp prg PRFScheme.functionQuery defer rules b F t).run h)).run c) := by
  rw [← mapStateTBase_prfIdealQueryImpl_hybImpl, QueryImpl.flattenStateT, StateT.run_mk,
    support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact hx

/-- Let `z` be a possible result of the call of `t` in the flattened hybrid with the
random-oracle hook, from the hybrid state `h` and the random-oracle cache `c`, and let `h'` be the
hybrid state of `z`. Then `HybStep rules t h h'` holds, the flag `prf` of `h'` is `prfAfter h t`,
and `h'` has the cache-miss mode of `h` if `prf` is set in `h`. -/
theorem hybImpl_roHook_support_full (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (c : (X →ₒ X).QueryCache)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache)}
    (hz : z ∈ support (((hybImpl prp prg roHook defer rules b F).flattenStateT t).run (h, c))) :
    HybStep rules t h z.2.1 ∧ z.2.1.game.prf = prfAfter h t ∧
      (h.game.prf = true → z.2.1.mode = h.mode) :=
  hybImpl_support_full prp prg PRFScheme.functionQuery defer rules b F t h
    (z := (z.1, z.2.1)) (mem_support_of_mem_support_simulateQ_run _ _ _
      (mem_support_hybImpl_roHook_flattenStateT prp prg defer rules b F t h c hz))

/-- Let `oa` be an oracle computation, `h` a hybrid state and `c` a random-oracle cache. Then the
run of `oa` from `(h, c)` against the flattened hybrid with the random-oracle hook is the run of
`oa` from `h` against the hybrid whose seed evaluator is the function oracle, in which the random
oracle of the PRF game answers the function queries from `c`. -/
theorem simulateQ_hybImpl_roHook_flattenStateT_run {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (h : HybState S X R) (c : (X →ₒ X).QueryCache) :
    (simulateQ (hybImpl prp prg roHook defer rules b F).flattenStateT oa).run (h, c) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
          ((simulateQ (hybImpl prp prg PRFScheme.functionQuery defer rules b F)
            oa).run h)).run c := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, mapStateTBase_prfIdealQueryImpl_hybImpl,
    Functor.map_map]
  exact (id_map _).symm

end RandomOracle

/-! ## The PRF entry position -/

section Entry

/-- The PRF entry position after one step, from the PRF entry position `e` and the query counter
`k` before the step and the value `p` of the flag `prf` after it. A set `e` stays. If `e` is
`none`, the new position is `some k` when `p` is set and `none` when it is not. -/
def entryNext (e : Option ℕ) (k : ℕ) (p : Bool) : Option ℕ :=
  match e with
  | some k' => some k'
  | none => if p then some k else none

omit [DecidableEq X] [SampleableType S] [SampleableType X] [SampleableType R] in
/-- After the query counter passes `j`, a step keeps the PRF entry position equal to `j` or
different from `j`. -/
private theorem entryNext_eq_some_iff_of_lt {j k : ℕ} (hjk : j < k) (e : Option ℕ) (p : Bool) :
    entryNext e k p = some j ↔ e = some j := by
  cases e with
  | some k' => rfl
  | none =>
    cases p
    · simp only [entryNext, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    · simp only [entryNext, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
      omega

/-- The handler `impl` with the PRF entry position as a second component of the state. Each call
updates the PRF entry position by `entryNext`. The map `view` reads the hybrid state from the state
of `impl`. -/
def recordEntry {ι : Type} {spec : OracleSpec ι} {σ : Type} (view : σ → HybState S X R)
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Option ℕ) ProbComp) :=
  impl.extendState fun _ s _ s' e => entryNext e (view s).queryCount (view s').game.prf

variable (j : ℕ) (b : Bool) (F : X → R)

/-- The handler of the ideal run of `prfRed prp prg j b A` for a fixed function `F`, with the PRF
entry position: the flattened deferred hybrid with the rule function `hybRuleAt j .oracle` and the
random-oracle hook. Its state is a hybrid state, a random-oracle cache and the PRF entry position.
-/
def idealEntryImpl : QueryImpl (pppSecuritySpec S X R)
    (StateT ((HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) ProbComp) :=
  recordEntry Prod.fst (hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT

/-- The deferred hybrid with the rule `uniformPair` at every position, with the PRF entry
position. Its state is a hybrid state and the PRF entry position. -/
def deferEntryImpl : QueryImpl (pppSecuritySpec S X R)
    (StateT (HybState S X R × Option ℕ) ProbComp) :=
  recordEntry id (hybImpl prp prg pure true (fun _ => .uniformPair) b F)

/-- From a state with `IdealRunInv j` and query counter at most `j`, one step of `idealEntryImpl`
(cache dropped) and one of `deferEntryImpl` give the same distribution of `doneView`. -/
private theorem idealEntryImpl_doneView (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hinv : IdealRunInv j s.1)
    (hd : ¬j < s.1.1.queryCount) :
    (fun z => doneView (fun u : HybState S X R × Option ℕ => j < u.1.queryCount)
        (fun u => decide (u.2 = some j)) (z.1, (z.2.1.1, z.2.2))) <$>
        (idealEntryImpl prp prg j b F t).run s =ᵈ
      doneView (fun u : HybState S X R × Option ℕ => j < u.1.queryCount)
        (fun u => decide (u.2 = some j)) <$> (deferEntryImpl prp prg b F t).run (s.1.1, s.2) := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  dsimp only at hinv hd ⊢
  by_cases hcase : h.queryCount < j ∨ isCountedQuery t = false
  · have hflat : ((hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT t).run
        (h, c) = (fun z => (z.1, (z.2, c))) <$>
          (hybImpl prp prg pure true (fun _ => .uniformPair) b F t).run h := by
      rcases hcase with hlt | ht
      · rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
          (hybRuleAt_ne_oracle j _ (Nat.ne_of_lt hlt))
          (fun hp hmo => absurd (hinv.2 hp hmo).1 (by omega)),
          hybImpl_run_congr_rule prp prg pure true (rules₂ := fun _ => .uniformPair) b F t h (by
            simp only [hybRuleAt, Function.update_apply, Nat.ne_of_lt hlt, ↓reduceIte, hybRule,
                hlt])]
      · rw [flattenStateT_hybImpl_run_of_not_countedQuery prp prg _ true _ b F ht h c,
          hybImpl_run_of_not_countedQuery prp prg b F pure true _ _ ht h]
    simp only [idealEntryImpl, deferEntryImpl, recordEntry, QueryImpl.extendState_apply, hflat,
      map_bind, map_pure, bind_map_left, id]
    exact EvalDistEq.refl _
  · rw [not_or, Bool.not_eq_false] at hcase
    obtain ⟨hlt, ht⟩ := hcase
    have hj : h.queryCount = j := by omega
    have hval : ∀ (z : (pppSecuritySpec S X R).Range t × HybState S X R × Option ℕ),
        z.2.1.queryCount = h.queryCount + 1 → z.2.2 = entryNext e h.queryCount (prfAfter h t) →
        doneView (fun u : HybState S X R × Option ℕ => j < u.1.queryCount)
          (fun u => decide (u.2 = some j)) z =
          .inl (decide (entryNext e h.queryCount (prfAfter h t) = some j)) := by
      intro z hcl he
      simp only [doneView, hcl, hj, Nat.lt_succ_self, ↓reduceIte, he]
    let w : Bool ⊕ ((pppSecuritySpec S X R).Range t × HybState S X R × Option ℕ) :=
      .inl (decide (entryNext e h.queryCount (prfAfter h t) = some j))
    refine (map_evalDistEq_pure_of_forall_mem_support _ _ w fun z hz => ?_).trans
      (map_evalDistEq_pure_of_forall_mem_support _ _ w fun z hz => ?_).symm
    · rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      obtain ⟨hstep, hprf, -⟩ := hybImpl_roHook_support_full prp prg true _ b F t h c hz.1
      refine hval (z.1, (z.2.1.1, z.2.2)) ?_ ?_
      · simpa only [ht, ↓reduceIte] using hstep.1
      · simpa only [← hprf] using hz.2
    · rw [deferEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      obtain ⟨hstep, hprf, -⟩ := hybImpl_support_full prp prg pure true _ b F t h hz.1
      refine hval z ?_ ?_
      · simpa only [ht, ↓reduceIte] using hstep.1
      · simpa only [id, ← hprf] using hz.2

/-- Let the query counter of `s` be past `j`. Then every state that one call of `idealEntryImpl`
reaches from `s` has its query counter past `j`, and its PRF entry position is `j` exactly if the
PRF entry position of `s` is `j`. -/
theorem idealEntryImpl_frozen (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hd : j < s.1.1.queryCount)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ}
    (hz : z ∈ support ((idealEntryImpl prp prg j b F t).run s)) :
    j < z.2.1.1.queryCount ∧ (z.2.2 = some j ↔ s.2 = some j) := by
  rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
  have hcl := (hybImpl_roHook_support_full prp prg true _ b F t s.1.1 s.1.2 hz.1).1.1
  refine ⟨by dsimp only at hd hcl ⊢; omega, ?_⟩
  rw [hz.2]
  exact entryNext_eq_some_iff_of_lt hd _ _

/-- Let `A` be a PRF-PRNG adversary. Run `A` against `idealEntryImpl` and against
`deferEntryImpl` from the initial hybrid state, no PRF entry position and, for `idealEntryImpl`,
the empty random-oracle cache. Then the two runs end with the PRF entry at position `j` with the
same probability. -/
theorem prEvent_entryAt_eq (adversary : PPPAdversary S X R) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) adversary).run ((HybState.init none, ∅),
        none)}[j < z.2.1.1.queryCount ∧ z.2.2 = some j] =
      Pr{let z ← (simulateQ (deferEntryImpl prp prg b F) adversary).run (HybState.init none,
        none)}[j < z.2.1.queryCount ∧ z.2.2 = some j] := by
  have key := map_simulateQ_run_evalDistEq_of_agree_until_done (idealEntryImpl prp prg j b F)
    (deferEntryImpl prp prg b F) (fun s => (s.1.1, s.2)) (fun s => IdealRunInv j s.1)
    (fun u : HybState S X R × Option ℕ => j < u.1.queryCount) (fun u => decide (u.2 = some j))
    (fun t s hs _ z hz => idealRunInv_step prp prg j b F t s.1 hs (z.1, z.2.1)
      (by rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
          exact hz.1))
    (fun t s hs hd => idealEntryImpl_doneView prp prg j b F t s hs hd)
    (fun t s hd z hz => ⟨(idealEntryImpl_frozen prp prg j b F t s hd hz).1,
      decide_eq_decide.mpr (idealEntryImpl_frozen prp prg j b F t s hd hz).2⟩)
    (fun t s hd z hz => by
      rw [deferEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
      have hcl := (hybImpl_support_full prp prg pure true _ b F t s.1 hz.1).1.1
      refine ⟨by dsimp only at hd hcl ⊢; omega, ?_⟩
      rw [hz.2]
      exact decide_eq_decide.mpr (entryNext_eq_some_iff_of_lt hd _ _))
    adversary ((HybState.init none, ∅), none) (idealRunInv_init j none)
  have h := key.prEvent_eq (fun x => x = true)
  simp only [prEvent_map, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

end Entry

end PRFPRNGScheme
