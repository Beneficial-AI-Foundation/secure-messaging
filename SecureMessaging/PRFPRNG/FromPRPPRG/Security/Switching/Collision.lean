/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Switching.Entry

/-!
# The collision probability of the PRF reduction

This module supports the PRP version of the PRF-PRNG security theorem of `fromPRPPRG prp prg`.
The switch from the PRF advantage of a PRF reduction to its PRP advantage costs the collision
probability of the reduction. This module bounds the probability of a collision in the ideal run
of the PRF reduction `prfRed` by a birthday bound times the probability of the PRF entry at
position `j`.

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`), `b` is a world, `j` is a
position and `F : X → R` is a fixed function. The counted queries, the query counter and the PRF
entry are those of `Security.Hybrids`. The ideal run of `prfRed`, the function queries, the random
oracle of the PRF game, the random-oracle cache, the PRF entry position and the handler
`idealEntryImpl` of the ideal run with the PRF entry position are those of
`Security.Switching.Entry`.

- A *collision* of a random-oracle cache is a pair of distinct inputs with the same answer
  (`OracleComp.CacheHasCollision`). The collision probability `PRPScheme.collisionProb B` of an
  adversary `B` is the probability that the run of `B` in the ideal PRF game ends with a
  collision.
- `EntryAt j` is the event *PRF entry at position `j`*: the query counter is past `j` and the PRF
  entry position is `j`.
- `PreEntryInv j` is an invariant of the states of `idealEntryImpl` before the PRF entry at
  position `j`. At such a state, at most one input of the random-oracle cache has an answer.

**Main result.** Let `X` be finite, let the state `s` satisfy `PreEntryInv j`, and let the
computation `oa` make at most `n` counted queries on every path. Then, in the run of `oa` against
`idealEntryImpl` from `s` (`prEvent_cacheCollision_le_mul_prEvent_entryAt`):

```text
Pr[the run ends with a collision] ≤ (∑_{i < n} i/|X|) · Pr[the run ends in EntryAt j]
```

The sum is `n(n - 1)/(2|X|)`. The initial state satisfies `PreEntryInv j` (`preEntryInv_init`).
The left side is the probability of a collision in the run of `oa` against the deferred hybrid
with rule `oracle` at position `j` whose seed evaluator is the function oracle, in which the
random oracle of the PRF game answers the function queries
(`prEvent_cacheCollision_idealEntryImpl_eq`).

The proof has three parts:

1. One call from a state that satisfies `PreEntryInv j` reaches a state that satisfies
   `PreEntryInv j`, or it is a counted query that reaches `EntryAt j` with at most one answered
   input in the random-oracle cache (`preEntryInv_step`).
2. A cache with at most one answered input has no collision
   (`OracleComp.not_cacheHasCollision_of_card_le_one`). Thus a run that never reaches `EntryAt j`
   ends with no collision.
3. From a state with at most one answered input in the random-oracle cache, a computation with at
   most `m` counted queries ends with a collision with probability at most `∑_{i < m + 1} i/|X|`
   (`prEvent_cacheCollision_le_of_card_le_one`).

`FromPRPPRG.Security` uses the main result to bound the collision probability of `prfRed`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `prf` be set in the hybrid state `h`. Then `prfAfter h t` holds for every query `t`. -/
private theorem prfAfter_of_prf {h : HybState S X R} (hp : h.game.prf = true)
    (t : (pppSecuritySpec S X R).Domain) : prfAfter h t = true := by
  rcases t with ((((n | i) | i) | i) | u) <;> simp only [prfAfter, hp, Bool.true_or]

/-- The invariant of the states of `idealEntryImpl` before the PRF entry at position `j`. It holds
at a state with the hybrid state `h`, the random-oracle cache `c` and the PRF entry position `e` if:
- `(h, c)` satisfies `IdealRunInv j`;
- `e` is set exactly if the flag `prf` is set in `h`;
- `e` is not `some j`;
- if `prf` is set in `h`, then the cache-miss mode of `h` is not the seed evaluator;
- at most one input of `c` has an answer. -/
def PreEntryInv (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) : Prop :=
  IdealRunInv j s.1 ∧ s.2.isSome = s.1.1.game.prf ∧ s.2 ≠ some j ∧
    (s.1.1.game.prf = true → s.1.1.mode ≠ .hook) ∧
    ∃ T : Finset X, T.card ≤ 1 ∧ ∀ x, s.1.2 x ≠ none → x ∈ T

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- The initial state of `idealEntryImpl` satisfies `PreEntryInv j`: the initial hybrid state with
no state drawn, the empty random-oracle cache and no PRF entry position. -/
theorem preEntryInv_init :
    PreEntryInv (S := S) (X := X) (R := R) j ((HybState.init none, ∅), none) :=
  ⟨idealRunInv_init j none, rfl, Option.some_ne_none j ∘ Eq.symm,
    fun hp => absurd hp Bool.false_ne_true, ∅, Finset.card_empty.trans_le zero_le_one,
    fun _ hx => absurd rfl hx⟩

/-- The event *PRF entry at position `j`* at a state of `idealEntryImpl`: the query counter is past
`j` and the PRF entry position is `j`. -/
def EntryAt (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) : Prop :=
  j < s.1.1.queryCount ∧ s.2 = some j

/-- Let `s` satisfy `PreEntryInv j`, and let `z` be a possible result of the call of `t` in
`idealEntryImpl` from `s`. If the state of `z` satisfies `EntryAt j`, then `t` is a counted query
and at most one input of the random-oracle cache of `z` has an answer. If not, the state of `z`
satisfies `PreEntryInv j`. -/
private theorem preEntryInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hs : PreEntryInv j s)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ}
    (hz : z ∈ support ((idealEntryImpl prp prg j b F t).run s)) :
    (EntryAt j z.2 → isCountedQuery t = true ∧
      ∃ T : Finset X, T.card ≤ 1 ∧ ∀ x, z.2.1.2 x ≠ none → x ∈ T) ∧
    (¬EntryAt j z.2 → PreEntryInv j z.2) := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  obtain ⟨hI, he, hej, hm, T, hT, hTc⟩ := hs
  dsimp only at hI he hej hm hTc
  rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  dsimp only at hz1 hz2
  obtain ⟨⟨hcl, -, hpm⟩, hprf, hmode⟩ := hybImpl_roHook_support_full prp prg true _ b F t h c hz1
  have hI' : IdealRunInv j z.2.1 := idealRunInv_step prp prg j b F t (h, c) hI (z.1, z.2.1) hz1
  have hcache : ∃ T' : Finset X, T'.card ≤ 1 ∧ ∀ x, z.2.1.2 x ≠ none → x ∈ T' := by
    by_cases hj : h.queryCount = j
    · have hc0 : c = ∅ := hI.1 hj.le
      subst hc0
      obtain ⟨T', hT', hT'c⟩ := OracleComp.exists_finset_cache_of_mem_support_romImpl _ _
        (hybImpl_functionQuery_isQueryBoundP prp prg true _ b F t h) ∅ ∅
        (fun x hx => absurd rfl hx)
        (mem_support_hybImpl_roHook_flattenStateT prp prg true _ b F t h ∅ hz1)
      refine ⟨T', hT'.trans ?_, hT'c⟩
      split <;> simp only [Finset.card_empty, zero_add, le_refl, zero_le]
    · rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
        (hybRuleAt_ne_oracle j _ hj) hm, support_map] at hz1
      obtain ⟨w, -, hw⟩ := hz1
      have hc' : z.2.1.2 = c := by
        rw [show z.2.1 = (z.1, z.2.1).2 from rfl, ← hw]
      exact ⟨T, hT, hc' ▸ hTc⟩
  -- the PRF entry at query count `j` comes from `e = none`, a new `prf`, and the query counter `j`
  have hentry : z.2.2 = some j → e = none ∧ h.game.prf = false ∧ z.2.1.1.game.prf = true ∧
      h.queryCount = j := by
    intro hej'
    cases e with
    | some k =>
      exact absurd (by rw [← hej', hz2]; rfl) hej
    | none =>
      cases hp' : z.2.1.1.game.prf
      · simp only [hz2, entryNext, hp', Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hej'
      · simp only [hz2, entryNext, hp', ↓reduceIte, Option.some.injEq] at hej'
        simp only [Option.isSome_none] at he
        exact ⟨rfl, he.symm, rfl, hej'⟩
  have hqueryCount : z.2.2 = some j → z.2.1.1.queryCount = h.queryCount + 1 := by
    intro hej'
    obtain ⟨-, hp0, hp1, -⟩ := hentry hej'
    rcases hpm hp1 with ⟨hp, -⟩ | ⟨-, hcl'⟩
    · rw [hp0] at hp
      exact absurd hp Bool.false_ne_true
    · exact hcl'
  refine ⟨fun hE => ⟨?_, hcache⟩, fun hE => ⟨hI', ?_, ?_, ?_, hcache⟩⟩
  · have hcl' := hqueryCount hE.2
    rw [hcl] at hcl'
    cases ht : isCountedQuery t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcl'
      omega
    · rfl
  · rw [hz2, hprf]
    cases e with
    | some k =>
      have hp : h.game.prf = true := by simpa only [Option.isSome_some] using he.symm
      simp only [entryNext, Option.isSome_some, prfAfter_of_prf hp]
    | none => cases prfAfter h t <;> simp only [entryNext, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none, Option.isSome_some]
  · intro hej'
    exact hE ⟨by rw [hqueryCount hej', (hentry hej').2.2.2]; exact Nat.lt_succ_self j, hej'⟩
  · intro hp' hmo
    by_cases hp : h.game.prf = true
    · exact hm hp (hmode hp ▸ hmo)
    · rcases hpm hp' with ⟨hp0, -⟩ | ⟨hmo', hcl'⟩
      · exact hp hp0
      · by_cases hj : h.queryCount = j
        · have he0 : e = none := by
            cases e with
            | some k => simp only [Option.isSome_some] at he; exact absurd he.symm hp
            | none => rfl
          refine hE ⟨by rw [hcl', hj]; exact Nat.lt_succ_self j, ?_⟩
          rw [hz2, he0, hj]
          simp only [entryNext, hp', ↓reduceIte]
        · exact hybRuleAt_entryMode_ne_oracle j _ hj (hmo' ▸ hmo)

/-- Let `oa` be an oracle computation and `s` a state of `idealEntryImpl` with the hybrid state
`h` and the random-oracle cache `c`. Then the run of `oa` against `idealEntryImpl` from `s` ends
with a collision in the random-oracle cache with the same probability as the run of `oa` from `h`
against the deferred hybrid with rule `oracle` at position `j` whose seed evaluator is the
function oracle, in which the random oracle of the PRF game answers the function queries from
`c`. -/
theorem prEvent_cacheCollision_idealEntryImpl_eq {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) oa).run s}[
        CacheHasCollision z.2.1.2] =
      Pr{let z ← (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
          ((simulateQ (hybImpl prp prg PRFScheme.functionQuery true (hybRuleAt j .oracle) b F)
            oa).run s.1.1)).run s.1.2}[CacheHasCollision z.2] := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  have hproj := OracleComp.extendState_run_proj_eq
    (hybImpl prp prg roHook true (hybRuleAt j .oracle) b F).flattenStateT
    (fun _ s _ s' e => entryNext e s.1.queryCount s'.1.game.prf) oa (h, c) e
  calc _ = Pr{let z ← Prod.map id Prod.fst <$>
          (simulateQ (idealEntryImpl prp prg j b F) oa).run ((h, c), e)}[
          CacheHasCollision z.2.2] := by
        rw [prEvent_map]
        rfl
    _ = _ := by
        rw [idealEntryImpl, recordEntry, hproj, simulateQ_hybImpl_roHook_flattenStateT_run,
          prEvent_map]

variable [Fintype X]

/-- Let `X` be finite, let at most one input of the random-oracle cache of `s` have an answer, and
let `oa` make at most `m` counted queries on every path. Then the run of `oa` against
`idealEntryImpl` from `s` ends with a collision in the random-oracle cache with probability at most
`∑_{i < m + 1} i/|X|`. -/
private theorem prEvent_cacheCollision_le_of_card_le_one {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (m : ℕ)
    (hm : oa.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) m)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ)
    (hT : ∃ T : Finset X, T.card ≤ 1 ∧ ∀ x, s.1.2 x ≠ none → x ∈ T) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) oa).run s}[
        CacheHasCollision z.2.1.2] ≤
      ∑ i ∈ Finset.range (m + 1), ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹ := by
  obtain ⟨T, hT1, hTc⟩ := hT
  rw [prEvent_cacheCollision_idealEntryImpl_eq]
  calc _ ≤ ∑ i ∈ Finset.range m, ((1 + i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹ :=
        OracleComp.prEvent_romImpl_cacheCollision_le_sum _ m 1
          (simulateQ_hybImpl_functionQuery_isQueryBoundP prp prg true _ b F oa m hm s.1.1) s.1.2
          (not_cacheHasCollision_of_card_le_one hT1 hTc) ⟨T, hT1, hTc⟩
    _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, add_comm 1]

/-- Let `X` be finite, let `s` satisfy `PreEntryInv j`, and let `oa` make at most `n` counted
queries on every path. Then, in the run of `oa` against `idealEntryImpl` from `s`,

```text
Pr[the run ends with a collision] ≤ (∑_{i < n} i/|X|) · Pr[the run ends in EntryAt j]
```

where a collision is a collision of the random-oracle cache. -/
theorem prEvent_cacheCollision_le_mul_prEvent_entryAt {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) n)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hs : PreEntryInv j s) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) oa).run s}[
        CacheHasCollision z.2.1.2] ≤
      (∑ i ∈ Finset.range n, ((i : ℕ) : ENNReal) * (Fintype.card X : ENNReal)⁻¹) *
        Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) oa).run s}[EntryAt j z.2] := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hc => ?_) bot_le
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨-, -, -, -, T, hT, hTc⟩ := hs
    exact not_cacheHasCollision_of_card_le_one hT hTc hc
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    obtain ⟨hpos, hrest⟩ := hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    refine prEvent_bind_le_mul_prEvent_bind_of_support _ _ _ _ _ _ fun z hz => ?_
    obtain ⟨hE, hN⟩ := preEntryInv_step prp prg j b F t s hs hz
    by_cases he : EntryAt j z.2
    · obtain ⟨ht, hT⟩ := hE he
      have hn0 : 0 < n := hpos.resolve_left fun h => h ht
      have hk := hrest z.1
      simp only [ht, ↓reduceIte] at hk
      rw [prEvent_eq_one_of_forall_mem_support _ _ fun w hw =>
        ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad _ (EntryAt j)
          (fun t' u hu w' hw' => ⟨(idealEntryImpl_frozen prp prg j b F t' u hu.1 hw').1,
            (idealEntryImpl_frozen prp prg j b F t' u hu.1 hw').2.mpr hu.2⟩) _ he w hw, mul_one]
      refine (prEvent_cacheCollision_le_of_card_le_one prp prg j b F _ (n - 1) hk z.2 hT).trans ?_
      rw [Nat.sub_add_cancel hn0]
    · exact ih z.1 n ((hrest z.1).mono (by split <;> omega)) z.2 (hN he)

end PRFPRNGScheme
