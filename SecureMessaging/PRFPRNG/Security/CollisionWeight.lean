/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.EntryWeight

/-!
# PRF-PRNG security of `fromPRPPRG` — the collision probability of the PRF reduction

The switching cost of `B_{b,j}` is its collision probability `Pr[coll(B_{b,j})]`
(`PRPScheme.collisionProb`). Let the adversary make at most `q` attempts on every path. Then the
ideal run of `B_{b,j}` with the entry clock ends with a collision with probability at most
`Pr[entry at j] · q(q − 1)/(2|X|)`, where `Pr[entry at j]` is the probability of the PRF entry at
clock `j` in the same run (`prEvent_cacheCollision_le_mul_prEvent_entryAt`).

`B_{b,j}` makes no function query before clock `j` and at most one at clock `j`. After clock `j`,
it makes function queries only if the attempt at `j` is the PRF entry. A collision needs two
queries, and thus needs the entry at `j`. After the entry, the cache of the random oracle has at
most one point, and the rest of the run makes at most `q − 1` function queries. The birthday sum
gives `∑_{i < q - 1} (1 + i)/|X| = q(q − 1)/(2|X|)`.
The induction over the adversary (`prEvent_cacheCollision_le_mul_prEvent_entryAt`) weights this
bound by the probability of the entry, without conditioning.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

/-- Let every possible first result `a` of `mx` bound the event `p` after `f a` by `c` times the
event `q` after `g a`. Then the event `p` after `mx >>= f` is at most `c` times the event `q` after
`mx >>= g`. -/
theorem prEvent_bind_le_mul_prEvent_bind_of_support {α β γ : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop) (c : ENNReal)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ c * Pr{let y ← g a}[q y]) :
    Pr{let y ← mx >>= f}[p y] ≤ c * Pr{let y ← mx >>= g}[q y] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm]
    gcongr
    exact h a ha
  · rw [prEvent_eq_zero_of_not_mem_support mx ha, zero_mul, zero_mul, mul_zero]

/-- Let the filled inputs of a cache `c` lie in a set of size at most one. Then `c` has no
collision. -/
theorem not_cacheHasCollision_of_card_le_one {X : Type} {c : (X →ₒ X).QueryCache} {T : Finset X}
    (hT : T.card ≤ 1) (hc : ∀ x, c x ≠ none → x ∈ T) : ¬CacheHasCollision c := by
  rintro ⟨t₁, t₂, u₁, u₂, hne, h₁, h₂, -⟩
  exact hne (Finset.card_le_one.mp hT t₁ (hc t₁ (by rw [h₁]; exact Option.some_ne_none _)) t₂
    (hc t₂ (by rw [h₂]; exact Option.some_ne_none _)))

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (F : X → R)

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `prf` hold at `h`. Then `prf` holds after every query from `h`. -/
theorem prfAfter_of_prf {h : HybState S X R} (hp : h.game.prf = true)
    (t : (pppSecuritySpec S X R).Domain) : prfAfter h t = true := by
  rcases t with ((((n | i) | i) | i) | u) <;> simp only [prfAfter, hp, Bool.true_or]

/-- The invariant of the ideal run of `B_{b,j}` with the entry clock, before the PRF entry at
clock `j`: `IdealInv j`, the entry clock is set exactly if `prf` holds and is not `j`, the
evaluator is not the hook if `prf` holds, and the filled inputs of the cache of the random oracle
lie in a set of at most one point. -/
def PreEntryInv (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) : Prop :=
  IdealInv j s.1 ∧ s.2.isSome = s.1.1.game.prf ∧ s.2 ≠ some j ∧
    (s.1.1.game.prf = true → s.1.1.mode ≠ .oracle) ∧
    ∃ T : Finset X, T.card ≤ 1 ∧ ∀ x, s.1.2 x ≠ none → x ∈ T

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `j` be a position. Then the initial state of the ideal run of `B_{b,j}` with the entry
clock satisfies `PreEntryInv j`. -/
theorem preEntryInv_init :
    PreEntryInv (S := S) (X := X) (R := R) j ((HybState.init none, ∅), none) :=
  ⟨idealInv_init j none, rfl, Option.some_ne_none j ∘ Eq.symm,
    fun hp => absurd hp Bool.false_ne_true, ∅, Finset.card_empty.trans_le zero_le_one,
    fun _ hx => absurd rfl hx⟩

/-- The PRF entry at clock `j`: the clock is past `j` and the entry clock is `j`. -/
def EntryAt (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) : Prop :=
  j < s.1.1.clock ∧ s.2 = some j

/-- Let `s` satisfy `PreEntryInv j`. Then every state that an oracle of the ideal run of `B_{b,j}`
with the entry clock reaches from `s` either is the PRF entry at clock `j`, after an attempt and
with at most one point in the cache of the random oracle, or satisfies `PreEntryInv j`. -/
theorem preEntryInv_step (t : (pppSecuritySpec S X R).Domain)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) (hs : PreEntryInv j s)
    {z : (pppSecuritySpec S X R).Range t × (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ}
    (hz : z ∈ support ((idealEntryImpl prp prg j b F t).run s)) :
    (EntryAt j z.2 → isAttempt t = true ∧
      ∃ T : Finset X, T.card ≤ 1 ∧ ∀ x, z.2.1.2 x ≠ none → x ∈ T) ∧
    (¬EntryAt j z.2 → PreEntryInv j z.2) := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  obtain ⟨hI, he, hej, hm, T, hT, hTc⟩ := hs
  dsimp only at hI he hej hm hTc
  rw [idealEntryImpl, recordEntry, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  dsimp only at hz1 hz2
  obtain ⟨⟨hcl, -, hpm⟩, hprf, hmode⟩ := hybImpl_roHook_support_full prp prg true _ b F t h c hz1
  have hI' : IdealInv j z.2.1 := idealInv_step prp prg j b F t (h, c) hI (z.1, z.2.1) hz1
  have hcache : ∃ T' : Finset X, T'.card ≤ 1 ∧ ∀ x, z.2.1.2 x ≠ none → x ∈ T' := by
    by_cases hj : h.clock = j
    · have hc0 : c = ∅ := hI.1 hj.le
      subst hc0
      obtain ⟨T', hT', hT'c⟩ := OracleComp.exists_finset_cache_of_mem_support_romImpl _ _
        (hybImpl_functionQuery_isQueryBoundP prp prg true _ b F t h) ∅ ∅
        (fun x hx => absurd rfl hx)
        (mem_support_hybImpl_roHook_flattenStateT prp prg true _ b F t h ∅ hz1)
      refine ⟨T', hT'.trans ?_, hT'c⟩
      split <;> simp only [Finset.card_empty, zero_add, le_refl, zero_le]
    · rw [flattenStateT_hybImpl_run_hookFree prp prg _ true _ b F t h c
        (hybLevelAt_ne_oracle j _ hj) hm, support_map] at hz1
      obtain ⟨w, -, hw⟩ := hz1
      have hc' : z.2.1.2 = c := by
        rw [show z.2.1 = (z.1, z.2.1).2 from rfl, ← hw]
      exact ⟨T, hT, hc' ▸ hTc⟩
  -- the PRF entry at clock `j` comes from `e = none`, a new `prf`, and the clock `j`
  have hentry : z.2.2 = some j → e = none ∧ h.game.prf = false ∧ z.2.1.1.game.prf = true ∧
      h.clock = j := by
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
  have hclock : z.2.2 = some j → z.2.1.1.clock = h.clock + 1 := by
    intro hej'
    obtain ⟨-, hp0, hp1, -⟩ := hentry hej'
    rcases hpm hp1 with ⟨hp, -⟩ | ⟨-, hcl'⟩
    · rw [hp0] at hp
      exact absurd hp Bool.false_ne_true
    · exact hcl'
  refine ⟨fun hE => ⟨?_, hcache⟩, fun hE => ⟨hI', ?_, ?_, ?_, hcache⟩⟩
  · have hcl' := hclock hE.2
    rw [hcl] at hcl'
    cases ht : isAttempt t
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
    exact hE ⟨by rw [hclock hej', (hentry hej').2.2.2]; exact Nat.lt_succ_self j, hej'⟩
  · intro hp' hmo
    by_cases hp : h.game.prf = true
    · exact hm hp (hmode hp ▸ hmo)
    · rcases hpm hp' with ⟨hp0, -⟩ | ⟨hmo', hcl'⟩
      · exact hp hp0
      · by_cases hj : h.clock = j
        · have he0 : e = none := by
            cases e with
            | some k => simp only [Option.isSome_some] at he; exact absurd he.symm hp
            | none => rfl
          refine hE ⟨by rw [hcl', hj]; exact Nat.lt_succ_self j, ?_⟩
          rw [hz2, he0, hj]
          simp only [entryNext, hp', ↓reduceIte]
        · exact hybLevelAt_entryMode_ne_oracle j _ hj (hmo' ▸ hmo)

/-- Let `s` be a state of the ideal run of `B_{b,j}` with the entry clock. Then the run from `s`
ends with a collision in the cache of the random oracle with the probability of a collision after
the run of `B_{b,j}` with the function oracle as the hook from the hybrid state of `s`, followed by
the random oracle from the cache of `s`. -/
theorem prEvent_cacheCollision_idealEntryImpl_eq {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α)
    (s : (HybState S X R × (X →ₒ X).QueryCache) × Option ℕ) :
    Pr{let z ← (simulateQ (idealEntryImpl prp prg j b F) oa).run s}[
        CacheHasCollision z.2.1.2] =
      Pr{let z ← (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X))
          ((simulateQ (hybImpl prp prg PRFScheme.functionQuery true (hybLevelAt j .oracle) b F)
            oa).run s.1.1)).run s.1.2}[CacheHasCollision z.2] := by
  obtain ⟨⟨h, c⟩, e⟩ := s
  have hproj := OracleComp.extendState_run_proj_eq
    (hybImpl prp prg roHook true (hybLevelAt j .oracle) b F).flattenStateT
    (fun _ s _ s' e => entryNext e s.1.clock s'.1.game.prf) oa (h, c) e
  calc _ = Pr{let z ← Prod.map id Prod.fst <$>
          (simulateQ (idealEntryImpl prp prg j b F) oa).run ((h, c), e)}[
          CacheHasCollision z.2.2] := by
        rw [prEvent_map]
        rfl
    _ = _ := by
        rw [idealEntryImpl, recordEntry, hproj, simulateQ_hybImpl_roHook_flattenStateT_run,
          prEvent_map]

variable [Fintype X]

/-- Let the cache of the random oracle at `s` have at most one point, and let `oa` make at most `m`
attempts on every path. Then the ideal run of `B_{b,j}` with the entry clock from `s` ends with a
collision in the cache with probability at most `∑_{i < m + 1} i/|X|`. -/
theorem prEvent_cacheCollision_le_of_card_le_one {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (m : ℕ)
    (hm : oa.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) m)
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

/-- Let `s` satisfy `PreEntryInv j`, and let `oa` make at most `n` attempts on every path. Then the
ideal run of `B_{b,j}` with the entry clock from `s` ends with a collision in the cache of the
random oracle with probability at most `∑_{i < n} i/|X|` times the probability of the PRF entry at
clock `j`. -/
theorem prEvent_cacheCollision_le_mul_prEvent_entryAt {α : Type}
    (oa : OracleComp (pppSecuritySpec S X R) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) n)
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
