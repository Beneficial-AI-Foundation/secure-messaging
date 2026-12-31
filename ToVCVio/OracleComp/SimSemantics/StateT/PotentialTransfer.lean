/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.PotentialBound
public import ToVCVio.ProgramLogic.Relational.Basic

/-!
# Transfer of a potential bound between stateful games

Game 2 simulates `impl₂` from `init₂` and has a potential bound `pb` with error `ε`. Game 1
simulates `impl₁` from `init₁`. `PotentialBound.probEvent_bad_le_of_transfer` gives game 1 the
bound `q · ε` of `PotentialBound.probEvent_bad_le` when each query of game 1 can be coupled with
a query of game 2 such that related reachable states stay related, or the state of game 2 becomes
bad. A counter and a budget limit the queries for which the coupling is needed.

The proof uses the potential `transferPotential` on game 1: the infimum of `pb.V` over the related
reachable states of game 2, capped at `1`.
-/

@[expose] public section

open OracleSpec ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace OracleComp

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ₁ σ₂ α : Type}
  {impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec₂ (StateT σ₂ ProbComp)}
  {init₁ : ProbComp σ₁} {init₂ : ProbComp σ₂} {bad₁ : σ₁ → Prop} {bad₂ : σ₂ → Prop}
  {p₁ : ι₁ → Prop} [DecidablePred p₁] {p₂ : ι₂ → Prop} [DecidablePred p₂] {ε : ℝ≥0∞}

namespace PotentialBound

/-- Let `pb` be a potential bound for game 2, and let `R` relate the states of game 1 to the
states of game 2. The potential of a state `s₁` of game 1 is the minimum of `1` and the infimum of
`pb.V s₂` over the reachable states `s₂` of game 2 related to `s₁`. -/
-- ANCHOR: OracleComp_PotentialBound_transferPotential
noncomputable def transferPotential (pb : PotentialBound impl₂ init₂ bad₂ p₂ ε)
    (R : σ₁ → σ₂ → Prop) (s₁ : σ₁) : ℝ≥0∞ :=
  min 1 (⨅ (s₂ : σ₂) (_ : R s₁ s₂ ∧ impl₂.Reachable init₂ s₂), pb.V s₂)
-- ANCHOR_END: OracleComp_PotentialBound_transferPotential

variable (pb : PotentialBound impl₂ init₂ bad₂ p₂ ε) {R : σ₁ → σ₂ → Prop}

/-- The potential of every state of game 1 is at most `1`. -/
theorem transferPotential_le_one (s₁ : σ₁) : pb.transferPotential R s₁ ≤ 1 :=
  min_le_left _ _

/-- Let `s₂` be a reachable state of game 2 that is related to `s₁` or bad. Then the potential of
`s₁` is at most `pb.V s₂`. -/
theorem transferPotential_le {s₁ : σ₁} {s₂ : σ₂} (hinv : impl₂.Reachable init₂ s₂)
    (h : R s₁ s₂ ∨ bad₂ s₂) :
    pb.transferPotential R s₁ ≤ pb.V s₂ := by
  rcases h with h | h
  · exact (min_le_right _ _).trans (iInf₂_le s₂ ⟨h, hinv⟩)
  · exact (min_le_left _ _).trans (pb.one_le s₂ h)

/-- Let bad states of game 1 be related only to bad states of game 2. Then the potential of a bad
state of game 1 is `1`. -/
theorem one_le_transferPotential (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂) {s₁ : σ₁}
    (hs₁ : bad₁ s₁) : 1 ≤ pb.transferPotential R s₁ :=
  le_min le_rfl (le_iInf fun s₂ => le_iInf fun h => pb.one_le s₂ (hbad s₁ s₂ h.1 hs₁))

/-- Let bad states of game 1 be related only to bad states of game 2, let `f` map the queries of
game 1 to queries of game 2, with `f t` counted in game 2 only if `t` is counted, let `t` be a
query of game 1, and let `s₁` be a state of game 1. Assume that if `s₁` is not bad, then from
every related reachable state `s₂` of game 2, the query `t` of game 1 and the query `f t` of
game 2 are coupled such that the next states are related or the next state of game 2 is bad. Then
the expected potential after `t` is at most the potential of `s₁` plus `ε` if `t` is counted, and
at most the potential of `s₁` otherwise. -/
theorem wp_transferPotential_le (f : ι₁ → ι₂) (hf : ∀ t, p₂ (f t) → p₁ t)
    (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂) (t : ι₁) (s₁ : σ₁)
    (hstep : ¬ bad₁ s₁ → ∀ s₂, R s₁ s₂ → impl₂.Reachable init₂ s₂ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ (f t)).run s₂)
        (fun z₁ z₂ => R z₁.2 z₂.2 ∨ bad₂ z₂.2)) :
    wp ((impl₁ t).run s₁) (fun z => pb.transferPotential R z.2) ≤
      pb.transferPotential R s₁ + if p₁ t then ε else 0 := by
  have hle1 : wp ((impl₁ t).run s₁) (fun z => pb.transferPotential R z.2) ≤ 1 :=
    wp_le_const_of_support _ fun z _ => pb.transferPotential_le_one z.2
  by_cases hb : bad₁ s₁
  · exact hle1.trans ((pb.one_le_transferPotential hbad hb).trans le_self_add)
  have hε : (if p₂ (f t) then ε else 0) ≤ if p₁ t then ε else 0 := by
    by_cases h₂ : p₂ (f t)
    · simp only [h₂, hf t h₂, ↓reduceIte, le_refl]
    · simp only [h₂, ↓reduceIte, zero_le]
  have key : ∀ s₂, R s₁ s₂ → impl₂.Reachable init₂ s₂ →
      wp ((impl₁ t).run s₁) (fun z => pb.transferPotential R z.2) ≤
        pb.V s₂ + if p₁ t then ε else 0 := by
    intro s₂ h hinv
    calc _ ≤ wp ((impl₂ (f t)).run s₂) (fun z => pb.V z.2) :=
          wp_le_of_relTriple (hstep hb s₂ h hinv) fun _ _ z₂ hz₂ hr =>
            pb.transferPotential_le (.step hinv (f t) hz₂) hr
      _ ≤ pb.V s₂ + if p₂ (f t) then ε else 0 := pb.step _ s₂ hinv
      _ ≤ _ := add_le_add le_rfl hε
  unfold transferPotential
  rw [← min_add_add_right]
  refine le_min (hle1.trans le_self_add) ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun s₂ => ?_
  rw [ENNReal.iInf_add]
  exact le_iInf fun ⟨h, hinv⟩ => key s₂ h hinv

include pb in
/-- Let `pb` be a potential bound for game 2 with error `ε`. Let `f` map the queries of game 1 to
queries of game 2, with `f t` counted in game 2 only if `t` is counted in game 1. Let `R` relate
the states of the two games, with bad states of game 1 related only to bad states of game 2. Let
`c` count the counted queries of game 1: `c` rises by at most `1` on a counted query and does not
rise on other queries. Let `B` be a budget. Assume:

* every initial state `s₁` of game 1 has `c s₁ = 0` and is related to an initial state of game 2;
* from a reachable state `s₁` of game 1 that is not bad, with `c s₁ ≤ B`, and `c s₁ < B` if `t`
  is counted, and from every related reachable state `s₂` of game 2, the query `t` of game 1 and
  the query `f t` of game 2 are coupled such that the next states are related or the next state
  of game 2 is bad.

Then for every computation `oa` with at most `q ≤ B` counted queries, the final state of game 1
is bad with probability at most `q · ε`. -/
-- ANCHOR: OracleComp_PotentialBound_probEvent_bad_le_of_transfer
theorem probEvent_bad_le_of_transfer (f : ι₁ → ι₂) (hf : ∀ t, p₂ (f t) → p₁ t)
    (R : σ₁ → σ₂ → Prop) (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂)
    (c : σ₁ → ℕ) (B : ℕ)
    (hinit : ∀ s₁ ∈ support init₁, c s₁ = 0 ∧ ∃ s₂ ∈ support init₂, R s₁ s₂)
    (hc : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), c z.2 ≤ c s + if p₁ t then 1 else 0)
    (hstep : ∀ t s₁ s₂, ¬ bad₁ s₁ → impl₁.Reachable init₁ s₁ → c s₁ ≤ B → (p₁ t → c s₁ < B) →
      R s₁ s₂ → impl₂.Reachable init₂ s₂ →
        RelTriple ((impl₁ t).run s₁) ((impl₂ (f t)).run s₂)
          (fun z₁ z₂ => R z₁.2 z₂.2 ∨ bad₂ z₂.2))
    (oa : OracleComp spec₁ α) (q : ℕ) (hq : oa.IsQueryBoundP p₁ q) (hqB : q ≤ B) :
    Pr{let z ← init₁ >>= fun s => (simulateQ impl₁ oa).run s}[bad₁ z.2] ≤ (q : ℝ≥0∞) * ε
-- ANCHOR_END: OracleComp_PotentialBound_probEvent_bad_le_of_transfer
    := by
  -- The invariant with `k` counted queries left.
  let Inv : ℕ → σ₁ → Prop := fun k s => impl₁.Reachable init₁ s ∧ c s + k ≤ q
  have hpres' : ∀ t k s, Inv k s → (p₁ t → 0 < k) →
      ∀ z ∈ support ((impl₁ t).run s), Inv (if p₁ t then k - 1 else k) z.2 := by
    intro t k s ⟨hI, hk⟩ hallow z hz
    refine ⟨.step hI t hz, ?_⟩
    have hle := hc t s z hz
    by_cases ht : p₁ t
    · have := hallow ht
      simp only [ht, ↓reduceIte] at hle ⊢
      omega
    · simp only [ht, ↓reduceIte] at hle ⊢
      omega
  have hstep' : ∀ t k s, Inv k s → (p₁ t → 0 < k) →
      wp ((impl₁ t).run s) (fun z => pb.transferPotential R z.2) ≤
        pb.transferPotential R s + if p₁ t then ε else 0 := by
    intro t k s₁ ⟨hI, hk⟩ hallow
    exact pb.wp_transferPotential_le f hf hbad t s₁ fun hb s₂ h hinv =>
      hstep t s₁ s₂ hb hI (by omega) (fun ht => by have := hallow ht; omega) h hinv
  refine (prEvent_le_wp _ (fun z : α × σ₁ => bad₁ z.2) (fun z => pb.transferPotential R z.2)
    fun z hz => pb.one_le_transferPotential hbad hz).trans ?_
  rw [wp_bind]
  refine wp_le_const_of_support _ fun s₁ hs₁ => ?_
  obtain ⟨hc0, s₂, hs₂, hR⟩ := hinit s₁ hs₁
  have h0 : pb.transferPotential R s₁ = 0 :=
    le_antisymm ((pb.transferPotential_le (.init hs₂) (Or.inl hR)).trans_eq (pb.zero s₂ hs₂))
      zero_le
  have h := wp_simulateQ_run_le_budget impl₁ Inv (fun s => pb.transferPotential R s) p₁ ε
    hpres' hstep' oa q hq s₁ ⟨.init hs₁, by omega⟩
  rwa [h0, zero_add] at h

end PotentialBound

end OracleComp
