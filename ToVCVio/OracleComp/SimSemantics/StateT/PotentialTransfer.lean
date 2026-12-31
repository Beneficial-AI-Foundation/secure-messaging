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

Game 2 simulates the oracles of `spec₂` by `impl₂` from `init₂` and has a potential bound `pb`
with error `ε` (`OracleComp.PotentialBound`). Game 1 simulates the oracles of `spec₁` by `impl₁`
from `init₁`. This file gives conditions under which game 1 has the bound `q · ε` of
`PotentialBound.probEvent_bad_le`, without a potential bound for game 1.

**Main result** (`PotentialBound.probEvent_bad_le_of_transfer`). Let `f` map the queries of
game 1 to queries of game 2, and let `R` relate the states of the two games, with a bad state of
game 1 related only to bad states of game 2. Assume that while game 1 has made fewer than a budget
`B` of counted queries, each query of game 1 from a state related to a state of game 2 that
satisfies `pb.Inv` is coupled with the query `f t` of game 2 such that the next states are related
or the next state of game 2 is bad. Then for every computation with at most `q ≤ B` counted
queries, the final state of game 1 is bad with probability at most `q · ε`.

The coupling relates the states only: it does not constrain the answers of the two oracles, and
the two games do not run the same computation.

## Proof

The potential of a state `s₁` of game 1 is `transferPotential`: the minimum of `1` and the
infimum of `pb.V s₂` over the states `s₂` of game 2 that satisfy `pb.Inv` and are related to
`s₁`. It is `1` on bad states (`one_le_transferPotential`) and `0` on initial states. Under the
coupling, a query raises its expected value by at most the step bound of `pb`
(`wp_transferPotential_le`), and `wp_simulateQ_run_le_budget` applies with the invariant
`Inv₁ s ∧ c s + k ≤ q`, for `k` counted queries left.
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
`pb.V s₂` over the states `s₂` that satisfy `pb.Inv` and are related to `s₁`. -/
-- ANCHOR: OracleComp_PotentialBound_transferPotential
noncomputable def transferPotential (pb : PotentialBound impl₂ init₂ bad₂ p₂ ε)
    (R : σ₁ → σ₂ → Prop) (s₁ : σ₁) : ℝ≥0∞ :=
  min 1 (⨅ (s₂ : σ₂) (_ : R s₁ s₂ ∧ pb.Inv s₂), pb.V s₂)
-- ANCHOR_END: OracleComp_PotentialBound_transferPotential

variable (pb : PotentialBound impl₂ init₂ bad₂ p₂ ε) {R : σ₁ → σ₂ → Prop}

theorem transferPotential_le_one (s₁ : σ₁) : pb.transferPotential R s₁ ≤ 1 :=
  min_le_left _ _

/-- Let `s₂` satisfy `pb.Inv`, and let `s₂` be related to `s₁` or bad. Then the potential of `s₁`
is at most `pb.V s₂`. -/
theorem transferPotential_le {s₁ : σ₁} {s₂ : σ₂} (hinv : pb.Inv s₂) (h : R s₁ s₂ ∨ bad₂ s₂) :
    pb.transferPotential R s₁ ≤ pb.V s₂ := by
  rcases h with h | h
  · exact (min_le_right _ _).trans (iInf₂_le s₂ ⟨h, hinv⟩)
  · exact (min_le_left _ _).trans (pb.one_le s₂ h)

/-- Let bad states of game 1 be related only to bad states of game 2. Then the potential of a bad
state of game 1 is `1`. -/
theorem one_le_transferPotential (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂) {s₁ : σ₁}
    (hs₁ : bad₁ s₁) : 1 ≤ pb.transferPotential R s₁ :=
  le_min le_rfl (le_iInf fun s₂ => le_iInf fun h => pb.one_le s₂ (hbad s₁ s₂ h.1 hs₁))

/-- Let bad states of game 1 be related only to bad states of game 2, let a counted query `t` of
game 1 be mapped to a query `f t` that is counted in game 2 only if `t` is counted, and let `s₁`
be a state of game 1. Assume that if `s₁` is not bad, then from every related state `s₂` that
satisfies `pb.Inv`, the query `t` of game 1 and the query `f t` of game 2 are coupled such that
the next states are related or the next state of game 2 is bad. Then the expected potential after
`t` is at most the potential of `s₁` plus `ε` if `t` is counted, and at most the potential of
`s₁` otherwise. -/
theorem wp_transferPotential_le (f : ι₁ → ι₂) (hf : ∀ t, p₂ (f t) → p₁ t)
    (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂) (t : ι₁) (s₁ : σ₁)
    (hstep : ¬ bad₁ s₁ → ∀ s₂, R s₁ s₂ → pb.Inv s₂ →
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
  have key : ∀ s₂, R s₁ s₂ → pb.Inv s₂ →
      wp ((impl₁ t).run s₁) (fun z => pb.transferPotential R z.2) ≤
        pb.V s₂ + if p₁ t then ε else 0 := by
    intro s₂ h hinv
    calc _ ≤ wp ((impl₂ (f t)).run s₂) (fun z => pb.V z.2) :=
          wp_le_of_relTriple (hstep hb s₂ h hinv) fun _ _ z₂ hz₂ hr =>
            pb.transferPotential_le (pb.pres (f t) s₂ hinv z₂ hz₂) hr
      _ ≤ pb.V s₂ + if p₂ (f t) then ε else 0 := pb.step _ s₂ hinv
      _ ≤ _ := add_le_add le_rfl hε
  unfold transferPotential
  rw [← min_add_add_right]
  refine le_min (hle1.trans le_self_add) ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun s₂ => ?_
  rw [ENNReal.iInf_add]
  exact le_iInf fun ⟨h, hinv⟩ => key s₂ h hinv

/-- Let `pb` be a potential bound for game 2 with error `ε`. Let `f` map the queries of game 1 to
queries of game 2, with `f t` counted in game 2 only if `t` is counted in game 1. Let `R` relate
the states of the two games, with bad states of game 1 related only to bad states of game 2. Let
`Inv₁` be an invariant of game 1, and let `c` count the counted queries of game 1: `c` rises by at
most `1` on a counted query and does not rise on other queries. Let `B` be a budget. Assume:

* every initial state `s₁` of game 1 satisfies `Inv₁`, has `c s₁ = 0`, and is related to an
  initial state of game 2;
* every query of game 1 preserves `Inv₁`;
* from a state `s₁` of game 1 that is not bad and satisfies `Inv₁`, with `c s₁ ≤ B`, and
  `c s₁ < B` if `t` is counted, and from every related state `s₂` that satisfies `pb.Inv`, the
  query `t` of game 1 and the query `f t` of game 2 are coupled such that the next states are
  related or the next state of game 2 is bad.

Then for every computation `oa` with at most `q ≤ B` counted queries, the final state of game 1
is bad with probability at most `q · ε`. -/
-- ANCHOR: OracleComp_PotentialBound_probEvent_bad_le_of_transfer
theorem probEvent_bad_le_of_transfer (f : ι₁ → ι₂) (hf : ∀ t, p₂ (f t) → p₁ t)
    (R : σ₁ → σ₂ → Prop) (hbad : ∀ s₁ s₂, R s₁ s₂ → bad₁ s₁ → bad₂ s₂)
    (Inv₁ : σ₁ → Prop) (c : σ₁ → ℕ) (B : ℕ)
    (hinit : ∀ s₁ ∈ support init₁, Inv₁ s₁ ∧ c s₁ = 0 ∧ ∃ s₂ ∈ support init₂, R s₁ s₂)
    (hpres : QueryImpl.PreservesInv impl₁ Inv₁)
    (hc : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), c z.2 ≤ c s + if p₁ t then 1 else 0)
    (hstep : ∀ t s₁ s₂, ¬ bad₁ s₁ → Inv₁ s₁ → c s₁ ≤ B → (p₁ t → c s₁ < B) →
      R s₁ s₂ → pb.Inv s₂ →
        RelTriple ((impl₁ t).run s₁) ((impl₂ (f t)).run s₂)
          (fun z₁ z₂ => R z₁.2 z₂.2 ∨ bad₂ z₂.2))
    (oa : OracleComp spec₁ α) (q : ℕ) (hq : oa.IsQueryBoundP p₁ q) (hqB : q ≤ B) :
    Pr{let z ← init₁ >>= fun s => (simulateQ impl₁ oa).run s}[bad₁ z.2] ≤ (q : ℝ≥0∞) * ε
-- ANCHOR_END: OracleComp_PotentialBound_probEvent_bad_le_of_transfer
    := by
  -- The invariant with `k` counted queries left.
  let Inv : ℕ → σ₁ → Prop := fun k s => Inv₁ s ∧ c s + k ≤ q
  have hpres' : ∀ t k s, Inv k s → (p₁ t → 0 < k) →
      ∀ z ∈ support ((impl₁ t).run s), Inv (if p₁ t then k - 1 else k) z.2 := by
    intro t k s ⟨hI, hk⟩ hallow z hz
    refine ⟨hpres t s hI z hz, ?_⟩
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
  obtain ⟨hI, hc0, s₂, hs₂, hR⟩ := hinit s₁ hs₁
  obtain ⟨hinv, hV0⟩ := pb.init s₂ hs₂
  have h0 : pb.transferPotential R s₁ = 0 :=
    le_antisymm ((pb.transferPotential_le hinv (Or.inl hR)).trans_eq hV0) zero_le
  have h := wp_simulateQ_run_le_budget impl₁ Inv (fun s => pb.transferPotential R s) p₁ ε
    hpres' hstep' oa q hq s₁ ⟨hI, by omega⟩
  rwa [h0, zero_add] at h

end PotentialBound

end OracleComp
