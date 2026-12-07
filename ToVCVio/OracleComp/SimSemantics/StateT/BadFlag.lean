/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.WPBound
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.ProgramLogic.NotationCore
import ToVCVio.OracleComp.SimSemantics.StateT.IdenticalUntilBadInvariant

/-!
# Stateful simulation with a sticky bad flag

For a stateful oracle `impl : QueryImpl spec (StateT σ ProbComp)` and a predicate `bad : σ → Bool`,
`trackedImpl impl bad` runs `impl` on `(s, b) : σ × Bool` and sets `b` permanently once a successor
state satisfies `bad`. The tracked invariant `trackedInv Inv bad (s, b)` holds when `b = true` or
when `Inv s` and `bad s = false`, so `Inv` need only be preserved from states that are not bad.

**Main results.**

- One-step preservation of `Inv` from non-bad states lifts to `trackedInv`
  (`trackedImpl_preserves`).
- Expected-score drift bounded by `ε` on `p`-queries bounds `Pr[flag = true]` after at most `q`
  `p`-queries by `score (s₀, false) + q · ε` (`tracked_bad_le_of_score_step`).
- When `Inv` implies `good`, `Pr[good = false]` at the end of a run is bounded by `Pr[flag = true]`
  in the tracked run (`prEvent_not_good_le_tracked_bad`).
- Two oracles that agree on all non-bad states satisfying `Inv` induce event probabilities within
  `Pr[flag = true]` of each other (`prEvent_simulateQ_run'_bounds_of_tracked`).
-/

@[expose] public section

open OracleSpec ENNReal
open OracleComp.ProgramLogic

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/-- Run an oracle and set the flag if the resulting state is bad. The flag is never cleared. -/
abbrev trackedImpl (impl : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Bool) :
    QueryImpl spec (StateT (σ × Bool) ProbComp) :=
  impl.extendState fun _ _ _ next flag => flag || bad next

/-- The tracked invariant: the flag is set, or the invariant holds and the state is not bad. -/
def trackedInv (Inv : σ → Prop) (bad : σ → Bool) (p : σ × Bool) : Prop :=
  p.2 = true ∨ (Inv p.1 ∧ bad p.1 = false)

/-- A tracked state with the flag clear satisfies the invariant and is not bad. -/
theorem trackedInv_of_flag_false {Inv : σ → Prop} {bad : σ → Bool} {p : σ × Bool}
    (hp : trackedInv Inv bad p) (h : p.2 = false) : Inv p.1 ∧ bad p.1 = false := by
  rcases hp with hflag | hgood
  · rw [h] at hflag
    cases hflag
  · exact hgood

/-- Once the flag is set, every tracked successor has it set. -/
theorem trackedImpl_preserves_flag (impl : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Bool) :
    QueryImpl.PreservesInv (trackedImpl impl bad) (fun p => p.2 = true) := by
  intro t p hp z hz
  rw [QueryImpl.extendState_apply, mem_support_bind_iff] at hz
  obtain ⟨y, -, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst hz
  simp [hp]

/-- One-step preservation of `Inv` from states that are not bad lifts to the tracked
invariant. -/
theorem trackedImpl_preserves (impl : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Bool)
    (Inv : σ → Prop)
    (hstep : ∀ t s, Inv s → bad s = false → ∀ z ∈ support ((impl t).run s), Inv z.2) :
    QueryImpl.PreservesInv (trackedImpl impl bad) (trackedInv Inv bad) := by
  intro t p hp z hz
  rw [QueryImpl.extendState_apply, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst z
  rcases hp with hflag | ⟨hinv, hgood⟩
  · left
    simp [hflag]
  by_cases hbad : bad y.2 = true
  · left
    simp [hbad]
  · right
    exact ⟨hstep t p.1 hinv hgood y hy, by simpa using hbad⟩

/-- The probability that the flag is set is at most the expected score, for any score that is
at least `1` on flagged states. -/
theorem tracked_bad_probability_le_score {α : Type} (score : σ × Bool → ℝ≥0∞)
    (hscore : ∀ p : σ × Bool, p.2 = true → 1 ≤ score p) (oa : ProbComp (α × (σ × Bool))) :
    Pr{let z ← oa}[z.2.2 = true] ≤ wp oa (fun z => score z.2) := by
  simpa only [one_mul] using
    markov_bound oa (fun z => score z.2) 1 (fun z => z.2.2 = true) (fun z hz => hscore z.2 hz)

/-- From a flagged state, one tracked query keeps the expected score within
`score (s, true) + ε` for every allowance `ε`, for any score that is constant on flagged
states: the flag stays set. -/
theorem trackedImpl_wp_flag_le (impl : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Bool) (score : σ × Bool → ℝ≥0∞) (c : ℝ≥0∞) (hc : ∀ s, score (s, true) = c)
    (t : ι) (s : σ) (ε : ℝ≥0∞) :
    wp (((trackedImpl impl bad) t).run (s, true)) (fun z => score z.2) ≤
      score (s, true) + ε := by
  refine le_add_right ?_
  refine wp_le_const_of_support _ ?_
  intro z hz
  rw [QueryImpl.extendState_apply, mem_support_bind_iff] at hz
  obtain ⟨y, -, hz⟩ := hz
  simp only [mem_support_pure_iff] at hz
  subst hz
  simp [hc]

/-- Per-query expected-score bounds, with an allowance of `ε` on queries satisfying `p` only,
give a bound `score (s₀, false) + q · ε` on the probability that the flag is set after a
computation making at most `q` queries satisfying `p`. -/
theorem tracked_bad_le_of_score_step (impl : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Bool) (Inv : σ → Prop) (score : σ × Bool → ℝ≥0∞)
    (p : ι → Prop) [DecidablePred p] (ε : ℝ≥0∞)
    (hscore1 : ∀ x : σ × Bool, x.2 = true → 1 ≤ score x)
    (hpres : QueryImpl.PreservesInv (trackedImpl impl bad) (trackedInv Inv bad))
    (hstep : ∀ t x, trackedInv Inv bad x →
      wp (((trackedImpl impl bad) t).run x) (fun z => score z.2) ≤
        score x + if p t then ε else 0)
    {α : Type} (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q)
    (s₀ : σ) (hinit : trackedInv Inv bad (s₀, false)) :
    Pr{let z ← (simulateQ (trackedImpl impl bad) oa).run (s₀, false)}[z.2.2 = true] ≤
      score (s₀, false) + (q : ℝ≥0∞) * ε :=
  (tracked_bad_probability_le_score score hscore1 _).trans
    (wp_simulateQ_run_le (trackedImpl impl bad) (trackedInv Inv bad) score p ε
      hpres hstep oa q hq (s₀, false) hinit)

/-- If `Inv` forces `good s = true`, the run of `impl` from `s₀` ends in a state with
`good s = false` with probability at most that of the flag being set at the end of the tracked
run from `(s₀, false)`. -/
theorem prEvent_not_good_le_tracked_bad (impl : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Bool) (Inv : σ → Prop) (good : σ → Bool) (hgood : ∀ s, Inv s → good s = true)
    (hpres : QueryImpl.PreservesInv (trackedImpl impl bad) (trackedInv Inv bad))
    {α : Type} (oa : OracleComp spec α) (s₀ : σ) (hinit : trackedInv Inv bad (s₀, false)) :
    Pr{let z ← (simulateQ impl oa).run s₀}[good z.2 = false] ≤
      Pr{let z ← (simulateQ (trackedImpl impl bad) oa).run (s₀, false)}[z.2.2 = true] := by
  rw [← extendState_run_proj_eq impl _ oa s₀ false, prEvent_map]
  refine prEvent_mono_of_support _ _ _ ?_
  intro z hz hnotgood
  rcases simulateQ_run_preservesInv (trackedImpl impl bad) (trackedInv Inv bad) hpres oa
      (s₀, false) hinit z hz with hflag | ⟨hinv, -⟩
  · exact hflag
  · simp [hgood _ hinv] at hnotgood

/-- Identical-until-bad via the tracked flag: if `trackedImpl left bad` preserves
`trackedInv Inv bad` and `left` and `right` agree on non-bad states satisfying `Inv`, then their
runs from `s` assign any event probabilities within the tracked bad-flag probability of `left`. -/
theorem prEvent_simulateQ_run'_bounds_of_tracked (left right : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Bool) (Inv : σ → Prop)
    (hpres : QueryImpl.PreservesInv (trackedImpl left bad) (trackedInv Inv bad))
    (hagree : ∀ t u, Inv u → bad u = false → (left t).run u = (right t).run u)
    {α : Type} (oa : OracleComp spec α) (event : α → Prop) (s : σ)
    (hs : trackedInv Inv bad (s, false)) :
    Pr{let x ← (simulateQ left oa).run' s}[event x] ≤
        Pr{let x ← (simulateQ right oa).run' s}[event x] +
          Pr{let z ← (simulateQ (trackedImpl left bad) oa).run (s, false)}[z.2.2 = true] ∧
      Pr{let x ← (simulateQ right oa).run' s}[event x] ≤
        Pr{let x ← (simulateQ left oa).run' s}[event x] +
          Pr{let z ← (simulateQ (trackedImpl left bad) oa).run (s, false)}[z.2.2 = true] := by
  have hproj : ∀ impl : QueryImpl spec (StateT σ ProbComp),
      Pr{let x ← (simulateQ impl oa).run' s}[event x] =
        Pr{let z ← (simulateQ (trackedImpl impl bad) oa).run (s, false)}[event z.1] := by
    intro impl
    rw [StateT.run'_eq, prEvent_map,
      ← extendState_run_proj_eq impl (fun _ _ _ next flag => flag || bad next) oa s false,
      prEvent_map]
    rfl
  have hagree' : ∀ t p, trackedInv Inv bad p → ¬ p.2 = true →
      (trackedImpl left bad t).run p = (trackedImpl right bad t).run p := by
    intro t p hp hgood
    rcases hp with hbad | ⟨hinv, hflag⟩
    · exact absurd hbad hgood
    · rw [QueryImpl.extendState_apply, QueryImpl.extendState_apply, hagree t p.1 hinv hflag]
  rw [hproj left, hproj right]
  exact prEvent_simulateQ_run_bounds_of_inv (trackedImpl left bad) (trackedImpl right bad)
    (trackedInv Inv bad) (fun p => p.2 = true) hpres (trackedImpl_preserves_flag left bad) hagree'
    oa event (s, false) hs

end OracleComp
