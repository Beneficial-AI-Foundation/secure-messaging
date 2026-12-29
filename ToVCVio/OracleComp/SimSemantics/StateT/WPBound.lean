/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Expected-payoff bound for stateful simulation

`wp_simulateQ_run_le_budget` bounds the rise of the expected score in a stateful simulation with
at most `q` counted queries by `q · epsilon`, if each counted query raises it by at most `epsilon`
and other queries do not raise it, on the states of an invariant indexed by the number of counted
queries left.
`wp_simulateQ_run_le` is its case with an invariant that does not depend on that number.
-/

@[expose] public section

open OracleSpec ENNReal
open OracleComp.ProgramLogic

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- Let `impl` implement the oracles of `spec` over states `σ`, let `score : σ → ℝ≥0∞`, let
`p : ι → Prop` mark the counted oracles, and let `Inv k` be a predicate on states for each number
`k` of counted queries left. For a computation `X : ProbComp (β × σ)`, write `E_X[score]` for the
expected score of the final state of `X`. Assume, for every oracle `t`, every `k` with
`p t → 0 < k`, and every state `s` satisfying `Inv k s`:

* every outcome of `(impl t).run s` satisfies `Inv (k - 1)` if `p t`, and `Inv k` otherwise;
* `E_{(impl t).run s}[score] ≤ score s + epsilon` if `p t`, and `≤ score s` otherwise.

Then for every computation `oa` with at most `q` counted queries and every state `s` satisfying
`Inv q s`, `E_{run oa from s}[score] ≤ score s + q · epsilon`. -/
lemma wp_simulateQ_run_le_budget
    (impl : QueryImpl spec (StateT σ ProbComp))
    (Inv : ℕ → σ → Prop) (score : σ → ℝ≥0∞)
    (p : ι → Prop) [DecidablePred p] (epsilon : ℝ≥0∞)
    (hpres : ∀ t k s, Inv k s → (p t → 0 < k) →
      ∀ z ∈ support ((impl t).run s), Inv (if p t then k - 1 else k) z.2)
    (hstep : ∀ t k s, Inv k s → (p t → 0 < k) →
      wp ((impl t).run s) (fun z => score z.2) ≤ score s + if p t then epsilon else 0)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q) :
    ∀ s, Inv q s →
      wp ((simulateQ impl oa).run s) (fun z => score z.2) ≤
        score s + (q : ℝ≥0∞) * epsilon := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure x =>
      intro s _
      simp only [simulateQ_pure, StateT.run_pure, ExactWPMonad.wp_pure, self_le_add_right]
  | @query_bind t cont ih =>
      intro s hs
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
      obtain ⟨hcan, hcont⟩ := hq
      have hallow : p t → 0 < q := fun ht => hcan.resolve_left (not_not_intro ht)
      rw [simulateQ_query_bind, StateT.run_bind, wp_bind]
      -- A support-wise tail bound `score + K` passes through the first query.
      have hK : ∀ K : ℝ≥0∞, (∀ z ∈ support ((impl t).run s),
          wp ((simulateQ impl (cont z.1)).run z.2) (fun w => score w.2) ≤ score z.2 + K) →
          wp ((impl t).run s)
              (fun z => wp ((simulateQ impl (cont z.1)).run z.2) (fun w => score w.2)) ≤
            wp ((impl t).run s) (fun z => score z.2) + K := fun K h =>
        (wp_mono_of_support _ h).trans_eq (by rw [wp_add, wp_const])
      by_cases ht : p t
      · have hqpos : 0 < q := hallow ht
        refine (hK _ fun z hz => ih z.1 (q - 1) (by simpa only [ht, ↓reduceIte] using hcont z.1)
          z.2 (by simpa only [ht, ↓reduceIte] using hpres t q s hs hallow z hz)).trans ?_
        calc
          wp ((impl t).run s) (fun z => score z.2) + (((q - 1 : ℕ) : ℝ≥0∞) * epsilon)
              ≤ (score s + epsilon) + (((q - 1 : ℕ) : ℝ≥0∞) * epsilon) :=
            add_le_add (by simpa only [ht, ↓reduceIte] using hstep t q s hs hallow) le_rfl
          _ = score s + (q : ℝ≥0∞) * epsilon := by
            have hcast : (((q - 1 : ℕ) : ℝ≥0∞) + 1) = (q : ℝ≥0∞) := by
              exact_mod_cast Nat.sub_add_cancel hqpos
            rw [← hcast, add_mul, one_mul]
            ac_rfl
      · refine (hK _ fun z hz => ih z.1 q (by simpa only [ht, ↓reduceIte] using hcont z.1) z.2
          (by simpa only [ht, ↓reduceIte] using hpres t q s hs hallow z hz)).trans ?_
        simpa only [ht, ↓reduceIte, add_zero] using
          add_le_add (hstep t q s hs hallow) (le_refl ((q : ℝ≥0∞) * epsilon))

/-- Let `impl` implement the oracles of `spec` over states `σ`, let `score : σ → ℝ≥0∞`, let
`p : ι → Prop` mark the counted oracles, and let `Inv` be a predicate on states that every query
preserves. For a computation `X : ProbComp (β × σ)`, write `E_X[score]` for the expected score of
the final state of `X`. Assume that for every oracle `t` and every state `s` satisfying `Inv s`,
`E_{(impl t).run s}[score] ≤ score s + epsilon` if `p t`, and `≤ score s` otherwise.

Then for every computation `oa` with at most `q` counted queries and every state `s` satisfying
`Inv s`, `E_{run oa from s}[score] ≤ score s + q · epsilon`. -/
lemma wp_simulateQ_run_le
    (impl : QueryImpl spec (StateT σ ProbComp))
    (Inv : σ → Prop) (score : σ → ℝ≥0∞)
    (p : ι → Prop) [DecidablePred p] (epsilon : ℝ≥0∞)
    (hpres : QueryImpl.PreservesInv impl Inv)
    (hstep : ∀ t s, Inv s →
      wp ((impl t).run s) (fun z => score z.2) ≤
        score s + if p t then epsilon else 0)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q) :
    ∀ s, Inv s →
      wp ((simulateQ impl oa).run s) (fun z => score z.2) ≤
        score s + (q : ℝ≥0∞) * epsilon :=
  wp_simulateQ_run_le_budget impl (fun _ => Inv) score p epsilon
    (fun t _ s hs _ => hpres t s hs) (fun t _ s hs _ => hstep t s hs) oa q hq

/-- If every query preserves `Inv` and does not increase the expected score,
then an arbitrary adaptive computation does not increase it either.  No query
bound is needed. -/
lemma wp_simulateQ_run_le_of_nonincreasing
    (impl : QueryImpl spec (StateT σ ProbComp))
    (Inv : σ → Prop) (score : σ → ℝ≥0∞)
    (hpres : QueryImpl.PreservesInv impl Inv)
    (hstep : ∀ t s, Inv s →
      wp ((impl t).run s) (fun z => score z.2) ≤ score s)
    (oa : OracleComp spec α) :
    ∀ s, Inv s →
      wp ((simulateQ impl oa).run s) (fun z => score z.2) ≤ score s := by
  intro s hs
  have h := wp_simulateQ_run_le impl Inv score
    (fun _ => False) 0 hpres (by
      intro t s' hs'
      simpa only [↓reduceIte, add_zero] using hstep t s' hs')
    oa 0 (isQueryBoundP_false oa 0) s hs
  simpa only [ge_iff_le, CharP.cast_eq_zero, mul_zero, add_zero] using h

end OracleComp
