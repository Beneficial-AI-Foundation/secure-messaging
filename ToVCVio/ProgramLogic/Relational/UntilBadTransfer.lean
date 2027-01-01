/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.MapLens
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
public import ToVCVio.OracleComp.SimSemantics.StateT.Reachable
public import ToVCVio.ProgramLogic.Relational.Basic

/-!
# Coupling two stateful runs up to a bad event, with a query budget

Two handlers `impl₁` and `impl₂` answer the queries of the same `spec`, each with its own state
type, and `bad` is a predicate on the states of `impl₁`. VCVio's
`relTriple_simulateQ_run_until_bad` couples the two runs of a computation `oa` if, from related
states whose first state is not bad, each query keeps the answers equal and the states related or
makes the first state bad, and if every query of `impl₁` keeps a bad state bad.

`relTriple_simulateQ_run_until_bad_of_isQueryBoundP` asks for this per-query coupling only within
a query budget. The relation `R k` on states carries the number `k` of counted queries left: a
counted query needs `k > 0` and leads to `R (k - 1)`. Then every computation with at most `q`
counted queries is coupled from states related by `R q`. A relation that also records a counter
of the state, with `counter + k ≤ budget`, gives the per-query coupling the bound
`counter < budget` before a counted query and `counter ≤ budget` before the other queries.

`relTriple_simulateQ_run_mapLens_until_bad_of_budget` states this coupling for a transfer from a
proved scheme Π₂ to a scheme Π₁, in the form of `PotentialBound.probEvent_bad_le_of_transfer`.
The first handler is the game of Π₁, and the bad event is on the second handler, the game of Π₂,
where a proof of Π₂ bounds it. The adversary against Π₂ runs the adversary against Π₁ through a
lens `l` that translates the answers. The per-query coupling is needed from related reachable
states within a budget `B` of a counter `c` on the states of Π₁.

From a coupling where the second outcome is bad or the observables `f` and `g` of the two outcomes
are equal, `prEvent_le_add_prEvent_bad_of_relTriple` and
`prEvent_right_le_add_prEvent_bad_of_relTriple` bound an event on the observable of each side by
the same event on the other side plus the probability of the bad event.

## Main statements

* `prEvent_le_add_prEvent_bad_of_relTriple`: `Pr₁[E ∘ f] ≤ Pr₂[E ∘ g] + Pr₂[bad]`.
* `prEvent_right_le_add_prEvent_bad_of_relTriple`: `Pr₂[E ∘ g] ≤ Pr₁[E ∘ f] + Pr₂[bad]`.
* `relTriple_simulateQ_run_until_bad_of_isQueryBoundP`: the coupling of two runs up to a bad
  event, with a query budget.
* `exists_mem_support_run_of_mem_support_comapLens`: the states reached under a pulled-back
  handler are states reached under the original handler.
* `relTriple_simulateQ_run_mapLens_until_bad_of_isQueryBoundP`: the coupling with the first
  handler pulled back along a lens.
* `relTriple_simulateQ_run_mapLens_until_bad_of_budget`: the coupling for a transfer, from related
  reachable states within a counter budget.
-/

@[expose] public section

open OracleSpec OracleComp

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}
  {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  [AnswerMeasure spec₁] [AnswerMeasure spec₂]
  [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]
  {σ₁ σ₂ : Type}

section Events

variable {α₁ α₂ : Type} {mx : OracleComp spec₁ α₁} {my : OracleComp spec₂ α₂}
  {bad : α₂ → Prop} {f : α₁ → β} {g : α₂ → β}

/-- Let `mx` and `my` be coupled such that the outcome of `my` is bad, or the observable `f` of
the outcome of `mx` equals the observable `g` of the outcome of `my`. Then for every event `E` on
the observables, `Pr[E (f x) | x ← mx] ≤ Pr[E (g y) | y ← my] + Pr[bad y | y ← my]`. -/
theorem prEvent_le_add_prEvent_bad_of_relTriple
    (h : RelTriple mx my (fun z₁ z₂ => bad z₂ ∨ f z₁ = g z₂)) (E : β → Prop) :
    Pr{let z ← mx}[E (f z)] ≤ Pr{let z ← my}[E (g z)] + Pr{let z ← my}[bad z] := by
  refine (prEvent_le_of_relTriple h (q := fun z => E (g z) ∨ bad z) ?_).trans
    (prEvent_or_le _ _ _)
  rintro z₁ z₂ (hb | hfg) hE
  · exact Or.inr hb
  · exact Or.inl (by rwa [← hfg])

/-- Let `mx` and `my` be coupled such that the outcome of `my` is bad, or the observable `f` of
the outcome of `mx` equals the observable `g` of the outcome of `my`. Then for every event `E` on
the observables, `Pr[E (g y) | y ← my] ≤ Pr[E (f x) | x ← mx] + Pr[bad y | y ← my]`. -/
theorem prEvent_right_le_add_prEvent_bad_of_relTriple
    (h : RelTriple mx my (fun z₁ z₂ => bad z₂ ∨ f z₁ = g z₂)) (E : β → Prop) :
    Pr{let z ← my}[E (g z)] ≤ Pr{let z ← mx}[E (f z)] + Pr{let z ← my}[bad z] := by
  refine le_trans (prEvent_mono _ _ _ fun z hE => (em (bad z)).elim Or.inr
    fun hb => Or.inl ⟨hE, hb⟩) ((prEvent_or_le my (fun z => E (g z) ∧ ¬bad z) bad).trans
      (add_le_add (prEvent_le_of_relTriple (relTriple_symm h) ?_) le_rfl))
  rintro z₂ z₁ (hb | hfg) ⟨hE, hnb⟩
  · exact absurd hb hnb
  · rwa [hfg]

end Events

/-- Let `impl₁` keep bad states bad, and let `R k` relate the states of `impl₁` and `impl₂` with
`k` counted queries left, where `p` marks the counted queries. Assume that from states related by
`R k` whose first state is not bad, each query `t` with `p t → 0 < k` is coupled such that the
first next state is bad, or the answers are equal and the next states are related by `R (k - 1)`
if `p t` and by `R k` otherwise. Let `oa` make at most `q` counted queries, and let the first
initial state be bad or the initial states be related by `R q`. Then the two runs of `oa` are
coupled such that the first final state is bad, or the outputs are equal and the final states are
related by `R k` for some `k`. -/
theorem relTriple_simulateQ_run_until_bad_of_isQueryBoundP
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R : ℕ → σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (p : ι → Prop) [DecidablePred p]
    (himpl : ∀ t k s₁ s₂, R k s₁ s₂ → ¬bad s₁ → (p t → 0 < k) →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
        (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R (if p t then k - 1 else k) z₁.2 z₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R q s₁ s₂) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
      (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ ∃ k, R k z₁.2 z₂.2)) := by
  refine relTriple_iff_relWP.2
    (PFunctor.Handler.Stateful.relWP_run_until_bad_of_isRollBound impl₁.toHandler impl₂.toHandler
      R (fun s₁ s₂ => ∃ k, R k s₁ s₂) bad (fun k _ _ h => ⟨k, h⟩) ?_ ?_ oa q
      ((isQueryBoundP_iff_isRollBound p oa q).1 hq) s₁ s₂ hs)
  · intro t k s₁ s₂ hcan hR hb
    exact relTriple_iff_relWP.1
      (himpl t k s₁ s₂ hR hb fun ht => hcan.resolve_left (not_not_intro ht))
  · -- From a bad first state, the first run stays bad whatever the second run does.
    intro _ ob₁ ob₂ _ t₁ t₂ _ _ ht
    exact relTriple_iff_relWP.1 (relTriple_post_mono (relTriple_prod (Q := fun _ => True)
      (forall_mem_support_simulateQ_run_of_bad impl₁ bad h_mono ob₁ ht) fun _ _ => trivial)
      fun _ _ h => h.1)

section mapLens

variable {ιA : Type} {specA : OracleSpec ιA}

omit [AnswerMeasure spec₁] [∀ t, Countable (spec₁.Range t)] in
/-- Let `z` be a possible result of the query `t` from `s` under the pulled-back handler
`impl.comapLens l`. Then the state of `z` is the state of a possible result of the query
`l.toFunA t` from `s` under `impl`. -/
theorem exists_mem_support_run_of_mem_support_comapLens
    (impl : QueryImpl specA (StateT σ₁ (OracleComp spec₁)))
    (l : PFunctor.Lens spec.toPFunctor specA.toPFunctor) (t : spec.Domain) (s : σ₁)
    (z : spec.Range t × σ₁) (hz : z ∈ support ((impl.comapLens l t).run s)) :
    ∃ y ∈ support ((impl (l.toFunA t)).run s), z.2 = y.2 := by
  rw [QueryImpl.comapLens_apply, StateT.run_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hy, rfl⟩

/-- Let `l` be a lens, and let `impl₁.comapLens l` and `impl₂` satisfy the hypotheses of
`relTriple_simulateQ_run_until_bad_of_isQueryBoundP`, with `impl₁` keeping bad states bad. Then the
run of `oa.mapLens l` under `impl₁` and the run of `oa` under `impl₂` are coupled such that the
first final state is bad, or the outputs are equal and the final states are related by `R k` for
some `k`. -/
theorem relTriple_simulateQ_run_mapLens_until_bad_of_isQueryBoundP
    (impl₁ : QueryImpl specA (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (l : PFunctor.Lens spec.toPFunctor specA.toPFunctor)
    (R : ℕ → σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (p : ι → Prop) [DecidablePred p]
    (himpl : ∀ t k s₁ s₂, R k s₁ s₂ → ¬bad s₁ → (p t → 0 < k) →
      RelTriple ((impl₁.comapLens l t).run s₁) ((impl₂ t).run s₂)
        (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R (if p t then k - 1 else k) z₁.2 z₂.2)))
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q)
    (s₁ : σ₁) (s₂ : σ₂) (hs : bad s₁ ∨ R q s₁ s₂) :
    RelTriple ((simulateQ impl₁ (oa.mapLens l)).run s₁) ((simulateQ impl₂ oa).run s₂)
      (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ ∃ k, R k z₁.2 z₂.2)) := by
  rw [OracleComp.simulateQ_mapLens]
  refine relTriple_simulateQ_run_until_bad_of_isQueryBoundP _ impl₂ R bad p himpl ?_ oa q hq
    s₁ s₂ hs
  intro t s hb z hz
  obtain ⟨y, hy, hyz⟩ := exists_mem_support_run_of_mem_support_comapLens impl₁ l t s z hz
  exact hyz ▸ h_mono _ s hb y hy

/-- Let `impl₁` be a handler for `spec` and `impl₂` a handler for `specA`, with initial
distributions `init₁` and `init₂`, and let the lens `l` translate the queries of `spec` to queries
of `specB`. Let `impl₂` keep bad states bad, let `p` mark the counted queries of `spec`, let the
counter `c` on the states of `impl₁` rise by at most `1` on a counted query and not rise on other
queries, and let `B` be a budget. Assume that from reachable states `s₁ ∼ s₂` related by `R`, with
`s₂` not bad, `c s₁ ≤ B`, and `c s₁ < B` if `t` is counted, the query `t` of `impl₁` and the query
`t` of `impl₂.comapLens l` are coupled such that the next state of `impl₂` is bad, or the answers
are equal and the next states are related. Let `oa` make at most `q` counted queries, and let
`s₁ ∼ s₂` be reachable states with `c s₁ + q ≤ B`. Then the run of `oa` under `impl₁` from `s₁`
and the run of `oa.mapLens l` under `impl₂` from `s₂` are coupled such that the final state of
`impl₂` is bad, or the outputs are equal and the final states are related. -/
-- ANCHOR: OracleComp_relTriple_simulateQ_run_mapLens_until_bad_of_budget
theorem relTriple_simulateQ_run_mapLens_until_bad_of_budget
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁))) (init₁ : OracleComp spec₁ σ₁)
    (impl₂ : QueryImpl specA (StateT σ₂ (OracleComp spec₂))) (init₂ : OracleComp spec₂ σ₂)
    (l : PFunctor.Lens spec.toPFunctor specA.toPFunctor)
    (R : σ₁ → σ₂ → Prop) (bad : σ₂ → Prop) (p : ι → Prop) [DecidablePred p]
    (c : σ₁ → ℕ) (B : ℕ)
    (hc : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), c z.2 ≤ c s + if p t then 1 else 0)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (hstep : ∀ t s₁ s₂, impl₁.Reachable init₁ s₁ → c s₁ ≤ B → (p t → c s₁ < B) →
      R s₁ s₂ → impl₂.Reachable init₂ s₂ → ¬bad s₂ →
        RelTriple ((impl₁ t).run s₁) ((impl₂.comapLens l t).run s₂)
          (fun z₁ z₂ => bad z₂.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)))
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP p q)
    (s₁ : σ₁) (s₂ : σ₂) (hr₁ : impl₁.Reachable init₁ s₁) (hr₂ : impl₂.Reachable init₂ s₂)
    (hR : R s₁ s₂) (hcq : c s₁ + q ≤ B) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ (oa.mapLens l)).run s₂)
      (fun z₁ z₂ => bad z₂.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2))
-- ANCHOR_END: OracleComp_relTriple_simulateQ_run_mapLens_until_bad_of_budget
    := by
  -- The related reachable states with `k` counted queries left.
  let R' : ℕ → σ₂ → σ₁ → Prop := fun k s₂ s₁ =>
    R s₁ s₂ ∧ impl₁.Reachable init₁ s₁ ∧ impl₂.Reachable init₂ s₂ ∧ c s₁ + k ≤ B
  refine relTriple_post_mono (relTriple_symm
    (relTriple_simulateQ_run_mapLens_until_bad_of_isQueryBoundP impl₂ impl₁ l R' bad p ?_ h_mono
      oa q hq s₂ s₁ (Or.inr ⟨hR, hr₁, hr₂, hcq⟩))) ?_
  · rintro t k s₂ s₁ ⟨hR, hr₁, hr₂, hk⟩ hb hkpos
    refine relTriple_post_mono (relTriple_symm (relTriple_and_support
      (hstep t s₁ s₂ hr₁ (by omega) (fun ht => by have := hkpos ht; omega) hR hr₂ hb))) ?_
    rintro z₂ z₁ ⟨hz₁, hz₂, hz | ⟨heq, hR'⟩⟩
    · exact Or.inl hz
    · obtain ⟨y, hy, hyz⟩ := exists_mem_support_run_of_mem_support_comapLens impl₂ l t s₂ z₂ hz₂
      refine Or.inr ⟨heq.symm, hR', .step hr₁ t hz₁, by rw [hyz]; exact .step hr₂ _ hy, ?_⟩
      have hle := hc t s₁ z₁ hz₁
      split_ifs at hle ⊢ with ht
      · have := hkpos ht
        omega
      · omega
  · rintro z₁ z₂ (hb | ⟨heq, k, hR, -⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨heq.symm, hR⟩

end mapLens

end OracleComp.ProgramLogic.Relational
