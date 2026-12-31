/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Small `RelTriple` Helpers

Lemmas about `RelTriple` that VCVio's `VCVio/ProgramLogic/Relational/Basic.lean` does not yet
provide.

For `ProbComp` computations `A`, `B` and `C`:

* `relTriple_refl_support`: `RelTriple A A (fun a b => a = b ∧ a ∈ support A)`.
  Running `A` on both sides gives the same output, and that output is a possible output of `A`.
  This strengthens `relTriple_refl`.

* `relTriple_map_map_of_pointwise`: `RelTriple (f <$> C) (g <$> C) R`
  if `R (f c) (g c)` for every `c`.
  Both sides share one run of `C`, so `R` only needs to hold for the pairs `(f c, g c)`.

* `relTriple_of_eq_map_map`: `RelTriple A B R`
  if `A = f <$> C`, `B = g <$> C` and `R (f c) (g c)` for every `c`.
  Same as the previous rule, with `A` and `B` given by equations.

* `wp_le_of_relTriple`: `wp A f ≤ wp B g`
  if `RelTriple A B R` and `f a ≤ g b` for all supported `a`, `b` with `R a b`.
  The expectation form of upstream `prEvent_le_of_relTriple`.

For `A : OracleComp spec₁ α` and `B : OracleComp spec₂ β`, where both specs have lossless,
finite answers:

* `relTriple_of_eq_pure_pure`: `RelTriple A B R` if `A = pure a`, `B = pure b` and `R a b`.
  Computations that just return a value are related when their values are.

* `relTriple_eqRel_of_prEvent_true_eq`: `RelTriple A B (EqRel Bool)`
  if both return `Bool` and `Pr{let x ← A}[x = true] = Pr{let x ← B}[x = true]`.
  Games with the same success probability can be coupled to output the same bit.

For `A : OracleComp spec₁ α` and `B : OracleComp spec₂ β` over specs with countable answers:

* `relTriple_and_support`: `RelTriple A B (fun a b => a ∈ support A ∧ b ∈ support B ∧ R a b)`
  if `RelTriple A B R`. A coupling gives probability 1 to pairs of possible outputs.

Candidate for upstream VCVio, next to `relTriple_refl`, `relTriple_map`, `relTriple_pure_pure`
and `prEvent_eq_of_relTriple_eqRel` in that file.
-/

@[expose] public section

universe u v

open ENNReal OracleSpec OracleComp

namespace OracleComp.ProgramLogic.Relational

/-- Diagonal coupling refined by the support: a computation is related to
itself by equality of outputs together with membership in its support. -/
lemma relTriple_refl_support {α : Type} (mx : ProbComp α) :
    RelTriple mx mx (fun a b => a = b ∧ a ∈ support mx) :=
  relTriple_refl_of_mem_support mx fun _ ha => ⟨rfl, ha⟩

/-- Mapping a single computation by two functions that are pointwise related
gives an `R`-triple of the two mapped computations.  Both sides share the draw
`mx`, so the outputs are perfectly correlated and `R (f a) (g a)` at each
sampled `a` suffices.  Taking `f := id` gives the map-right special case. -/
lemma relTriple_map_map_of_pointwise {α β γ : Type} (mx : ProbComp α)
    (f : α → β) (g : α → γ) {R : β → γ → Prop}
    (h : ∀ a, R (f a) (g a)) :
    RelTriple (f <$> mx) (g <$> mx) R :=
  relTriple_map (R := R) (relTriple_post_mono (relTriple_refl_support mx)
    (by rintro a b ⟨rfl, _⟩; exact h a))

/-- Let `oa` and `ob` be the images of a common computation `mx` under `f` and
`g`, and let `f a` and `g a` be `R`-related for every `a`. Then `oa` and `ob`
are `R`-related. -/
lemma relTriple_of_eq_map_map {α β γ : Type} {oa : ProbComp β} {ob : ProbComp γ}
    {mx : ProbComp α} {f : α → β} {g : α → γ} {R : β → γ → Prop}
    (hoa : oa = f <$> mx) (hob : ob = g <$> mx) (h : ∀ a, R (f a) (g a)) :
    RelTriple oa ob R :=
  hoa ▸ hob ▸ relTriple_map_map_of_pointwise mx f g h

/-- Let `oa` and `ob` be `R`-related, and let `f a ≤ g b` for all `a ∈ support oa` and
`b ∈ support ob` with `R a b`. Then `wp oa f ≤ wp ob g`. -/
lemma wp_le_of_relTriple {α β : Type} {oa : ProbComp α} {ob : ProbComp β}
    {R : RelPost α β} (h : RelTriple oa ob R) {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hfg : ∀ a ∈ support oa, ∀ b ∈ support ob, R a b → f a ≤ g b) :
    wp oa f ≤ wp ob g := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  have h1 : ∫⁻ a, f a ∂𝒟[oa] = ∫⁻ z, f z.1 ∂c.joint := by
    have e : 𝒟[oa] = c.joint.map Prod.fst := c.isCoupling.fst_eq.symm
    calc ∫⁻ a, f a ∂𝒟[oa] = ∫⁻ a, f a ∂(c.joint.map Prod.fst) := by rw [← e]
      _ = _ := MeasureTheory.lintegral_map Measurable.of_discrete measurable_fst
  have h2 : ∫⁻ b, g b ∂𝒟[ob] = ∫⁻ z, g z.2 ∂c.joint := by
    have e : 𝒟[ob] = c.joint.map Prod.snd := c.isCoupling.snd_eq.symm
    calc ∫⁻ b, g b ∂𝒟[ob] = ∫⁻ b, g b ∂(c.joint.map Prod.snd) := by rw [← e]
      _ = _ := MeasureTheory.lintegral_map Measurable.of_discrete measurable_snd
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, wp_eq_lintegral _ _ Measurable.of_discrete,
    h1, h2]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [hc, ae_mem_support_prod c] with z hR hs
  exact hfg _ hs.1 _ hs.2 hR

section AnySpec

variable {ι₁ : Type u} {ι₂ : Type v} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
  [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]

/-- Let `oa` and `ob` be the pure computations returning `a` and `b`, and let `a`
and `b` be `R`-related. Then `oa` and `ob` are `R`-related. -/
lemma relTriple_of_eq_pure_pure {α β : Type}
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {a : α} {b : β} {R : α → β → Prop}
    (hoa : oa = pure a) (hob : ob = pure b) (hR : R a b) :
    RelTriple oa ob R :=
  hoa ▸ hob ▸ relTriple_pure_pure hR

/-- Let `mx` and `my` be Boolean computations over lossless specs that output
`true` with equal probability. Then `mx` and `my` are related by output
equality. Neither can fail, so they also output `false` with equal probability.
Converse of upstream `prEvent_eq_of_relTriple_eqRel`. -/
lemma relTriple_eqRel_of_prEvent_true_eq
    {mx : OracleComp spec₁ Bool} {my : OracleComp spec₂ Bool}
    (h : Pr{let x ← mx}[x = true] = Pr{let x ← my}[x = true]) :
    RelTriple mx my (EqRel Bool) := by
  refine relTriple_eqRel_of_evalDistEq (EvalDistEq.of_evalDist_eq ?_)
  refine MeasureTheory.Measure.ext_of_singleton fun b => ?_
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  cases b
  · have hx := prEvent_not_eq_one_sub mx (· = true)
    have hy := prEvent_not_eq_one_sub my (· = true)
    simp only [Bool.not_eq_true] at hx hy
    rw [hx, hy, h]
  · exact h

end AnySpec

section Support

variable {ι₁ : Type u} {ι₂ : Type v} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
  [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]

/-- Let `oa` and `ob` be `R`-related. Then they are related by `R` together with membership of
each output in the support of its computation. -/
lemma relTriple_and_support {α β : Type} {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {R : RelPost α β} (h : RelTriple oa ob R) :
    RelTriple oa ob (fun a b => a ∈ support oa ∧ b ∈ support ob ∧ R a b) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  refine relTriple_iff_relWP.2 ⟨c, ?_⟩
  filter_upwards [hc, ae_mem_support_prod c] with z hR hs
  exact ⟨hs.1, hs.2, hR⟩

end Support

end OracleComp.ProgramLogic.Relational
