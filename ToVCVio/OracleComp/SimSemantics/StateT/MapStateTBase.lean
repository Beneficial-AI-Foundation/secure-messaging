/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Base-state invariant preservation through `mapStateTBase` / `flattenStateT`

`mapStateTBase` simulates the base computation of an inner query implementation
without changing its `σ`-state component. Therefore any per-query invariant on
`σ` is preserved by `outer.mapStateTBase inner`. After `flattenStateT`, the same
invariant holds on the first component of the product state `σ × τ`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace OracleComp

universe u

variable {ι₀ ι₁ ι' : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
  {spec' : OracleSpec ι'} {σ τ : Type}

/-- The outer reinterpretation `outer.mapStateTBase inner` preserves any per-query `σ`-invariant of
`inner`. The outer query implementation acts on the base computation `(inner t).run s : OracleComp
spec₁ (Range × σ)`, so the `σ`-component of every reachable value is one reachable by `inner`
itself (`support_simulateQ_run'_subset`). -/
theorem mapStateTBase_run_preserves_inv
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec')))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (inv : σ → Prop)
    (hinv : ∀ (t : spec₀.Domain) (s : σ), inv s →
      ∀ y ∈ support ((inner t).run s), inv y.2)
    (t : spec₀.Domain) (s : σ) (hs : inv s) (q : τ) :
    ∀ y ∈ support (((outer.mapStateTBase inner) t).run s |>.run q), inv y.1.2 := by
  intro y hy
  -- `((outer.mapStateTBase inner) t).run s = simulateQ outer ((inner t).run s)` by `rfl`.
  have hy' : y.1 ∈ support ((simulateQ outer ((inner t).run s)).run' q) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨y, hy, rfl⟩
  exact hinv t s hs y.1 (support_simulateQ_run'_subset outer ((inner t).run s) q hy')

/-- The `flattenStateT` reassociation transports a per-query `σ`-invariant of `inner` onto the
first (`σ`) component of the flattened product state of `(outer.mapStateTBase inner).flattenStateT`.
This is exactly the `hinv` side condition of `run'_simulateQ_eq_of_query_map_eq_inv'` for the
composed handler. -/
theorem flattenStateT_mapStateTBase_run_preserves_inv
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec')))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (inv : σ → Prop)
    (hinv : ∀ (t : spec₀.Domain) (s : σ), inv s →
      ∀ y ∈ support ((inner t).run s), inv y.2)
    (t : spec₀.Domain) (s : σ × τ) (hs : inv s.1) :
    ∀ y ∈ support (((outer.mapStateTBase inner).flattenStateT t).run s), inv y.2.1 := by
  obtain ⟨s, q⟩ := s
  intro y hy
  -- Unfold the flattened run to a bind over the composed-base run; the `σ`-component `.2.1`
  -- comes from the inner value `.1.2`.
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact mapStateTBase_run_preserves_inv outer inner inv hinv t s hs q z hz

/-- An extended inner implementation under `mapStateTBase`, flattened: one step runs the inner
step inside the outer implementation, then applies the update `aux` of `QueryImpl.extendState`. -/
theorem flattenStateT_mapStateTBase_extendState_run {Q : Type}
    (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (aux : (t : spec₀.Domain) → σ → spec₀.Range t → σ → Q → Q)
    (t : spec₀.Domain) (s : σ) (h : Q) (q : τ) :
    ((outer.mapStateTBase (inner.extendState aux)).flattenStateT t).run ((s, h), q) =
      (fun y => (y.1.1, ((y.1.2, aux t s y.1.1 y.1.2 h), y.2))) <$>
        (simulateQ outer ((inner t).run s)).run q := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, QueryImpl.extendState_apply,
    simulateQ_bind]
  simp only [simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- Let `impl` be a handler over `StateT σ (StateT τ ProbComp)`, `t` a query, `f : σ × τ → σ` a
map, `h : σ` and `c : τ`. Then the call of `t` in the flattened handler `impl.flattenStateT` from
`(h, c)`, with the new state `(h', c')` replaced by `f (h', c')`, is the call of `t` in `impl`
from `h` and then from `c`, with the new states `h'` and `c'` replaced by `f (h', c')`. -/
theorem flattenStateT_run_bind_pure {ι : Type} {spec : OracleSpec ι} {σ τ : Type}
    (impl : QueryImpl spec (StateT σ (StateT τ ProbComp))) (t : spec.Domain)
    (f : σ × τ → σ) (h : σ) (c : τ) :
    (impl.flattenStateT t).run (h, c) >>= (fun z => pure (z.1, f z.2)) =
      (fun x => (x.1.1, f (x.1.2, x.2))) <$> ((impl t).run h).run c := by
  rw [QueryImpl.flattenStateT, StateT.run_mk]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- Let `impl` be a handler over `StateT σ (StateT τ ProbComp)`, and let `z` be a possible result
of the call of `t` in the flattened handler `impl.flattenStateT` from `(h, c)`. Then the state of
`z` is a pair `(h', c')` of the new states that the call of `t` in `impl` reaches from `h` and
then from `c`. -/
theorem flattenStateT_support_snd {ι : Type} {spec : OracleSpec ι} {σ τ : Type}
    (impl : QueryImpl spec (StateT σ (StateT τ ProbComp))) (t : spec.Domain)
    (h : σ) (c : τ) {z : spec.Range t × (σ × τ)}
    (hz : z ∈ support ((impl.flattenStateT t).run (h, c))) :
    z.2 ∈ support ((fun x => (x.1.2, x.2)) <$> ((impl t).run h).run c) := by
  rw [QueryImpl.flattenStateT, StateT.run_mk, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [support_map]
  exact ⟨x, hx, rfl⟩

end OracleComp
