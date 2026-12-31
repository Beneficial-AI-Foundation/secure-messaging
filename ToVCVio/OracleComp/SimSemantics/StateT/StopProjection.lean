/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.Stop

/-!
# State projections for stopped adaptive executions

`stoppedRun_eq_of_state_map` proves that projecting the state preserves the result of a
stopped execution. The projection must commute with each query and preserve the stopping
test on states satisfying the invariant.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {ι σ τ : Type} {spec : OracleSpec ι}

/-- An execution whose stopping test is always false returns the ordinary result. -/
theorem stoppedRun_false (impl : QueryImpl spec (StateT σ ProbComp))
    (adv : OracleComp spec Bool) (s : σ) :
    stoppedRun impl (fun _ => false) adv s = (simulateQ impl adv).run' s := by
  induction adv using OracleComp.inductionOn generalizing s with
  | pure a => simp [stoppedRun_pure]
  | query_bind query cont ih =>
    rw [stoppedRun_query_bind]
    simp only [Bool.false_eq_true, ite_false, ih, StateT.run'_eq,
      run_simulateQ_query_bind, map_bind]

/-- Let `left` preserve `Inv`, and let `f` commute with query answers and successor states
under `Inv`. If `stopRight (f s) = stopLeft s` whenever `Inv s`, both stopped executions
return the same Boolean computation from corresponding invariant states. -/
theorem stoppedRun_eq_of_state_map
    (left : QueryImpl spec (StateT σ ProbComp))
    (right : QueryImpl spec (StateT τ ProbComp))
    (f : σ → τ) (Inv : σ → Prop) (stopLeft : σ → Bool) (stopRight : τ → Bool)
    (hpres : QueryImpl.PreservesInv left Inv)
    (hstep : ∀ query s, Inv s →
      (right query).run (f s) = Prod.map id f <$> (left query).run s)
    (hstop : ∀ s, Inv s → stopRight (f s) = stopLeft s)
    (adv : OracleComp spec Bool) (s : σ) (hs : Inv s) :
    stoppedRun right stopRight adv (f s) = stoppedRun left stopLeft adv s := by
  induction adv using OracleComp.inductionOn generalizing s with
  | pure a => simp [stoppedRun_pure]
  | query_bind query cont ih =>
    rw [stoppedRun_query_bind, stoppedRun_query_bind, hstep query s hs, bind_map_left]
    apply bind_congr_of_forall_mem_support
    intro w hw
    have hn := hpres query s hs w hw
    simp only [Prod.map, id_eq, hstop w.2 hn]
    split
    · rfl
    · exact ih w.1 w.2 hn

end OracleComp
