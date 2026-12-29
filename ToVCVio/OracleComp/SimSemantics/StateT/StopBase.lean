/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.OracleComp.SimSemantics.StateT.Stop
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import PolyFun.Control.Monad.Hom

/-!
# Stopped runs over an arbitrary base monad

`stoppedRun` (in `Stop.lean`) runs a Boolean computation against a stateful oracle over a base
monad, and stops with output `false` at the first query whose successor state satisfies a
test. A reduction that makes queries of its own runs the same simulation over `OracleComp spec'`.

**Definitions.**

- `QueryImpl.liftStateTBase` lifts a stateful oracle over `ProbComp` to one over
  `OracleComp spec'`.

**Results.**

- `simulateQ_stoppedRun`: answering the queries of `spec'` with `so` turns the stopped run over
  `OracleComp spec'` into the stopped run of the oracle whose steps are answered by `so`
  (`so.mapStateTBase impl`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace OracleComp

variable {ι ι' σ : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- Answering the queries of `spec'` with `so` commutes with the stopped run: the stopped run of
`impl` over `OracleComp spec'`, simulated by `so`, is the stopped run of `so.mapStateTBase impl`,
the oracle whose steps are answered by `so`. -/
theorem simulateQ_stoppedRun (so : QueryImpl spec' ProbComp)
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (stop : σ → Bool)
    (oa : OracleComp spec Bool) (s : σ) :
    simulateQ so (stoppedRun impl stop oa s) = stoppedRun (so.mapStateTBase impl) stop oa s := by
  let Ψ : OptionT (StateT σ (OracleComp spec')) →ᵐ OptionT (StateT σ ProbComp) :=
    OptionT.mapHom (StateT.mapHom (simulateQ' so))
  have hΨ : ∀ (x : OptionT (StateT σ (OracleComp spec')) Bool) (s : σ),
      simulateQ so ((x.run).run s) = ((Ψ x).run).run s := fun _ _ => rfl
  have himpl : (fun t => Ψ (stopOnState impl stop t)) =
      stopOnState (so.mapStateTBase impl) stop := by
    funext t
    apply OptionT.ext
    apply StateT.ext
    intro s'
    change simulateQ so (((stopOnState impl stop t).run).run s') =
      ((stopOnState (so.mapStateTBase impl) stop t).run).run s'
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, simulateQ_map]
    rfl
  simp only [stoppedRun, optionRun, simulateQ_map]
  rw [hΨ, simulateQ_natural, himpl]

end OracleComp

namespace QueryImpl

variable {ι σ : Type} {spec : OracleSpec ι}

/-- Lift a stateful oracle over `m` to one over `n`, lifting each step of its base monad. -/
@[simps -isSimp]
def liftStateTBase {m n : Type → Type} [MonadLiftT m n]
    (impl : QueryImpl spec (StateT σ m)) : QueryImpl spec (StateT σ n) :=
  ⟨fun t => StateT.mk fun s => liftM ((impl t).run s)⟩

end QueryImpl
