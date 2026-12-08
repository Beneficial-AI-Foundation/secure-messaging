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

`stoppedRun` (in `Stop.lean`) runs a Boolean computation against a stateful oracle over
`ProbComp`, and stops with output `false` at the first query whose successor state satisfies a
test. A reduction that makes queries of its own runs the same simulation over `OracleComp spec'`.

**Definitions.**

- `stopOnStateM`, `optionRunM`, and `stoppedRunM` define `stopOnState`, `optionRun`, and
  `stoppedRun` over a base monad `m` instead of `ProbComp`.
- `QueryImpl.liftStateTBase` lifts a stateful oracle over `ProbComp` to one over
  `OracleComp spec'`.

**Results.**

- `stoppedRunM_probComp`: over `ProbComp`, `stoppedRunM` is `stoppedRun`.
- `simulateQ_stoppedRunM`: answering the queries of `spec'` with `so` turns the stopped run over
  `OracleComp spec'` into the stopped run of the oracle whose steps are answered by `so`
  (`so.mapStateTBase impl`).
- `mapStateTBase_liftStateTBase`: answering the steps of a lifted oracle with `so` gives back the
  oracle, when `so` answers every lifted sampling computation by itself.
-/

@[expose] public section

open OracleSpec OracleComp

namespace OracleComp

variable {ι ι' σ : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- `stopOnState` over a base monad `m`: answer each query as `impl` does, except that the answer
becomes `none` when `stop` holds on the successor state; that state is kept. -/
def stopOnStateM {m : Type → Type} [Monad m] (impl : QueryImpl spec (StateT σ m))
    (stop : σ → Bool) : QueryImpl spec (OptionT (StateT σ m)) :=
  fun t => OptionT.mk fun s => do
    let (answer, next) ← (impl t).run s
    pure (if stop next then none else some answer, next)

/-- `optionRun` over a base monad `m`: run `oa` from `s`, returning its output bit, or `false` at
the first `none` answer; the final state is discarded. -/
def optionRunM {m : Type → Type} [Monad m] (impl : QueryImpl spec (OptionT (StateT σ m)))
    (oa : OracleComp spec Bool) (s : σ) : m Bool :=
  (fun z => z.1.getD false) <$> ((simulateQ impl oa).run).run s

/-- `stoppedRun` over a base monad `m`: run `oa` from `s` against `impl`, returning `false` at the
first query whose successor state satisfies `stop`, and otherwise the output bit of `oa`. -/
def stoppedRunM {m : Type → Type} [Monad m] (impl : QueryImpl spec (StateT σ m))
    (stop : σ → Bool) (oa : OracleComp spec Bool) (s : σ) : m Bool :=
  optionRunM (stopOnStateM impl stop) oa s

/-- Over `ProbComp`, `stoppedRunM` is `stoppedRun`. -/
theorem stoppedRunM_probComp (impl : QueryImpl spec (StateT σ ProbComp)) (stop : σ → Bool)
    (oa : OracleComp spec Bool) (s : σ) :
    stoppedRunM impl stop oa s = stoppedRun impl stop oa s := rfl

/-- `stopOnStateM impl stop t` runs `impl t` and answers `none` if `stop` holds on the
successor. -/
theorem stopOnStateM_run_eq_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec (StateT σ m)) (stop : σ → Bool) (t : spec.Domain) (s : σ) :
    ((stopOnStateM impl stop t).run).run s =
      (fun y => (if stop y.2 then none else some y.1, y.2)) <$> (impl t).run s := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- Answering the queries of `spec'` with `so` commutes with the stopped run: the stopped run of
`impl` over `OracleComp spec'`, simulated by `so`, is the stopped run of `so.mapStateTBase impl`,
the oracle whose steps are answered by `so`. -/
theorem simulateQ_stoppedRunM (so : QueryImpl spec' ProbComp)
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (stop : σ → Bool)
    (oa : OracleComp spec Bool) (s : σ) :
    simulateQ so (stoppedRunM impl stop oa s) = stoppedRun (so.mapStateTBase impl) stop oa s := by
  let Ψ : OptionT (StateT σ (OracleComp spec')) →ᵐ OptionT (StateT σ ProbComp) :=
    OptionT.mapHom (StateT.mapHom (simulateQ' so))
  have hΨ : ∀ (x : OptionT (StateT σ (OracleComp spec')) Bool) (s : σ),
      simulateQ so ((x.run).run s) = ((Ψ x).run).run s := fun _ _ => rfl
  have himpl : (fun t => Ψ (stopOnStateM impl stop t)) =
      stopOnState (so.mapStateTBase impl) stop := by
    funext t
    apply OptionT.ext
    apply StateT.ext
    intro s'
    change simulateQ so (((stopOnStateM impl stop t).run).run s') =
      ((stopOnState (so.mapStateTBase impl) stop t).run).run s'
    rw [stopOnStateM_run_eq_map, stopOnState_run_eq_map, simulateQ_map]
    rfl
  simp only [stoppedRunM, optionRunM, stoppedRun, optionRun, simulateQ_map]
  rw [hΨ, simulateQ_natural, himpl]

end OracleComp

namespace QueryImpl

variable {ι σ : Type} {spec : OracleSpec ι}

/-- Lift a stateful oracle over `m` to one over `n`, lifting each step of its base monad. -/
def liftStateTBase {m n : Type → Type} [MonadLiftT m n]
    (impl : QueryImpl spec (StateT σ m)) : QueryImpl spec (StateT σ n) :=
  fun t => StateT.mk fun s => liftM ((impl t).run s)

/-- If `so` answers every lifted sampling computation by itself, then answering the steps of a
lifted oracle with `so` gives back the oracle. -/
theorem mapStateTBase_liftStateTBase {ι' : Type} {spec' : OracleSpec ι'}
    [MonadLiftT ProbComp (OracleComp spec')] (so : QueryImpl spec' ProbComp)
    (hso : ∀ {α : Type} (x : ProbComp α), simulateQ so (liftM x : OracleComp spec' α) = x)
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    so.mapStateTBase (impl.liftStateTBase (n := OracleComp spec')) = impl := by
  funext t
  apply StateT.ext
  intro s
  exact hso _

end QueryImpl
