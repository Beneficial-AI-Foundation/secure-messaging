/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.Security.PRFRed
public import SecureMessaging.PRFPRNG.Security.PRGHop
public import ToVCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# PRF-PRNG security of `fromPRPPRG` — reductions with a lazy random function

The reductions `prfRed` and `prgRed` draw the whole function `F ←$ (X → R)` before they run the
adversary, which takes time exponential in the input length. ACD19 reads `ε_prp` and `ε_prg` as
bounds for efficient adversaries. The reductions `prfRedLazy` and `prgRedLazy` answer `F(I)` by a
lazy random oracle instead, which draws `F(I) ←$ R` at the first `chall-prf(I)`. They have the same
PRF, PRP and PRG advantages as `prfRed` and `prgRed` (`prfAdvantage_prfRedLazy`,
`prpAdvantage_prfRedLazy`, `prgAdvantage_prgRedLazy`). The security theorems state their bounds
for `prfRedLazy` and `prgRedLazy`.

The hybrid reads `F` only in `chall-prf(I)`, as `F(I)`. The hybrid with a hook for `F`
(`hybImplHook`) reads `F(I)` by a call `fq(I)` in its base monad. With the hook `I ↦ F(I)`, it is
the hybrid with `F` (`hybImplHook_pure`). The reductions with `F` as an oracle, `prfRedOracle` and
`prgRedOracle`, take the oracle `X →ₒ R` as the hook. The table `F` as the answer of this oracle
gives the eager reductions (`prfRed_eq_bind_tableFwdImpl`), and a lazy random oracle gives the
lazy reductions. For the PRF reduction, the two answers have the same law against every
challenger that answers each lifted `ProbComp` computation by itself and keeps its state on it
(`OracleComp.simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending`). The real PRF, the ideal PRF
and the ideal PRP challengers satisfy this premise (`PRFScheme.simulateQ_prfRealQueryImpl_liftComp`,
`PRFScheme.simulateQ_prfIdealQueryImpl_liftComp`, `PRPScheme.simulateQ_prpQueryImpl_liftComp`).
The PRG reduction has no challenger oracle, and the random oracle model gives the same law
(`OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable`).

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.3.2.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-! ## The hybrid with a hook for `F` -/

section Hook

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- `chall-prf(I)` of the hybrid with the hook `fq` for the function `F`. It reads `r ← fq(I)` and
runs `chall-prf(I)` with `F(I) = r`. -/
def hybChallPrfHook (ev : X → m X) (fq : X → m R) (lvl : ℕ → WorkLevel S R) (b : Bool) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i => (monadLift (fq i) : StateT (HybState S X R) m R) >>= fun r =>
    hybChallPrf prp prg ev lvl b (fun _ => r) i

/-- The oracles of the hybrid over the base monad `m` with the hook `fq` for the function `F`. -/
def hybImplHook (ev : X → m X) (fq : X → m R) (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    (b : Bool) : QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg ev lazy lvl
    + hybChallPrfHook prp prg ev fq lvl b
    + hybChallPrng prp prg ev lazy lvl b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-- Let `F` be a function. Then the hybrid with the hook `I ↦ F(I)` is the hybrid with `F`. -/
theorem hybImplHook_pure [LawfulMonad m] (ev : X → m X) (F : X → R) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) (b : Bool) :
    hybImplHook prp prg ev (fun i => pure (F i)) lazy lvl b = hybImpl prp prg ev lazy lvl b F := by
  funext t
  rcases t with ((((q | i) | i) | i) | u)
  · rfl
  · rfl
  · refine StateT.ext fun h => ?_
    simp only [hybImplHook, hybChallPrfHook, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      monadLift_pure, pure_bind]
    rfl
  · rfl
  · rfl

end Hook

section Natural

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n]
  (outer : QueryImpl spec' n)
  (hlift : ∀ {α : Type} (p : ProbComp α),
    simulateQ outer (liftM p : OracleComp spec' α) = (liftM p : n α))
include hlift

/-- Let `outer` answer lifted `ProbComp` computations by their lift. Then pushing `outer` through
the base monad of the hybrid with the hooks `ev` and `fq` gives the hybrid with the hooks
`I ↦ outer(ev(I))` and `I ↦ outer(fq(I))`. -/
theorem mapStateTBase_hybImplHook (ev : X → OracleComp spec' X)
    (fq : X → OracleComp spec' R) (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) :
    outer.mapStateTBase (hybImplHook prp prg ev fq lazy lvl b) =
      hybImplHook prp prg (fun x => simulateQ outer (ev x)) (fun x => simulateQ outer (fq x)) lazy
        lvl b := by
  have hF : ∀ F : X → R, outer.mapStateTBase (hybImpl prp prg ev lazy lvl b F) =
      hybImpl prp prg (fun x => simulateQ outer (ev x)) lazy lvl b F :=
    mapStateTBase_hybImpl prp prg outer hlift ev lazy lvl b
  let F₀ : X → R := fun _ => Classical.arbitrary R
  funext t
  rcases t with ((((q | i) | i) | i) | u)
  · exact congrFun (hF F₀) (.inl (.inl (.inl (.inl q))))
  · exact congrFun (hF F₀) (.inl (.inl (.inl (.inr i))))
  · refine StateT.ext fun h => ?_
    have hr : ∀ r : R, simulateQ outer ((hybChallPrf prp prg ev lvl b (fun _ => r) i).run h) =
        (hybChallPrf prp prg (fun x => simulateQ outer (ev x)) lvl b (fun _ => r) i).run h :=
      fun r => by
        have := congrArg (fun impl => (impl (.inl (.inl (.inr i)))).run h) (hF fun _ => r)
        simp only [QueryImpl.mapStateTBase, StateT.run_mk] at this
        exact this
    simp only [QueryImpl.mapStateTBase, StateT.run_mk, hybImplHook, hybChallPrfHook,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    erw [StateT.run_bind, StateT.run_bind]
    simp only [StateT.run_monadLift, monadLift_self, simulateQ_bind, bind_assoc, pure_bind]
    exact congrArg _ (funext hr)
  · exact congrFun (hF F₀) (.inl (.inr i))
  · exact congrFun (hF F₀) (.inr u)

end Natural

/-! ## The PRF reduction -/

/-- The PRF reduction `B_{b,j}` with `F` as an oracle. It runs the lazy hybrid with level `oracle`
at position `j`, with the function oracle as the evaluator hook and the oracle `X →ₒ R` as the
hook for `F`, from the state `none`. -/
def prfRedOracle (adversary : PPPAdversary S X R) :
    OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) Bool :=
  (simulateQ (hybImplHook prp prg
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inl (.inr x))))
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inr x)))
    true (hybLevelAt j .oracle) b) adversary).run' (HybState.init none)

/-- The PRF reduction `B_{b,j}` with a lazy random function `F`. It runs `prfRedOracle` and answers
`F` by a lazy random oracle, which draws `F(I) ←$ R` at the first query of `I`. -/
def prfRedLazy (adversary : PPPAdversary S X R) : OracleComp (PRFScheme.PRFOracleSpec X X) Bool :=
  (simulateQ lazyFwdImpl (prfRedOracle prp prg j b adversary)).run' ∅

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `g` be a table. Then `tableFwdImpl g` answers lifted `ProbComp` computations by their
lift. -/
theorem simulateQ_tableFwdImpl_liftM (g : X → R) {α : Type} (p : ProbComp α) :
    simulateQ (tableFwdImpl g) (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) α) =
      (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) (fun t => rfl)]
  exact (QueryImpl.simulateQ_liftM_eq_of_query (QueryImpl.id' (PRFScheme.PRFOracleSpec X X)) _
    (fun t => rfl) p).symm.trans (simulateQ_id' _)

/-- Let `A` be a PRF-PRNG adversary. Then `B_{b,j}` draws `F ←$ (X → R)` and runs `prfRedOracle`
with the oracle `X →ₒ R` answered by `F`. -/
theorem prfRed_eq_bind_tableFwdImpl [SampleableType (X → R)] (adversary : PPPAdversary S X R) :
    prfRed prp prg j b adversary =
      (liftM ($ᵗ (X → R)) : OracleComp (PRFScheme.PRFOracleSpec X X) (X → R)) >>= fun F =>
        simulateQ (tableFwdImpl F) (prfRedOracle prp prg j b adversary) := by
  refine congrArg _ (funext fun F => ?_)
  rw [prfRedOracle, QueryImpl.simulateQ_mapStateTBase_run',
    mapStateTBase_hybImplHook prp prg _ (simulateQ_tableFwdImpl_liftM F)]
  have hev : (fun x => simulateQ (tableFwdImpl F)
      (liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inl (.inr x))))) =
        PRFScheme.functionQuery :=
    funext fun x => QueryImpl.simulateQ_add_query_left _ _ (Sum.inr x)
  have hfq : (fun x => simulateQ (tableFwdImpl F)
      (liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inr x)))) = fun x => pure (F x) :=
    funext fun x => QueryImpl.simulateQ_add_query_right _ _ x
  rw [hev, hfq, hybImplHook_pure]

/-- Let `outer` be a stateful handler of the PRF oracles that answers lifted `ProbComp`
computations by their lift, and let `A` be a PRF-PRNG adversary. Then the runs of
`prfRedLazy` and `B_{b,j}` under `outer` have the same joint law of output and state. -/
theorem simulateQ_prfRedLazy_run_evalDistEq [SampleableType (X → R)] {σ : Type}
    (outer : QueryImpl (PRFScheme.PRFOracleSpec X X) (StateT σ ProbComp))
    (hlift : ∀ {β : Type} (p : ProbComp β),
      simulateQ outer (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) β) =
        (liftM p : StateT σ ProbComp β))
    (adversary : PPPAdversary S X R) (s : σ) :
    (simulateQ outer (prfRedLazy prp prg j b adversary)).run s =ᵈ
      (simulateQ outer (prfRed prp prg j b adversary)).run s := by
  refine (simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending outer hlift _ ∅ s).trans ?_
  rw [prfRed_eq_bind_tableFwdImpl, simulateQ_bind, hlift]
  simp only [tableExtending_empty, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind]
  exact EvalDistEq.refl _

/-- Let `o` be a handler of the PRF oracles over `ProbComp` that answers lifted `ProbComp`
computations by themselves, and let `A` be a PRF-PRNG adversary. Then the runs of `prfRedLazy` and
`B_{b,j}` under `o` have the same output distribution. -/
theorem simulateQ_prfRedLazy_evalDistEq [SampleableType (X → R)]
    (o : QueryImpl (PRFScheme.PRFOracleSpec X X) ProbComp)
    (ho : ∀ {β : Type} (p : ProbComp β),
      simulateQ o (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) β) = p)
    (adversary : PPPAdversary S X R) :
    simulateQ o (prfRedLazy prp prg j b adversary) =ᵈ
      simulateQ o (prfRed prp prg j b adversary) := by
  let outer := o.liftTarget (StateT Unit ProbComp)
  have hrun : ∀ {β : Type} (oa : OracleComp (PRFScheme.PRFOracleSpec X X) β),
      (simulateQ outer oa).run () = (·, ()) <$> simulateQ o oa := fun oa => by
    simp only [outer, simulateQ_liftTarget, liftM, StateT.run_monadLift, monadLift_self,
      bind_pure_comp]
  have h := (simulateQ_prfRedLazy_run_evalDistEq prp prg j b outer
    (fun p => by rw [simulateQ_liftTarget, ho]) adversary ()).map Prod.fst
  simpa only [hrun, Functor.map_map, id_map'] using h

/-- Let `A` be a PRF-PRNG adversary. Then `prfRedLazy` and `B_{b,j}` have the same PRF advantage
against `Π`. -/
theorem prfAdvantage_prfRedLazy [SampleableType (X → R)] (adversary : PPPAdversary S X R) :
    prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary) =
      prp.toPRFScheme.prfAdvantage (prfRed prp prg j b adversary) := by
  have hreal : prp.toPRFScheme.prfRealExperiment (prfRedLazy prp prg j b adversary) =ᵈ
      prp.toPRFScheme.prfRealExperiment (prfRed prp prg j b adversary) :=
    EvalDistEq.bind_right _ fun k => simulateQ_prfRedLazy_evalDistEq prp prg j b _
      (fun p => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ k p) adversary
  have hideal : PRFScheme.prfIdealExperiment (prfRedLazy prp prg j b adversary) =ᵈ
      PRFScheme.prfIdealExperiment (prfRed prp prg j b adversary) := by
    simp only [PRFScheme.prfIdealExperiment, StateT.run'_eq]
    exact (simulateQ_prfRedLazy_run_evalDistEq prp prg j b _
      (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) adversary ∅).map Prod.fst
  rw [PRFScheme.prfAdvantage, PRFScheme.prfAdvantage, hreal.evalDist_eq, hideal.evalDist_eq]

/-- Let `A` be a PRF-PRNG adversary. Then `prfRedLazy` and `B_{b,j}` have the same PRP advantage
against `Π`. -/
theorem prpAdvantage_prfRedLazy [SampleableType (X → R)] [SampleableType (Equiv.Perm X)]
    (adversary : PPPAdversary S X R) :
    prp.prpAdvantage (prfRedLazy prp prg j b adversary) =
      prp.prpAdvantage (prfRed prp prg j b adversary) := by
  have hreal : PRPScheme.prpRealExp prp (prfRedLazy prp prg j b adversary) =ᵈ
      PRPScheme.prpRealExp prp (prfRed prp prg j b adversary) :=
    EvalDistEq.bind_right _ fun k => simulateQ_prfRedLazy_evalDistEq prp prg j b _
      (fun p => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ k p) adversary
  have hideal : PRPScheme.prpIdealExp (prfRedLazy prp prg j b adversary) =ᵈ
      PRPScheme.prpIdealExp (prfRed prp prg j b adversary) :=
    EvalDistEq.bind_right _ fun π => simulateQ_prfRedLazy_evalDistEq prp prg j b _
      (fun p => PRPScheme.simulateQ_prpQueryImpl_liftComp _ p) adversary
  rw [PRPScheme.prpAdvantage, PRPScheme.prpAdvantage, hreal.evalDist_eq, hideal.evalDist_eq]

/-! ## The PRG reduction -/

/-- The PRG reduction `P_{b,j}` with `F` as an oracle, on the challenge `y` and the current state
`σ₀`. It runs the eager hybrid with the level `given y` at position `j`, with the oracle `X →ₒ R`
as the hook for `F`, from the state `σ₀`. -/
def prgRedOracle (adversary : PPPAdversary S X R) (y : S × R) (σ₀ : S) :
    OracleComp (unifSpec + (X →ₒ R)) Bool :=
  (simulateQ (hybImplHook prp prg (fun x => pure x)
    (fun x => liftM ((unifSpec + (X →ₒ R)).query (.inr x))) false (hybLevelAt j (.given y)) b)
    adversary).run' (HybState.init (some σ₀))

/-- The PRG reduction `P_{b,j}` with a lazy random function `F`. On the challenge `y`, it draws
`σ₀ ←$ S` and runs `prgRedOracle` in the random oracle model, which draws `F(I) ←$ R` at the first
query of `I`. -/
def prgRedLazy (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => do
    let σ₀ ← $ᵗ S
    (simulateQ (X →ₒ R).romImpl (prgRedOracle prp prg j b adversary y σ₀)).run' ∅

/-- Let `A` be a PRF-PRNG adversary and `y` a challenge. Then `prgRedLazy` and `P_{b,j}` have the
same output distribution on `y`. -/
theorem prgRedLazy_evalDistEq [SampleableType (X → R)] (adversary : PPPAdversary S X R)
    (y : S × R) :
    prgRedLazy prp prg j b adversary y =ᵈ prgRed prp prg j b adversary y := by
  have hlift : ∀ (g : X → R) {α : Type} (p : ProbComp α),
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (liftM p : OracleComp (unifSpec + (X →ₒ R)) α) = (liftM p : ProbComp α) := fun g α p => by
    rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) fun t => rfl]
    exact simulateQ_ofLift_eq_self p
  simp only [prgRedLazy, prgRed, hybExp, Bool.false_eq_true, ↓reduceIte, bind_map_left]
  refine EvalDistEq.bind_right _ fun σ₀ => ?_
  let : MeasurableSpace Bool := ⊤
  refine (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable _ ∅)).trans ?_
  refine EvalDistEq.bind_right _ fun g => ?_
  rw [completeTable_empty, prgRedOracle, QueryImpl.simulateQ_mapStateTBase_run',
    mapStateTBase_hybImplHook prp prg _ (hlift g)]
  have hev : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) (pure x)) =
      (pure : X → ProbComp X) := funext fun x => simulateQ_pure _ x
  have hfq : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
      (liftM ((unifSpec + (X →ₒ R)).query (.inr x)))) = fun x => pure (g x) :=
    funext fun x => by
      rw [simulateQ_spec_query]
      rfl
  rw [hev, hfq, hybImplHook_pure]

/-- Let `A` be a PRF-PRNG adversary. Then `prgRedLazy` and `P_{b,j}` have the same PRG advantage
against `G`. -/
theorem prgAdvantage_prgRedLazy [SampleableType (X → R)] (adversary : PPPAdversary S X R) :
    prg.prgAdvantage (prgRedLazy prp prg j b adversary) =
      prg.prgAdvantage (prgRed prp prg j b adversary) := by
  have hreal : prg.prgRealExperiment (prgRedLazy prp prg j b adversary) =ᵈ
      prg.prgRealExperiment (prgRed prp prg j b adversary) :=
    EvalDistEq.bind_right _ fun x => prgRedLazy_evalDistEq prp prg j b adversary _
  have hideal : PRGScheme.prgIdealExperiment (prgRedLazy prp prg j b adversary) =ᵈ
      PRGScheme.prgIdealExperiment (prgRed prp prg j b adversary) :=
    EvalDistEq.bind_right _ fun y => prgRedLazy_evalDistEq prp prg j b adversary y
  rw [PRGScheme.prgAdvantage, PRGScheme.prgAdvantage, hreal.evalDist_eq, hideal.evalDist_eq]

end PRFPRNGScheme
