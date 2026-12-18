/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRF
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRG
public import ToVCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# The reductions with a lazy random function

This module defines the PRF reduction `prfRedLazy` and the PRG reduction `prgRedLazy` of the
PRF-PRNG security proof of `fromPRPPRG prp prg`. They are the adversaries in the statements of the
security theorems. The module proves that they have the same advantages as the reductions `prfRed`
of `Security.Reduction.PRF` and `prgRed` of `Security.Reduction.PRG`.

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`), `A` is a PRF-PRNG adversary,
`b` is a world and `j` is a position. The hybrids, the levels, the evaluator hook, the deferred
hybrid and the eager hybrid are those of `Security.Hybrids`.

- The *random function* `F : X → R` gives the output `F(I)` of `chall-prf(I)` in world 1. The
  oracles of the hybrid (`hybImpl`) take `F` as a parameter. The reductions `prfRed` and `prgRed`
  draw the whole function `F ←$ (X → R)` before they run `A`. The table of `F` has `|X|` entries.
- A *lazy random function* draws `F(I) ←$ R` at the first use of `I` and returns the same value
  at each later use of `I`.
- A *function hook* `fq : X → m R` is a computation in the base monad `m` of the hybrid that
  stands for `F`. The *hybrid with a function hook* (`hybImplFnHook`) is the hybrid in which each
  call `chall-prf(I)` first runs `r ← fq(I)` and then uses `r` as `F(I)`.
- `prfRedOracle` and `prgRedOracle` are the two reductions with an extra oracle `X →ₒ R`, whose
  query is the function hook.
- `B_{b,j} = prfRedLazy prp prg j b A` is a PRF adversary. It runs the deferred hybrid in world
  `b` with level `oracle` at position `j`. The evaluator hook is the function oracle of the PRF
  game, and a lazy random function answers the function hook.
- `P_{b,j} = prgRedLazy prp prg j b A` is a PRG adversary. On the challenge `y` it runs the eager
  hybrid in world `b` with level `given y` at position `j`, and a lazy random function answers the
  function hook.

The word "lazy" in `prfRedLazy` and `prgRedLazy` is about the random function `F` only. It does
not say whether the hybrid is deferred or eager: `prfRedLazy` runs the deferred hybrid and
`prgRedLazy` runs the eager hybrid, as `prfRed` and `prgRed` do.

**Main results.** For every PRF-PRNG adversary `A`, every world `b` and every position `j`:

```text
Adv^prf(Π, B_{b,j}) = Adv^prf(Π, prfRed prp prg j b A)    (prfAdvantage_prfRedLazy)
Adv^prp(Π, B_{b,j}) = Adv^prp(Π, prfRed prp prg j b A)    (prpAdvantage_prfRedLazy)
Adv^prg(G, P_{b,j}) = Adv^prg(G, prgRed prp prg j b A)    (prgAdvantage_prgRedLazy)
```

The reductions `prfRed` and `prgRed` are `prfRedOracle` and `prgRedOracle` with the extra oracle
answered by a uniform table `F ←$ (X → R)`. For the PRF reduction, a lazy random function and a
uniform table give the same law against every handler of the PRF oracles that answers each lifted
`ProbComp` computation by its lift
(`OracleComp.simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending`). The handlers of the real PRF
game, the ideal PRF game and the ideal PRP game satisfy this premise. The PRG reduction has no
oracle besides uniform sampling, and VCVio's
`OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable` gives the same law.

`FromPRPPRG.Security` states its bounds in terms of the advantages of `B_{b,j}` and `P_{b,j}`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-! ## The hybrid with a function hook -/

section Hook

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- `chall-prf(I)` of the hybrid with the function hook `fq`. Each call first runs `r ← fq(I)`,
also when the call is refused and when the world is 0, and then runs `chall-prf(I)` of the hybrid
with `F(I) = r`. -/
def hybChallPrfFnHook (ev : X → m X) (fq : X → m R) (lvl : ℕ → UpLevel S R) (b : Bool) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i => (monadLift (fq i) : StateT (HybState S X R) m R) >>= fun r =>
    hybChallPrf prp prg ev lvl b (fun _ => r) i

/-- The oracles of the *hybrid with a function hook* over the base monad `m`: the oracles of
`hybImpl`, with `chall-prf` replaced by `hybChallPrfFnHook`, which reads `F(I)` from the function
hook `fq : X → m R`. The evaluator hook `ev`, the flag `defer`, the level function `lvl` and the
world `b` are those of `hybImpl`. -/
def hybImplFnHook (ev : X → m X) (fq : X → m R) (defer : Bool) (lvl : ℕ → UpLevel S R)
    (b : Bool) : QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg ev defer lvl
    + hybChallPrfFnHook prp prg ev fq lvl b
    + hybChallPrng prp prg ev defer lvl b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-- Let `F` be a function. Then the hybrid with the function hook that returns `F(I)` on `I` is
the hybrid with `F`. -/
private theorem hybImplFnHook_pure [LawfulMonad m] (ev : X → m X) (F : X → R) (defer : Bool)
    (lvl : ℕ → UpLevel S R) (b : Bool) :
    hybImplFnHook prp prg ev (fun i => pure (F i)) defer lvl b =
      hybImpl prp prg ev defer lvl b F := by
  funext t
  rcases t with ((((q | i) | i) | i) | u)
  · rfl
  · rfl
  · refine StateT.ext fun h => ?_
    simp only [hybImplFnHook, hybChallPrfFnHook, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      monadLift_pure, pure_bind]
    rfl
  · rfl
  · rfl

end Hook

section RespectsLifts

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {n : Type → Type} [Monad n] [LawfulMonad n] [MonadLiftT ProbComp n]
  (outer : QueryImpl spec' n)
  (hlift : ∀ {α : Type} (p : ProbComp α),
    simulateQ outer (liftM p : OracleComp spec' α) = (liftM p : n α))
include hlift

/-- Let `outer` be a handler of the oracles `spec'` in a monad `n` that answers every lifted
`ProbComp` computation by its lift. Consider the hybrid over `OracleComp spec'` with the evaluator
hook `ev` and the function hook `fq`. Then answering its `spec'` queries by `outer` gives the
hybrid over `n` with the evaluator hook `I ↦ outer(ev(I))` and the function hook
`I ↦ outer(fq(I))`. -/
private theorem mapStateTBase_hybImplFnHook (ev : X → OracleComp spec' X)
    (fq : X → OracleComp spec' R) (defer : Bool) (lvl : ℕ → UpLevel S R) (b : Bool) :
    outer.mapStateTBase (hybImplFnHook prp prg ev fq defer lvl b) =
      hybImplFnHook prp prg (fun x => simulateQ outer (ev x)) (fun x => simulateQ outer (fq x))
        defer lvl b := by
  have hF : ∀ F : X → R, outer.mapStateTBase (hybImpl prp prg ev defer lvl b F) =
      hybImpl prp prg (fun x => simulateQ outer (ev x)) defer lvl b F :=
    mapStateTBase_hybImpl prp prg outer hlift ev defer lvl b
  let F₀ : X → R := fun _ => Classical.arbitrary R
  funext t
  rcases t with ((((q | i) | i) | i) | u)
  · exact congrFun (hF F₀) (pppSecuritySpec.OUnif q)
  · exact congrFun (hF F₀) (pppSecuritySpec.OProcess i)
  · refine StateT.ext fun h => ?_
    have hr : ∀ r : R, simulateQ outer ((hybChallPrf prp prg ev lvl b (fun _ => r) i).run h) =
        (hybChallPrf prp prg (fun x => simulateQ outer (ev x)) lvl b (fun _ => r) i).run h :=
      fun r => by
        have := congrArg (fun impl => (impl (pppSecuritySpec.OChallPrf i)).run h) (hF fun _ => r)
        simp only [QueryImpl.mapStateTBase, StateT.run_mk] at this
        exact this
    simp only [QueryImpl.mapStateTBase, StateT.run_mk, hybImplFnHook, hybChallPrfFnHook,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    erw [StateT.run_bind, StateT.run_bind]
    simp only [StateT.run_monadLift, monadLift_self, simulateQ_bind, bind_assoc, pure_bind]
    exact congrArg _ (funext hr)
  · exact congrFun (hF F₀) (.inl (.inr i))
  · exact congrFun (hF F₀) (.inr u)

end RespectsLifts

/-! ## The PRF reduction -/

/-- The PRF reduction with the random function `F` as an oracle. It is a computation with the
oracles of the PRF game, which are uniform sampling and the function oracle `O : X → X`, and with
an extra oracle `X →ₒ R`. It runs the adversary against the deferred hybrid with a function hook
in world `b` with level `oracle` at position `j`, from a state that is not drawn yet, and returns
the bit of the adversary. The evaluator hook is the query `O(I)`, and the function hook is the
query of `I` to the extra oracle. -/
def prfRedOracle (adversary : PPPAdversary S X R) :
    OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) Bool :=
  (simulateQ (hybImplFnHook prp prg
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inl (.inr x))))
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inr x)))
    true (hybLevelAt j .oracle) b) adversary).run' (HybState.init none)

-- ANCHOR: prfRedLazy
/-- The *PRF reduction* `B_{b,j}` of the security theorems, for the world `b` and the position
`j`. It is an adversary in the PRF game for functions `X → X`: besides uniform sampling, its only
oracle is the function oracle `O : X → X`.

`B_{b,j}` runs the PRF-PRNG adversary `A` and returns the bit of `A`. Number the counted queries
of `A` from 0. `B_{b,j}` answers the oracles of `A` as the deferred hybrid in world `b` with level
`oracle` at position `j` and with `O` as the evaluator hook. The counted query at position `k`
computes, on the current state `σ`:
- A fresh update at `k < j` draws `(σ', R) ←$ S × R` and leaves the new state not drawn.
- A fresh update at `k = j` computes `G(O(I))`, and `G(x)` for `x ←$ X` if `I = ⊥`.
- A fresh update at `k > j` computes `G(Π_σ(I))`, with `I ←$ X` if `I = ⊥`. An update that is not
  fresh computes `G(Π_σ(I))` at every position.
- A cache miss at `k < j` draws `(σ', R) ←$ S × R`.
- A cache miss at `k ≥ j` computes `G(x)` for `x ←$ X` if the PRF entry is below `j`, `G(O(I))`
  if the PRF entry is at `j`, and `G(Π_σ(I))` if the PRF entry is above `j`.

Thus `B_{b,j}` queries `O` in two cases only: in a fresh update at position `j` with `I ≠ ⊥`,
and in each cache miss of a run whose PRF entry is at position `j`.

`B_{b,j}` samples the rest itself. It starts from a state that is not drawn, and it draws
`σ ←$ S` whenever `corr`, an update `G(Π_σ(I))` or a cache miss `G(Π_σ(I))` finds the state not
drawn. In world 1 it draws a uniform output for each accepted `chall-prng`. At each call
`chall-prf(I)`, accepted or refused and in both worlds, it reads `F(I)` from a lazy random
function: the first read of `I` draws `F(I) ←$ R`, and a later read returns the same value. Only
an accepted `chall-prf(I)` in world 1 outputs `F(I)`. -/
def prfRedLazy (adversary : PPPAdversary S X R) : OracleComp (PRFScheme.PRFOracleSpec X X) Bool :=
  (simulateQ lazyFwdImpl (prfRedOracle prp prg j b adversary)).run' ∅
-- ANCHOR_END: prfRedLazy

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `g : X → R` be a table. Then `tableFwdImpl g` answers every lifted `ProbComp` computation
by its lift. -/
private theorem simulateQ_tableFwdImpl_liftM (g : X → R) {α : Type} (p : ProbComp α) :
    simulateQ (tableFwdImpl g) (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) α) =
      (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) (fun t => rfl)]
  exact (QueryImpl.simulateQ_liftM_eq_of_query (QueryImpl.id' (PRFScheme.PRFOracleSpec X X)) _
    (fun t => rfl) p).symm.trans (simulateQ_id' _)

/-- Let `A` be a PRF-PRNG adversary. Then `prfRed prp prg j b A` is the computation that draws
`F ←$ (X → R)` and runs `prfRedOracle prp prg j b A` with the oracle `X →ₒ R` answered by the
table `F`. -/
private theorem prfRed_eq_bind_tableFwdImpl [SampleableType (X → R)]
    (adversary : PPPAdversary S X R) :
    prfRed prp prg j b adversary =
      (liftM ($ᵗ (X → R)) : OracleComp (PRFScheme.PRFOracleSpec X X) (X → R)) >>= fun F =>
        simulateQ (tableFwdImpl F) (prfRedOracle prp prg j b adversary) := by
  refine congrArg _ (funext fun F => ?_)
  rw [prfRedOracle, QueryImpl.simulateQ_mapStateTBase_run',
    mapStateTBase_hybImplFnHook prp prg _ (simulateQ_tableFwdImpl_liftM F)]
  have hev : (fun x => simulateQ (tableFwdImpl F)
      (liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inl (.inr x))))) =
        PRFScheme.functionQuery :=
    funext fun x => QueryImpl.simulateQ_add_query_left _ _ (Sum.inr x)
  have hfq : (fun x => simulateQ (tableFwdImpl F)
      (liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inr x)))) = fun x => pure (F x) :=
    funext fun x => QueryImpl.simulateQ_add_query_right _ _ x
  rw [hev, hfq, hybImplFnHook_pure]

/-- Let `outer` be a stateful handler of the PRF oracles that answers every lifted `ProbComp`
computation by its lift, let `s` be a state of `outer` and `A` a PRF-PRNG adversary. Then the runs
of `prfRedLazy prp prg j b A` and of `prfRed prp prg j b A` under `outer` from `s` have the same
joint law of output and final state. -/
private theorem simulateQ_prfRedLazy_run_evalDistEq [SampleableType (X → R)] {σ : Type}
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

/-- Let `o` be a handler of the PRF oracles over `ProbComp` that answers every lifted `ProbComp`
computation by itself, and let `A` be a PRF-PRNG adversary. Then the runs of
`prfRedLazy prp prg j b A` and of `prfRed prp prg j b A` under `o` have the same output
distribution. -/
private theorem simulateQ_prfRedLazy_evalDistEq [SampleableType (X → R)]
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

/-- Let `A` be a PRF-PRNG adversary, `b` a world and `j` a position, and let
`B_{b,j} = prfRedLazy prp prg j b A`. Then `B_{b,j}` and `prfRed prp prg j b A` have the same PRF
advantage against `Π`:

```text
Adv^prf(Π, B_{b,j}) = Adv^prf(Π, prfRed prp prg j b A)
```
-/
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

/-- Let `A` be a PRF-PRNG adversary, `b` a world and `j` a position, and let
`B_{b,j} = prfRedLazy prp prg j b A`. Then `B_{b,j}` and `prfRed prp prg j b A` have the same PRP
advantage against `Π`:

```text
Adv^prp(Π, B_{b,j}) = Adv^prp(Π, prfRed prp prg j b A)
```
-/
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

/-- The PRG reduction with the random function `F` as an oracle, on the challenge `y ∈ S × R` and
the initial state `σ₀`. It is a computation with uniform sampling and an extra oracle `X →ₒ R`. It
runs the adversary against the eager hybrid with a function hook in world `b` with level `given y`
at position `j`, from the initial state `σ₀`, and returns the bit of the adversary. The function
hook is the query of `I` to the extra oracle. No level of this hybrid calls the evaluator hook. -/
def prgRedOracle (adversary : PPPAdversary S X R) (y : S × R) (σ₀ : S) :
    OracleComp (unifSpec + (X →ₒ R)) Bool :=
  (simulateQ (hybImplFnHook prp prg (fun x => pure x)
    (fun x => liftM ((unifSpec + (X →ₒ R)).query (.inr x))) false (hybLevelAt j (.given y)) b)
    adversary).run' (HybState.init (some σ₀))

-- ANCHOR: prgRedLazy
/-- The *PRG reduction* `P_{b,j}` of the security theorems, for the world `b` and the position
`j`. It is an adversary in the PRG game of `G : X → S × R`: it receives a challenge `y ∈ S × R`,
and it has no oracle besides uniform sampling.

On `y`, `P_{b,j}` draws the initial state `σ₀ ←$ S`, runs the PRF-PRNG adversary `A` and returns
the bit of `A`. Number the counted queries of `A` from 0. `P_{b,j}` answers the oracles of `A` as
the eager hybrid in world `b` with level `given y` at position `j`. The counted query at position
`k` computes, on the current state `σ`:
- A fresh update or a cache miss at `k < j` draws `(σ', R) ←$ S × R`.
- A fresh update or a cache miss at `k = j` returns the challenge `y`.
- A fresh update at `k > j` computes `G(Π_σ(I))`, with `I ←$ X` if `I = ⊥`. An update that is not
  fresh computes `G(Π_σ(I))` at every position.
- A cache miss at `k > j` computes `G(x)` for `x ←$ X` if the PRF entry is at `j` or below, and
  `G(Π_σ(I))` if the PRF entry is above `j`.

Thus only the counted query at position `j` reads the challenge `y`.

`P_{b,j}` samples the rest itself. In world 1 it draws a uniform output for each accepted
`chall-prng`. At each call `chall-prf(I)`, accepted or refused and in both worlds, it reads `F(I)`
from a lazy random function: the first read of `I` draws `F(I) ←$ R`, and a later read returns
the same value. Only an accepted `chall-prf(I)` in world 1 outputs `F(I)`. -/
def prgRedLazy (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => do
    let σ₀ ← $ᵗ S
    (simulateQ (X →ₒ R).romImpl (prgRedOracle prp prg j b adversary y σ₀)).run' ∅
-- ANCHOR_END: prgRedLazy

/-- Let `A` be a PRF-PRNG adversary and `y` a challenge. Then `prgRedLazy prp prg j b A` and
`prgRed prp prg j b A` have the same output distribution on `y`. -/
private theorem prgRedLazy_evalDistEq [SampleableType (X → R)] (adversary : PPPAdversary S X R)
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
    mapStateTBase_hybImplFnHook prp prg _ (hlift g)]
  have hev : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) (pure x)) =
      (pure : X → ProbComp X) := funext fun x => simulateQ_pure _ x
  have hfq : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
      (liftM ((unifSpec + (X →ₒ R)).query (.inr x)))) = fun x => pure (g x) :=
    funext fun x => by
      rw [simulateQ_spec_query]
      rfl
  rw [hev, hfq, hybImplFnHook_pure]

/-- Let `A` be a PRF-PRNG adversary, `b` a world and `j` a position, and let
`P_{b,j} = prgRedLazy prp prg j b A`. Then `P_{b,j}` and `prgRed prp prg j b A` have the same PRG
advantage against `G`:

```text
Adv^prg(G, P_{b,j}) = Adv^prg(G, prgRed prp prg j b A)
```
-/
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
