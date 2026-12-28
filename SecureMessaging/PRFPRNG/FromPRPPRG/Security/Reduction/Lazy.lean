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
PRF-PRNG security proof of `fromPRPPRG prp prg`. Each adversary of the security theorems samples a
challenge bit `b ∈ {0, 1}` and a query position `j`. The adversary `𝓑` runs `B_{b,j}`, and `𝓟` runs
`P_{b,j}` on its challenge (`Reduction.Average`). The module proves that `B_{b,j}` and `P_{b,j}`
have the output distributions of `prfRed` (`Reduction.PRF`) and `prgRed` (`Reduction.PRG`).

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`) and `A` is a PRF-PRNG
adversary. The hybrids, the update rules, the seed evaluator and the deferred and eager hybrid
are those of `Security.Hybrids`.

- The *random function* `F : X → R` gives the output `F(I)` of `chall-prf(I)` for `b = 1`.
  `prfRed` and `prgRed` draw the whole table `F ←$ (X → R)` before they run `A`.

- A *lazy random function* draws `F(I) ←$ R` at the first use of `I` and returns the same value
  at each later use of `I`.

- A *random-function lookup* `queryF : X → m R` stands for `F` in the base monad `m`. The
  *hybrid with a random-function lookup* (`hybImplFnHook`) runs `r ← queryF(I)` at each call
  `chall-prf(I)` and uses `r` as `F(I)`.

- `prfRedOracle` and `prgRedOracle` are the two reductions with an extra oracle `X →ₒ R` as the
  random-function lookup.

- `B_{b,j} = prfRedLazy prp prg j b A` and `P_{b,j} = prgRedLazy prp prg j b A` answer the extra
  oracle by a lazy random function. "Lazy" refers to `F` only: `B_{b,j}` runs the deferred hybrid
  and `P_{b,j}` the eager hybrid, as `prfRed` and `prgRed` do.

**Main results.** Let `A` be a PRF-PRNG adversary, `b ∈ {0, 1}` a challenge bit and `j` a position.

- Let `outer` be a handler of the PRF oracles that answers each lifted `ProbComp` computation by
  its lift. Then the runs of `B_{b,j}` and of `prfRed prp prg j b A` under `outer` have the same
  joint distribution of output and final state (`simulateQ_prfRedLazy_run_evalDistEq`). The ideal
  PRF handler satisfies the premise. For a handler over `ProbComp` that answers each lifted
  `ProbComp` computation by itself, such as the real PRF handler, the runs have the same output
  distribution (`simulateQ_prfRedLazy_evalDistEq`).

- On every challenge `y`, `P_{b,j}` and `prgRed prp prg j b A` have the same output distribution
  (`prgRedLazy_evalDistEq`).

**Proof sketch.** `prfRed` and `prgRed` are `prfRedOracle` and `prgRedOracle` with the extra
oracle answered by a uniform table `F ←$ (X → R)`. A lazy random function and a uniform table
give the same distribution: for the PRF reduction by
`OracleComp.simulateQ_lazyFwdImpl_run'_evalDistEq_tableExtending`, and for the PRG reduction by
`OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable` of VCVio.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type} [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool)

/-! ## The hybrid with a random-function lookup -/

section Hook

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- `chall-prf(I)` of the hybrid with the random-function lookup `queryF`. Each call runs
`r ← queryF(I)`, also when refused and for `b = 0`, and then `chall-prf(I)` of the hybrid with
`F(I) = r`. -/
def hybChallPrfFnHook (evalSeed : X → m X) (queryF : X → m R) (rules : ℕ → UpdateRule S R)
    (b : Bool) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i => (monadLift (queryF i) : StateT (HybState S X R) m R) >>= fun r =>
    hybChallPrf prp prg evalSeed rules b (fun _ => r) i

/-- The oracles of the *hybrid with a random-function lookup* `queryF : X → m R`: the oracles of
`hybImpl`, with `chall-prf` replaced by `hybChallPrfFnHook`. -/
def hybImplFnHook (evalSeed : X → m X) (queryF : X → m R) (defer : Bool)
    (rules : ℕ → UpdateRule S R)
    (b : Bool) : QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg evalSeed defer rules
    + hybChallPrfFnHook prp prg evalSeed queryF rules b
    + hybChallPrng prp prg evalSeed defer rules b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-- Let `F` be a function. Then the hybrid with the random-function lookup `I ↦ pure F(I)` is the
hybrid with `F`. -/
private theorem hybImplFnHook_pure [LawfulMonad m] (evalSeed : X → m X) (F : X → R) (defer : Bool)
    (rules : ℕ → UpdateRule S R) (b : Bool) :
    hybImplFnHook prp prg evalSeed (fun i => pure (F i)) defer rules b =
      hybImpl prp prg evalSeed defer rules b F := by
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

/-- Let `outer` be a handler of `spec'` that answers every lifted `ProbComp` computation by its
lift. Then `outer` maps the hybrid with the seed evaluator `evalSeed` and the random-function
lookup `queryF` to the hybrid with `I ↦ outer(evalSeed(I))` and `I ↦ outer(queryF(I))`. -/
private theorem mapStateTBase_hybImplFnHook (evalSeed : X → OracleComp spec' X)
    (queryF : X → OracleComp spec' R) (defer : Bool) (rules : ℕ → UpdateRule S R) (b : Bool) :
    outer.mapStateTBase (hybImplFnHook prp prg evalSeed queryF defer rules b) =
      hybImplFnHook prp prg (fun x => simulateQ outer (evalSeed x))
          (fun x => simulateQ outer (queryF x))
        defer rules b := by
  have hF : ∀ F : X → R, outer.mapStateTBase (hybImpl prp prg evalSeed defer rules b F) =
      hybImpl prp prg (fun x => simulateQ outer (evalSeed x)) defer rules b F :=
    mapStateTBase_hybImpl prp prg outer hlift evalSeed defer rules b
  let F₀ : X → R := fun _ => Classical.arbitrary R
  funext t
  rcases t with ((((q | i) | i) | i) | u)
  · exact congrFun (hF F₀) (pppSecuritySpec.OUnif q)
  · exact congrFun (hF F₀) (pppSecuritySpec.OProcess i)
  · refine StateT.ext fun h => ?_
    have hr : ∀ r : R, simulateQ outer
        ((hybChallPrf prp prg evalSeed rules b (fun _ => r) i).run h) =
        (hybChallPrf prp prg (fun x => simulateQ outer (evalSeed x)) rules b (fun _ => r) i).run h
            :=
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

/-- The PRF reduction with the random function `F` as an extra oracle `X →ₒ R`. It runs the
adversary on the deferred hybrid with challenge bit `b ∈ {0, 1}` and rule `oracle` at position `j`.
The seed evaluator is the function oracle `O` of the PRF game, and the extra oracle is the
random-function lookup. -/
def prfRedOracle (adversary : PPPAdversary S X R) :
    OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) Bool :=
  (simulateQ (hybImplFnHook prp prg
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inl (.inr x))))
    (fun x => liftM ((PRFScheme.PRFOracleSpec X X + (X →ₒ R)).query (.inr x)))
    true (hybRuleAt j .oracle) b) adversary).run' (HybState.init none)

-- ANCHOR: prfRedLazy
/-- The *PRF reduction* `B_{b,j}` for the challenge bit `b ∈ {0, 1}` and the position `j`. It is a
PRF adversary whose only oracle besides uniform sampling is the function oracle `O : X → X`.

`B_{b,j}` runs `A` on the deferred hybrid with challenge bit `b` and rule `oracle` at position `j`,
with `O` as the seed evaluator and a lazy random function for `F`, and returns the bit of `A`. The
update-rule table of `Security.Hybrids` gives the `P-Up` call of each fresh update and cache miss.
`B_{b,j}` queries `O` only in a fresh update at position `j` with `I ≠ ⊥`, and in each cache miss
of a run whose PRF entry is at position `j`. -/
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
joint distribution of output and final state. -/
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

/-- Let `o` be a handler of the PRF oracles over `ProbComp` that answers every lifted `ProbComp`
computation by itself, and let `A` be a PRF-PRNG adversary. Then the runs of
`prfRedLazy prp prg j b A` and of `prfRed prp prg j b A` under `o` have the same output
distribution. -/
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

/-! ## The PRG reduction -/

/-- The PRG reduction with the random function `F` as an extra oracle `X →ₒ R`, on the challenge
`y ∈ S × R` and the initial state `σ₀`. It runs the adversary on the eager hybrid with challenge bit
`b ∈ {0, 1}` and rule `given y` at position `j`. The extra oracle is the random-function lookup.
No rule of this hybrid calls the seed evaluator. -/
def prgRedOracle (adversary : PPPAdversary S X R) (y : S × R) (σ₀ : S) :
    OracleComp (unifSpec + (X →ₒ R)) Bool :=
  (simulateQ (hybImplFnHook prp prg (fun x => pure x)
    (fun x => liftM ((unifSpec + (X →ₒ R)).query (.inr x))) false (hybRuleAt j (.given y)) b)
    adversary).run' (HybState.init (some σ₀))

-- ANCHOR: prgRedLazy
/-- The *PRG reduction* `P_{b,j}` for the challenge bit `b ∈ {0, 1}` and the position `j`. It is an
adversary in the PRG game of `G : X → S × R` with no oracle besides uniform sampling.

On the challenge `y ∈ S × R`, `P_{b,j}` draws `σ₀ ←$ S` and runs `A` on the eager hybrid with
challenge bit `b` and rule `given y` at position `j`, with a lazy random function for `F`. It
returns the bit of `A`. The update-rule table of `Security.Hybrids` gives the `P-Up` call of each
fresh update and cache miss. Only the `P-Up` call at position `j` reads `y`. -/
def prgRedLazy (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => do
    let σ₀ ← $ᵗ S
    (simulateQ (X →ₒ R).romImpl (prgRedOracle prp prg j b adversary y σ₀)).run' ∅
-- ANCHOR_END: prgRedLazy

/-- Let `A` be a PRF-PRNG adversary and `y` a challenge. Then `prgRedLazy prp prg j b A` and
`prgRed prp prg j b A` have the same output distribution on `y`. -/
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
    mapStateTBase_hybImplFnHook prp prg _ (hlift g)]
  have hev : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) (pure x)) =
      (pure : X → ProbComp X) := funext fun x => simulateQ_pure _ x
  have hfq : (fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
      (liftM ((unifSpec + (X →ₒ R)).query (.inr x)))) = fun x => pure (g x) :=
    funext fun x => by
      rw [simulateQ_spec_query]
      rfl
  rw [hev, hfq, hybImplFnHook_pure]

end PRFPRNGScheme
