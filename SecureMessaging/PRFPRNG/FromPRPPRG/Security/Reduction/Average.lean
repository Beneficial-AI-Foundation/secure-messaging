/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Lazy
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFReal
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.PRFIdeal
public import SecureMessaging.PRFPRNG.FromPRPPRG.Security.Switching.Entry
public import ToVCVio.CryptoFoundations.PRPSwitching
public import ToVCVio.OracleComp.Constructions.EpochChoice
public import ToVCVio.OracleComp.EvalDist

/-!
# The reductions that draw the hop

This module defines the PRF reduction `prfRedAvg` and the PRG reduction `prgRedAvg` of the
PRF-PRNG security proof of `fromPRPPRG prp prg`. They are the adversaries in the statements of
`security` and `security_of_prf`.

**Setting.** `Π` is a PRP (`prp`), `G : X → S × R` is a PRG (`prg`), `A` is a PRF-PRNG adversary
and `q` is a natural number. The hybrids `H_j` (`hybGame`) and `H_j^Π` (`hybGamePi`) of a world
`b` are those of `Security.Hybrids`, and `B_{b,j} = prfRedLazy prp prg j b A` and
`P_{b,j} = prgRedLazy prp prg j b A` are the reductions of `Security.Reduction.Lazy`.

- `drawHop q run` draws a world `b ←$ {0, 1}` and a position `j ←$ {0, …, q − 1}`, runs
  `run b j` and returns its bit, negated if `b = 1`. For `q = 0` it uses `j = 0`.
- `𝓑 = prfRedAvg prp prg q A` is `drawHop` on the reductions `B_{b,j}`.
- `𝓟 = prgRedAvg prp prg q A` is `drawHop` on the reductions `P_{b,j}`, on its challenge `y`.

The proof visits the hops of world 0 from `H_0` to `H_q` and the hops of world 1 from `H_q` back
to `H_0`. The negated bit for `b = 1` gives the reverse direction.

**Main results.** Let `q ≠ 0`, and let `ΔB` be the probability that `𝓑` returns 1 in the real
PRF experiment minus that probability in the ideal PRF experiment. Let `ΔP` be the same difference
for `𝓟` in the PRG experiments. If the key generation of `Π` is uniform on `S`, then

```text
ΔB = (2q)⁻¹ · Σ_{j < q} ((Pr[H_j = 1] − Pr[H_j^Π = 1])_{b=0} − (Pr[H_j = 1] − Pr[H_j^Π = 1])_{b=1})
                                                         -- prfRealExperiment_sub_prfRedAvg
ΔP = (2q)⁻¹ · Σ_{j < q} ((Pr[H_j^Π = 1] − Pr[H_{j+1} = 1])_{b=0}
                          − (Pr[H_j^Π = 1] − Pr[H_{j+1} = 1])_{b=1})
                                                         -- prgRealExperiment_sub_prgRedAvg
Pr[coll(𝓑)] = (2q)⁻¹ · Σ_{b ∈ {0,1}} Σ_{j < q} Pr[coll(prfRed prp prg j b A)]
                                                         -- toReal_collisionProb_prfRedAvg
```

`Pr[coll(·)]` is `PRPScheme.collisionProb`. The last identity needs no assumption on the key
generation.

If `A` makes at most `q` counted queries on every path, then `𝓑` makes at most `q` queries to its
function oracle on every path (`prfRedAvg_isQueryBoundP`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

/-! ## Drawing the hop -/

section DrawHop

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- Draws a world `b ←$ {0, 1}` and a position `j ←$ {0, …, q − 1}`, runs `run b j` and returns
its bit, negated if `b = 1`. For `q = 0` it uses the position 0. -/
def drawHop (q : ℕ) (run : Bool → ℕ → m Bool) : m Bool := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : m Bool)
  let e ← (liftM (ToVCVio.epochChoice q) : m ℕ)
  let z ← run b (e - 1)
  pure (z ^^ b)

end DrawHop

variable {X : Type}

/-- Let `impl` be a handler of the PRF oracles that answers every lifted `ProbComp` computation by
its lift. Then `impl` commutes with `drawHop`. -/
private theorem simulateQ_drawHop {n : Type → Type} [Monad n] [LawfulMonad n]
    [MonadLiftT ProbComp n]
    (impl : QueryImpl (PRFScheme.PRFOracleSpec X X) n)
    (hlift : ∀ {β : Type} (p : ProbComp β),
      simulateQ impl (liftM p : OracleComp (PRFScheme.PRFOracleSpec X X) β) = (liftM p : n β))
    (q : ℕ) (run : Bool → ℕ → OracleComp (PRFScheme.PRFOracleSpec X X) Bool) :
    simulateQ impl (drawHop q run) = drawHop q fun b j => simulateQ impl (run b j) := by
  simp only [drawHop, simulateQ_bind, hlift, simulateQ_pure]

/-- Let `run b j` be a computation in `ProbComp` for every world `b` and every position `j`. Then
`drawHop q run` is the uniform draws of `b` and `e` followed by `run b (e − 1)` with its bit
negated if `b = 1`. -/
private theorem drawHop_probComp (q : ℕ) (run : Bool → ℕ → ProbComp Bool) :
    drawHop q run = (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let e ← ToVCVio.epochChoice q
      (fun z => z ^^ b) <$> run b (e - 1)) := by
  simp only [drawHop, liftM, monadLift_self, map_eq_bind_pure_comp, Function.comp_def]

/-- Let `run b j` be a computation in a state monad over `ProbComp` for every world `b` and every
position `j`, and let `s` be a state. Then the run of `drawHop q run` from `s` is the uniform
draws of `b` and `e` followed by the run of `run b (e − 1)` from `s`, with its bit negated if
`b = 1`. -/
private theorem drawHop_run {σ : Type} (q : ℕ) (run : Bool → ℕ → StateT σ ProbComp Bool) (s : σ) :
    (drawHop q run).run s = (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let e ← ToVCVio.epochChoice q
      (fun z => (z.1 ^^ b, z.2)) <$> (run b (e - 1)).run s) := by
  simp only [drawHop, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]

/-- Let `mk` draw a value that `run` uses. Then drawing it before `drawHop` and drawing it inside
each run give the same output distribution. -/
private theorem bind_drawHop_evalDistEq {κ : Type} (mk : ProbComp κ) (q : ℕ)
    (run : κ → Bool → ℕ → ProbComp Bool) :
    (do let k ← mk; drawHop q (run k)) =ᵈ drawHop q (fun b j => do let k ← mk; run k b j) := by
  simp only [drawHop_probComp, map_eq_bind_pure_comp, bind_assoc]
  refine (OracleComp.EvalDistEq.bind_bind_swap mk ($ᵗ Bool) _).trans
    (EvalDistEq.bind_right _ fun b => ?_)
  exact OracleComp.EvalDistEq.bind_bind_swap mk (ToVCVio.epochChoice q) _

/-- Let `r₁ b j` and `r₂ b j` have the same output distribution for every world `b` and every
position `j`. Then `drawHop q r₁` and `drawHop q r₂` have the same output distribution. -/
private theorem drawHop_evalDistEq (q : ℕ) {r₁ r₂ : Bool → ℕ → ProbComp Bool}
    (h : ∀ b j, r₁ b j =ᵈ r₂ b j) : drawHop q r₁ =ᵈ drawHop q r₂ := by
  simp only [drawHop_probComp]
  exact EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun e => (h b (e - 1)).map _

/-- Let `q ≠ 0`. Then the probability of an event after the draws `b ←$ {0, 1}` and
`e ← epochChoice q` is its average over the worlds `b` and the positions `e − 1 < q`. -/
private theorem toReal_prEvent_drawHop_bind {α : Type} (q : ℕ) (hq : q ≠ 0)
    (f : Bool → ℕ → ProbComp α)
    (p : α → Prop) :
    (Pr{let x ← (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let e ← ToVCVio.epochChoice q
        f b (e - 1))}[p x]).toReal =
      (2 * q : ℝ)⁻¹ * ∑ b : Bool, ∑ j ∈ Finset.range q, (Pr{let x ← f b j}[p x]).toReal := by
  rw [OracleComp.prEvent_uniform_bind_toReal]
  simp only [ToVCVio.toReal_prEvent_epochChoice_bind q hq, Nat.add_sub_cancel, Fintype.card_bool,
    Finset.sum_range, ← Finset.mul_sum, mul_inv, ← mul_assoc, Nat.cast_ofNat]

/-- Let `r` be a computation with a bit output and `b` a bit. Then the probability that
`z ^^ b = 1` after `z ← r` is the probability of `z = 1` for `b = 0` and one minus it for
`b = 1`. -/
private theorem toReal_prEvent_map_xor (r : ProbComp Bool) (b : Bool) :
    (Pr{let x ← (fun z => z ^^ b) <$> r}[x = true]).toReal =
      if b then 1 - (Pr{let x ← r}[x = true]).toReal else (Pr{let x ← r}[x = true]).toReal := by
  cases b with
  | false => simp only [Bool.xor_false, id_map', Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [Bool.xor_true, ↓reduceIte]
    rw [ToVCVio.prEvent_true_not_map r,
      ENNReal.toReal_sub_of_le (prEvent_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Let `q ≠ 0`, and let `r₁` and `r₂` be two families of runs. Then the difference of the
probabilities that `drawHop q r₁` and `drawHop q r₂` return 1 is `(2q)⁻¹` times the sum over the
positions `j < q` of the difference at world 0 minus the difference at world 1. -/
private theorem toReal_prEvent_drawHop_sub (q : ℕ) (hq : q ≠ 0) (r₁ r₂ : Bool → ℕ → ProbComp Bool) :
    (Pr{let x ← drawHop q r₁}[x = true]).toReal - (Pr{let x ← drawHop q r₂}[x = true]).toReal =
      (2 * q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (((Pr{let x ← r₁ false j}[x = true]).toReal - (Pr{let x ← r₂ false j}[x = true]).toReal) -
          ((Pr{let x ← r₁ true j}[x = true]).toReal -
            (Pr{let x ← r₂ true j}[x = true]).toReal)) := by
  rw [drawHop_probComp, drawHop_probComp,
    toReal_prEvent_drawHop_bind q hq (fun b j => (fun z => z ^^ b) <$> r₁ b j),
    toReal_prEvent_drawHop_bind q hq (fun b j => (fun z => z ^^ b) <$> r₂ b j)]
  simp only [toReal_prEvent_map_xor, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_sub_distrib]
  ring

/-- Let `prf` be a PRF scheme on `X` and `k` a key. Then the real PRF handler of `prf` with the key
`k` commutes with `drawHop`. -/
private theorem simulateQ_prfRealQueryImpl_drawHop {K : Type} (prf : PRFScheme K X X) (k : K)
    (q : ℕ)
    (run : Bool → ℕ → OracleComp (PRFScheme.PRFOracleSpec X X) Bool) :
    simulateQ (prf.prfRealQueryImpl k) (drawHop q run) =
      drawHop q fun b j => simulateQ (prf.prfRealQueryImpl k) (run b j) :=
  simulateQ_drawHop (n := ProbComp) _ (fun p => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ _ p)
    q run

/-- Let `X` be a type with a uniform sampler. Then the ideal PRF handler on `X` commutes with
`drawHop`. -/
private theorem simulateQ_prfIdealQueryImpl_drawHop [DecidableEq X] [SampleableType X] (q : ℕ)
    (run : Bool → ℕ → OracleComp (PRFScheme.PRFOracleSpec X X) Bool) :
    simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X)) (drawHop q run) =
      drawHop q fun b j => simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X)) (run b j) :=
  simulateQ_drawHop (n := StateT ((X →ₒ X).QueryCache) ProbComp) _
    (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) q run

/-! ## The reductions -/

variable [DecidableEq X] {S R : Type} [SampleableType S] [SampleableType X] [SampleableType R]
  (prp : PRPScheme S X) (prg : PRGScheme X (S × R))

/-- The PRF reduction `𝓑` against `Π`: it draws a world `b ←$ {0, 1}` and a position
`j ←$ {0, …, q − 1}`, runs `B_{b,j} = prfRedLazy prp prg j b A` with its function oracle and
returns its bit, negated if `b = 1`. For `q = 0` it uses `j = 0`. -/
-- ANCHOR: prfRedAvg
def prfRedAvg (q : ℕ) (adversary : PPPAdversary S X R) :
    OracleComp (PRFScheme.PRFOracleSpec X X) Bool :=
  drawHop q fun b j => prfRedLazy prp prg j b adversary
-- ANCHOR_END: prfRedAvg

/-- The PRG reduction `𝓟` against `G`: on the challenge `y ∈ S × R`, it draws a world
`b ←$ {0, 1}` and a position `j ←$ {0, …, q − 1}`, runs `P_{b,j} = prgRedLazy prp prg j b A`
on `y` and returns its bit, negated if `b = 1`. For `q = 0` it uses `j = 0`. -/
-- ANCHOR: prgRedAvg
def prgRedAvg (q : ℕ) (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => drawHop q fun b j => prgRedLazy prp prg j b adversary y
-- ANCHOR_END: prgRedAvg

/-! ## The query bound of `𝓑` -/

section QueryBound

/-- The queries of the function oracle of the PRF game, among the queries of the PRF game with an
extra oracle `X →ₒ R`. -/
private def isFnQuery : (PRFScheme.PRFOracleSpec X X + (X →ₒ R)).Domain → Bool
  | .inl t => t.isRight
  | .inr _ => false

omit [SampleableType S] [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- A lifted `ProbComp` computation makes no function query. -/
private theorem liftM_isQueryBoundP_isFnQuery {α : Type} (oa : ProbComp α) :
    (liftM oa : OracleComp (PRFScheme.PRFOracleSpec X X + (X →ₒ R)) α).IsQueryBoundP
      (fun t => isFnQuery (X := X) (R := R) t = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ ih
    exact (isQueryBoundP_query_iff (spec := PRFScheme.PRFOracleSpec X X + (X →ₒ R)) _
      (Sum.inl (Sum.inl n)) 0).2 fun h => by simp [isFnQuery] at h


section FnHook

variable {ι' : Type} {spec' : OracleSpec ι'} [MonadLiftT ProbComp (OracleComp spec')]
  {p : ι' → Prop} [DecidablePred p]

/-- `hybImpl_isQueryBoundP` for the hybrid with a random-function lookup that makes no
`p`-query. -/
private theorem hybImplFnHook_isQueryBoundP
    (hlift : ∀ {α : Type} (oa : ProbComp α), (liftM oa : OracleComp spec' α).IsQueryBoundP p 0)
    {evalSeed : X → OracleComp spec' X} (hev : ∀ x, (evalSeed x).IsQueryBoundP p 1)
    {queryF : X → OracleComp spec' R} (hF : ∀ x, (queryF x).IsQueryBoundP p 0)
    (defer : Bool) (rules : ℕ → UpdateRule S R) (b : Bool)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) :
    ((hybImplFnHook prp prg evalSeed queryF defer rules b t).run h).IsQueryBoundP p
      (if isCountedQuery t = true then 1 else 0) := by
  let F₀ : X → R := fun _ => Classical.arbitrary R
  rcases t with ((((n | i) | i) | i) | u)
  · exact hybImpl_isQueryBoundP prp prg hlift hev defer rules b F₀ (.inl (.inl (.inl (.inl n)))) h
  · exact hybImpl_isQueryBoundP prp prg hlift hev defer rules b F₀ (.inl (.inl (.inl (.inr i)))) h
  · change IsQueryBoundP (((monadLift (queryF i) : StateT (HybState S X R) (OracleComp spec') R) >>=
      (fun r => hybChallPrf prp prg evalSeed rules b (fun _ => r) i)).run h) p 1
    rw [StateT.run_bind]
    erw [StateT.run_monadLift]
    rw [bind_assoc]; simp only [pure_bind]
    exact isQueryBoundP_bind (n := 0) (hF i) fun r _ =>
      hybImpl_isQueryBoundP prp prg hlift hev defer rules b (fun _ => r) (.inl (.inl (.inr i))) h
  · exact hybImpl_isQueryBoundP prp prg hlift hev defer rules b F₀ (.inl (.inr i)) h
  · exact hybImpl_isQueryBoundP prp prg hlift hev defer rules b F₀ (.inr u) h

end FnHook

/-- If `A` makes at most `q` counted queries, then `prfRedOracle` makes at most `q` function
queries. -/
private theorem prfRedOracle_isQueryBoundP (b : Bool) (j : ℕ) (adversary : PPPAdversary S X R)
    (q : ℕ)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    (prfRedOracle prp prg j b adversary).IsQueryBoundP
      (fun t => isFnQuery (X := X) (R := R) t = true) q := by
  unfold prfRedOracle
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hq (fun t h => ?_) _
  refine hybImplFnHook_isQueryBoundP prp prg liftM_isQueryBoundP_isFnQuery (fun x => ?_)
    (fun x => ?_) _ _ _ t h
  · exact (isQueryBoundP_query_iff (spec := PRFScheme.PRFOracleSpec X X + (X →ₒ R)) _
      (Sum.inl (Sum.inr x)) 1).2 fun _ => Nat.one_pos
  · exact (isQueryBoundP_query_iff (spec := PRFScheme.PRFOracleSpec X X + (X →ₒ R)) _
      (Sum.inr x) 0).2 fun h => by simp [isFnQuery] at h

omit [SampleableType S] [SampleableType X] in
/-- One step of the lazy random function makes one function query for a function query and none
otherwise. -/
private theorem lazyFwdImpl_isQueryBoundP (t : (PRFScheme.PRFOracleSpec X X + (X →ₒ R)).Domain)
    (c : (X →ₒ R).QueryCache) :
    ((OracleComp.lazyFwdImpl (spec := PRFScheme.PRFOracleSpec X X) (D := X) (R := R) t).run c
      ).IsQueryBoundP (fun t => t.isRight = true)
      (if isFnQuery (X := X) (R := R) t = true then 1 else 0) := by
  rcases t with t | x
  · simp only [OracleComp.lazyFwdImpl, QueryImpl.add_apply_inl]
    rw [QueryImpl.liftTarget_apply_run, isQueryBoundP_map_iff]
    rcases t with n | x
    · exact (isQueryBoundP_query_iff (spec := PRFScheme.PRFOracleSpec X X) _ (Sum.inl n) 0).2
        fun h => by simp at h
    · exact (isQueryBoundP_query_iff (spec := PRFScheme.PRFOracleSpec X X) _ (Sum.inr x) 1).2
        fun _ => Nat.one_pos
  · simp only [OracleComp.lazyFwdImpl, QueryImpl.add_apply_inr, QueryImpl.withCaching_apply,
      isFnQuery, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [StateT.run_bind]
      refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
      erw [StateT.run_monadLift]
      exact isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftM_isRight _)
        fun _ _ => isQueryBoundP_pure _ _ _

/-- Let `A` make at most `q` counted queries on every path. Then `𝓑 = prfRedAvg prp prg q A` makes
at most `q` queries to its function oracle on every path. -/
-- ANCHOR: prfRedAvg_isQueryBoundP
theorem prfRedAvg_isQueryBoundP (q : ℕ) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    (prfRedAvg prp prg q adversary).IsQueryBoundP (fun t => t.isRight = true) q
-- ANCHOR_END: prfRedAvg_isQueryBoundP
    := by
  have hlazy : ∀ b j, (prfRedLazy prp prg j b adversary).IsQueryBoundP
      (fun t => t.isRight = true) q := fun b j => by
    unfold prfRedLazy
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step
      (prfRedOracle_isQueryBoundP prp prg b j adversary q hq) lazyFwdImpl_isQueryBoundP ∅
  unfold prfRedAvg drawHop
  simpa only [zero_add, add_zero] using
    isQueryBoundP_bind (n := 0) (isQueryBoundP_liftM_isRight _) fun b _ =>
    isQueryBoundP_bind (n := 0) (isQueryBoundP_liftM_isRight _) fun e _ =>
      isQueryBoundP_bind (m := 0) (hlazy b (e - 1)) fun _ _ => isQueryBoundP_pure _ _ _

end QueryBound

variable [SampleableType (X → R)]

/-- Let the key generation of `Π` be uniform on `S`, let `q ≠ 0` and let `A` be a PRF-PRNG
adversary. Then the probability that `𝓑 = prfRedAvg prp prg q A` returns 1 in the real PRF
experiment minus that probability in the ideal PRF experiment is `(2q)⁻¹` times the sum over the
positions `j < q` of `Pr[H_j = 1] − Pr[H_j^Π = 1]` in world 0 minus the same difference in
world 1. -/
theorem prfRealExperiment_sub_prfRedAvg (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (hq : q ≠ 0) (adversary : PPPAdversary S X R) :
    (Pr{let x ← prp.toPRFScheme.prfRealExperiment (prfRedAvg prp prg q adversary)}[
        x = true]).toReal -
      (Pr{let x ← PRFScheme.prfIdealExperiment (prfRedAvg prp prg q adversary)}[x = true]).toReal =
      (2 * q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (((Pr{let x ← hybGame prp prg j false adversary}[x = true]).toReal -
            (Pr{let x ← hybGamePi prp prg j false adversary}[x = true]).toReal) -
          ((Pr{let x ← hybGame prp prg j true adversary}[x = true]).toReal -
            (Pr{let x ← hybGamePi prp prg j true adversary}[x = true]).toReal)) := by
  have hreal : prp.toPRFScheme.prfRealExperiment (prfRedAvg prp prg q adversary) =ᵈ
      drawHop q fun b j => hybGame prp prg j b adversary := by
    simp only [PRFScheme.prfRealExperiment, prfRedAvg]
    simp only [simulateQ_prfRealQueryImpl_drawHop]
    exact (bind_drawHop_evalDistEq _ q _).trans (drawHop_evalDistEq q fun b j =>
      (EvalDistEq.bind_right _ fun k => simulateQ_prfRedLazy_evalDistEq prp prg j b _
        (fun p => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ k p) adversary).trans
        (prfRealExperiment_prfRed_evalDistEq prp prg j b hkey adversary))
  have hideal : PRFScheme.prfIdealExperiment (prfRedAvg prp prg q adversary) =ᵈ
      drawHop q fun b j => hybGamePi prp prg j b adversary := by
    simp only [PRFScheme.prfIdealExperiment, prfRedAvg, StateT.run'_eq,
      simulateQ_prfIdealQueryImpl_drawHop, drawHop_run, drawHop_probComp, map_bind,
      Functor.map_map]
    refine EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun e => ?_
    have h := ((simulateQ_prfRedLazy_run_evalDistEq prp prg (e - 1) b _
      (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) adversary ∅).map Prod.fst).trans
      (prfIdealExperiment_prfRed_evalDistEq prp prg (e - 1) b adversary)
    simpa only [Functor.map_map, Function.comp_def] using h.map (fun z => z ^^ b)
  rw [hreal.prEvent_eq, hideal.prEvent_eq, toReal_prEvent_drawHop_sub q hq]

/-- Let `q ≠ 0` and let `A` be a PRF-PRNG adversary. Then the probability that
`𝓟 = prgRedAvg prp prg q A` returns 1 in the real PRG experiment minus that probability in the
ideal PRG experiment is `(2q)⁻¹` times the sum over the positions `j < q` of
`Pr[H_j^Π = 1] − Pr[H_{j+1} = 1]` in world 0 minus the same difference in world 1. -/
theorem prgRealExperiment_sub_prgRedAvg (q : ℕ) (hq : q ≠ 0) (adversary : PPPAdversary S X R) :
    (Pr{let x ← prg.prgRealExperiment (prgRedAvg prp prg q adversary)}[x = true]).toReal -
      (Pr{let x ← PRGScheme.prgIdealExperiment (prgRedAvg prp prg q adversary)}[
        x = true]).toReal =
      (2 * q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (((Pr{let x ← hybGamePi prp prg j false adversary}[x = true]).toReal -
            (Pr{let x ← hybGame prp prg (j + 1) false adversary}[x = true]).toReal) -
          ((Pr{let x ← hybGamePi prp prg j true adversary}[x = true]).toReal -
            (Pr{let x ← hybGame prp prg (j + 1) true adversary}[x = true]).toReal)) := by
  have hreal : prg.prgRealExperiment (prgRedAvg prp prg q adversary) =ᵈ
      drawHop q fun b j => hybGamePi prp prg j b adversary := by
    simp only [PRGScheme.prgRealExperiment, prgRedAvg]
    exact (bind_drawHop_evalDistEq _ q _).trans (drawHop_evalDistEq q fun b j =>
      (EvalDistEq.bind_right _ fun s => prgRedLazy_evalDistEq prp prg j b adversary _).trans
        (prgRealExperiment_prgRed_evalDistEq prp prg j b adversary))
  have hideal : PRGScheme.prgIdealExperiment (prgRedAvg prp prg q adversary) =ᵈ
      drawHop q fun b j => hybGame prp prg (j + 1) b adversary := by
    simp only [PRGScheme.prgIdealExperiment, prgRedAvg]
    exact (bind_drawHop_evalDistEq _ q _).trans (drawHop_evalDistEq q fun b j =>
      (EvalDistEq.bind_right _ fun y => prgRedLazy_evalDistEq prp prg j b adversary y).trans
        (prgIdealExperiment_prgRed_evalDistEq prp prg j b adversary))
  rw [hreal.prEvent_eq, hideal.prEvent_eq, toReal_prEvent_drawHop_sub q hq]

/-- Let `q ≠ 0` and let `A` be a PRF-PRNG adversary. Then the collision probability of
`𝓑 = prfRedAvg prp prg q A` is the average of the collision probabilities of the reductions
`prfRed prp prg j b A` over the worlds `b` and the positions `j < q`. -/
theorem toReal_collisionProb_prfRedAvg (q : ℕ) (hq : q ≠ 0) (adversary : PPPAdversary S X R) :
    (PRPScheme.collisionProb (prfRedAvg prp prg q adversary)).toReal =
      (2 * q : ℝ)⁻¹ * ∑ b : Bool, ∑ j ∈ Finset.range q,
        (PRPScheme.collisionProb (prfRed prp prg j b adversary)).toReal := by
  simp only [PRPScheme.collisionProb, prfRedAvg,
    simulateQ_prfIdealQueryImpl_drawHop, drawHop_run]
  rw [toReal_prEvent_drawHop_bind q hq (fun b j => (fun z => (z.1 ^^ b, z.2)) <$>
    (simulateQ PRFScheme.prfIdealQueryImpl (prfRedLazy prp prg j b adversary)).run ∅)]
  refine congrArg ((2 * q : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [prEvent_map]
  exact congrArg ENNReal.toReal ((simulateQ_prfRedLazy_run_evalDistEq prp prg j b _
    (fun p => PRFScheme.simulateQ_prfIdealQueryImpl_liftComp p) adversary ∅).prEvent_eq _)

end PRFPRNGScheme
