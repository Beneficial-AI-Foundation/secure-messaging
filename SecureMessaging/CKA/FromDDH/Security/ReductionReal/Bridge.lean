/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.CKA.FromDDH.Security.ReductionReal.RelStep

/-!
# CKA from DDH — Reduction (real) — Endpoint Bridge

This file proves that `securityReductionRealGame` and `indExpRealGame`
with `isRandom = false` have the same probability of returning `false`.

The proof first compares the reduction game with the parameterized honest real
game, then compares the parameterized honest real game with the ordinary real
CKA game.

There are two cases for the initial state. In the general case, both games start
from `(.sendReady (x₀ • gen), .recvReady x₀)`. In the initial-challenge case,
`gp.challengeEpoch = 1 ∧ gp.challengedParty = .A`, the reduction starts from
`(.sendReady (a • gen), .recvReady 0)` and the ordinary CKA game starts from
`(.sendReady (x₀ • gen), .recvReady x₀)`.

The final lemma is `prEvent_securityReductionRealGame_eq_honestFalse`.
-/

@[expose] public section

open ToVCVio OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic.Relational
open scoped OracleComp.ProgramLogic

namespace ddhCKA

open DDH

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G] [SampleableType G]
variable {gen : G}

open CKAScheme DiffieHellman ckaSecuritySpec

variable [DecidableEq G]

section Step2
variable [Inhabited F]
variable [Fintype G]

omit [Inhabited F] [Fintype G] in
/-- Special-case honest bridge with the embedding scalar fixed.

When `challengeEpoch = 1` and `challengedParty = A`, the parameterized honest
real game with `a = x₀` fixed and `b ← $ᵗ F` sampled is equal in distribution
to the ordinary real CKA game from the same state. -/
lemma evalDistEq_special_honest_fixed_a_eager
    (gp : GameParams) (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (x₀ : F)
  (adversary : OracleComp (ckaSecuritySpec (CKAState F G) G G F) Bool)
  (s : GameState (CKAState F G) G G) :
    (do
      let b ← ($ᵗ F : ProbComp F)
      (simulateQ (honestImplParamReal gp gen x₀ b) adversary).run' s) =ᵈ
    ((simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run' s) := by
  have h_bind_fixed : ∀ b,
      (do
        let a ← ($ᵗ F : ProbComp F)
        (simulateQ (honestImplParamReal gp gen a b) adversary).run' s) =ᵈ
      ((simulateQ (honestImplParamReal gp gen x₀ b) adversary).run' s) :=
    fun b => evalDistEq_sample_simulateQ_run'_of_param_indep
      (fun a => honestImplParamReal gp gen a b) adversary s x₀ fun a t s' => by
        rw [honestImpl_param_real_a_indep_special (gen := gen) gp h_special_case b t s' a x₀]
  exact (EvalDistEq.bind_right _ fun b => (h_bind_fixed b).symm).trans
    (evalDistEq_eager_honest_lazy (gen := gen) gp s adversary)

omit [Inhabited F] [Fintype G] in
/-- General-case real-branch endpoint for a fixed initial secret `x₀`.

Assuming `¬ (gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)`, the reduction
game with real DDH key `(a * b) • gen` has the same `false` output probability
as the regular false-branch CKA game from the same initial state. -/
lemma prEvent_general_per_x₀
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
  (h_general_case : ¬ (gp.challengeEpoch = 1 ∧ gp.challengedParty = .A))
    (adversary : CKAAdversary (CKAState F G) G G F) (x₀ : F) :
    Pr{let x ← (do
      let a ← ($ᵗ F : ProbComp F)
      let b ← ($ᵗ F : ProbComp F)
      (simulateQ
          (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] =
    Pr{let x ← ((simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] := by
  exact (evalDistEq_eager_reduction_lazy
    (gen := gen) gp hΔFS hΔPCS h_general_case x₀ adversary).prEvent_eq (· = false)

omit [Inhabited F] [Fintype G] in
/-- General-case (`¬ (challengeEpoch = 1 ∧ challengedParty = A)`) game-level bridge.

Stated with `x₀ ← $ᵗ F` sampled *inside* on both sides (matching the shape
Step (2)'s dispatch produces in the non-initial-challenge case). -/
lemma prEvent_general_pointwise
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
  (h_general_case : ¬ (gp.challengeEpoch = 1 ∧ gp.challengedParty = .A))
    (adversary : CKAAdversary (CKAState F G) G G F) :
    Pr{let x ← (do
      let a ← ($ᵗ F : ProbComp F)
      let b ← ($ᵗ F : ProbComp F)
      let x₀ ← ($ᵗ F : ProbComp F)
      (simulateQ
          (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] =
    Pr{let x ← (do
      let x₀ ← ($ᵗ F : ProbComp F)
      (simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] := by
  -- Move x₀ outermost on LHS: first swap (b, x₀) under the outer a, then
  -- swap (a, x₀) at the top. Then apply the per-fixed-x₀ claim.
  calc Pr{let x ← (do
        let a ← ($ᵗ F : ProbComp F)
        let b ← ($ᵗ F : ProbComp F)
        let x₀ ← ($ᵗ F : ProbComp F)
        (simulateQ
            (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
          (initGameState
            (CKAState.sendReady (x₀ • gen) : CKAState F G)
            (CKAState.recvReady x₀ : CKAState F G)))}[x = false]
      _ = Pr{let x ← (do
          let a ← ($ᵗ F : ProbComp F)
          let x₀ ← ($ᵗ F : ProbComp F)
          let b ← ($ᵗ F : ProbComp F)
          (simulateQ
              (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen))
              adversary).run'
            (initGameState
              (CKAState.sendReady (x₀ • gen) : CKAState F G)
              (CKAState.recvReady x₀ : CKAState F G)))}[x = false] := by
        refine prEvent_bind_congr _ _ _ _ _ fun a => ?_
        exact (EvalDistEq.bind_bind_swap _ _ _).prEvent_eq _
      _ = Pr{let x ← (do
          let x₀ ← ($ᵗ F : ProbComp F)
          let a ← ($ᵗ F : ProbComp F)
          let b ← ($ᵗ F : ProbComp F)
          (simulateQ
              (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
            (initGameState
              (CKAState.sendReady (x₀ • gen) : CKAState F G)
              (CKAState.recvReady x₀ : CKAState F G)))}[x = false] :=
          (EvalDistEq.bind_bind_swap _ _ _).prEvent_eq _
      _ = _ := by
        refine prEvent_bind_congr _ _ _ _ _ fun x₀ => ?_
        exact prEvent_general_per_x₀ gp hΔFS hΔPCS h_general_case adversary x₀

omit [Inhabited F] [Fintype G] in
/-- Special-case per-fixed-`x₀` claim: with the rename `a ↔ x₀`, reduction's
init `(.sendReady (x₀•gen), .recvReady 0)` (stB dead) and honest's
`(.sendReady (x₀•gen), .recvReady x₀)`
produce the same output distribution after the remaining `b ← $ᵗ F` peel. -/
lemma prEvent_special_per_x₀
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (adversary : CKAAdversary (CKAState F G) G G F) (x₀ : F) :
    Pr{let x ← (do
      let b ← ($ᵗ F : ProbComp F)
      (simulateQ
          (reductionOracleImpl gp gen (x₀ • gen) (b • gen) ((x₀ * b) • gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          ((.recvReady 0) : CKAState F G)))}[x = false] =
    Pr{let x ← ((simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] := by
  let s₀R : GameState (CKAState F G) G G :=
    initGameState (CKAState.sendReady (x₀ • gen) : CKAState F G) ((.recvReady 0) : CKAState F G)
  let s₀H : GameState (CKAState F G) G G :=
    initGameState
      (CKAState.sendReady (x₀ • gen) : CKAState F G)
      (CKAState.recvReady x₀ : CKAState F G)
  calc
    Pr{let x ← (do
        let b ← ($ᵗ F : ProbComp F)
        (simulateQ
            (reductionOracleImpl gp gen (x₀ • gen) (b • gen) ((x₀ * b) • gen)) adversary).run'
          s₀R)}[x = false]
      = Pr{let x ← (do
          let b ← ($ᵗ F : ProbComp F)
          (simulateQ (honestImplParamReal gp gen x₀ b) adversary).run' s₀H)}[x = false] := by
            refine prEvent_bind_congr _ _ _ _ _ fun b => ?_
            exact (OracleComp.ProgramLogic.Relational.evalDistEq_of_relTriple_eqRel
              (OracleComp.ProgramLogic.Relational.relTriple_simulateQ_run'
                (impl₁ := reductionOracleImpl gp gen (x₀ • gen) (b • gen) ((x₀ * b) • gen))
                (impl₂ := honestImplParamReal gp gen x₀ b)
                (R_state := reductionHonestRel gp gen x₀ b)
                (oa := adversary)
                (s₁ := s₀R) (s₂ := s₀H)
                (by
                  intro t sR sH hrel
                  exact reduction_honest_param_real_step_rel
                    (gen := gen) gp hΔFS hΔPCS x₀ b t sR sH hrel)
                (by
                  rcases h_special_case with ⟨h_challengeEpoch, h_cp⟩
                  simp only [reductionHonestRel, reachableShape, epochCounterInv, initGameState,
                      stateShapeInv, CKAState.sendReady.injEq, CKAState.recvReady.injEq, and_self,
                      and_true, exists_eq_right', imp_self, h_cp, reduceCtorEq, h_challengeEpoch,
                      tsub_self, and_false, zero_ne_one, or_self, or_false, true_and, false_and,
                      or_true, implies_true, zero_add, allowCorrPCS, max_self, hΔPCS,
                      Nat.not_ofNat_le_one, decide_false, allowCorrFS, hΔFS, Nat.reduceAdd,
                      nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, Bool.or_self, Bool.false_eq_true,
                      IsEmpty.forall_iff, s₀H, s₀R]))).prEvent_eq _
    _ = Pr{let x ← ((simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
          s₀H)}[x = false] := by
            exact (evalDistEq_special_honest_fixed_a_eager (gen := gen)
              gp h_special_case x₀ adversary s₀H).prEvent_eq (· = false)

omit [Inhabited F] [Fintype G] in
/-- Special-case (`gp = ⟨1, _, _, .A⟩`) bridge: reduction init `(.sendReady (a•gen), .recvReady 0)`
with outer `a ←$ F` equals honest init `(.sendReady (x₀•gen), .recvReady x₀)` with
outer `x₀ ←$ F` (renaming `a ↔ x₀`), averaged over the remaining `b ←$ F`. -/
lemma prEvent_special_pointwise
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (adversary : CKAAdversary (CKAState F G) G G F) :
    Pr{let x ← (do
      let a ← ($ᵗ F : ProbComp F)
      let b ← ($ᵗ F : ProbComp F)
      (simulateQ
          (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (a • gen) : CKAState F G)
          ((.recvReady 0) : CKAState F G)))}[x = false] =
    Pr{let x ← (do
      let x₀ ← ($ᵗ F : ProbComp F)
      (simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G)))}[x = false] := by
  refine prEvent_bind_congr _ _ _ _ _ fun x₀ => ?_
  exact prEvent_special_per_x₀ gp hΔFS hΔPCS h_special_case adversary x₀

omit [Inhabited F] [Fintype G] in
/-- **Step (2) of the real branch.** Game-level bridge:
`Pr{let x ← securityReductionRealGame}[x = false] = Pr{let x ← CKA^{isRandom = false}}[x = false]`.

Unfolds both games, case-splits on `reductionInitState`'s `if`, and reduces
each branch to one of the named inner bridges above. -/
lemma prEvent_securityReductionRealGame_eq_honestFalse
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (adversary : CKAAdversary (CKAState F G) G G F) :
    Pr{let x ← securityReductionRealGame (gen := gen) gp adversary}[x = false] =
    Pr{let x ← indExpRealGame (gen := gen) gp adversary}[x = false] := by
  unfold securityReductionRealGame indExpRealGame
  by_cases h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A
  · -- Special: `reductionInitState` = `pure (init .sendReady gA .recvReady 0)` (no x₀ sample).
    simp only [reductionInitState, ite_eq_left h_special_case, pure_bind]
    exact prEvent_special_pointwise (gen := gen) gp hΔFS hΔPCS h_special_case adversary
  · -- General: `reductionInitState` = `do x₀ ← $F; pure (init .sendReady (x₀•gen) .recvReady x₀)`.
    simp only [reductionInitState, ite_eq_right h_special_case, bind_assoc, pure_bind]
    exact prEvent_general_pointwise (gen := gen) gp hΔFS hΔPCS h_special_case adversary



end Step2

end ddhCKA
