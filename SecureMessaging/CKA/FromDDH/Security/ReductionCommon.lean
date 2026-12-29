/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.ProgramLogic.Relational.Basic
public import SecureMessaging.CKA.FromDDH.Security.GameOracles.PerQuery

/-!
# Shared Left/Right Per-Query Relational Lemmas

This file factors out per-query relational lemmas with a left/right interface.

The common shape is left/right:

```lean
R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop
hrel : R sL sR

RelTriple (leftOracleCall.run sL) (rightOracleCall.run sR)
  (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
```

Each lemma couples one left oracle call with one right oracle call, proves that
their visible answers agree, and preserves an abstract state relation `R`.
The callers choose the concrete relation and discharge any premises about
counters, guards, or local state agreement.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic.Relational
open scoped OracleComp.ProgramLogic

namespace ddhCKA

open DDH

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [AddCommGroup G] [Module F G] [SampleableType G]

open CKAScheme DiffieHellman ckaSecuritySpec

variable [DecidableEq G]

section Step2
variable [Inhabited F]
variable [Fintype G]

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
  [Inhabited F] [Fintype G] in
/-- Left/right `corruptB` relational step. For related states `R sL sR`,
matching counters, and B-state agreement at enabled corruption points, the
paired `oracleCorruptB` calls return equal outputs and leave the resulting
states related by `R`. -/
lemma relTriple_oracleCorruptB_of_state_rel
    (gp : GameParams)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_tA : sL.tA = sR.tA) (h_tB : sL.tB = sR.tB)
    (h_safeB : (allowCorrPCS gp sL || allowCorrFS gp sL .B) = true → sL.stB = sR.stB)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleCorruptB gp (CKAState F G) G G ()).run sL)
      ((oracleCorruptB gp (CKAState F G) G G ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  unfold oracleCorruptB
  have h_guard :
      (allowCorrPCS gp sR || allowCorrFS gp sR .B) =
        (allowCorrPCS gp sL || allowCorrFS gp sL .B) := by
    simp only [allowCorrPCS, allowCorrFS, h_tA, h_tB]
  by_cases h : allowCorrPCS gp sL || allowCorrFS gp sL .B
  · have hR : (allowCorrPCS gp sR || allowCorrFS gp sR .B) = true := by
      rw [h_guard]
      exact h
    exact relTriple_of_eq_pure_pure
      ((StateT.run_get_bind_ite_eq_then_of_pred_true (fun state => allowCorr gp state .B)
        _ _ sL h).trans (StateT.run_pure _ _))
      ((StateT.run_get_bind_ite_eq_then_of_pred_true (fun state => allowCorr gp state .B)
        _ _ sR hR).trans (StateT.run_pure _ _))
      ⟨by simp only [h_safeB h], hrel⟩
  · have hL : (allowCorrPCS gp sL || allowCorrFS gp sL .B) = false :=
      Bool.eq_false_iff.mpr h
    have hR : (allowCorrPCS gp sR || allowCorrFS gp sR .B) = false := by
      rw [h_guard]
      exact hL
    exact relTriple_of_eq_pure_pure
      ((StateT.run_get_bind_ite_eq_else_of_pred_false (fun state => allowCorr gp state .B)
        _ _ sL hL).trans (StateT.run_pure _ _))
      ((StateT.run_get_bind_ite_eq_else_of_pred_false (fun state => allowCorr gp state .B)
        _ _ sR hR).trans (StateT.run_pure _ _))
      ⟨rfl, hrel⟩

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
  [Inhabited F] [Fintype G] in
/-- Left/right `corruptA` relational step. For related states `R sL sR`,
matching counters, and A-state agreement at enabled corruption points, the
paired `oracleCorruptA` calls return equal outputs and leave the resulting
states related by `R`. -/
lemma relTriple_oracleCorruptA_of_state_rel
    (gp : GameParams)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_tA : sL.tA = sR.tA) (h_tB : sL.tB = sR.tB)
    (h_safeA : (allowCorrPCS gp sL || allowCorrFS gp sL .A) = true → sL.stA = sR.stA)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleCorruptA gp (CKAState F G) G G ()).run sL)
      ((oracleCorruptA gp (CKAState F G) G G ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  unfold oracleCorruptA
  have h_guard :
      (allowCorrPCS gp sR || allowCorrFS gp sR .A) =
        (allowCorrPCS gp sL || allowCorrFS gp sL .A) := by
    simp only [allowCorrPCS, allowCorrFS, h_tA, h_tB]
  by_cases h : allowCorrPCS gp sL || allowCorrFS gp sL .A
  · have hR : (allowCorrPCS gp sR || allowCorrFS gp sR .A) = true := by
      rw [h_guard]
      exact h
    exact relTriple_of_eq_pure_pure
      ((StateT.run_get_bind_ite_eq_then_of_pred_true (fun state => allowCorr gp state .A)
        _ _ sL h).trans (StateT.run_pure _ _))
      ((StateT.run_get_bind_ite_eq_then_of_pred_true (fun state => allowCorr gp state .A)
        _ _ sR hR).trans (StateT.run_pure _ _))
      ⟨by simp only [h_safeA h], hrel⟩
  · have hL : (allowCorrPCS gp sL || allowCorrFS gp sL .A) = false :=
      Bool.eq_false_iff.mpr h
    have hR : (allowCorrPCS gp sR || allowCorrFS gp sR .A) = false := by
      rw [h_guard]
      exact hL
    exact relTriple_of_eq_pure_pure
      ((StateT.run_get_bind_ite_eq_else_of_pred_false (fun state => allowCorr gp state .A)
        _ _ sL hL).trans (StateT.run_pure _ _))
      ((StateT.run_get_bind_ite_eq_else_of_pred_false (fun state => allowCorr gp state .A)
        _ _ sR hR).trans (StateT.run_pure _ _))
      ⟨rfl, hrel⟩

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
  [Inhabited F] [Fintype G] in
/-- Left/right uniform-query relational step. For related states
`R sL sR`, the paired `oracleUnif n` calls are coupled on the same uniform
answer; their visible results agree and the resulting states remain related by
`R`. -/
lemma relTriple_oracleUnif_of_state_rel
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (n : unifSpec.Domain)
    (sL sR : GameState (CKAState F G) G G)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleUnif (CKAState F G) G G n).run sL)
      ((oracleUnif (CKAState F G) G G n).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  unfold oracleUnif
  change OracleComp.ProgramLogic.Relational.RelTriple
    ((query n : ProbComp ((unifSpec).Range n)) >>= fun u => pure (u, sL))
    ((query n : ProbComp ((unifSpec).Range n)) >>= fun u => pure (u, sR))
    (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
  refine OracleComp.ProgramLogic.Relational.relTriple_bind
    (OracleComp.ProgramLogic.Relational.relTriple_refl
      (spec₁ := unifSpec) (oa := (query n : ProbComp ((unifSpec).Range n)))) ?_
  intro uL uR hu
  subst hu
  exact OracleComp.ProgramLogic.Relational.relTriple_pure_pure
    (spec₁ := unifSpec) (spec₂ := unifSpec)
    ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] in
/-- Left/right disabled-action `recvB` relational step. For `R sL sR`,
equal last actions, and a disabled `recvB` transition at `sL`, the paired
`oracleRecvB` calls both return `()` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_oracleRecvB_invalid_of_state_rel
    (gen : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.recvB = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleRecvB (ddhCKA F G gen) ()).run sL)
      ((oracleRecvB (ddhCKA F G gen) ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.recvB = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.recvB = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (oracleRecvB (ddhCKA F G gen) ()).run sL =
        (pure ((), sL) : ProbComp (Unit × GameState (CKAState F G) G G)) := by
    unfold oracleRecvB
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (oracleRecvB (ddhCKA F G gen) ()).run sR =
        (pure ((), sR) : ProbComp (Unit × GameState (CKAState F G) G G)) := by
    unfold oracleRecvB
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := ((), sL)) (b := ((), sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] in
/-- Left/right disabled-action `recvA` relational step. For `R sL sR`,
equal last actions, and a disabled `recvA` transition at `sL`, the paired
`oracleRecvA` calls both return `()` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_oracleRecvA_invalid_of_state_rel
    (gen : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.recvA = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleRecvA (ddhCKA F G gen) ()).run sL)
      ((oracleRecvA (ddhCKA F G gen) ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.recvA = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.recvA = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (oracleRecvA (ddhCKA F G gen) ()).run sL =
        (pure ((), sL) : ProbComp (Unit × GameState (CKAState F G) G G)) := by
    unfold oracleRecvA
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (oracleRecvA (ddhCKA F G gen) ()).run sR =
        (pure ((), sR) : ProbComp (Unit × GameState (CKAState F G) G G)) := by
    unfold oracleRecvA
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := ((), sL)) (b := ((), sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Left/right disabled-action `sendA` relational step. For `R sL sR`,
equal last actions, and a disabled `sendA` transition at `sL`, the paired
left/right `sendA` calls both return `none` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_reductionSendA_invalid_of_state_rel
    (gp : GameParams) (gen : G) (a : F)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.sendA = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionSendA (F := F) gp gen (a • gen) ()).run sL)
      ((honestSendAparam (F := F) gp gen a ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.sendA = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.sendA = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (reductionSendA (F := F) gp gen (a • gen) ()).run sL =
        (pure (none, sL) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold reductionSendA
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_predR :
      (validStep sR.lastAction CKAAction.sendA &&
        (gp.challengedParty == CKAParty.B) &&
        isOtherSendBeforeChall gp { sR with tA := sR.tA + 1 }) = false := by
    rw [h_vR]
    simp only [Bool.false_and]
  have h_runR :
      (honestSendAparam (F := F) gp gen a ()).run sR =
        (pure (none, sR) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    rw [honestSendA_param_run_eq_when_pred_false (gen := gen) gp a sR h_predR]
    unfold oracleSendA
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Left/right disabled-action `sendB` relational step. For `R sL sR`,
equal last actions, and a disabled `sendB` transition at `sL`, the paired
left/right `sendB` calls both return `none` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_reductionSendB_invalid_of_state_rel
    (gp : GameParams) (gen : G) (a : F)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.sendB = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionSendB (F := F) gp gen (a • gen) ()).run sL)
      ((honestSendBparam (F := F) gp gen a ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.sendB = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.sendB = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (reductionSendB (F := F) gp gen (a • gen) ()).run sL =
        (pure (none, sL) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold reductionSendB
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_predR :
      (validStep sR.lastAction CKAAction.sendB &&
        (gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp { sR with tB := sR.tB + 1 }) = false := by
    rw [h_vR]
    simp only [Bool.false_and]
  have h_runR :
      (honestSendBparam (F := F) gp gen a ()).run sR =
        (pure (none, sR) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    rw [honestSendB_param_run_eq_when_pred_false (gen := gen) gp a sR h_predR]
    unfold oracleSendB
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Left/right inactive `challA` relational step. For `R sL sR` and
inactive left/right challenge predicates, the paired left/right `challA` calls
both return `none` and establish `pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_reductionChallA_pred_false_of_state_rel
    (mode : HonestChallengeMode)
    (gp : GameParams) (gen : G) (b : F) (gB gT gTH : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_predL : ((gp.challengedParty == CKAParty.A &&
          validStep sL.lastAction CKAAction.challA) &&
        isChallengeEpoch gp { sL with tA := sL.tA + 1 }) = false)
    (h_predR : ((validStep sR.lastAction CKAAction.challA &&
          (gp.challengedParty == CKAParty.A)) &&
        isChallengeEpoch gp { sR with tA := sR.tA + 1 }) = false)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionChallA (F := F) gp gB gT ()).run sL)
      ((honestChallAparamMode (F := F) mode gp gen b gTH ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_runL :
      (reductionChallA (F := F) gp gB gT ()).run sL =
        (pure (none, sL) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold reductionChallA
    rw [StateT.run_get_bind]
    by_cases h_guard :
        (gp.challengedParty == CKAParty.A &&
          validStep sL.lastAction CKAAction.challA) = true
    · have h_epochL :
          isChallengeEpoch gp { sL with tA := sL.tA + 1 } = false := by
        simpa only [h_guard, Bool.true_and] using h_predL
      simp only [h_guard, ↓reduceIte, h_epochL, Bool.false_eq_true, StateT.run_pure]
    · have h_guardL :
        (gp.challengedParty == CKAParty.A &&
          validStep sL.lastAction CKAAction.challA) = false :=
        Bool.eq_false_iff.mpr h_guard
      simp only [h_guardL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (honestChallAparamMode (F := F) mode gp gen b gTH ()).run sR =
        (pure (none, sR) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    have h_param_false :
        ¬ (((validStep sR.lastAction CKAAction.challA &&
              (gp.challengedParty == CKAParty.A)) &&
            isChallengeEpoch gp { sR with tA := sR.tA + 1 }) = true) := by
      simp only [h_predR, Bool.false_eq_true, not_false_eq_true]
    unfold honestChallAparamMode
    rw [StateT.run_get_bind]
    rw [ite_eq_right h_param_false]
    unfold oracleChallA
    rw [StateT.run_get_bind]
    by_cases h_valid : validStep sR.lastAction CKAAction.challA = true
    · have h_tail :
          ((gp.challengedParty == CKAParty.A) &&
            isChallengeEpoch gp { sR with tA := sR.tA + 1 }) = false := by
        simpa only [Bool.and_eq_false_imp, beq_iff_eq, h_valid, Bool.true_and] using h_predR
      have h_tail_not :
          ¬ (((gp.challengedParty == CKAParty.A) &&
            isChallengeEpoch gp { sR with tA := sR.tA + 1 }) = true) := by
        simp only [h_tail, Bool.false_eq_true, not_false_eq_true]
      rw [ite_eq_left h_valid]
      rw [ite_eq_right h_tail_not]
      rfl
    · rw [ite_eq_right h_valid]
      rfl
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Left/right inactive `challB` relational step. For `R sL sR` and
inactive left/right challenge predicates, the paired left/right `challB` calls
both return `none` and establish `pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_reductionChallB_pred_false_of_state_rel
    (mode : HonestChallengeMode)
    (gp : GameParams) (gen : G) (b : F) (gB gT gTH : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_predL : ((gp.challengedParty == CKAParty.B &&
          validStep sL.lastAction CKAAction.challB) &&
        isChallengeEpoch gp { sL with tB := sL.tB + 1 }) = false)
    (h_predR : ((validStep sR.lastAction CKAAction.challB &&
          (gp.challengedParty == CKAParty.B)) &&
        isChallengeEpoch gp { sR with tB := sR.tB + 1 }) = false)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionChallB (F := F) gp gB gT ()).run sL)
      ((honestChallBparamMode (F := F) mode gp gen b gTH ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_runL :
      (reductionChallB (F := F) gp gB gT ()).run sL =
        (pure (none, sL) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold reductionChallB
    rw [StateT.run_get_bind]
    by_cases h_guard :
        (gp.challengedParty == CKAParty.B &&
          validStep sL.lastAction CKAAction.challB) = true
    · have h_epochL :
          isChallengeEpoch gp { sL with tB := sL.tB + 1 } = false := by
        simpa only [h_guard, Bool.true_and] using h_predL
      simp only [h_guard, ↓reduceIte, h_epochL, Bool.false_eq_true, StateT.run_pure]
    · have h_guardL :
        (gp.challengedParty == CKAParty.B &&
          validStep sL.lastAction CKAAction.challB) = false :=
        Bool.eq_false_iff.mpr h_guard
      simp only [h_guardL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (honestChallBparamMode (F := F) mode gp gen b gTH ()).run sR =
        (pure (none, sR) : ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    have h_param_false :
        ¬ (((validStep sR.lastAction CKAAction.challB &&
              (gp.challengedParty == CKAParty.B)) &&
            isChallengeEpoch gp { sR with tB := sR.tB + 1 }) = true) := by
      simp only [h_predR, Bool.false_eq_true, not_false_eq_true]
    unfold honestChallBparamMode
    rw [StateT.run_get_bind]
    rw [ite_eq_right h_param_false]
    unfold oracleChallB
    rw [StateT.run_get_bind]
    by_cases h_valid : validStep sR.lastAction CKAAction.challB = true
    · have h_tail :
          ((gp.challengedParty == CKAParty.B) &&
            isChallengeEpoch gp { sR with tB := sR.tB + 1 }) = false := by
        simpa only [Bool.and_eq_false_imp, beq_iff_eq, h_valid, Bool.true_and] using h_predR
      have h_tail_not :
          ¬ (((gp.challengedParty == CKAParty.B) &&
            isChallengeEpoch gp { sR with tB := sR.tB + 1 }) = true) := by
        simp only [h_tail, Bool.false_eq_true, not_false_eq_true]
      rw [ite_eq_left h_valid]
      rw [ite_eq_right h_tail_not]
      rfl
    · rw [ite_eq_right h_valid]
      rfl
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [DecidableEq G] [Inhabited F] [Fintype G] in
/-- Left/right disabled-action `sendArleak` relational step. For
`R sL sR`, equal last actions, and a disabled `sendA` transition at `sL`, the
paired leak-oracle calls both return `none` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_oracleSendA_rleak_invalid_of_state_rel
    (gp : GameParams) (gen : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.sendA = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleSendArleak gp (ddhCKA F G gen) ()).run sL)
      ((oracleSendArleak gp (ddhCKA F G gen) ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.sendA = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.sendA = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (oracleSendArleak gp (ddhCKA F G gen) ()).run sL =
        (pure (none, sL) :
          ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
    unfold oracleSendArleak
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (oracleSendArleak gp (ddhCKA F G gen) ()).run sR =
        (pure (none, sR) :
          ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
    unfold oracleSendArleak
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

omit [DecidableEq G] [Inhabited F] [Fintype G] in
/-- Left/right disabled-action `sendBrleak` relational step. For
`R sL sR`, equal last actions, and a disabled `sendB` transition at `sL`, the
paired leak-oracle calls both return `none` and establish
`pL.1 = pR.1 ∧ R pL.2 pR.2`. -/
lemma relTriple_oracleSendB_rleak_invalid_of_state_rel
    (gp : GameParams) (gen : G)
    (R : GameState (CKAState F G) G G → GameState (CKAState F G) G G → Prop)
    (sL sR : GameState (CKAState F G) G G)
    (h_last : sL.lastAction = sR.lastAction)
    (h_v : ¬ validStep sL.lastAction CKAAction.sendB = true)
    (hrel : R sL sR) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((oracleSendBrleak gp (ddhCKA F G gen) ()).run sL)
      ((oracleSendBrleak gp (ddhCKA F G gen) ()).run sR)
      (fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2) := by
  have h_vL : validStep sL.lastAction CKAAction.sendB = false :=
    Bool.eq_false_iff.mpr h_v
  have h_vR : validStep sR.lastAction CKAAction.sendB = false := by
    rw [← h_last]
    exact h_vL
  have h_runL :
      (oracleSendBrleak gp (ddhCKA F G gen) ()).run sL =
        (pure (none, sL) :
          ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
    unfold oracleSendBrleak
    rw [StateT.run_get_bind]
    simp only [h_vL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have h_runR :
      (oracleSendBrleak gp (ddhCKA F G gen) ()).run sR =
        (pure (none, sR) :
          ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
    unfold oracleSendBrleak
    rw [StateT.run_get_bind]
    simp only [h_vR, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  refine relTriple_of_eq_pure_pure
    (R := fun pL pR => pL.1 = pR.1 ∧ R pL.2 pR.2)
    (a := (none, sL)) (b := (none, sR)) h_runL h_runR ⟨rfl, hrel⟩

end Step2

end ddhCKA
