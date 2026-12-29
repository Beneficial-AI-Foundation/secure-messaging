/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.CKA.FromDDH.Security.ReductionCommon
public import SecureMessaging.CKA.FromDDH.Security.GameOracles.Bridge

/-!
# CKA from DDH — Reduction (real) — State Relation and Per-Query Step

This file defines a state relation between game states obtained
from the reduction game and game states obtained from the parameterized honest CKA game.
It proves that this relation is an invariant, i.e. it is preserved by each oracle query.

For

- `R := reductionHonestRel gp gen a b`,
- a reduction state `sR`, and
- a parameterized honest CKA state `sH`

the relation `R sR sH` synchronizes counters, last action, public messages,
keys, and corruption-visible local states between `sR` and `sH`.

The step theorem proves, for each oracle query `t`,

```lean
RelTriple
  ((reductionOracleImpl gp gen
      (a • gen) (b • gen) ((a * b) • gen) t).run sR)
  ((honestImplParamReal gp gen a b t).run sH)
  (fun pR pH => pR.1 = pH.1 ∧ R pR.2 pH.2)
```

from any states satisfying `R sR sH`, i.e. the two one-query runs return
the same visible answer and their post-states again satisfy `R`.

`ReductionReal/Bridge.lean` uses this as the inductive step for `simulateQ`:
at an adversary node `query t >>= k`, the step lemma handles query `t`, and the
induction hypothesis applies to the continuation `k` at the related post-state.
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

omit [Fintype G] in
/-- Real-branch simulation invariant between reduction and honest states. -/
def reductionHonestRel (gp : GameParams) (gen : G) (a b : F)
    (sR sH : GameState (CKAState F G) G G) : Prop :=
  -- The honest-side state has the protocol shape reachable from generator `gen`.
  reachableShape gen sH ∧
  -- The two states agree on counters, last action, transcript cells, and keys.
  sR.tA = sH.tA ∧
  sR.tB = sH.tB ∧
  sR.lastAction = sH.lastAction ∧
  sR.rhoA = sH.rhoA ∧
  sR.rhoB = sH.rhoB ∧
  sR.keyA = sH.keyA ∧
  sR.keyB = sH.keyB ∧
  -- At the initial action marker, both epoch counters are zero.
  (sR.lastAction = none → sR.tA = 0 ∧ sR.tB = 0) ∧
  -- A's local store either agrees, or is one of the two allowed dead-store cases.
  (sR.stA = sH.stA ∨
    (gp.challengedParty = .B ∧ sR.tA = gp.challengeEpoch - 1 ∧
      sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady a) ∨
    (gp.challengedParty = .A ∧ sR.tA = gp.challengeEpoch ∧
      sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady b)) ∧
  -- B's local store has the symmetric agreement-or-dead-store alternatives.
  (sR.stB = sH.stB ∨
    (gp.challengedParty = .A ∧ sR.tB = gp.challengeEpoch - 1 ∧
      sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady a) ∨
    (gp.challengedParty = .B ∧ sR.tB = gp.challengeEpoch ∧
      sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady b)) ∧
  -- In these A-side control states, the store disjunction must use the `0`/`a` branch.
  (gp.challengedParty = .B → sR.tA = gp.challengeEpoch - 1 →
    (sR.lastAction = some .sendA ∨ sR.lastAction = some .challA ∨
      sR.lastAction = some .recvB) →
    sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady a) ∧
  -- In these B-side control states, the store disjunction must use the `0`/`a` branch.
  (gp.challengedParty = .A → sR.tB + 1 = gp.challengeEpoch →
    (sR.lastAction = none ∨ sR.lastAction = some .sendB ∨ sR.lastAction = some .challB ∨
      sR.lastAction = some .recvA) →
    sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady a) ∧
  -- The PCS gate, or A's FS gate, rules out an A-side dead store.
  ((allowCorrPCS gp sR || allowCorrFS gp sR .A) = true → sR.stA = sH.stA) ∧
  -- The PCS gate, or B's FS gate, rules out a B-side dead store.
  ((allowCorrPCS gp sR || allowCorrFS gp sR .B) = true → sR.stB = sH.stB)

omit [Fintype F] [DecidableEq F] [SampleableType F] [SampleableType G]
  [DecidableEq G] [Inhabited F] [Fintype G] in
/-- Preservation of `reductionHonestRel` by a successful `recvB` step.

After B receives A's value `y`, both executions set B's local state to
`.sendReady (y • gen)`. The B-state part of the relation is therefore equality;
the assumptions record what is still needed for A's state. -/
private lemma reductionHonestRel_after_recvB
    (gp : GameParams) (a b y : F) (cR cH : Bool)
    (sR sH : GameState (CKAState F G) G G)
    (h_phase : sH.tA = sH.tB + 1)
    (h_stAH : sH.stA = (.recvReady y : CKAState F G))
    (h_rhoBH : sH.rhoB = none)
    (h_keyBH : sH.keyB = none)
    (h_tA : sR.tA = sH.tA) (h_tB : sR.tB = sH.tB)
    (h_rhoB : sR.rhoB = sH.rhoB) (h_keyB : sR.keyB = sH.keyB)
    (h_stA : sR.stA = sH.stA ∨
      (gp.challengedParty = .B ∧ sR.tA = gp.challengeEpoch - 1 ∧
        sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady a) ∨
      (gp.challengedParty = .A ∧ sR.tA = gp.challengeEpoch ∧
        sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady b))
    (h_pendingA : gp.challengedParty = .B → sR.tA = gp.challengeEpoch - 1 →
      sR.stA = (.recvReady 0 : CKAState F G) ∧ sH.stA = .recvReady a)
    (h_safeA : (allowCorrPCS gp sR || allowCorrFS gp sR .A) = true →
      sR.stA = sH.stA) :
    reductionHonestRel gp gen a b
      { sR with
        tB := sR.tB + 1, stB := .sendReady (y • gen),
        rhoA := none, keyA := none, correct := cR,
        lastAction := some .recvB }
      { sH with
        tB := sH.tB + 1, stB := .sendReady (y • gen),
        rhoA := none, keyA := none, correct := cH,
        lastAction := some .recvB } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, y, ?_, rfl, rfl, ?_, rfl, ?_⟩
    · simpa only [epochCounterInv] using h_phase
    · simpa only using h_stAH
    · simpa only using h_rhoBH
    · simpa only using h_keyBH
  · simp only [h_tA]
  · simp only [h_tB]
  · rfl
  · rfl
  · simp only [h_rhoB]
  · rfl
  · simp only [h_keyB]
  · intro h
    simp only [reduceCtorEq] at h
  · simp only [h_stA]
  · exact Or.inl rfl
  · intro h_cp h_tA _h_last
    exact h_pendingA h_cp h_tA
  · intro _h_cp _h_tB h_last
    simp only [reduceCtorEq, Option.some.injEq, or_self] at h_last
  · intro h
    apply h_safeA
    by_cases h_allow_post :
        allowCorrPCS gp
          ({ sR with
            tB := sR.tB + 1, stB := .sendReady (y • gen),
            rhoA := none, keyA := none, correct := cR,
            lastAction := some .recvB } :
            GameState (CKAState F G) G G) = true
    · have h_allow_succ :
          allowCorrPCS gp {sR with tB := sR.tB + 1} = true := by
        simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
      have h_allow_pre := allowCorr_of_allowCorr_tB_succ gp sR h_allow_succ
      simp only [h_allow_pre, Bool.true_or]
    · have h_allow_post_false :
          allowCorrPCS gp
            ({ sR with
              tB := sR.tB + 1, stB := .sendReady (y • gen),
              rhoA := none, keyA := none, correct := cR,
              lastAction := some .recvB } :
              GameState (CKAState F G) G G) = false :=
        Bool.eq_false_iff.mpr h_allow_post
      have h_finished_post :
          allowCorrFS gp
            ({ sR with
              tB := sR.tB + 1, stB := .sendReady (y • gen),
              rhoA := none, keyA := none, correct := cR,
              lastAction := some .recvB } :
              GameState (CKAState F G) G G) .A = true := by
        simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using h
      have h_finished_pre : allowCorrFS gp sR .A = true := by
        simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
      simp only [h_finished_pre, Bool.or_true]
  · intro _h
    rfl

omit [Fintype F] [DecidableEq F] [SampleableType F] [SampleableType G]
  [DecidableEq G] [Inhabited F] [Fintype G] in
/-- Preservation of `reductionHonestRel` by a successful `recvA` step.

After A receives B's value `x`, both executions set A's local state to
`.sendReady (x • gen)`. The A-state part of the relation is therefore equality;
the assumptions record what is still needed for B's state. -/
private lemma reductionHonestRel_after_recvA
    (gp : GameParams) (a b x : F) (cR cH : Bool)
    (sR sH : GameState (CKAState F G) G G)
    (h_phase : sH.tB = sH.tA + 1)
    (h_stBH : sH.stB = (.recvReady x : CKAState F G))
    (h_rhoAH : sH.rhoA = none)
    (h_keyAH : sH.keyA = none)
    (h_tA : sR.tA = sH.tA) (h_tB : sR.tB = sH.tB)
    (h_rhoA : sR.rhoA = sH.rhoA) (h_keyA : sR.keyA = sH.keyA)
    (h_stB : sR.stB = sH.stB ∨
      (gp.challengedParty = .A ∧ sR.tB = gp.challengeEpoch - 1 ∧
        sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady a) ∨
      (gp.challengedParty = .B ∧ sR.tB = gp.challengeEpoch ∧
        sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady b))
    (h_pendingB : gp.challengedParty = .A → sR.tB + 1 = gp.challengeEpoch →
      sR.stB = (.recvReady 0 : CKAState F G) ∧ sH.stB = .recvReady a)
    (h_safeB : (allowCorrPCS gp sR || allowCorrFS gp sR .B) = true →
      sR.stB = sH.stB) :
    reductionHonestRel gp gen a b
      { sR with
        tA := sR.tA + 1, stA := .sendReady (x • gen),
        rhoB := none, keyB := none, correct := cR,
        lastAction := some .recvA }
      { sH with
        tA := sH.tA + 1, stA := .sendReady (x • gen),
        rhoB := none, keyB := none, correct := cH,
        lastAction := some .recvA } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, x, rfl, ?_, ?_, rfl, ?_, rfl⟩
    · simpa only [epochCounterInv] using h_phase.symm
    · simpa only using h_stBH
    · simpa only using h_rhoAH
    · simpa only using h_keyAH
  · simp only [h_tA]
  · simp only [h_tB]
  · rfl
  · simp only [h_rhoA]
  · rfl
  · simp only [h_keyA]
  · rfl
  · intro h
    simp only [reduceCtorEq] at h
  · exact Or.inl rfl
  · simp only [h_stB]
  · intro _h_cp _h_tA h_last
    simp only [Option.some.injEq, reduceCtorEq, or_self] at h_last
  · intro h_cp h_tB _h_last
    exact h_pendingB h_cp h_tB
  · intro _h
    rfl
  · intro h
    apply h_safeB
    by_cases h_allow_post :
        allowCorrPCS gp
          ({ sR with
            tA := sR.tA + 1, stA := .sendReady (x • gen),
            rhoB := none, keyB := none, correct := cR,
            lastAction := some .recvA } :
            GameState (CKAState F G) G G) = true
    · have h_allow_succ :
          allowCorrPCS gp {sR with tA := sR.tA + 1} = true := by
        simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
      have h_allow_pre := allowCorr_of_allowCorr_tA_succ gp sR h_allow_succ
      simp only [h_allow_pre, Bool.true_or]
    · have h_allow_post_false :
          allowCorrPCS gp
            ({ sR with
              tA := sR.tA + 1, stA := .sendReady (x • gen),
              rhoB := none, keyB := none, correct := cR,
              lastAction := some .recvA } :
              GameState (CKAState F G) G G) = false :=
        Bool.eq_false_iff.mpr h_allow_post
      have h_finished_post :
          allowCorrFS gp
            ({ sR with
              tA := sR.tA + 1, stA := .sendReady (x • gen),
              rhoB := none, keyB := none, correct := cR,
              lastAction := some .recvA } :
              GameState (CKAState F G) G G) .B = true := by
        simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using h
      have h_finished_pre : allowCorrFS gp sR .B = true := by
        simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
      simp only [h_finished_pre, Bool.or_true]

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `corruptB` oracle case. -/
private lemma reduction_honest_param_real_corruptB_rel
    (gp : GameParams) (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (h_tA : sR.tA = sH.tA) (h_tB : sR.tB = sH.tB)
    (h_safeB : (allowCorrPCS gp sR || allowCorrFS gp sR .B) = true →
      sR.stB = sH.stB)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)
        OCorruptB).run sR)
      ((honestImplParamReal gp gen a b OCorruptB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  exact relTriple_oracleCorruptB_of_state_rel
    (gp := gp)
    (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
    (sL := sR) (sR := sH) h_tA h_tB h_safeB hrel

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `corruptA` oracle case. -/
private lemma reduction_honest_param_real_corruptA_rel
    (gp : GameParams) (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (h_tA : sR.tA = sH.tA) (h_tB : sR.tB = sH.tB)
    (h_safeA : (allowCorrPCS gp sR || allowCorrFS gp sR .A) = true →
      sR.stA = sH.stA)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)
        OCorruptA).run sR)
      ((honestImplParamReal gp gen a b OCorruptA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  exact relTriple_oracleCorruptA_of_state_rel
    (gp := gp)
    (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
    (sL := sR) (sR := sH) h_tA h_tB h_safeA hrel

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch uniform oracle case. -/
private lemma reduction_honest_param_real_unif_rel
    (gp : GameParams) (a b : F) (n : unifSpec.Domain)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)
        (OUnif n)).run sR)
      ((honestImplParamReal gp gen a b (OUnif n)).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl]
  exact relTriple_oracleUnif_of_state_rel
    (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
    (n := n) (sL := sR) (sR := sH) hrel

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `challB` oracle case. -/
private lemma reduction_honest_param_real_challB_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OChallB).run sR)
      ((honestImplParamReal gp gen a b OChallB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  by_cases h_cp : gp.challengedParty = CKAParty.B
  · by_cases h_v : validStep sR.lastAction CKAAction.challB = true
    · have h_vH : validStep sH.lastAction CKAAction.challB = true := by
        rw [← h_last]
        exact h_v
      by_cases h_epoch :
          isChallengeEpoch gp {sR with tB := sR.tB + 1} = true
      · have h_epochH :
            isChallengeEpoch gp {sH with tB := sH.tB + 1} = true := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq, h_tB] using h_epoch
        have h_lastH : sH.lastAction = some CKAAction.recvB :=
          (validStep_challB_eq_true_iff sH.lastAction).mp h_vH
        rcases (by
          simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
            using h_shape) with
          ⟨h_phase, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
        have h_tB_chall : sR.tB + 1 = gp.challengeEpoch := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq] using h_epoch
        have h_tA_embed : sR.tA = gp.challengeEpoch - 1 := by
          have h_phaseR : sR.tA = sR.tB := by omega
          omega
        have h_pending :=
          h_pendingA h_cp h_tA_embed (by rw [h_last, h_lastH]; simp only [Option.some.injEq,
              reduceCtorEq, or_true])
        rcases h_pending with ⟨h_stAR, h_stAH_dead⟩
        have hy : y = a := by
          rw [h_stAH] at h_stAH_dead
          exact CKAState.recvReady.inj h_stAH_dead
        subst y
        have h_key_eq : b • (a • gen) = (a * b) • gen := by
          rw [smul_smul, mul_comm]
        have h_runR :
            (reductionChallB (F := F) gp (b • gen) ((a * b) • gen) ()).run sR =
              (pure (some (b • gen, (a * b) • gen),
                { sR with
                  tB := sR.tB + 1, stB := (.recvReady 0 : CKAState F G),
                  rhoB := some (b • gen), keyB := some ((a * b) • gen),
                  lastAction := some .challB }) :
                ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
          unfold reductionChallB
          rw [StateT.run_get_bind]
          simp only [h_cp, BEq.rfl, h_v, Bool.and_self, ↓reduceIte, h_epoch, bind_pure_comp,
              StateT.run_map, StateT.run_set, map_pure]
        have h_epochH_nat : sH.tB + 1 = gp.challengeEpoch := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq] using h_epochH
        have h_runH :
            (honestChallBparam (F := F) gp gen b ()).run sH =
              (pure (some (b • gen, (a * b) • gen),
                { sH with
                  tB := sH.tB + 1, stB := (.recvReady b : CKAState F G),
                  rhoB := some (b • gen), keyB := some ((a * b) • gen),
                  lastAction := some .challB }) :
                ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
          unfold honestChallBparam
          rw [StateT.run_get_bind]
          simp only [validStep, h_lastH, h_cp, BEq.rfl, Bool.and_self, isChallengeEpoch,
              GameState.tP, h_epochH_nat, ↓reduceIte, h_stBH, h_key_eq,
              HonestChallengeMode.outputKey, bind_pure_comp, StateT.run_map, StateT.run_set,
              map_pure]
        refine relTriple_of_eq_pure_pure
          (oa := (reductionChallB (F := F) gp (b • gen) ((a * b) • gen) ()).run sR)
          (ob := (honestChallBparam (F := F) gp gen b ()).run sH)
          (R := fun pR pH =>
            pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
          (a := (some (b • gen, (a * b) • gen),
            { sR with
              tB := sR.tB + 1, stB := (.recvReady 0 : CKAState F G),
              rhoB := some (b • gen), keyB := some ((a * b) • gen),
              lastAction := some .challB }))
          (b := (some (b • gen, (a * b) • gen),
            { sH with
              tB := sH.tB + 1, stB := (.recvReady b : CKAState F G),
              rhoB := some (b • gen), keyB := some ((a * b) • gen),
              lastAction := some .challB }))
          h_runR h_runH ?_
        refine ⟨rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, b, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase.symm
          · simpa only using h_stAH_dead
          · rfl
          · simpa only using h_rhoAH
          · rfl
          · simpa only using h_keyAH
          · simp only [h_key_eq]
        · simp only [h_tA]
        · simp only [h_tB]
        · rfl
        · simp only [h_rhoA]
        · rfl
        · simp only [h_keyA]
        · rfl
        · intro h
          simp only [reduceCtorEq] at h
        · exact Or.inr (Or.inl ⟨h_cp, h_tA_embed, h_stAR, h_stAH_dead⟩)
        · exact Or.inr (Or.inr ⟨h_cp, h_tB_chall, rfl, rfl⟩)
        · intro _h_cp _h_tA h_last_post
          simp only [Option.some.injEq, reduceCtorEq, or_self] at h_last_post
        · intro h_cpA _h_tB _h_last_post
          simp only [h_cp, reduceCtorEq] at h_cpA
        · intro hsafe
          exfalso
          simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, Order.add_one_le_iff, Bool.or_eq_true,
              decide_eq_true_eq] at hsafe
          omega
        · intro hsafe
          exfalso
          simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, add_le_add_iff_right, Bool.or_eq_true,
              decide_eq_true_eq] at hsafe
          omega
      · have h_epochR :
            isChallengeEpoch gp {sR with tB := sR.tB + 1} = false :=
          Bool.eq_false_iff.mpr h_epoch
        have h_epochH :
            isChallengeEpoch gp {sH with tB := sH.tB + 1} = false := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_eq_false_iff_ne, ne_eq,
              h_tB] using h_epochR
        exact relTriple_reductionChallB_pred_false_of_state_rel
          (mode := .real) (gp := gp) (gen := gen) (b := b)
          (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
          (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
          (sL := sR) (sR := sH)
          (by simp only [h_cp, BEq.rfl, h_v, Bool.and_self, h_epochR, Bool.and_false])
          (by simp only [h_vH, h_cp, BEq.rfl, Bool.and_self, h_epochH, Bool.and_false])
          hrel_self
    · have h_vR : validStep sR.lastAction CKAAction.challB = false :=
        Bool.eq_false_iff.mpr h_v
      have h_vH : validStep sH.lastAction CKAAction.challB = false := by
        rw [← h_last]
        exact h_vR
      exact relTriple_reductionChallB_pred_false_of_state_rel
        (mode := .real) (gp := gp) (gen := gen) (b := b)
        (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
        (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
        (sL := sR) (sR := sH)
        (by simp only [h_cp, BEq.rfl, h_vR, Bool.and_false, Bool.false_and])
        (by simp only [h_vH, Bool.false_and])
        hrel_self
  · have h_cp_ne : (gp.challengedParty == CKAParty.B) = false := by
      cases h_party : gp.challengedParty <;> simp only [h_party, reduceCtorEq, not_false_eq_true,
          beq_eq_false_iff_ne, ne_eq, not_true_eq_false] at h_cp ⊢
    exact relTriple_reductionChallB_pred_false_of_state_rel
      (mode := .real) (gp := gp) (gen := gen) (b := b)
      (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH)
      (by simp only [h_cp_ne, Bool.false_and])
      (by simp only [h_cp_ne, Bool.and_false, Bool.false_and])
      hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `challA` oracle case. -/
private lemma reduction_honest_param_real_challA_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OChallA).run sR)
      ((honestImplParamReal gp gen a b OChallA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  by_cases h_cp : gp.challengedParty = CKAParty.A
  · by_cases h_v : validStep sR.lastAction CKAAction.challA = true
    · have h_vH : validStep sH.lastAction CKAAction.challA = true := by
        rw [← h_last]
        exact h_v
      by_cases h_epoch :
          isChallengeEpoch gp {sR with tA := sR.tA + 1} = true
      · have h_epochH :
            isChallengeEpoch gp {sH with tA := sH.tA + 1} = true := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq, h_tA] using h_epoch
        rcases (validStep_challA_eq_true_iff sH.lastAction).mp h_vH with h_lastH | h_lastH
        all_goals
          rcases (by
            simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
              using h_shape) with
            ⟨h_phase, x, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
          have h_tA_chall : sR.tA + 1 = gp.challengeEpoch := by
            simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq] using h_epoch
          have h_tB_embed : sR.tB = gp.challengeEpoch - 1 := by
            have h_phaseR : sR.tB = sR.tA := by omega
            omega
          have h_last_embed :
              sR.lastAction = none ∨
              sR.lastAction = some CKAAction.sendB ∨
                sR.lastAction = some CKAAction.challB ∨
                  sR.lastAction = some CKAAction.recvA := by
            rw [h_last, h_lastH]
            simp only [reduceCtorEq, or_self, or_false, Option.some.injEq, or_true]
          have h_pending :=
            h_pendingB h_cp (by omega) h_last_embed
          rcases h_pending with ⟨h_stBR, h_stBH_dead⟩
          have hx : x = a := by
            rw [h_stBH] at h_stBH_dead
            exact CKAState.recvReady.inj h_stBH_dead
          subst x
          have h_key_eq : b • (a • gen) = (a * b) • gen := by
            rw [smul_smul, mul_comm]
          have h_runR :
              (reductionChallA (F := F) gp (b • gen) ((a * b) • gen) ()).run sR =
                (pure (some (b • gen, (a * b) • gen),
                  { sR with
                    tA := sR.tA + 1, stA := (.recvReady 0 : CKAState F G),
                    rhoA := some (b • gen), keyA := some ((a * b) • gen),
                    lastAction := some .challA }) :
                  ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
            unfold reductionChallA
            rw [StateT.run_get_bind]
            simp only [h_cp, BEq.rfl, h_v, Bool.and_self, ↓reduceIte, h_epoch, bind_pure_comp,
                StateT.run_map, StateT.run_set, map_pure]
          have h_epochH_nat : sH.tA + 1 = gp.challengeEpoch := by
            simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_iff_eq] using h_epochH
          have h_runH :
              (honestChallAparam (F := F) gp gen b ()).run sH =
                (pure (some (b • gen, (a * b) • gen),
                  { sH with
                    tA := sH.tA + 1, stA := (.recvReady b : CKAState F G),
                    rhoA := some (b • gen), keyA := some ((a * b) • gen),
                    lastAction := some .challA }) :
                  ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
            unfold honestChallAparam
            rw [StateT.run_get_bind]
            simp only [validStep, h_lastH, h_cp, BEq.rfl, Bool.and_self, isChallengeEpoch,
                GameState.tP, h_epochH_nat, ↓reduceIte, h_stAH, h_key_eq,
                HonestChallengeMode.outputKey, bind_pure_comp, StateT.run_map, StateT.run_set,
                map_pure]
          refine relTriple_of_eq_pure_pure
            (oa := (reductionChallA (F := F) gp (b • gen) ((a * b) • gen) ()).run sR)
            (ob := (honestChallAparam (F := F) gp gen b ()).run sH)
            (R := fun pR pH =>
              pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
            (a := (some (b • gen, (a * b) • gen),
              { sR with
                tA := sR.tA + 1, stA := (.recvReady 0 : CKAState F G),
                rhoA := some (b • gen), keyA := some ((a * b) • gen),
                lastAction := some .challA }))
            (b := (some (b • gen, (a * b) • gen),
              { sH with
                tA := sH.tA + 1, stA := (.recvReady b : CKAState F G),
                rhoA := some (b • gen), keyA := some ((a * b) • gen),
                lastAction := some .challA }))
            h_runR h_runH ?_
          refine ⟨rfl, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine ⟨?_, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase
            · rfl
            · simpa only using h_stBH_dead
            · rfl
            · simpa only using h_rhoBH
            · simp only [h_key_eq]
            · simpa only using h_keyBH
          · simp only [h_tA]
          · simp only [h_tB]
          · rfl
          · rfl
          · simp only [h_rhoB]
          · rfl
          · simp only [h_keyB]
          · intro h
            simp only [reduceCtorEq] at h
          · exact Or.inr (Or.inr ⟨h_cp, h_tA_chall, rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨h_cp, h_tB_embed, h_stBR, h_stBH_dead⟩)
          · intro h_cpB _h_tA _h_last_post
            simp only [h_cp, reduceCtorEq] at h_cpB
          · intro _h_cp _h_tB h_last_post
            simp only [reduceCtorEq, Option.some.injEq, or_self] at h_last_post
          · intro hsafe
            exfalso
            simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, add_le_add_iff_right,
                Bool.or_eq_true, decide_eq_true_eq] at hsafe
            omega
          · intro hsafe
            exfalso
            simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, Order.add_one_le_iff,
                Bool.or_eq_true, decide_eq_true_eq] at hsafe
            omega
      · have h_epochR :
            isChallengeEpoch gp {sR with tA := sR.tA + 1} = false :=
          Bool.eq_false_iff.mpr h_epoch
        have h_epochH :
            isChallengeEpoch gp {sH with tA := sH.tA + 1} = false := by
          simpa only [isChallengeEpoch, GameState.tP, h_cp, beq_eq_false_iff_ne, ne_eq,
              h_tA] using h_epochR
        exact relTriple_reductionChallA_pred_false_of_state_rel
          (mode := .real) (gp := gp) (gen := gen) (b := b)
          (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
          (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
          (sL := sR) (sR := sH)
          (by simp only [h_cp, BEq.rfl, h_v, Bool.and_self, h_epochR, Bool.and_false])
          (by simp only [h_vH, h_cp, BEq.rfl, Bool.and_self, h_epochH, Bool.and_false])
          hrel_self
    · have h_vR : validStep sR.lastAction CKAAction.challA = false :=
        Bool.eq_false_iff.mpr h_v
      have h_vH : validStep sH.lastAction CKAAction.challA = false := by
        rw [← h_last]
        exact h_vR
      exact relTriple_reductionChallA_pred_false_of_state_rel
        (mode := .real) (gp := gp) (gen := gen) (b := b)
        (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
        (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
        (sL := sR) (sR := sH)
        (by simp only [h_cp, BEq.rfl, h_vR, Bool.and_false, Bool.false_and])
        (by simp only [h_vH, Bool.false_and])
        hrel_self
  · have h_cp_ne : (gp.challengedParty == CKAParty.A) = false := by
      cases h_party : gp.challengedParty <;> simp only [h_party, not_true_eq_false, reduceCtorEq,
          not_false_eq_true, beq_eq_false_iff_ne, ne_eq] at h_cp ⊢
    exact relTriple_reductionChallA_pred_false_of_state_rel
      (mode := .real) (gp := gp) (gen := gen) (b := b)
      (gB := b • gen) (gT := (a * b) • gen) (gTH := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH)
      (by simp only [h_cp_ne, Bool.false_and])
      (by simp only [h_cp_ne, Bool.and_false, Bool.false_and])
      hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `recvB` oracle case. -/
private lemma reduction_honest_param_real_recvB_rel
    (gp : GameParams)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) ORecvB).run sR)
      ((honestImplParamReal gp gen a b ORecvB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  by_cases h_v : validStep sR.lastAction CKAAction.recvB = true
  · have h_vH : validStep sH.lastAction CKAAction.recvB = true := by
      rw [← h_last]
      exact h_v
    rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
      simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
    all_goals
      rcases (by
        simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
          using h_shape) with
        ⟨h_phase, x, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
      have h_stBR_inl : ∃ xR : F, sR.stB = (.recvReady xR : CKAState F G) := by
        rcases h_stB with h_eq | h_dead | h_dead
        · exact ⟨x, by rw [h_eq, h_stBH]⟩
        · rcases h_dead with ⟨_, _, h_stBR, _⟩
          exact ⟨0, h_stBR⟩
        · rcases h_dead with ⟨_, _, h_stBR, _⟩
          exact ⟨0, h_stBR⟩
      rcases h_stBR_inl with ⟨xR, h_stBR⟩
      have h_rhoAR : sR.rhoA = some (y • gen) := by
        rw [h_rhoA, h_rhoAH]
      have h_keyAR : sR.keyA = some (y • (x • gen)) := by
        rw [h_keyA, h_keyAH]
      let cR : Bool :=
        sR.correct && (sR.keyA == some (xR • (y • gen)))
      let cH : Bool :=
        sH.correct && (sH.keyA == some (x • (y • gen)))
      have h_runR :
          (oracleRecvB (ddhCKA F G gen) ()).run sR =
            (pure ((), { sR with
              tB := sR.tB + 1, stB := .sendReady (y • gen),
              rhoA := none, keyA := none, correct := cR,
              lastAction := some .recvB }) :
              ProbComp (Unit × GameState (CKAState F G) G G)) := by
        unfold oracleRecvB
        rw [StateT.run_get_bind]
        simp only [h_v, ↓reduceIte, h_rhoAR, ddhCKA, bind_pure_comp, h_stBR, recv, h_keyAR,
            Option.some_beq_some, StateT.run_set, cR]
      have h_runH :
          (oracleRecvB (ddhCKA F G gen) ()).run sH =
            (pure ((), { sH with
              tB := sH.tB + 1, stB := .sendReady (y • gen),
              rhoA := none, keyA := none, correct := cH,
              lastAction := some .recvB }) :
              ProbComp (Unit × GameState (CKAState F G) G G)) := by
        unfold oracleRecvB
        rw [StateT.run_get_bind]
        simp only [validStep, h_lastH, ↓reduceIte, h_rhoAH, ddhCKA, bind_pure_comp, h_stBH, recv,
            h_keyAH, Option.some_beq_some, StateT.run_set, cH]
      refine relTriple_of_eq_pure_pure
        (oa := (oracleRecvB (ddhCKA F G gen) ()).run sR)
        (ob := (oracleRecvB (ddhCKA F G gen) ()).run sH)
        (R := fun pR pH =>
          pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
        (a := ((), { sR with
          tB := sR.tB + 1, stB := .sendReady (y • gen),
          rhoA := none, keyA := none, correct := cR,
          lastAction := some .recvB }))
        (b := ((), { sH with
          tB := sH.tB + 1, stB := .sendReady (y • gen),
          rhoA := none, keyA := none, correct := cH,
          lastAction := some .recvB }))
        h_runR h_runH ?_
      exact ⟨rfl, reductionHonestRel_after_recvB (gen := gen) gp a b y cR cH
        sR sH h_phase h_stAH h_rhoBH h_keyBH h_tA h_tB h_rhoB h_keyB
        h_stA
        (by
          intro h_cp h_tA_embed
          exact h_pendingA h_cp h_tA_embed (by rw [h_last, h_lastH]; simp only [Option.some.injEq,
              reduceCtorEq, or_self, or_false, or_true]))
        h_safeA⟩
  · exact relTriple_oracleRecvB_invalid_of_state_rel
      (gen := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendB` oracle case
when the query is the DDH embedding step. -/
private lemma reduction_honest_param_real_sendB_embed_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH)
    (h_v : validStep sR.lastAction CKAAction.sendB = true)
    (h_embed :
      ((gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp { sR with tB := sR.tB + 1 }) = true) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendB).run sR)
      ((honestImplParamReal gp gen a b OSendB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  have h_vH : validStep sH.lastAction CKAAction.sendB = true := by
    rw [← h_last]
    exact h_v
  rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
  rcases (by
    simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
      using h_shape) with
    ⟨h_phase, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
  have h_stBR : sR.stB = (.sendReady (y • gen) : CKAState F G) := by
    rcases h_stB with h_eq | h_dead | h_dead
    · rw [h_eq, h_stBH]
    · rcases h_dead with ⟨_, _, _, h_stBH_dead⟩
      rw [h_stBH] at h_stBH_dead
      cases h_stBH_dead
    · rcases h_dead with ⟨_, _, _, h_stBH_dead⟩
      rw [h_stBH] at h_stBH_dead
      cases h_stBH_dead
  have h_key_eq : y • (a • gen) = a • (y • gen) := by
    rw [smul_smul, smul_smul, mul_comm]
  have h_cpA : gp.challengedParty = CKAParty.A := by
    cases h_party : gp.challengedParty <;> simp only [h_party, BEq.rfl, Bool.true_and,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and] at h_embed ⊢
  have h_other :
      isOtherSendBeforeChall gp {sR with tB := sR.tB + 1} = true := by
    simpa only [h_cpA, BEq.rfl, Bool.true_and] using h_embed
  have h_otherH :
      isOtherSendBeforeChall gp {sH with tB := sH.tB + 1} = true := by
    simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cpA, beq_iff_eq,
        h_tB] using h_other
  have h_tB_embed : sR.tB + 1 = gp.challengeEpoch - 1 := by
    simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cpA, beq_iff_eq] using
      h_other
  have h_tB_embedH : sH.tB + 1 = gp.challengeEpoch - 1 := by
    omega
  have h_stAR : sR.stA = (.recvReady y : CKAState F G) := by
    rcases h_stA with h_eq | h_dead | h_dead
    · rw [h_eq, h_stAH]
    · rcases h_dead with ⟨h_cpB, _, _, _⟩
      simp only [h_cpA, reduceCtorEq] at h_cpB
    · rcases h_dead with ⟨_, h_tA_dead, _, _⟩
      have h_phaseR : sR.tA = sR.tB := by omega
      omega
  have h_embed_prop :
      gp.challengedParty = CKAParty.A ∧
        isOtherSendBeforeChall gp {sR with tB := sR.tB + 1} = true :=
    ⟨h_cpA, h_other⟩
  have h_runR :
      (reductionSendB (F := F) gp gen (a • gen) ()).run sR =
        (pure (some (a • gen, y • (a • gen)),
          { sR with
            tB := sR.tB + 1, stB := (.recvReady 0 : CKAState F G),
            rhoB := some (a • gen), keyB := some (y • (a • gen)),
            lastAction := some .sendB }) :
          ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold reductionSendB
    rw [StateT.run_get_bind]
    simp only [h_v, ↓reduceIte, h_cpA, BEq.rfl, isOtherSendBeforeChall, GameState.tP,
        CKAParty.other, h_tB_embed, Bool.and_self, h_stAR, bind_pure_comp, StateT.run_map,
        StateT.run_set, map_pure]
  have h_predH :
      (validStep sH.lastAction CKAAction.sendB &&
        (gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp {sH with tB := sH.tB + 1}) = true := by
    simp only [validStep, h_lastH, h_cpA, BEq.rfl, Bool.and_self, isOtherSendBeforeChall,
        GameState.tP, CKAParty.other, h_tB_embedH]
  have h_runH :
      (honestSendBparam (F := F) gp gen a ()).run sH =
        (pure (some (a • gen, a • (y • gen)),
          { sH with
            tB := sH.tB + 1, stB := (.recvReady a : CKAState F G),
            rhoB := some (a • gen), keyB := some (a • (y • gen)),
            lastAction := some .sendB }) :
          ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
    unfold honestSendBparam
    rw [StateT.run_get_bind]
    simp only [validStep, h_lastH, h_cpA, BEq.rfl, Bool.and_self, isOtherSendBeforeChall,
        GameState.tP, CKAParty.other, h_tB_embedH, ↓reduceIte, h_stBH, bind_pure_comp,
        StateT.run_map, StateT.run_set, map_pure]
  refine relTriple_of_eq_pure_pure
    (oa := (reductionSendB (F := F) gp gen (a • gen) ()).run sR)
    (ob := (honestSendBparam (F := F) gp gen a ()).run sH)
    (R := fun pR pH =>
      pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
    (a := (some (a • gen, y • (a • gen)),
      { sR with
        tB := sR.tB + 1, stB := (.recvReady 0 : CKAState F G),
        rhoB := some (a • gen), keyB := some (y • (a • gen)),
        lastAction := some .sendB }))
    (b := (some (a • gen, a • (y • gen)),
      { sH with
        tB := sH.tB + 1, stB := (.recvReady a : CKAState F G),
        rhoB := some (a • gen), keyB := some (a • (y • gen)),
        lastAction := some .sendB }))
    h_runR h_runH ?_
  refine ⟨by simp only [h_key_eq], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, a, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase.symm
    · simpa only using h_stAH
    · rfl
    · simpa only using h_rhoAH
    · rfl
    · simpa only using h_keyAH
    · rfl
  · simp only [h_tA]
  · simp only [h_tB]
  · rfl
  · simp only [h_rhoA]
  · rfl
  · simp only [h_keyA]
  · simp only [h_key_eq]
  · intro h
    simp only [reduceCtorEq] at h
  · simp only [h_stA]
  · exact Or.inr (Or.inl ⟨h_cpA, h_tB_embed, rfl, rfl⟩)
  · intro h_cpB _h_tA h_last_post
    simp only [Option.some.injEq, reduceCtorEq, or_self] at h_last_post
  · intro _h_cp _h_tB h_last_post
    exact ⟨rfl, rfl⟩
  · intro hsafe
    exfalso
    simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, Order.add_one_le_iff, Bool.or_eq_true,
        decide_eq_true_eq] at hsafe
    omega
  · intro hsafe
    exfalso
    simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, add_le_add_iff_right, Bool.or_eq_true,
        decide_eq_true_eq] at hsafe
    omega

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendB` oracle case
when the query is valid and samples a fresh exponent. -/
private lemma reduction_honest_param_real_sendB_sample_rel
    (gp : GameParams)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH)
    (h_v : validStep sR.lastAction CKAAction.sendB = true)
    (h_embed :
      ¬((gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp { sR with tB := sR.tB + 1 }) = true) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendB).run sR)
      ((honestImplParamReal gp gen a b OSendB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  have h_vH : validStep sH.lastAction CKAAction.sendB = true := by
    rw [← h_last]
    exact h_v
  rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
  rcases (by
    simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
      using h_shape) with
    ⟨h_phase, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
  have h_stBR : sR.stB = (.sendReady (y • gen) : CKAState F G) := by
    rcases h_stB with h_eq | h_dead | h_dead
    · rw [h_eq, h_stBH]
    · rcases h_dead with ⟨_, _, _, h_stBH_dead⟩
      rw [h_stBH] at h_stBH_dead
      cases h_stBH_dead
    · rcases h_dead with ⟨_, _, _, h_stBH_dead⟩
      rw [h_stBH] at h_stBH_dead
      cases h_stBH_dead
  have h_key_eq : y • (a • gen) = a • (y • gen) := by
    rw [smul_smul, smul_smul, mul_comm]
  have h_embed_false :
      ((gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp {sR with tB := sR.tB + 1}) = false :=
    Bool.eq_false_iff.mpr h_embed
  have h_predH :
      (validStep sH.lastAction CKAAction.sendB &&
        (gp.challengedParty == CKAParty.A) &&
        isOtherSendBeforeChall gp {sH with tB := sH.tB + 1}) = false := by
    cases h_party : gp.challengedParty
    · have h_otherR_false :
          isOtherSendBeforeChall gp {sR with tB := sR.tB + 1} = false := by
        have h_embed_false' := h_embed_false
        simp only [h_party] at h_embed_false'
        exact h_embed_false'
      have h_tB_not : ¬ sR.tB + 1 = gp.challengeEpoch - 1 := by
        simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party,
            beq_eq_false_iff_ne, ne_eq]
          using h_otherR_false
      have h_otherH_false :
          isOtherSendBeforeChall gp {sH with tB := sH.tB + 1} = false := by
        apply Bool.eq_false_iff.mpr
        intro h_otherH_true
        apply h_tB_not
        simpa only [h_tB, isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party, beq_iff_eq]
          using h_otherH_true
      simpa only [validStep, h_lastH, BEq.rfl, Bool.and_self, isOtherSendBeforeChall, GameState.tP,
          CKAParty.other, h_party, Bool.true_and, beq_eq_false_iff_ne, ne_eq] using h_otherH_false
    · simp only [validStep, h_lastH, Bool.true_and, Bool.and_eq_false_imp, beq_iff_eq, reduceCtorEq,
        IsEmpty.forall_iff]
  have h_embed_prop_false :
      ¬ (gp.challengedParty = CKAParty.A ∧
        isOtherSendBeforeChall gp {sR with tB := sR.tB + 1} = true) := by
    intro hprop
    rcases hprop with ⟨h_cpA', h_other'⟩
    simp only [h_cpA', BEq.rfl, h_other', Bool.and_self, Bool.true_eq_false] at h_embed_false
  have h_runR :
      (reductionSendB (F := F) gp gen (a • gen) ()).run sR =
        ((fun x =>
          (some (x • gen, x • (y • gen)),
            { sR with
              tB := sR.tB + 1, stB := (.recvReady x : CKAState F G),
              rhoB := some (x • gen), keyB := some (x • (y • gen)),
              lastAction := some .sendB })) <$> ($ᵗ F : ProbComp F)) := by
    unfold reductionSendB
    rw [StateT.run_get_bind]
    cases h_party : gp.challengedParty
    · simp only [h_party, BEq.rfl, isOtherSendBeforeChall, GameState.tP, CKAParty.other,
        Bool.true_and, beq_eq_false_iff_ne, ne_eq, h_v, ↓reduceIte, beq_iff_eq, bind_pure_comp,
        send, h_stBR, liftM_map, bind_map_left] at h_embed_false ⊢
      simp only [h_embed_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_pure_comp, StateT.run_map, StateT.run_set, map_pure, Functor.map_map]
    · simp only [h_v, ↓reduceIte, isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, send, h_stBR, bind_pure_comp,
        liftM_map, bind_map_left, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_map, StateT.run_set, map_pure, Functor.map_map]
  have h_runH :
      (honestSendBparam (F := F) gp gen a ()).run sH =
        ((fun x =>
          (some (x • gen, x • (y • gen)),
            { sH with
              tB := sH.tB + 1, stB := (.recvReady x : CKAState F G),
              rhoB := some (x • gen), keyB := some (x • (y • gen)),
              lastAction := some .sendB })) <$> ($ᵗ F : ProbComp F)) := by
    rw [honestSendB_param_run_eq_when_pred_false (gen := gen) gp a sH h_predH]
    unfold oracleSendB
    rw [StateT.run_get_bind]
    simp only [validStep, h_lastH, ↓reduceIte, ddhCKA, bind_pure_comp, h_stBH, send, liftM_map,
        bind_map_left, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map,
        StateT.run_set, map_pure, Functor.map_map]
  refine relTriple_of_eq_map_map h_runR h_runH fun xR => ?_
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, xR, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase.symm
    · simpa only using h_stAH
    · rfl
    · simpa only using h_rhoAH
    · rfl
    · simpa only using h_keyAH
    · rfl
  · simp only [h_tA]
  · simp only [h_tB]
  · rfl
  · simp only [h_rhoA]
  · rfl
  · simp only [h_keyA]
  · rfl
  · intro h
    simp only [reduceCtorEq] at h
  · simp only [h_stA]
  · exact Or.inl rfl
  · intro h_cpB _h_tA h_last_post
    simp only [Option.some.injEq, reduceCtorEq, or_self] at h_last_post
  · intro h_cpA h_tB_embed _h_last_post
    have h_tB_embed' : sR.tB + 1 + 1 = gp.challengeEpoch := by
      simpa only using h_tB_embed
    have h_tB_prev : sR.tB + 1 = gp.challengeEpoch - 1 := by
      rw [← h_tB_embed']
      omega
    exact False.elim (h_embed_prop_false ⟨h_cpA, by
      simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cpA,
        beq_iff_eq] using h_tB_prev⟩)
  · intro hsafe
    apply h_safeA
    by_cases h_allow_post :
        allowCorrPCS gp
          ({ sR with
            tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
            rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
            lastAction := some .sendB } :
            GameState (CKAState F G) G G) = true
    · have h_allow_succ :
          allowCorrPCS gp {sR with tB := sR.tB + 1} = true := by
        simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
      have h_allow_pre := allowCorr_of_allowCorr_tB_succ gp sR h_allow_succ
      simp only [h_allow_pre, Bool.true_or]
    · have h_allow_post_false :
          allowCorrPCS gp
            ({ sR with
              tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
              rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
              lastAction := some .sendB } :
              GameState (CKAState F G) G G) = false :=
        Bool.eq_false_iff.mpr h_allow_post
      have h_finished_post :
          allowCorrFS gp
            ({ sR with
              tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
              rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
              lastAction := some .sendB } :
              GameState (CKAState F G) G G) .A = true := by
        simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using hsafe
      have h_finished_pre : allowCorrFS gp sR .A = true := by
        simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
      simp only [h_finished_pre, Bool.or_true]
  · intro _hsafe
    rfl

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendB` oracle case. -/
private lemma reduction_honest_param_real_sendB_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendB).run sR)
      ((honestImplParamReal gp gen a b OSendB).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  by_cases h_v : validStep sR.lastAction CKAAction.sendB = true
  · by_cases h_embed :
        ((gp.challengedParty == CKAParty.A) &&
          isOtherSendBeforeChall gp {sR with tB := sR.tB + 1}) = true
    · exact reduction_honest_param_real_sendB_embed_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self h_v h_embed
    · exact reduction_honest_param_real_sendB_sample_rel
        (gen := gen) gp a b sR sH hrel_self h_v h_embed
  · simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr]
    exact relTriple_reductionSendB_invalid_of_state_rel
      (gp := gp) (gen := gen) (a := a)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `recvA` oracle case. -/
private lemma reduction_honest_param_real_recvA_rel
    (gp : GameParams)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) ORecvA).run sR)
      ((honestImplParamReal gp gen a b ORecvA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  by_cases h_v : validStep sR.lastAction CKAAction.recvA = true
  · have h_vH : validStep sH.lastAction CKAAction.recvA = true := by
      rw [← h_last]
      exact h_v
    rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
      simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
    all_goals
      rcases (by
        simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
          using h_shape) with
        ⟨h_phase, x, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
      have h_stAR_inl : ∃ yR : F, sR.stA = (.recvReady yR : CKAState F G) := by
        rcases h_stA with h_eq | h_dead | h_dead
        · exact ⟨y, by rw [h_eq, h_stAH]⟩
        · rcases h_dead with ⟨_, _, h_stAR, _⟩
          exact ⟨0, h_stAR⟩
        · rcases h_dead with ⟨_, _, h_stAR, _⟩
          exact ⟨0, h_stAR⟩
      rcases h_stAR_inl with ⟨yR, h_stAR⟩
      have h_rhoBR : sR.rhoB = some (x • gen) := by
        rw [h_rhoB, h_rhoBH]
      have h_keyBR : sR.keyB = some (x • (y • gen)) := by
        rw [h_keyB, h_keyBH]
      let cR : Bool :=
        sR.correct && (sR.keyB == some (yR • (x • gen)))
      let cH : Bool :=
        sH.correct && (sH.keyB == some (y • (x • gen)))
      have h_runR :
          (oracleRecvA (ddhCKA F G gen) ()).run sR =
            (pure ((), { sR with
              tA := sR.tA + 1, stA := .sendReady (x • gen),
              rhoB := none, keyB := none, correct := cR,
              lastAction := some .recvA }) :
              ProbComp (Unit × GameState (CKAState F G) G G)) := by
        unfold oracleRecvA
        rw [StateT.run_get_bind]
        simp only [h_v, ↓reduceIte, h_rhoBR, ddhCKA, bind_pure_comp, h_stAR, recv, h_keyBR,
            Option.some_beq_some, StateT.run_set, cR]
      have h_runH :
          (oracleRecvA (ddhCKA F G gen) ()).run sH =
            (pure ((), { sH with
              tA := sH.tA + 1, stA := .sendReady (x • gen),
              rhoB := none, keyB := none, correct := cH,
              lastAction := some .recvA }) :
              ProbComp (Unit × GameState (CKAState F G) G G)) := by
        unfold oracleRecvA
        rw [StateT.run_get_bind]
        simp only [validStep, h_lastH, ↓reduceIte, h_rhoBH, ddhCKA, bind_pure_comp, h_stAH, recv,
            h_keyBH, Option.some_beq_some, StateT.run_set, cH]
      refine relTriple_of_eq_pure_pure
        (oa := (oracleRecvA (ddhCKA F G gen) ()).run sR)
        (ob := (oracleRecvA (ddhCKA F G gen) ()).run sH)
        (R := fun pR pH =>
          pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
        (a := ((), { sR with
          tA := sR.tA + 1, stA := .sendReady (x • gen),
          rhoB := none, keyB := none, correct := cR,
          lastAction := some .recvA }))
        (b := ((), { sH with
          tA := sH.tA + 1, stA := .sendReady (x • gen),
          rhoB := none, keyB := none, correct := cH,
          lastAction := some .recvA }))
        h_runR h_runH ?_
      exact ⟨rfl, reductionHonestRel_after_recvA (gen := gen) gp a b x cR cH
        sR sH h_phase h_stBH h_rhoAH h_keyAH h_tA h_tB h_rhoA h_keyA
        h_stB
        (by
          intro h_cp h_tB_embed
          exact h_pendingB h_cp h_tB_embed (by rw [h_last, h_lastH]; simp only [reduceCtorEq,
              Option.some.injEq, or_self, or_false, or_true]))
        h_safeB⟩
  · exact relTriple_oracleRecvA_invalid_of_state_rel
      (gen := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendA` oracle case
when the query is the DDH embedding step. -/
private lemma reduction_honest_param_real_sendA_embed_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH)
    (h_v : validStep sR.lastAction CKAAction.sendA = true)
    (h_embed :
      ((gp.challengedParty == CKAParty.B) &&
        isOtherSendBeforeChall gp { sR with tA := sR.tA + 1 }) = true) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendA).run sR)
      ((honestImplParamReal gp gen a b OSendA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  have h_vH : validStep sH.lastAction CKAAction.sendA = true := by
    rw [← h_last]
    exact h_v
  rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
  all_goals
    rcases (by
      simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
        using h_shape) with
      ⟨h_phase, x, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
    have h_stAR : sR.stA = (.sendReady (x • gen) : CKAState F G) := by
      rcases h_stA with h_eq | h_dead | h_dead
      · rw [h_eq, h_stAH]
      · rcases h_dead with ⟨_, _, _, h_stAH_dead⟩
        rw [h_stAH] at h_stAH_dead
        cases h_stAH_dead
      · rcases h_dead with ⟨_, _, _, h_stAH_dead⟩
        rw [h_stAH] at h_stAH_dead
        cases h_stAH_dead
    have h_key_eq : x • (a • gen) = a • (x • gen) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h_cpB : gp.challengedParty = CKAParty.B := by
      cases h_party : gp.challengedParty <;> simp only [h_party, Bool.and_eq_true, beq_iff_eq,
          reduceCtorEq, false_and, BEq.rfl, Bool.true_and] at h_embed ⊢
    have h_other :
        isOtherSendBeforeChall gp {sR with tA := sR.tA + 1} = true := by
      simpa only [h_cpB, BEq.rfl, Bool.true_and] using h_embed
    have h_tA_embed : sR.tA + 1 = gp.challengeEpoch - 1 := by
      simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cpB,
          beq_iff_eq] using h_other
    have h_tA_embedH : sH.tA + 1 = gp.challengeEpoch - 1 := by
      omega
    have h_stBR : sR.stB = (.recvReady x : CKAState F G) := by
      rcases h_stB with h_eq | h_dead | h_dead
      · rw [h_eq, h_stBH]
      · rcases h_dead with ⟨h_cpA, _, _, _⟩
        simp only [h_cpB, reduceCtorEq] at h_cpA
      · rcases h_dead with ⟨_, h_tB_dead, _, h_stBH_dead⟩
        have h_phaseR : sR.tA = sR.tB := by omega
        omega
    have h_runR :
        (reductionSendA (F := F) gp gen (a • gen) ()).run sR =
          (pure (some (a • gen, x • (a • gen)),
            { sR with
              tA := sR.tA + 1, stA := (.recvReady 0 : CKAState F G),
              rhoA := some (a • gen), keyA := some (x • (a • gen)),
              lastAction := some .sendA }) :
            ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
      unfold reductionSendA
      rw [StateT.run_get_bind]
      simp only [h_v, ↓reduceIte, h_cpB, BEq.rfl, isOtherSendBeforeChall, GameState.tP,
          CKAParty.other, h_tA_embed, Bool.and_self, h_stBR, bind_pure_comp, StateT.run_map,
          StateT.run_set, map_pure]
    have h_predH :
        (validStep sH.lastAction CKAAction.sendA &&
          (gp.challengedParty == CKAParty.B) &&
          isOtherSendBeforeChall gp {sH with tA := sH.tA + 1}) = true := by
      simp only [validStep, h_lastH, h_cpB, BEq.rfl, Bool.and_self, isOtherSendBeforeChall,
          GameState.tP, CKAParty.other, h_tA_embedH]
    have h_runH :
        (honestSendAparam (F := F) gp gen a ()).run sH =
          (pure (some (a • gen, a • (x • gen)),
            { sH with
              tA := sH.tA + 1, stA := (.recvReady a : CKAState F G),
              rhoA := some (a • gen), keyA := some (a • (x • gen)),
              lastAction := some .sendA }) :
            ProbComp (Option (G × G) × GameState (CKAState F G) G G)) := by
      unfold honestSendAparam
      rw [StateT.run_get_bind]
      simp only [validStep, h_lastH, h_cpB, BEq.rfl, Bool.and_self, isOtherSendBeforeChall,
          GameState.tP, CKAParty.other, h_tA_embedH, ↓reduceIte, h_stAH, bind_pure_comp,
          StateT.run_map, StateT.run_set, map_pure]
    refine relTriple_of_eq_pure_pure
      (oa := (reductionSendA (F := F) gp gen (a • gen) ()).run sR)
      (ob := (honestSendAparam (F := F) gp gen a ()).run sH)
      (R := fun pR pH =>
        pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
      (a := (some (a • gen, x • (a • gen)),
        { sR with
          tA := sR.tA + 1, stA := (.recvReady 0 : CKAState F G),
          rhoA := some (a • gen), keyA := some (x • (a • gen)),
          lastAction := some .sendA }))
      (b := (some (a • gen, a • (x • gen)),
        { sH with
          tA := sH.tA + 1, stA := (.recvReady a : CKAState F G),
          rhoA := some (a • gen), keyA := some (a • (x • gen)),
          lastAction := some .sendA }))
      h_runR h_runH ?_
    refine ⟨by simp only [h_key_eq], ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, x, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase
      · rfl
      · simpa only using h_stBH
      · rfl
      · simpa only using h_rhoBH
      · simp only
      · simpa only using h_keyBH
    · simp only [h_tA]
    · simp only [h_tB]
    · rfl
    · rfl
    · simp only [h_rhoB]
    · simp only [h_key_eq]
    · simp only [h_keyB]
    · intro h
      simp only [reduceCtorEq] at h
    · exact Or.inr (Or.inl ⟨h_cpB, h_tA_embed, rfl, rfl⟩)
    · simp only [h_stB]
    · intro _h_cp _h_tA h_last_post
      exact ⟨rfl, rfl⟩
    · intro h_cpA _h_tB h_last_post
      simp only [reduceCtorEq, Option.some.injEq, or_self] at h_last_post
    · intro hsafe
      exfalso
      simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, add_le_add_iff_right, Bool.or_eq_true,
          decide_eq_true_eq] at hsafe
      omega
    · intro hsafe
      exfalso
      simp only [allowCorrPCS, hΔPCS, allowCorrFS, hΔFS, Order.add_one_le_iff, Bool.or_eq_true,
          decide_eq_true_eq] at hsafe
      omega

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendA` oracle case
when the query is valid and samples a fresh exponent. -/
private lemma reduction_honest_param_real_sendA_sample_rel
    (gp : GameParams)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH)
    (h_v : validStep sR.lastAction CKAAction.sendA = true)
    (h_embed :
      ¬((gp.challengedParty == CKAParty.B) &&
        isOtherSendBeforeChall gp { sR with tA := sR.tA + 1 }) = true) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendA).run sR)
      ((honestImplParamReal gp gen a b OSendA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  have h_vH : validStep sH.lastAction CKAAction.sendA = true := by
    rw [← h_last]
    exact h_v
  rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
  all_goals
    rcases (by
      simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
        using h_shape) with
      ⟨h_phase, x, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
    have h_stAR : sR.stA = (.sendReady (x • gen) : CKAState F G) := by
      rcases h_stA with h_eq | h_dead | h_dead
      · rw [h_eq, h_stAH]
      · rcases h_dead with ⟨_, _, _, h_stAH_dead⟩
        rw [h_stAH] at h_stAH_dead
        cases h_stAH_dead
      · rcases h_dead with ⟨_, _, _, h_stAH_dead⟩
        rw [h_stAH] at h_stAH_dead
        cases h_stAH_dead
    have h_key_eq : x • (a • gen) = a • (x • gen) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h_embed_false :
        ((gp.challengedParty == CKAParty.B) &&
          isOtherSendBeforeChall gp {sR with tA := sR.tA + 1}) = false :=
      Bool.eq_false_iff.mpr h_embed
    have h_predH :
        (validStep sH.lastAction CKAAction.sendA &&
          (gp.challengedParty == CKAParty.B) &&
          isOtherSendBeforeChall gp {sH with tA := sH.tA + 1}) = false := by
      cases h_party : gp.challengedParty
      · simp only [validStep, h_lastH, Bool.true_and, Bool.and_eq_false_imp, beq_iff_eq,
          reduceCtorEq, IsEmpty.forall_iff]
      · have h_otherR_false :
            isOtherSendBeforeChall gp {sR with tA := sR.tA + 1} = false := by
          have h_embed_false' := h_embed_false
          simp only [h_party] at h_embed_false'
          exact h_embed_false'
        have h_tA_not : ¬ sR.tA + 1 = gp.challengeEpoch - 1 := by
          simpa only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party,
              beq_eq_false_iff_ne, ne_eq]
            using h_otherR_false
        have h_otherH_false :
            isOtherSendBeforeChall gp {sH with tA := sH.tA + 1} = false := by
          apply Bool.eq_false_iff.mpr
          intro h_otherH_true
          apply h_tA_not
          simpa only [h_tA, isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party,
              beq_iff_eq]
            using h_otherH_true
        simpa only [validStep, h_lastH, BEq.rfl, Bool.and_self, isOtherSendBeforeChall,
            GameState.tP, CKAParty.other, h_party, Bool.true_and, beq_eq_false_iff_ne,
            ne_eq] using h_otherH_false
    have h_runR :
        (reductionSendA (F := F) gp gen (a • gen) ()).run sR =
          ((fun y =>
            (some (y • gen, y • (x • gen)),
              { sR with
                tA := sR.tA + 1, stA := (.recvReady y : CKAState F G),
                rhoA := some (y • gen), keyA := some (y • (x • gen)),
                lastAction := some .sendA })) <$> ($ᵗ F : ProbComp F)) := by
      unfold reductionSendA
      rw [StateT.run_get_bind]
      cases h_party : gp.challengedParty
      · simp only [h_v, ↓reduceIte, isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_party,
          Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, send, h_stAR, bind_pure_comp,
          liftM_map, bind_map_left, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_map, StateT.run_set, map_pure, Functor.map_map]
      · simp only [h_party, BEq.rfl, isOtherSendBeforeChall, GameState.tP, CKAParty.other,
          Bool.true_and, beq_eq_false_iff_ne, ne_eq, h_v, ↓reduceIte, beq_iff_eq, bind_pure_comp,
          send, h_stAR, liftM_map, bind_map_left] at h_embed_false ⊢
        simp only [h_embed_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
            bind_pure_comp, StateT.run_map, StateT.run_set, map_pure, Functor.map_map]
    have h_runH :
        (honestSendAparam (F := F) gp gen a ()).run sH =
          ((fun y =>
            (some (y • gen, y • (x • gen)),
              { sH with
                tA := sH.tA + 1, stA := (.recvReady y : CKAState F G),
                rhoA := some (y • gen), keyA := some (y • (x • gen)),
                lastAction := some .sendA })) <$> ($ᵗ F : ProbComp F)) := by
      rw [honestSendA_param_run_eq_when_pred_false (gen := gen) gp a sH h_predH]
      unfold oracleSendA
      rw [StateT.run_get_bind]
      simp only [validStep, h_lastH, ↓reduceIte, ddhCKA, bind_pure_comp, h_stAH, send, liftM_map,
          bind_map_left, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map,
          StateT.run_set, map_pure, Functor.map_map]
    refine relTriple_of_eq_map_map h_runR h_runH fun yR => ?_
    refine ⟨rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, x, yR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase
      · rfl
      · simpa only using h_stBH
      · rfl
      · simpa only using h_rhoBH
      · rfl
      · simpa only using h_keyBH
    · simp only [h_tA]
    · simp only [h_tB]
    · rfl
    · rfl
    · simp only [h_rhoB]
    · rfl
    · simp only [h_keyB]
    · intro h
      simp only [reduceCtorEq] at h
    · exact Or.inl rfl
    · simp only [h_stB]
    · intro h_cpB h_tA_embed _h_last_post
      exfalso
      apply h_embed
      simp only [h_cpB, BEq.rfl, isOtherSendBeforeChall, GameState.tP, CKAParty.other,
          Bool.true_and, beq_iff_eq]
      simpa only using h_tA_embed
    · intro h_cpA _h_tB h_last_post
      simp only [reduceCtorEq, Option.some.injEq, or_self] at h_last_post
    · intro _hsafe
      rfl
    · intro hsafe
      apply h_safeB
      by_cases h_allow_post :
          allowCorrPCS gp
            ({ sR with
              tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
              rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
              lastAction := some .sendA } :
              GameState (CKAState F G) G G) = true
      · have h_allow_succ :
            allowCorrPCS gp {sR with tA := sR.tA + 1} = true := by
          simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
        have h_allow_pre := allowCorr_of_allowCorr_tA_succ gp sR h_allow_succ
        simp only [h_allow_pre, Bool.true_or]
      · have h_allow_post_false :
            allowCorrPCS gp
              ({ sR with
                tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
                rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
                lastAction := some .sendA } :
                GameState (CKAState F G) G G) = false :=
          Bool.eq_false_iff.mpr h_allow_post
        have h_finished_post :
            allowCorrFS gp
              ({ sR with
                tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
                rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
                lastAction := some .sendA } :
                GameState (CKAState F G) G G) .B = true := by
          simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using hsafe
        have h_finished_pre : allowCorrFS gp sR .B = true := by
          simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
        simp only [h_finished_pre, Bool.or_true]

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendA` oracle case. -/
private lemma reduction_honest_param_real_sendA_rel
    (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendA).run sR)
      ((honestImplParamReal gp gen a b OSendA).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  by_cases h_v : validStep sR.lastAction CKAAction.sendA = true
  · by_cases h_embed :
        ((gp.challengedParty == CKAParty.B) &&
          isOtherSendBeforeChall gp {sR with tA := sR.tA + 1}) = true
    · exact reduction_honest_param_real_sendA_embed_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self h_v h_embed
    · exact reduction_honest_param_real_sendA_sample_rel
        (gen := gen) gp a b sR sH hrel_self h_v h_embed
  · simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr]
    exact relTriple_reductionSendA_invalid_of_state_rel
      (gp := gp) (gen := gen) (a := a)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendArleak` oracle case. -/
private lemma reduction_honest_param_real_sendArleak_rel
    (gp : GameParams) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendArleak).run sR)
      ((honestImplParamReal gp gen a b OSendArleak).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr]
  by_cases h_v : validStep sR.lastAction CKAAction.sendA = true
  · have h_vH : validStep sH.lastAction CKAAction.sendA = true := by
      rw [← h_last]
      exact h_v
    by_cases h_allow : allowCorrPCS gp {sR with tA := sR.tA + 1} = true
    · have h_allowH : allowCorrPCS gp {sH with tA := sH.tA + 1} = true := by
        simpa only [allowCorrPCS, decide_eq_true_eq, h_tA, h_tB] using h_allow
      have h_allow_pre := allowCorr_of_allowCorr_tA_succ gp sR h_allow
      have h_stA_eq : sR.stA = sH.stA := h_safeA (by simp only [h_allow_pre, Bool.true_or])
      rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
        simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
      all_goals
        rcases (by
          simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
            using h_shape) with
          ⟨h_phase, x, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
        have h_stAR : sR.stA = (.sendReady (x • gen) : CKAState F G) := by
          rw [h_stA_eq, h_stAH]
        have h_allowR' :
            allowCorrPCS gp {sR with
              tA := sR.tA + 1, stA := (.sendReady (x • gen) : CKAState F G)} = true := by
          simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow
        have h_allowH' :
            allowCorrPCS gp {sH with
              tA := sH.tA + 1, stA := (.sendReady (x • gen) : CKAState F G)} = true := by
          simpa only [allowCorrPCS, decide_eq_true_eq] using h_allowH
        have h_runR :
            (oracleSendArleak gp (ddhCKA F G gen) ()).run sR =
              ((fun y =>
                (some (y • gen, y • (x • gen), y),
                  { sR with
                    tA := sR.tA + 1, stA := (.recvReady y : CKAState F G),
                    rhoA := some (y • gen), keyA := some (y • (x • gen)),
                    lastAction := some .sendA })) <$> ($ᵗ F : ProbComp F)) := by
          unfold oracleSendArleak
          rw [StateT.run_get_bind]
          rw [ite_eq_left h_v]
          rw [ite_eq_left h_allow]
          simp only [ddhCKA, bind_pure_comp, h_stAR, sendRleak, liftM_map, bind_map_left,
              StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
              map_pure, Functor.map_map]
        have h_runH :
            (oracleSendArleak gp (ddhCKA F G gen) ()).run sH =
              ((fun y =>
                (some (y • gen, y • (x • gen), y),
                  { sH with
                    tA := sH.tA + 1, stA := (.recvReady y : CKAState F G),
                    rhoA := some (y • gen), keyA := some (y • (x • gen)),
                    lastAction := some .sendA })) <$> ($ᵗ F : ProbComp F)) := by
          unfold oracleSendArleak
          rw [StateT.run_get_bind]
          rw [ite_eq_left (by simp only [validStep, h_lastH])]
          rw [ite_eq_left h_allowH]
          simp only [ddhCKA, bind_pure_comp, h_stAH, sendRleak, liftM_map, bind_map_left,
              StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
              map_pure, Functor.map_map]
        refine relTriple_of_eq_map_map h_runR h_runH fun yR => ?_
        refine ⟨rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, x, yR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase
          · rfl
          · simpa only using h_stBH
          · rfl
          · simpa only using h_rhoBH
          · rfl
          · simpa only using h_keyBH
        · simp only [h_tA]
        · simp only [h_tB]
        · rfl
        · rfl
        · simp only [h_rhoB]
        · rfl
        · simp only [h_keyB]
        · intro h
          simp only [reduceCtorEq] at h
        · exact Or.inl rfl
        · simp only [h_stB]
        · intro _h_cp h_tA_embed _h_last_post
          exfalso
          simp only at h_tA_embed
          have h_le_max : max (sR.tA + 1) sR.tB + gp.ΔPCS ≤ gp.challengeEpoch := by
            simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow
          have h_le_tA : sR.tA + 1 + gp.ΔPCS ≤ gp.challengeEpoch :=
            le_trans (Nat.add_le_add_right (le_max_left (sR.tA + 1) sR.tB) gp.ΔPCS)
              h_le_max
          simp only [hΔPCS] at h_le_tA
          omega
        · intro _h_cp _h_tB h_last_post
          simp only [reduceCtorEq, Option.some.injEq, or_self] at h_last_post
        · intro _hsafe
          rfl
        · intro hsafe
          apply h_safeB
          by_cases h_allow_post :
              allowCorrPCS gp
                ({ sR with
                  tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
                  rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
                  lastAction := some .sendA } :
                  GameState (CKAState F G) G G) = true
          · have h_allow_succ :
                allowCorrPCS gp {sR with tA := sR.tA + 1} = true := by
              simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
            have h_allow_pre := allowCorr_of_allowCorr_tA_succ gp sR h_allow_succ
            simp only [h_allow_pre, Bool.true_or]
          · have h_allow_post_false :
                allowCorrPCS gp
                  ({ sR with
                    tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
                    rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
                    lastAction := some .sendA } :
                    GameState (CKAState F G) G G) = false :=
              Bool.eq_false_iff.mpr h_allow_post
            have h_finished_post :
                allowCorrFS gp
                  ({ sR with
                    tA := sR.tA + 1, stA := (.recvReady yR : CKAState F G),
                    rhoA := some (yR • gen), keyA := some (yR • (x • gen)),
                    lastAction := some .sendA } :
                    GameState (CKAState F G) G G) .B = true := by
              simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using hsafe
            have h_finished_pre : allowCorrFS gp sR .B = true := by
              simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
            simp only [h_finished_pre, Bool.or_true]
    · have h_allowR : allowCorrPCS gp {sR with tA := sR.tA + 1} = false :=
        Bool.eq_false_iff.mpr h_allow
      have h_allowH : allowCorrPCS gp {sH with tA := sH.tA + 1} = false := by
        simpa only [allowCorrPCS, decide_eq_false_iff_not, not_le, h_tA, h_tB] using h_allowR
      have h_runR :
          (oracleSendArleak gp (ddhCKA F G gen) ()).run sR =
            (pure (none, sR) :
              ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
        unfold oracleSendArleak
        rw [StateT.run_get_bind]
        simp only [h_v, ↓reduceIte, h_allowR, Bool.false_eq_true, StateT.run_pure]
      have h_runH :
          (oracleSendArleak gp (ddhCKA F G gen) ()).run sH =
            (pure (none, sH) :
              ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
        unfold oracleSendArleak
        rw [StateT.run_get_bind]
        simp only [h_vH, ↓reduceIte, h_allowH, Bool.false_eq_true, StateT.run_pure]
      refine relTriple_of_eq_pure_pure
        (R := fun pR pH =>
          pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
        (a := (none, sR)) (b := (none, sH)) h_runR h_runH ⟨rfl, hrel_self⟩
  · exact relTriple_oracleSendA_rleak_invalid_of_state_rel
      (gp := gp) (gen := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation for the real-branch `sendBrleak` oracle case. -/
private lemma reduction_honest_param_real_sendBrleak_rel
    (gp : GameParams) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) OSendBrleak).run sR)
      ((honestImplParamReal gp gen a b OSendBrleak).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  simp only [reductionOracleImpl, honestImplParamReal, QueryImpl.add_apply_inr]
  by_cases h_v : validStep sR.lastAction CKAAction.sendB = true
  · have h_vH : validStep sH.lastAction CKAAction.sendB = true := by
      rw [← h_last]
      exact h_v
    by_cases h_allow : allowCorrPCS gp {sR with tB := sR.tB + 1} = true
    · have h_allowH : allowCorrPCS gp {sH with tB := sH.tB + 1} = true := by
        simpa only [allowCorrPCS, decide_eq_true_eq, h_tA, h_tB] using h_allow
      have h_allow_pre := allowCorr_of_allowCorr_tB_succ gp sR h_allow
      have h_stB_eq : sR.stB = sH.stB := h_safeB (by simp only [h_allow_pre, Bool.true_or])
      rcases h_lastH : sH.lastAction with _ | (_ | _ | _ | _ | _ | _) <;>
        simp only [validStep, h_lastH, Bool.false_eq_true] at h_vH
      rcases (by
        simpa only [reachableShape, epochCounterInv, h_lastH, stateShapeInv]
          using h_shape) with
        ⟨h_phase, y, h_stAH, h_stBH, h_rhoAH, h_rhoBH, h_keyAH, h_keyBH⟩
      have h_stBR : sR.stB = (.sendReady (y • gen) : CKAState F G) := by
        rw [h_stB_eq, h_stBH]
      have h_runR :
          (oracleSendBrleak gp (ddhCKA F G gen) ()).run sR =
            ((fun x =>
              (some (x • gen, x • (y • gen), x),
                { sR with
                  tB := sR.tB + 1, stB := (.recvReady x : CKAState F G),
                  rhoB := some (x • gen), keyB := some (x • (y • gen)),
                  lastAction := some .sendB })) <$> ($ᵗ F : ProbComp F)) := by
        unfold oracleSendBrleak
        rw [StateT.run_get_bind]
        rw [ite_eq_left h_v]
        rw [ite_eq_left h_allow]
        simp only [ddhCKA, bind_pure_comp, h_stBR, sendRleak, liftM_map, bind_map_left,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
            map_pure, Functor.map_map]
      have h_runH :
          (oracleSendBrleak gp (ddhCKA F G gen) ()).run sH =
            ((fun x =>
              (some (x • gen, x • (y • gen), x),
                { sH with
                  tB := sH.tB + 1, stB := (.recvReady x : CKAState F G),
                  rhoB := some (x • gen), keyB := some (x • (y • gen)),
                  lastAction := some .sendB })) <$> ($ᵗ F : ProbComp F)) := by
        unfold oracleSendBrleak
        rw [StateT.run_get_bind]
        rw [ite_eq_left (by simp only [validStep, h_lastH])]
        rw [ite_eq_left h_allowH]
        simp only [ddhCKA, bind_pure_comp, h_stBH, sendRleak, liftM_map, bind_map_left,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set,
            map_pure, Functor.map_map]
      refine relTriple_of_eq_map_map h_runR h_runH fun xR => ?_
      refine ⟨rfl, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, xR, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [epochCounterInv, Nat.add_right_cancel_iff] using h_phase.symm
        · simpa only using h_stAH
        · rfl
        · simpa only using h_rhoAH
        · rfl
        · simpa only using h_keyAH
        · rfl
      · simp only [h_tA]
      · simp only [h_tB]
      · rfl
      · simp only [h_rhoA]
      · rfl
      · simp only [h_keyA]
      · rfl
      · intro h
        simp only [reduceCtorEq] at h
      · simp only [h_stA]
      · exact Or.inl rfl
      · intro _h_cp _h_tA h_last_post
        simp only [Option.some.injEq, reduceCtorEq, or_self] at h_last_post
      · intro _h_cp h_tB_embed _h_last_post
        exfalso
        simp only at h_tB_embed
        have h_le_max : max sR.tA (sR.tB + 1) + gp.ΔPCS ≤ gp.challengeEpoch := by
          simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow
        have h_le_tB : sR.tB + 1 + gp.ΔPCS ≤ gp.challengeEpoch :=
          le_trans (Nat.add_le_add_right (le_max_right sR.tA (sR.tB + 1)) gp.ΔPCS)
            h_le_max
        simp only [hΔPCS] at h_le_tB
        omega
      · intro hsafe
        apply h_safeA
        by_cases h_allow_post :
            allowCorrPCS gp
              ({ sR with
                tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
                rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
                lastAction := some .sendB } :
                GameState (CKAState F G) G G) = true
        · have h_allow_succ :
              allowCorrPCS gp {sR with tB := sR.tB + 1} = true := by
            simpa only [allowCorrPCS, decide_eq_true_eq] using h_allow_post
          have h_allow_pre := allowCorr_of_allowCorr_tB_succ gp sR h_allow_succ
          simp only [h_allow_pre, Bool.true_or]
        · have h_allow_post_false :
              allowCorrPCS gp
                ({ sR with
                  tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
                  rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
                  lastAction := some .sendB } :
                  GameState (CKAState F G) G G) = false :=
            Bool.eq_false_iff.mpr h_allow_post
          have h_finished_post :
              allowCorrFS gp
                ({ sR with
                  tB := sR.tB + 1, stB := (.recvReady xR : CKAState F G),
                  rhoB := some (xR • gen), keyB := some (xR • (y • gen)),
                  lastAction := some .sendB } :
                  GameState (CKAState F G) G G) .A = true := by
            simpa only [decide_eq_true_eq, h_allow_post_false, Bool.false_or] using hsafe
          have h_finished_pre : allowCorrFS gp sR .A = true := by
            simpa only [allowCorrFS, decide_eq_true_eq] using h_finished_post
          simp only [h_finished_pre, Bool.or_true]
      · intro _hsafe
        rfl
    · have h_allowR : allowCorrPCS gp {sR with tB := sR.tB + 1} = false :=
        Bool.eq_false_iff.mpr h_allow
      have h_allowH : allowCorrPCS gp {sH with tB := sH.tB + 1} = false := by
        simpa only [allowCorrPCS, decide_eq_false_iff_not, not_le, h_tA, h_tB] using h_allowR
      have h_runR :
          (oracleSendBrleak gp (ddhCKA F G gen) ()).run sR =
            (pure (none, sR) :
              ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
        unfold oracleSendBrleak
        rw [StateT.run_get_bind]
        simp only [h_v, ↓reduceIte, h_allowR, Bool.false_eq_true, StateT.run_pure]
      have h_runH :
          (oracleSendBrleak gp (ddhCKA F G gen) ()).run sH =
            (pure (none, sH) :
              ProbComp (Option (G × G × F) × GameState (CKAState F G) G G)) := by
        unfold oracleSendBrleak
        rw [StateT.run_get_bind]
        simp only [h_vH, ↓reduceIte, h_allowH, Bool.false_eq_true, StateT.run_pure]
      refine relTriple_of_eq_pure_pure
        (R := fun pR pH =>
          pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2)
        (a := (none, sR)) (b := (none, sH)) h_runR h_runH ⟨rfl, hrel_self⟩
  · exact relTriple_oracleSendB_rleak_invalid_of_state_rel
      (gp := gp) (gen := gen)
      (R := fun sR sH => reductionHonestRel gp gen a b sR sH)
      (sL := sR) (sR := sH) h_last h_v hrel_self

omit [Inhabited F] [Fintype G] in
/-- Per-query preservation of the real-branch relation `reductionHonestRel`. -/
lemma reduction_honest_param_real_step_rel
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
    (a b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (sR sH : GameState (CKAState F G) G G)
    (hrel : reductionHonestRel gp gen a b sR sH) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen) t).run sR)
      ((honestImplParamReal gp gen a b t).run sH)
      (fun pR pH => pR.1 = pH.1 ∧ reductionHonestRel gp gen a b pR.2 pH.2) := by
  rcases hrel with
    ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
      h_none, h_stA, h_stB, h_pendingA,
      h_pendingB, h_safeA, h_safeB⟩
  have hrel_self : reductionHonestRel gp gen a b sR sH := by
    exact
      ⟨h_shape, h_tA, h_tB, h_last, h_rhoA, h_rhoB, h_keyA, h_keyB,
        h_none, h_stA, h_stB, h_pendingA,
        h_pendingB, h_safeA, h_safeB⟩
  match t with
  | OCorruptB =>
      exact reduction_honest_param_real_corruptB_rel
        (gen := gen) gp a b sR sH h_tA h_tB h_safeB hrel_self
  | OCorruptA =>
      exact reduction_honest_param_real_corruptA_rel
        (gen := gen) gp a b sR sH h_tA h_tB h_safeA hrel_self
  | OChallB =>
      exact reduction_honest_param_real_challB_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self
  | OChallA =>
      exact reduction_honest_param_real_challA_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self
  | ORecvB =>
      exact reduction_honest_param_real_recvB_rel
        (gen := gen) gp a b sR sH hrel_self
  | OSendB =>
      exact reduction_honest_param_real_sendB_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self
  | ORecvA =>
      exact reduction_honest_param_real_recvA_rel
        (gen := gen) gp a b sR sH hrel_self
  | OSendA =>
      exact reduction_honest_param_real_sendA_rel
        (gen := gen) gp hΔFS hΔPCS a b sR sH hrel_self
  | OSendArleak =>
      exact reduction_honest_param_real_sendArleak_rel
        (gen := gen) gp hΔPCS a b sR sH hrel_self
  | OSendBrleak =>
      exact reduction_honest_param_real_sendBrleak_rel
        (gen := gen) gp hΔPCS a b sR sH hrel_self
  | OUnif n =>
      exact reduction_honest_param_real_unif_rel
        (gen := gen) gp a b n sR sH hrel_self

omit [Inhabited F] [Fintype G] in
/-- Let `ΔFS = 1`, `ΔPCS = 2`, and let the challenge not be A's at epoch 1. Then for fixed
`x₀`, `a`, `b`, the reduction with DDH inputs `(a • gen, b • gen, (a * b) • gen)` and
`honestImplParamReal gp gen a b` give the same output distribution from the initial state
determined by `x₀`. -/
lemma evalDistEq_reduction_honest_param_real
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
  (h_general_case : ¬ (gp.challengeEpoch = 1 ∧ gp.challengedParty = .A))
    (x₀ a b : F)
    (adversary : OracleComp (ckaSecuritySpec (CKAState F G) G G F) Bool) :
    ((simulateQ
        (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen))
        adversary).run'
      (initGameState
        (CKAState.sendReady (x₀ • gen) : CKAState F G)
        (CKAState.recvReady x₀ : CKAState F G))) =ᵈ
    ((simulateQ (honestImplParamReal gp gen a b) adversary).run'
      (initGameState
        (CKAState.sendReady (x₀ • gen) : CKAState F G)
        (CKAState.recvReady x₀ : CKAState F G))) := by
  refine OracleComp.ProgramLogic.Relational.evalDistEq_of_relTriple_eqRel
    (OracleComp.ProgramLogic.Relational.relTriple_simulateQ_run' _ _
      (reductionHonestRel gp gen a b) _ ?_ _ _ ?_)
  · intro t sR sH hrel
    exact reduction_honest_param_real_step_rel
      (gen := gen) gp hΔFS hΔPCS a b t sR sH hrel
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rfl
      · exact ⟨x₀, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro _
      exact ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · intro _ _ h_last
      rcases h_last with h_last | h_last | h_last <;> cases h_last
    · intro h_cp h_tB _h_last
      have h_challengeEpoch : gp.challengeEpoch = 1 := by
        simpa only [initGameState, zero_add] using h_tB.symm
      exact False.elim (h_general_case ⟨h_challengeEpoch, h_cp⟩)
    · intro _
      rfl
    · intro _
      rfl


omit [Inhabited F] [Fintype G] in
/-- **Reduction–honest bridge.**

For any adversary, the lazy reduction simulation is equal in distribution
to the honest CKA simulation. This is the whole-adversary form of the
real-branch reduction/honest equivalence. -/
lemma evalDistEq_eager_reduction_lazy
  (gp : GameParams) (hΔFS : gp.ΔFS = 1) (hΔPCS : gp.ΔPCS = 2)
  (h_general_case : ¬ (gp.challengeEpoch = 1 ∧ gp.challengedParty = .A))
    (x₀ : F)
    (adversary : OracleComp (ckaSecuritySpec (CKAState F G) G G F) Bool) :
    (do
      let a ← ($ᵗ F : ProbComp F)
      let b ← ($ᵗ F : ProbComp F)
      (simulateQ
          (reductionOracleImpl gp gen (a • gen) (b • gen) ((a * b) • gen)) adversary).run'
        (initGameState
          (CKAState.sendReady (x₀ • gen) : CKAState F G)
          (CKAState.recvReady x₀ : CKAState F G))) =ᵈ
    ((simulateQ (ckaSecurityImpl gp false (ddhCKA F G gen)) adversary).run'
      (initGameState
        (CKAState.sendReady (x₀ • gen) : CKAState F G)
        (CKAState.recvReady x₀ : CKAState F G))) := by
  let s₀ : GameState (CKAState F G) G G :=
    initGameState
      (CKAState.sendReady (x₀ • gen) : CKAState F G)
      (CKAState.recvReady x₀ : CKAState F G)
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b =>
    evalDistEq_reduction_honest_param_real
      (gen := gen) gp hΔFS hΔPCS h_general_case x₀ a b adversary).trans
    ((EvalDistEq.bind_bind_swap ($ᵗ F : ProbComp F) ($ᵗ F : ProbComp F)
      fun a b => (simulateQ (honestImplParamReal gp gen a b) adversary).run' s₀).trans ?_)
  exact evalDistEq_eager_honest_lazy (gen := gen) gp s₀ adversary


end Step2

end ddhCKA
