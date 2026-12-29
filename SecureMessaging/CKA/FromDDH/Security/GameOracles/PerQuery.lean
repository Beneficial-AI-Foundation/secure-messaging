/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.CKA.FromDDH.Security.GameOracles.Defs
public import ToVCVio.Control.StateT
public import SecureMessaging.CKA.FromDDH.Common
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# CKA from DDH — Game Oracles — Per-Query Reasoning

The ordinary CKA send/challenge oracles sample Diffie-Hellman scalars inside the
handler. The parameterized honest oracles make the relevant samples explicit:
`a` for the embedding send, `b` for the real challenge, and `gT` for the random
challenge output key. Away from those selected events, they agree with the
regular CKA oracle.

For each parameterized send/challenge query, the cases are:

* **off-party**: the query is for the branch not selected by
  `gp.challengedParty`;
* **off-event**: the branch matches, but the timing or previous-action guard is
  false;
* **active**: the selected send or challenge event fires, so the parameterized
  oracle actually uses its external parameter.

The lemmas below prove the corresponding dispatch equalities, active run
equations, post-event parameter independence facts, and state/counter
preservation facts used by the whole-adversary bridge.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal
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

/-! ### Off-party dispatch

Each `O_param` oracle, when the firing party of the oracle does not match
`challengedParty`, is pointwise equal to the regular CKA oracle. -/

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- When the challenged party is `A` (so `sendA` is not the embedding
side), `honestSendAparam` is pointwise equal to `oracleSendA (ddhCKA F G gen)`. -/
lemma honestSendA_param_run_eq_at_chal_A
    (gp : GameParams) (h_cp : gp.challengedParty = .A)
    (a : F) (s : GameState (CKAState F G) G G) :
    (honestSendAparam (F := F) gp gen a ()).run s =
    (oracleSendA (ddhCKA F G gen) ()).run s := by
  have h_beq : (gp.challengedParty == CKAParty.B) = false := by simp only [h_cp,
      beq_eq_false_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  simp only [StateT.run, honestSendAparam, h_beq, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, LawfulMonadStateOf.get_bind_const, QueryImpl.mk_apply]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Off-party dispatch: at `challengedParty = .B`, `honestSendBparam` is pointwise equal
to `oracleSendB (ddhCKA F G gen)`. -/
lemma honestSendB_param_run_eq_at_chal_B
    (gp : GameParams) (h_cp : gp.challengedParty = .B)
    (a : F) (s : GameState (CKAState F G) G G) :
    (honestSendBparam (F := F) gp gen a ()).run s =
    (oracleSendB (ddhCKA F G gen) ()).run s := by
  have h_beq : (gp.challengedParty == CKAParty.A) = false := by simp only [h_cp,
      beq_eq_false_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  simp only [StateT.run, honestSendBparam, h_beq, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, LawfulMonadStateOf.get_bind_const, QueryImpl.mk_apply]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Off-party dispatch: at `challengedParty = .B`, `honestChallAparam` is pointwise equal
to `oracleChallA gp (ddhCKA F G gen)`. -/
lemma honestChallA_param_run_eq_at_chal_B
    (gp : GameParams) (h_cp : gp.challengedParty = .B)
    (b : F) (s : GameState (CKAState F G) G G) :
    (honestChallAparam (F := F) gp gen b ()).run s =
  (oracleChallA gp false (ddhCKA F G gen) ()).run s := by
  have h_beq : (gp.challengedParty == CKAParty.A) = false := by simp only [h_cp,
      beq_eq_false_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  unfold honestChallAparam honestChallAparamMode
  simp only [h_beq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Off-party dispatch: at `challengedParty = .A`, `honestChallBparam` is pointwise equal
to `oracleChallB gp (ddhCKA F G gen)`. -/
lemma honestChallB_param_run_eq_at_chal_A
    (gp : GameParams) (h_cp : gp.challengedParty = .A)
    (b : F) (s : GameState (CKAState F G) G G) :
    (honestChallBparam (F := F) gp gen b ()).run s =
  (oracleChallB gp false (ddhCKA F G gen) ()).run s := by
  have h_beq : (gp.challengedParty == CKAParty.B) = false := by simp only [h_cp,
      beq_eq_false_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  unfold honestChallBparam honestChallBparamMode
  simp only [h_beq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-! ### Predicate-false dispatch (send oracles)

When the firing predicate (conjunction of valid-step + party match +
event-timing) is false at a query, the `O_param` `send` oracle reduces to the
regular CKA `send` oracle. The two `_param` `send` lemmas below cover both
parties; the analogous `chall` lemmas appear in the chall section. -/

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- **Generic predicate-false dispatch for `sendA`.**

Lazy `sendA` equals eager `oracleSendA` at any state where the
embedding-firing predicate is false. -/
lemma honestSendA_param_run_eq_when_pred_false
    (gp : GameParams) (a : F) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.sendA &&
               (gp.challengedParty == CKAParty.B) &&
               isOtherSendBeforeChall gp { s with tA := s.tA + 1 }) = false) :
    (honestSendAparam (F := F) gp gen a ()).run s =
    (oracleSendA (ddhCKA F G gen) ()).run s := by
  unfold honestSendAparam
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Symmetric: lazy `sendB` equals eager when the on-party (`challengedParty = .A`)
embedding predicate is false. -/
lemma honestSendB_param_run_eq_when_pred_false
    (gp : GameParams) (a : F) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.sendB &&
               (gp.challengedParty == CKAParty.A) &&
               isOtherSendBeforeChall gp { s with tB := s.tB + 1 }) = false) :
    (honestSendBparam (F := F) gp gen a ()).run s =
    (oracleSendB (ddhCKA F G gen) ()).run s := by
  unfold honestSendBparam
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

/-! ### Active-firing run equations (send oracles)

When the selected send event fires, `honestSend{A,B}_param` does not sample a
fresh scalar. It uses the external scalar `a` and reduces to a pure
answer/post-state pair. -/

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Active `sendA` run equation at `challengedParty = .B`.

If `sendA` is valid, the send-before-challenge guard holds after incrementing
`tA`, and `s.stA = .sendReady h`, then the handler returns
`some (a • gen, a • h)` and moves A to the corresponding receive-ready
post-state. -/
lemma honestSendA_param_run_eq_at_chal_B_inr
    (gp : GameParams) (h_cp : gp.challengedParty = .B)
    (a : F) (h : G) (s : GameState (CKAState F G) G G)
    (h_valid : validStep s.lastAction CKAAction.sendA = true)
    (h_other : isOtherSendBeforeChall gp { s with tA := s.tA + 1 } = true)
    (h_stA : s.stA = CKAState.sendReady h) :
    (honestSendAparam (F := F) gp gen a ()).run s =
      pure (some (a • gen, a • h),
        { s with
          stA := (.recvReady a : CKAState F G),
          rhoA := some (a • gen),
          keyA := some (a • h),
          lastAction := some .sendA,
          tA := s.tA + 1 }) := by
  have h_other' :
      isOtherSendBeforeChall gp { s with stA := CKAState.sendReady h, tA := s.tA + 1 } = true := by
    simpa only [h_stA] using h_other
  simp only [honestSendAparam, h_cp, BEq.rfl, Bool.and_true, Bool.and_eq_true, bind_pure_comp,
      QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind, h_valid, h_stA, h_other',
      and_self, ↓reduceIte, StateT.run_map, StateT.run_set, map_pure]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Active `sendB` run equation at `challengedParty = .A`.

If `sendB` is valid, the send-before-challenge guard holds after incrementing
`tB`, and `s.stB = .sendReady h`, then the handler returns
`some (a • gen, a • h)` and moves B to the corresponding receive-ready
post-state. -/
lemma honestSendB_param_run_eq_at_chal_A_inr
    (gp : GameParams) (h_cp : gp.challengedParty = .A)
    (a : F) (h : G) (s : GameState (CKAState F G) G G)
    (h_valid : validStep s.lastAction CKAAction.sendB = true)
    (h_other : isOtherSendBeforeChall gp { s with tB := s.tB + 1 } = true)
    (h_stB : s.stB = CKAState.sendReady h) :
    (honestSendBparam (F := F) gp gen a ()).run s =
      pure (some (a • gen, a • h),
        { s with
          stB := (.recvReady a : CKAState F G),
          rhoB := some (a • gen),
          keyB := some (a • h),
          lastAction := some .sendB,
          tB := s.tB + 1 }) := by
  have h_other' :
      isOtherSendBeforeChall gp { s with stB := CKAState.sendReady h, tB := s.tB + 1 } = true := by
    simpa only [h_stB] using h_other
  simp only [honestSendBparam, h_cp, BEq.rfl, Bool.and_true, Bool.and_eq_true, bind_pure_comp,
      QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind, h_valid, h_stB, h_other',
      and_self, ↓reduceIte, StateT.run_map, StateT.run_set, map_pure]

/-! ### Special-case impl-level independence (real branch)

When `challengeEpoch = 1` and `challengedParty = .A`, the embedding event
(`sendB` at `t* − 1 = 0`) is unreachable, so `honestImplParamReal` never
consumes `a`. The lemma below states `a`-independence of the full impl at
every state, with no state precondition. -/

omit [Inhabited F] [Fintype G] in
/-- In the special case `challengeEpoch = 1`, `challengedParty = A`, the output
of `honestImplParamReal` does not depend on the parameter `a` at any query. -/
lemma honestImpl_param_real_a_indep_special
    (gp : GameParams) (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (a₁ a₂ : F) :
    (honestImplParamReal gp gen a₁ b t).run s =
    (honestImplParamReal gp gen a₂ b t).run s := by
  rcases h_special_case with ⟨h_challengeEpoch, h_cp⟩
  match t with
  | OChallB =>
    simp only [honestImplParamReal, honestChallBparam, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    simp only [honestImplParamReal, honestChallAparam, honestChallAparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendB =>
    change (honestSendBparam gp gen a₁ ()).run s = (honestSendBparam gp gen a₂ ()).run s
    have h_pred_false :
        (validStep s.lastAction CKAAction.sendB &&
          (gp.challengedParty == CKAParty.A) &&
          isOtherSendBeforeChall gp { s with tB := s.tB + 1 }) = false := by
      have h_other_false :
          isOtherSendBeforeChall gp { s with tB := s.tB + 1 } = false := by
        simp only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cp, h_challengeEpoch,
            tsub_self, Nat.reduceBeqDiff]
      simp only [h_cp, BEq.rfl, Bool.and_true, h_other_false, Bool.and_false]
    rw [honestSendB_param_run_eq_when_pred_false (gen := gen) gp a₁ s h_pred_false,
      honestSendB_param_run_eq_when_pred_false (gen := gen) gp a₂ s h_pred_false]
  | OSendA =>
    simp only [honestImplParamReal, honestSendAparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

/-! ### Predicate-false dispatch (chall oracles, real and rand)

Counterpart of the `send`-side predicate-false section above: when the
challenge-firing predicate is false, each `O_param` `chall` oracle (in
both `_real` and `_rand` modes) reduces to the regular `oracleChall`. -/

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Lazy `challA` equals eager when the challenge-firing predicate is false. -/
lemma honestChallA_param_run_eq_when_pred_false
    (gp : GameParams) (b : F) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.challA &&
               (gp.challengedParty == CKAParty.A) &&
               isChallengeEpoch gp { s with tA := s.tA + 1 }) = false) :
    (honestChallAparam (F := F) gp gen b ()).run s =
    (oracleChallA gp false (ddhCKA F G gen) ()).run s := by
  unfold honestChallAparam honestChallAparamMode
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Lazy `challB` equals eager when the challenge-firing predicate is false. -/
lemma honestChallB_param_run_eq_when_pred_false
    (gp : GameParams) (b : F) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.challB &&
               (gp.challengedParty == CKAParty.B) &&
               isChallengeEpoch gp { s with tB := s.tB + 1 }) = false) :
    (honestChallBparam (F := F) gp gen b ()).run s =
    (oracleChallB gp false (ddhCKA F G gen) ()).run s := by
  unfold honestChallBparam honestChallBparamMode
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand lazy `challA` equals eager when the challenge-firing predicate is false. -/
lemma honestChallA_param_rand_run_eq_when_pred_false
    (gp : GameParams) (b : F) (gT : G) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.challA &&
               (gp.challengedParty == CKAParty.A) &&
               isChallengeEpoch gp { s with tA := s.tA + 1 }) = false) :
    (honestChallAparamRand (F := F) gp gen b gT ()).run s =
    (oracleChallA gp true (ddhCKA F G gen) ()).run s := by
  unfold honestChallAparamRand honestChallAparamMode
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand lazy `challB` equals eager when the challenge-firing predicate is false. -/
lemma honestChallB_param_rand_run_eq_when_pred_false
    (gp : GameParams) (b : F) (gT : G) (s : GameState (CKAState F G) G G)
    (h_pred : (validStep s.lastAction CKAAction.challB &&
               (gp.challengedParty == CKAParty.B) &&
               isChallengeEpoch gp { s with tB := s.tB + 1 }) = false) :
    (honestChallBparamRand (F := F) gp gen b gT ()).run s =
    (oracleChallB gp true (ddhCKA F G gen) ()).run s := by
  unfold honestChallBparamRand honestChallBparamMode
  exact StateT.run_get_bind_ite_eq_else_of_pred_false _ _ _ s h_pred

/-! ### Active-firing run equations (chall oracles)

Mirror of the active-firing run equations for the `send` oracles for
the challenge oracles. At the firing event the oracle is deterministic in
the external `b` (the state update is identical to that of a CKA challA/B
with internal sample `x = b`); the value returned to the adversary depends on
`mode` (real: `b • h`, rand: external `gT`). -/
omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Active branch-mode `challA` run equation at `challengedParty = A` with
`s.stA = .sendReady h` for some `h : G`. The state update is shared by real and
rand modes; only `mode.outputKey` changes the value returned to the adversary. -/
lemma honestChallA_param_mode_run_eq_at_chal_A_inr
    (mode : HonestChallengeMode) (gp : GameParams) (h_cp : gp.challengedParty = .A)
    (b : F) (gT h : G) (s : GameState (CKAState F G) G G)
    (h_valid : validStep s.lastAction CKAAction.challA = true)
    (h_epoch : isChallengeEpoch gp { s with tA := s.tA + 1 } = true)
    (h_stA : s.stA = CKAState.sendReady h) :
    (honestChallAparamMode (F := F) mode gp gen b gT ()).run s =
      pure (some (b • gen, mode.outputKey b h gT),
        { s with
          stA := (.recvReady b : CKAState F G),
          rhoA := some (b • gen),
          keyA := some (b • h),
          lastAction := some .challA,
          tA := s.tA + 1 }) := by
  have h_epoch' :
      isChallengeEpoch gp
        { s with stA := CKAState.sendReady h, tA := s.tA + 1 } = true := by
    simpa only [h_stA] using h_epoch
  simp only [h_cp, BEq.rfl, Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey,
      bind_pure_comp, HonestChallengeMode.isRandom, StateT.run_bind, StateT.run_get, pure_bind,
      h_valid, h_stA, h_epoch', and_self, ↓reduceIte, StateT.run_map, StateT.run_set, map_pure]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Active branch-mode `challB` run equation at `challengedParty = B`, symmetric to
`honestChallA_param_mode_run_eq_at_chal_A_inr`. -/
lemma honestChallB_param_mode_run_eq_at_chal_B_inr
    (mode : HonestChallengeMode) (gp : GameParams) (h_cp : gp.challengedParty = .B)
    (b : F) (gT h : G) (s : GameState (CKAState F G) G G)
    (h_valid : validStep s.lastAction CKAAction.challB = true)
    (h_epoch : isChallengeEpoch gp { s with tB := s.tB + 1 } = true)
    (h_stB : s.stB = CKAState.sendReady h) :
    (honestChallBparamMode (F := F) mode gp gen b gT ()).run s =
      pure (some (b • gen, mode.outputKey b h gT),
        { s with
          stB := (.recvReady b : CKAState F G),
          rhoB := some (b • gen),
          keyB := some (b • h),
          lastAction := some .challB,
          tB := s.tB + 1 }) := by
  have h_epoch' :
      isChallengeEpoch gp
        { s with stB := CKAState.sendReady h, tB := s.tB + 1 } = true := by
     simpa only [h_stB] using h_epoch
  simp only [h_cp, BEq.rfl, Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey,
      bind_pure_comp, HonestChallengeMode.isRandom, StateT.run_bind, StateT.run_get, pure_bind,
      h_valid, h_stB, h_epoch', and_self, ↓reduceIte, StateT.run_map, StateT.run_set, map_pure]

/-! ### Special-case impl-level independence (rand branch) -/

omit [Inhabited F] [Fintype G] in
/-- Rand special case: the output of `honestImplParamRand` does not depend
on the embedding parameter `a`, for the same reason as in
`honestImpl_param_real_a_indep_special`. -/
lemma honestImpl_param_rand_a_indep_special
    (gp : GameParams) (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (b : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (a₁ a₂ : F) :
    (honestImplParamRand gp gen a₁ b gT t).run s =
    (honestImplParamRand gp gen a₂ b gT t).run s := by
  rcases h_special_case with ⟨h_challengeEpoch, h_cp⟩
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    simp only [honestImplParamRand, honestChallAparamRand, honestChallAparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendB =>
    change (honestSendBparam gp gen a₁ ()).run s = (honestSendBparam gp gen a₂ ()).run s
    have h_pred_false :
        (validStep s.lastAction CKAAction.sendB &&
          (gp.challengedParty == CKAParty.A) &&
          isOtherSendBeforeChall gp { s with tB := s.tB + 1 }) = false := by
      have h_other_false :
          isOtherSendBeforeChall gp { s with tB := s.tB + 1 } = false := by
        simp only [isOtherSendBeforeChall, GameState.tP, CKAParty.other, h_cp, h_challengeEpoch,
            tsub_self, Nat.reduceBeqDiff]
      simp only [h_cp, BEq.rfl, Bool.and_true, h_other_false, Bool.and_false]
    rw [honestSendB_param_run_eq_when_pred_false (gen := gen) gp a₁ s h_pred_false,
      honestSendB_param_run_eq_when_pred_false (gen := gen) gp a₂ s h_pred_false]
  | OSendA =>
    simp only [honestImplParamRand, honestSendAparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Special rand case: once A has reached the challenge epoch (`gp.challengeEpoch ≤ s.tA`),
the output of `honestImplParamRand` no longer depends on the challenge
parameter `b`, because no further `challA` can fire. -/
lemma honestImpl_param_rand_b_indep_post_challA_special
    (gp : GameParams) (h_special_case : gp.challengeEpoch = 1 ∧ gp.challengedParty = .A)
    (a : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : gp.challengeEpoch ≤ s.tA)
    (b₁ b₂ : F) :
    (honestImplParamRand gp gen a b₁ gT t).run s =
    (honestImplParamRand gp gen a b₂ gT t).run s := by
  rcases h_special_case with ⟨h_challengeEpoch, h_cp⟩
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    change (honestChallAparamRand gp gen b₁ gT ()).run s =
      (honestChallAparamRand gp gen b₂ gT ()).run s
    have h_epoch_false : isChallengeEpoch gp { s with tA := s.tA + 1 } = false := by
      simp only [h_challengeEpoch, isChallengeEpoch, GameState.tP, h_cp, Nat.reduceBeqDiff,
          beq_eq_false_iff_ne, ne_eq] at h_post ⊢
      omega
    have h_pred_false :
        (validStep s.lastAction CKAAction.challA &&
          (gp.challengedParty == CKAParty.A) &&
          isChallengeEpoch gp { s with tA := s.tA + 1 }) = false := by
      simp only [h_cp, BEq.rfl, Bool.and_true, h_epoch_false, Bool.and_false]
    rw [honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b₁ gT s h_pred_false,
      honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b₂ gT s h_pred_false]
  | OSendB =>
    simp only [honestImplParamRand, honestSendBparam, h_cp, BEq.rfl, Bool.and_true,
        Bool.and_eq_true, bind_pure_comp, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendA =>
    simp only [honestImplParamRand, honestSendAparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

/-! ### Per-oracle parameter independence

For each individual `O_param` oracle, the output is unchanged when the
external scalar (`a`, `b`, or `gT`) varies, off the firing event. These are
the *handler-local* `hindep` lemmas used by `consumeLazy`'s parameter-
independence hypothesis, and by the full-impl lemmas below. -/

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- When the challenged party is `B`, `honestSendAparam` is `a`-independent
at any state where the embedding cannot fire (`s.tA + 1 ≠ gp.challengeEpoch - 1`,
i.e., this `sendA` call is not the one that would substitute `a`). -/
lemma honestSendA_param_a_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (a₁ a₂ : F)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch - 1) :
    (honestSendAparam (F := F) gp gen a₁ ()).run s =
    (honestSendAparam (F := F) gp gen a₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.sendA &&
       (gp.challengedParty == CKAParty.B) &&
       isOtherSendBeforeChall gp { s with tA := s.tA + 1 }) = false := by
    have h_o : isOtherSendBeforeChall gp { s with tA := s.tA + 1 } = false := by
      simp only [isOtherSendBeforeChall, GameState.tP, h_cp, CKAParty.other]
      exact decide_eq_false h_post
    simp only [h_o, Bool.and_false]
  rw [honestSendA_param_run_eq_when_pred_false gp a₁ s h_pred_false,
      honestSendA_param_run_eq_when_pred_false gp a₂ s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Mirror of `honestSendA_param_a_indep_post_event` at `challengedParty = .A`: after the
sendB embedding has fired, further sendB calls are `a`-independent. -/
lemma honestSendB_param_a_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (a₁ a₂ : F)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch - 1) :
    (honestSendBparam (F := F) gp gen a₁ ()).run s =
    (honestSendBparam (F := F) gp gen a₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.sendB &&
       (gp.challengedParty == CKAParty.A) &&
       isOtherSendBeforeChall gp { s with tB := s.tB + 1 }) = false := by
    have h_o : isOtherSendBeforeChall gp { s with tB := s.tB + 1 } = false := by
      simp only [isOtherSendBeforeChall, GameState.tP, h_cp, CKAParty.other]
      exact decide_eq_false h_post
    simp only [h_o, Bool.and_false]
  rw [honestSendB_param_run_eq_when_pred_false gp a₁ s h_pred_false,
      honestSendB_param_run_eq_when_pred_false gp a₂ s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- After the `challA` challenge has fired (`s.tA ≥ gp.challengeEpoch`), further
challA calls are `b`-independent. -/
lemma honestChallA_param_b_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (b₁ b₂ : F)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch) :
    (honestChallAparam (F := F) gp gen b₁ ()).run s =
    (honestChallAparam (F := F) gp gen b₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challA &&
       (gp.challengedParty == CKAParty.A) &&
       isChallengeEpoch gp { s with tA := s.tA + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tA := s.tA + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallA_param_run_eq_when_pred_false gp b₁ s h_pred_false,
      honestChallA_param_run_eq_when_pred_false gp b₂ s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- After the `challB` challenge has fired (`s.tB ≥ gp.challengeEpoch`), further
challB calls are `b`-independent. -/
lemma honestChallB_param_b_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (b₁ b₂ : F)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch) :
    (honestChallBparam (F := F) gp gen b₁ ()).run s =
    (honestChallBparam (F := F) gp gen b₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challB &&
       (gp.challengedParty == CKAParty.B) &&
       isChallengeEpoch gp { s with tB := s.tB + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tB := s.tB + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallB_param_run_eq_when_pred_false gp b₁ s h_pred_false,
      honestChallB_param_run_eq_when_pred_false gp b₂ s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand challenge handler is `b`-independent after A's challenge window. -/
lemma honestChallA_param_rand_b_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (b₁ b₂ : F) (gT : G)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch) :
    (honestChallAparamRand (F := F) gp gen b₁ gT ()).run s =
    (honestChallAparamRand (F := F) gp gen b₂ gT ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challA &&
       (gp.challengedParty == CKAParty.A) &&
       isChallengeEpoch gp { s with tA := s.tA + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tA := s.tA + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b₁ gT s h_pred_false,
      honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b₂ gT s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand challenge handler is `b`-independent after B's challenge window. -/
lemma honestChallB_param_rand_b_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (b₁ b₂ : F) (gT : G)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch) :
    (honestChallBparamRand (F := F) gp gen b₁ gT ()).run s =
    (honestChallBparamRand (F := F) gp gen b₂ gT ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challB &&
       (gp.challengedParty == CKAParty.B) &&
       isChallengeEpoch gp { s with tB := s.tB + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tB := s.tB + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallB_param_rand_run_eq_when_pred_false (gen := gen) gp b₁ gT s h_pred_false,
      honestChallB_param_rand_run_eq_when_pred_false (gen := gen) gp b₂ gT s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand challenge handler is `gT`-independent after A's challenge window. -/
lemma honestChallA_param_rand_gT_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (b : F) (gT₁ gT₂ : G)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch) :
    (honestChallAparamRand (F := F) gp gen b gT₁ ()).run s =
    (honestChallAparamRand (F := F) gp gen b gT₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challA &&
       (gp.challengedParty == CKAParty.A) &&
       isChallengeEpoch gp { s with tA := s.tA + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tA := s.tA + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b gT₁ s h_pred_false,
      honestChallA_param_rand_run_eq_when_pred_false (gen := gen) gp b gT₂ s h_pred_false]

omit [Inhabited F] [Fintype G] [DecidableEq G] in
/-- Rand challenge handler is `gT`-independent after B's challenge window. -/
lemma honestChallB_param_rand_gT_indep_post_event
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (b : F) (gT₁ gT₂ : G)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch) :
    (honestChallBparamRand (F := F) gp gen b gT₁ ()).run s =
    (honestChallBparamRand (F := F) gp gen b gT₂ ()).run s := by
  have h_pred_false :
      (validStep s.lastAction CKAAction.challB &&
       (gp.challengedParty == CKAParty.B) &&
       isChallengeEpoch gp { s with tB := s.tB + 1 }) = false := by
    have h_e : isChallengeEpoch gp { s with tB := s.tB + 1 } = false := by
      simp only [isChallengeEpoch, GameState.tP, h_cp]
      exact decide_eq_false h_post
    simp only [h_e, Bool.and_false]
  rw [honestChallB_param_rand_run_eq_when_pred_false (gen := gen) gp b gT₁ s h_pred_false,
      honestChallB_param_rand_run_eq_when_pred_false (gen := gen) gp b gT₂ s h_pred_false]

omit [Inhabited F] [Fintype G] in
/-! ### Full-impl parameter independence

Per-oracle independence above promoted to the full `honestImplParamReal` /
`honestImplParamRand` set: under a state invariant ensuring no further
firing event can happen, the output at every oracle index is independent of
the corresponding parameter. Together with the special-case lemmas, these
provide the `hindep` hypotheses that `consumeLazy` requires in
`evalDistEq_ckaSecurityImpl_lazy_eager`. -/

omit [Inhabited F] [Fintype G] in
/-- **Full impl-level `a`-independence at `challengedParty = .B`, post-`sendA`-event.**

Lazy honest impl is `a`-independent at every oracle index, given the
state invariant `s.tA + 1 ≠ gp.challengeEpoch - 1` (no further sendA embedding
can fire). -/
lemma honestImpl_param_real_a_indep_post_sendA
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch - 1)
    (a₁ a₂ : F) :
    (honestImplParamReal gp gen a₁ b t).run s =
    (honestImplParamReal gp gen a₂ b t).run s := by
  match t with
  | OChallB =>  -- challB at h_cp = .B uses parameter b, not a
    simp only [honestImplParamReal, honestChallBparam, honestChallBparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OChallA =>  -- challA at h_cp = .B is off-party
    simp only [honestImplParamReal, honestChallAparam, honestChallAparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OSendB =>  -- sendB at h_cp = .B is off-party
    simp only [honestImplParamReal, honestSendBparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendA =>  -- sendA: hit at challengedParty=B
    change (honestSendAparam gp gen a₁ ()).run s = (honestSendAparam gp gen a₂ ()).run s
    exact honestSendA_param_a_indep_post_event (gen := gen) gp h_cp a₁ a₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Mirror of `honestImpl_param_real_a_indep_post_sendA` at `challengedParty = .A`. Lazy
honest impl is `a`-independent at every oracle index, given the state
invariant `s.tB + 1 ≠ gp.challengeEpoch - 1` (no further sendB embedding can fire). -/
lemma honestImpl_param_real_a_indep_post_sendB
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch - 1)
    (a₁ a₂ : F) :
    (honestImplParamReal gp gen a₁ b t).run s =
    (honestImplParamReal gp gen a₂ b t).run s := by
  match t with
  | OChallB =>  -- challB at h_cp = .A is off-party
    simp only [honestImplParamReal, honestChallBparam, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>  -- challA at h_cp = .A uses parameter b, not a
    simp only [honestImplParamReal, honestChallAparam, honestChallAparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendB =>  -- sendB: hit at challengedParty=A
    change (honestSendBparam gp gen a₁ ()).run s = (honestSendBparam gp gen a₂ ()).run s
    exact honestSendB_param_a_indep_post_event (gen := gen) gp h_cp a₁ a₂ s h_post
  | OSendA =>  -- sendA at h_cp = .A is off-party
    simp only [honestImplParamReal, honestSendAparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Mirror of `honestImpl_param_real_a_indep_post_sendA` for the post-`challA`
event at `challengedParty = .A`: the impl is `b`-independent at every oracle index. -/
lemma honestImpl_param_real_b_indep_post_challA
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (a : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch)
    (b₁ b₂ : F) :
    (honestImplParamReal gp gen a b₁ t).run s =
    (honestImplParamReal gp gen a b₂ t).run s := by
  match t with
  | OChallB =>  -- challB at h_cp = .A is off-party
    simp only [honestImplParamReal, honestChallBparam, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>  -- challA: hit at challengedParty=A
    change (honestChallAparam gp gen b₁ ()).run s = (honestChallAparam gp gen b₂ ()).run s
    exact honestChallA_param_b_indep_post_event (gen := gen) gp h_cp b₁ b₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendB | ORecvA | OSendA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Mirror of `honestImpl_param_real_a_indep_post_sendA` for the post-`challB`
event at `challengedParty = .B`: the impl is `b`-independent at every oracle index. -/
lemma honestImpl_param_real_b_indep_post_challB
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (a : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch)
    (b₁ b₂ : F) :
    (honestImplParamReal gp gen a b₁ t).run s =
    (honestImplParamReal gp gen a b₂ t).run s := by
  match t with
  | OChallA =>  -- challA at h_cp = .B is off-party
    simp only [honestImplParamReal, honestChallAparam, honestChallAparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallB =>  -- challB: hit at challengedParty=B
    change (honestChallBparam gp gen b₁ ()).run s = (honestChallBparam gp gen b₂ ()).run s
    exact honestChallB_param_b_indep_post_event (gen := gen) gp h_cp b₁ b₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendA | ORecvA | OSendB | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `a`-independent after the A-side embedding window. -/
lemma honestImpl_param_rand_a_indep_post_sendA
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (b : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch - 1)
    (a₁ a₂ : F) :
    (honestImplParamRand gp gen a₁ b gT t).run s =
    (honestImplParamRand gp gen a₂ b gT t).run s := by
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OChallA =>
    simp only [honestImplParamRand, honestChallAparamRand, honestChallAparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OSendB =>
    simp only [honestImplParamRand, honestSendBparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendA =>
    change (honestSendAparam gp gen a₁ ()).run s =
      (honestSendAparam gp gen a₂ ()).run s
    exact honestSendA_param_a_indep_post_event (gen := gen) gp h_cp a₁ a₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `a`-independent after the B-side embedding window. -/
lemma honestImpl_param_rand_a_indep_post_sendB
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (b : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch - 1)
    (a₁ a₂ : F) :
    (honestImplParamRand gp gen a₁ b gT t).run s =
    (honestImplParamRand gp gen a₂ b gT t).run s := by
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    simp only [honestImplParamRand, honestChallAparamRand, honestChallAparamMode, h_cp, BEq.rfl,
        Bool.and_true, Bool.and_eq_true, HonestChallengeMode.outputKey, bind_pure_comp,
        HonestChallengeMode.isRandom, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendB =>
    change (honestSendBparam gp gen a₁ ()).run s =
      (honestSendBparam gp gen a₂ ()).run s
    exact honestSendB_param_a_indep_post_event (gen := gen) gp h_cp a₁ a₂ s h_post
  | OSendA =>
    simp only [honestImplParamRand, honestSendAparam, h_cp, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, and_false, false_and, ↓reduceIte, LawfulMonadStateOf.get_bind_const,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA
  | ORecvB | ORecvA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `b`-independent after A's challenge window. -/
lemma honestImpl_param_rand_b_indep_post_challA
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (a : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch)
    (b₁ b₂ : F) :
    (honestImplParamRand gp gen a b₁ gT t).run s =
    (honestImplParamRand gp gen a b₂ gT t).run s := by
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    change (honestChallAparamRand gp gen b₁ gT ()).run s =
      (honestChallAparamRand gp gen b₂ gT ()).run s
    exact honestChallA_param_rand_b_indep_post_event (gen := gen) gp h_cp b₁ b₂ gT s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendB | ORecvA | OSendA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `b`-independent after B's challenge window. -/
lemma honestImpl_param_rand_b_indep_post_challB
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (a : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch)
    (b₁ b₂ : F) :
    (honestImplParamRand gp gen a b₁ gT t).run s =
    (honestImplParamRand gp gen a b₂ gT t).run s := by
  match t with
  | OChallA =>
    simp only [honestImplParamRand, honestChallAparamRand, honestChallAparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallB =>
    change (honestChallBparamRand gp gen b₁ gT ()).run s =
      (honestChallBparamRand gp gen b₂ gT ()).run s
    exact honestChallB_param_rand_b_indep_post_event (gen := gen) gp h_cp b₁ b₂ gT s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendA | ORecvA | OSendB | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `gT`-independent after A's challenge window. -/
lemma honestImpl_param_rand_gT_indep_post_challA
    (gp : GameParams) (h_cp : gp.challengedParty = .A) (a b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tA + 1 ≠ gp.challengeEpoch)
    (gT₁ gT₂ : G) :
    (honestImplParamRand gp gen a b gT₁ t).run s =
    (honestImplParamRand gp gen a b gT₂ t).run s := by
  match t with
  | OChallB =>
    simp only [honestImplParamRand, honestChallBparamRand, honestChallBparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallA =>
    change (honestChallAparamRand gp gen b gT₁ ()).run s =
      (honestChallAparamRand gp gen b gT₂ ()).run s
    exact honestChallA_param_rand_gT_indep_post_event (gen := gen) gp h_cp b gT₁ gT₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendB | ORecvA | OSendA | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

omit [Inhabited F] [Fintype G] in
/-- Rand impl is `gT`-independent after B's challenge window. -/
lemma honestImpl_param_rand_gT_indep_post_challB
    (gp : GameParams) (h_cp : gp.challengedParty = .B) (a b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G) (h_post : s.tB + 1 ≠ gp.challengeEpoch)
    (gT₁ gT₂ : G) :
    (honestImplParamRand gp gen a b gT₁ t).run s =
    (honestImplParamRand gp gen a b gT₂ t).run s := by
  match t with
  | OChallA =>
    simp only [honestImplParamRand, honestChallAparamRand, honestChallAparamMode, h_cp,
        Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, ↓reduceIte,
        HonestChallengeMode.isRandom, LawfulMonadStateOf.get_bind_const, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
  | OChallB =>
    change (honestChallBparamRand gp gen b gT₁ ()).run s =
      (honestChallBparamRand gp gen b gT₂ ()).run s
    exact honestChallB_param_rand_gT_indep_post_event (gen := gen) gp h_cp b gT₁ gT₂ s h_post
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB
  | OSendA | ORecvA | OSendB | OUnif _ =>
    -- `simp only` instead of `rfl`: the kernel checks this much faster.
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

/-! ### State preservation and auxiliary

Invariants of the game state preserved by individual (non-`O_param`) oracles —
corruption queries don't change state, receive queries preserve the
reachable-shape invariant — and counter-monotonicity lemmas for the
parameterized impl, plus small arithmetic helpers used elsewhere. -/

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [AddCommGroup G]
  [Module F G] [SampleableType G] [DecidableEq G] [Inhabited F] [Fintype G] in
/-- Helper: corruption oracles don't modify state. -/
lemma oracleCorrupt_state_unchanged
    (gp : GameParams) (party : CKAParty) (s : GameState (CKAState F G) G G)
    (z : Option (CKAState F G) × GameState (CKAState F G) G G) :
    z ∈ support (((match party with
      | .A => oracleCorruptA gp (CKAState F G) G G
      | .B => oracleCorruptB gp (CKAState F G) G G) ()).run s) → z.2 = s := by
  cases party
  · unfold oracleCorruptA
    rw [StateT.run_get_bind]
    intro hz
    split_ifs at hz <;>
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        exact congrArg Prod.snd hz
  · unfold oracleCorruptB
    rw [StateT.run_get_bind]
    intro hz
    split_ifs at hz <;>
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        exact congrArg Prod.snd hz

/-- Lifting a probabilistic computation into `StateT` can change only the returned value;
the state component of every supported output remains the initial state. -/
lemma stateT_liftM_preserves_state {σ α : Type} (oa : ProbComp α)
    (s : σ) (z : α × σ)
    (hz : z ∈ support ((liftM oa : StateT σ ProbComp α).run s)) :
    z.2 = s := by
  rw [OracleComp.liftM_run_StateT] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hz
  rcases hz with ⟨_, _, hzu⟩
  exact congrArg Prod.snd hzu

lemma validStep_challB_eq_true_iff (last : Option CKAAction) :
    validStep last CKAAction.challB = true ↔ last = some CKAAction.recvB := by
  cases last with
  | none => simp only [validStep, Bool.false_eq_true, reduceCtorEq]
  | some action => cases action <;> simp only [validStep, Bool.false_eq_true, Option.some.injEq,
      reduceCtorEq]

lemma validStep_challA_eq_true_iff (last : Option CKAAction) :
    validStep last CKAAction.challA = true ↔
      last = none ∨ last = some CKAAction.recvA := by
  cases last with
  | none => simp only [validStep, reduceCtorEq, or_false]
  | some action => cases action <;> simp only [validStep, Bool.false_eq_true, reduceCtorEq,
      Option.some.injEq, or_self, or_true]

omit [Inhabited F] [Fintype G] in
/-- Shape-only version of the DDH-CKA `recvB` preservation fact. Unlike the
correctness proof's invariant, this deliberately ignores the `correct` flag. -/
lemma oracleRecvB_preserves_reachableShape :
    QueryImpl.PreservesInv (oracleRecvB (ddhCKA F G gen)) (reachableShape gen) := by
  intro _ σ hσ z hz
  rcases σ with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
  cases hGuard : validStep last .recvB
  · have : z = ((), ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩) := by
      simpa only [oracleRecvB, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind,
          hGuard, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] using hz
    subst this
    exact hσ
  · rcases last with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> simp only [validStep,
      Bool.false_eq_true] at hGuard
    all_goals
      rcases (by simpa only [reachableShape, epochCounterInv, stateShapeInv] using hσ) with
        ⟨hphase, x, y, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have : z = ((), ⟨.recvReady y, .sendReady (y • gen),
          none, none, none, none, correct,
          some .recvB, epA, epB + 1⟩) := by
        simpa only [oracleRecvB, validStep, reduceCtorEq, imp_self, implies_true, ddhCKA,
            bind_pure_comp, recv, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind,
            ↓reduceIte, smul_comm x y gen, BEq.rfl, Bool.and_true, StateT.run_set,
            MonadAttach.support_pure, Set.mem_singleton_iff] using hz
      subst this
      refine ⟨?_, y, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa only [epochCounterInv] using hphase

omit [Inhabited F] [Fintype G] in
/-- Shape-only version of the DDH-CKA `recvA` preservation fact. Unlike the
correctness proof's invariant, this deliberately ignores the `correct` flag. -/
lemma oracleRecvA_preserves_reachableShape :
    QueryImpl.PreservesInv (oracleRecvA (ddhCKA F G gen)) (reachableShape gen) := by
  intro _ σ hσ z hz
  rcases σ with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
  cases hGuard : validStep last .recvA
  · have : z = ((), ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩) := by
      simpa only [oracleRecvA, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind,
          hGuard, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, MonadAttach.support_pure,
          Set.mem_singleton_iff] using hz
    subst this
    exact hσ
  · rcases last with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> simp only [validStep,
      Bool.false_eq_true] at hGuard
    all_goals
      rcases (by simpa only [reachableShape, epochCounterInv, stateShapeInv] using hσ) with
        ⟨hphase, x, y, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have : z = ((), ⟨.sendReady (x • gen), .recvReady x,
          none, none, none, none, correct,
          some .recvA, epA + 1, epB⟩) := by
        simpa only [oracleRecvA, validStep, reduceCtorEq, imp_self, implies_true, ddhCKA,
            bind_pure_comp, recv, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, pure_bind,
            ↓reduceIte, smul_comm y x gen, BEq.rfl, Bool.and_true, StateT.run_set,
            MonadAttach.support_pure, Set.mem_singleton_iff] using hz
      subst this
      refine ⟨?_, x, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa only [epochCounterInv] using hphase.symm

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [AddCommGroup G]
  [Module F G] [SampleableType G] [DecidableEq G] [Inhabited F] [Fintype G] in
/-- If corruption is still allowed after incrementing B's counter, it was already
allowed before the increment. -/
lemma allowCorr_of_allowCorr_tB_succ
    (gp : GameParams) (s : GameState (CKAState F G) G G)
    (h : allowCorrPCS gp { s with tB := s.tB + 1 } = true) :
    allowCorrPCS gp s = true := by
  simp only [allowCorrPCS, decide_eq_true_eq] at h ⊢
  omega

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [AddCommGroup G]
  [Module F G] [SampleableType G] [DecidableEq G] [Inhabited F] [Fintype G] in
/-- If corruption is still allowed after incrementing A's counter, it was already
allowed before the increment. -/
lemma allowCorr_of_allowCorr_tA_succ
    (gp : GameParams) (s : GameState (CKAState F G) G G)
    (h : allowCorrPCS gp { s with tA := s.tA + 1 } = true) :
    allowCorrPCS gp s = true := by
  simp only [allowCorrPCS, decide_eq_true_eq] at h ⊢
  omega

omit [Inhabited F] [Fintype G] in
/-- **Per-query `tA`/`tB` monotonicity.**

Every oracle in `honestImplParamReal` either leaves `state.tA` /
`state.tB` unchanged, or increments exactly one of them by `1`. The
two are orthogonal: A-side oracles (`oracleSendA`, `oracleRecvA`,
`oracleChallA`, `honestSendAparam`, `honestChallAparam`) only touch
`tA`; B-side oracles (`oracleSendB`, `oracleRecvB`, `oracleChallB`,
`honestSendBparam`, `honestChallBparam`) only touch `tB`. Both
inequalities underpin the post-event `a`/`b`-independence arguments. -/
lemma honestImpl_param_real_t_monotone
    (gp : GameParams) (a b : F)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G)
    (z : (ckaSecuritySpec (CKAState F G) G G F).Range t × GameState (CKAState F G) G G)
    (hz : z ∈ support ((honestImplParamReal gp gen a b t).run s)) :
    s.tA ≤ z.2.tA ∧ s.tB ≤ z.2.tB := by
  match t with
  | OSendBrleak =>
    change z ∈ support ((oracleSendBrleak gp (ddhCKA F G gen) ()).run s) at hz
    unfold oracleSendBrleak at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [ddhCKA, sendRleak] at hz ⊢
    split_ifs at hz
    all_goals
      cases sB <;>
      simp_all only [StateT.run_pure, StateT.run_set, support_pure,
        StateT.run_bind, StateT.run_map, StateT.run_monadLift,
        monadLift_self, pure_bind, bind_pure_comp, map_pure, liftM_map,
        bind_map_left, Functor.map_map, support_map, support_uniformSample,
        Set.image_univ]
      <;> (first
        | have hpair := Set.mem_singleton_iff.mp hz
          cases hpair
          simp only [Std.le_refl, and_self]
        | rcases hz with ⟨_, rfl⟩
          simp only [Std.le_refl, le_add_iff_nonneg_right, zero_le, and_self])
  | OSendArleak =>
    change z ∈ support ((oracleSendArleak gp (ddhCKA F G gen) ()).run s) at hz
    unfold oracleSendArleak at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [ddhCKA, sendRleak] at hz ⊢
    split_ifs at hz
    all_goals
      cases sA <;>
      simp_all only [StateT.run_pure, StateT.run_set, support_pure,
        StateT.run_bind, StateT.run_map, StateT.run_monadLift,
        monadLift_self, pure_bind, bind_pure_comp, map_pure, liftM_map,
        bind_map_left, Functor.map_map, support_map, support_uniformSample,
        Set.image_univ]
      <;> (first
        | have hpair := Set.mem_singleton_iff.mp hz
          cases hpair
          simp only [Std.le_refl, and_self]
        | rcases hz with ⟨_, rfl⟩
          simp only [le_add_iff_nonneg_right, zero_le, Std.le_refl, and_self])
  | OCorruptB =>
    -- oracleCorruptB: state unchanged
    simp only [honestImplParamReal] at hz
    have h_eq := oracleCorrupt_state_unchanged gp .B s z hz
    rw [h_eq]
    exact ⟨le_refl _, le_refl _⟩
  | OCorruptA =>
    -- oracleCorruptA: state unchanged
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hz
    have h_eq := oracleCorrupt_state_unchanged gp .A s z hz
    rw [h_eq]
    exact ⟨le_refl _, le_refl _⟩
  | OChallB =>
    change z ∈ support ((honestChallBparam (F := F) gp gen b ()).run s) at hz
    unfold honestChallBparam at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleChallB, pure_bind, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sB <;>
      by_cases hv : validStep last CKAAction.challB = true <;>
      by_cases hcp : gp.challengedParty = CKAParty.B <;>
      simp_all only [Bool.true_and,
        Bool.false_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true, not_false_eq_true, StateT.run_bind,
        StateT.run_get, StateT.run_map, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, ↓reduceIte, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [Std.le_refl,
          le_add_iff_nonneg_right, zero_le, and_self])
  | OChallA =>
    change z ∈ support ((honestChallAparam (F := F) gp gen b ()).run s) at hz
    unfold honestChallAparam at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleChallA, pure_bind, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sA <;>
      by_cases hv : validStep last CKAAction.challA = true <;>
      by_cases hcp : gp.challengedParty = CKAParty.A <;>
      simp_all only [Bool.true_and,
        Bool.false_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true, not_false_eq_true, StateT.run_bind,
        StateT.run_get, StateT.run_map, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, ↓reduceIte, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [
          le_add_iff_nonneg_right, zero_le, Std.le_refl, and_self])
  | ORecvB =>
    change z ∈ support ((oracleRecvB (ddhCKA F G gen) ()).run s) at hz
    unfold oracleRecvB at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [ddhCKA, recv] at hz ⊢
    split_ifs at hz
    all_goals
      cases ρA <;>
      cases sB <;>
      simp_all only [StateT.run_set, StateT.run_pure, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [Std.le_refl, and_self,
          le_add_iff_nonneg_right, zero_le])
  | OSendB =>
    change z ∈ support ((honestSendBparam (F := F) gp gen a ()).run s) at hz
    unfold honestSendBparam at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleSendB, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sB <;>
      by_cases hv : validStep last CKAAction.sendB = true <;>
      simp_all only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, StateT.run_pure,
        support_pure, Bool.false_and, Bool.false_eq_true, StateT.run_map, StateT.run_set,
        map_pure, not_and, Bool.not_eq_true, StateT.run_bind, StateT.run_get, pure_bind,
        ↓reduceIte, liftM_pure, not_false_eq_true, liftM_map, bind_map_left,
        StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map, support_map,
        support_uniformSample, Set.image_univ]
      <;> (first
        | have hpair := Set.mem_singleton_iff.mp hz
          cases hpair
          simp only [Std.le_refl, le_add_iff_nonneg_right, zero_le, and_self]
        | rcases hz with ⟨_, rfl⟩
          simp only [Std.le_refl, le_add_iff_nonneg_right, zero_le, and_self])
  | ORecvA =>
    change z ∈ support ((oracleRecvA (ddhCKA F G gen) ()).run s) at hz
    unfold oracleRecvA at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [ddhCKA, recv] at hz ⊢
    split_ifs at hz
    all_goals
      cases ρB <;>
      cases sA <;>
      simp_all only [StateT.run_set, StateT.run_pure, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [Std.le_refl, and_self,
          le_add_iff_nonneg_right, zero_le])
  | OSendA =>
    change z ∈ support ((honestSendAparam (F := F) gp gen a ()).run s) at hz
    unfold honestSendAparam at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleSendA, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sA <;>
      by_cases hv : validStep last CKAAction.sendA = true <;>
      simp_all only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, StateT.run_pure,
        support_pure, Bool.false_and, Bool.false_eq_true, StateT.run_map, StateT.run_set,
        map_pure, not_and, Bool.not_eq_true, StateT.run_bind, StateT.run_get, pure_bind,
        ↓reduceIte, liftM_pure, not_false_eq_true, liftM_map, bind_map_left,
        StateT.run_monadLift, monadLift_self, bind_pure_comp, Functor.map_map, support_map,
        support_uniformSample, Set.image_univ]
      <;> (first
        | have hpair := Set.mem_singleton_iff.mp hz
          cases hpair
          simp only [le_add_iff_nonneg_right, zero_le, Std.le_refl, and_self]
        | rcases hz with ⟨_, rfl⟩
          simp only [le_add_iff_nonneg_right, zero_le, Std.le_refl, and_self])
  | OUnif n =>
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [honestImplParamReal, QueryImpl.add_apply_inl, oracleUnif,
      QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply] at hz
    set s0 : GameState (CKAState F G) G G :=
      { stA := sA, stB := sB, rhoA := ρA, rhoB := ρB, keyA := kA, keyB := kB,
        correct := correct, lastAction := last, tA := epA, tB := epB }
      with hs0
    set probInner : ProbComp ((ckaSecuritySpec (CKAState F G) G G F).Range (OUnif n)) :=
      liftM (OracleSpec.query (spec := unifSpec) n) with hpi
    have hz_state : z.2 = s0 :=
      stateT_liftM_preserves_state (oa := probInner) (s := s0) (z := z) hz
    rw [hz_state]
    exact ⟨le_refl _, le_refl _⟩

omit [Inhabited F] [Fintype G] in
/-- Let `t` be an oracle index other than `OChallA` and `OChallB`. Then the rand
and real honest stacks have the same handler at `t`.

The proof rewrites with `QueryImpl.add_apply_inl`/`_inr` instead of closing by
`rfl`, because a defeq check makes the kernel unfold both `+` chains, which is
slow. -/
lemma honestImplParamRand_eq_real_of_ne_chall
    (gp : GameParams) (a b : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (hA : t ≠ OChallA) (hB : t ≠ OChallB) :
    honestImplParamRand gp gen a b gT t = honestImplParamReal gp gen a b t := by
  match t with
  | OChallA => exact absurd rfl hA
  | OChallB => exact absurd rfl hB
  | OSendBrleak | OSendArleak | OCorruptB | OCorruptA | ORecvB | OSendB | ORecvA
  | OSendA | OUnif _ =>
    simp only [honestImplParamRand, honestImplParamReal, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr]
    rfl

omit [Inhabited F] [Fintype G] in
/-- The rand honest stack preserves monotonicity of both local counters. -/
lemma honestImpl_param_rand_t_monotone
    (gp : GameParams) (a b : F) (gT : G)
    (t : (ckaSecuritySpec (CKAState F G) G G F).Domain)
    (s : GameState (CKAState F G) G G)
    (z : (ckaSecuritySpec (CKAState F G) G G F).Range t × GameState (CKAState F G) G G)
    (hz : z ∈ support ((honestImplParamRand gp gen a b gT t).run s)) :
    s.tA ≤ z.2.tA ∧ s.tB ≤ z.2.tB := by
  match t with
  | OCorruptB =>
    simp only [honestImplParamRand] at hz
    have h_eq := oracleCorrupt_state_unchanged gp .B s z hz
    rw [h_eq]
    exact ⟨le_refl _, le_refl _⟩
  | OCorruptA =>
    simp only [honestImplParamRand, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hz
    have h_eq := oracleCorrupt_state_unchanged gp .A s z hz
    rw [h_eq]
    exact ⟨le_refl _, le_refl _⟩
  | OChallB =>
    change z ∈ support ((honestChallBparamRand (F := F) gp gen b gT ()).run s) at hz
    unfold honestChallBparamRand at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleChallB, pure_bind, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sB <;>
      by_cases hv : validStep last CKAAction.challB = true <;>
      by_cases hcp : gp.challengedParty = CKAParty.B <;>
      simp_all only [Bool.true_and,
        Bool.false_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true, not_false_eq_true, StateT.run_bind,
        StateT.run_get, StateT.run_map, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, ↓reduceIte, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [Std.le_refl,
          le_add_iff_nonneg_right, zero_le, and_self])
  | OChallA =>
    change z ∈ support ((honestChallAparamRand (F := F) gp gen b gT ()).run s) at hz
    unfold honestChallAparamRand at hz
    rw [StateT.run_get_bind] at hz
    rcases s with ⟨sA, sB, ρA, ρB, kA, kB, correct, last, epA, epB⟩
    simp only [oracleChallA, pure_bind, bind_pure_comp, ddhCKA, send] at hz ⊢
    split_ifs at hz
    all_goals
      cases sA <;>
      by_cases hv : validStep last CKAAction.challA = true <;>
      by_cases hcp : gp.challengedParty = CKAParty.A <;>
      simp_all only [Bool.true_and,
        Bool.false_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true, not_false_eq_true, StateT.run_bind,
        StateT.run_get, StateT.run_map, StateT.run_set, StateT.run_pure,
        pure_bind, map_pure, ↓reduceIte, support_pure]
      <;> (have hpair := Set.mem_singleton_iff.mp hz; cases hpair; simp only [
          le_add_iff_nonneg_right, zero_le, Std.le_refl, and_self])
  | OSendBrleak | OSendArleak | ORecvB | OSendB
  | ORecvA | OSendA | OUnif _ =>
    rw [honestImplParamRand_eq_real_of_ne_chall (gen := gen) gp a b gT _
      (by simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true])
      (by simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true])] at hz
    exact honestImpl_param_real_t_monotone (gen := gen) gp a b _ s z hz

/-- If a counter has already reached `epoch - 1`, the next counter value cannot still be
`epoch - 1`. This discharges the post-send embedding-window side conditions. -/
lemma next_ne_prev_epoch_of_prev_epoch_le {epoch counter : Nat}
    (h : epoch - 1 ≤ counter) : counter + 1 ≠ epoch - 1 := by
  omega

/-- If a counter has already reached `epoch`, the next counter value cannot still be `epoch`.
This discharges the post-challenge side conditions. -/
lemma next_ne_epoch_of_epoch_le {epoch counter : Nat}
    (h : epoch ≤ counter) : counter + 1 ≠ epoch := by
  omega

end Step2

end ddhCKA
