/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Basic
public import SecureMessaging.SCKA.OppRKEM.Correctness.SendSpec

/-!
# Deciding leaking-send exposure before sampling

The function `plannedExposure` computes the exposed epochs from the sender's state.
If any of these epochs has been challenged, the leaking send returns `none` and leaves
the game state unchanged. Testing for this conflict before sampling preserves the joint
distribution of reply and state (`oracleSendArleak_run_planned`, `oracleSendBrleak_run_planned`).
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp SCKAScheme

variable {Par EK DK CT K Sym : Type}

/-- Epochs that a successful leaking send from `st` will expose, determined before sampling. -/
def plannedExposure (st : State Par EK DK CT Sym) : Finset ℕ :=
  if canAdvance st then roundExposure (st.res.resEpoch + 2)
  else if canEncaps st then roundExposure st.res.resEpoch else ∅

/-- The state before a successful send determines which epochs its coins expose. -/
theorem sendRleak_exposure_eq (role : RKEMScheme.Role)
    (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : State Par EK DK CT Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State Par EK DK CT Sym) (coins : SendRand leak.KeygenRand leak.EncRand)
    (hout : some (key, msg, epoch, st', coins) ∈
      support (sendRleak role rkem leak ecEk ecCt st)) :
    vulnRleak st coins = plannedExposure st := by
  obtain ⟨⟨tRes, ekPeer, ct, ich⟩, ⟨tReq, dk, ek, ch, upd⟩, ack, par⟩ := st
  simp only [sendRleak, ack_at, decide_eq_true_eq, EpochTable.getElem_fun,
    EpochTable.getElem_list] at hout
  simp only [plannedExposure, canAdvance_iff, canEncaps_iff, vulnRleak, roundExposure]
  split at hout
  on_goal 1 =>
    rw [mem_support_bind_iff] at hout
    obtain ⟨⟨_, _⟩, _, hout⟩ := hout
  all_goals repeat' split at hout
  all_goals simp only [mem_support_bind_iff, mem_support_pure_iff, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq] at hout
  all_goals grind

variable (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K] [DecidableEq Sym]
  (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
  (leak : rkem.RandLeak)

/-- The joint reply and state of A's leaking send, with the exposure conflict decided before
sampling and the successful exposure set determined by the input state. -/
theorem oracleSendArleak_run_planned
    (s : GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)) :
    (oracleSendArleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
      (if plannedExposure s.stA ∩ s.challenged ≠ ∅ then pure (none, s) else do
        let out ← sendArleak rkem ecEk ecCt leak s.stA
        match out with
        | none => pure (none, s)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendAUpdate s key msg epoch st with
              exposed := s.exposed ∪ plannedExposure s.stA })) := by
  by_cases hc : plannedExposure s.stA ∩ s.challenged ≠ ∅
  · rw [ite_eq_left hc]
    exact SCKAScheme.oracleSendArleak_rejected_evalDistEq
      (scheme rkem hDet ecEk ecCt leak) vulnRleak s (plannedExposure s.stA)
      (sendRleak_exposure_eq .A rkem ecEk ecCt leak s.stA) hc
  · rw [ite_eq_right hc]
    rw [SCKAScheme.oracleSendArleak_run_eq, map_eq_bind_pure_comp]
    dsimp only [scheme, Function.comp_def]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have hv := sendRleak_exposure_eq .A rkem ecEk ecCt leak s.stA
        key msg epoch st coins hout
      simp only [hv, hc, ↓reduceIte]
      exact EvalDistEq.refl _

/-- The joint reply and state of B's leaking send, with the exposure conflict decided before
sampling and the successful exposure set determined by the input state. -/
theorem oracleSendBrleak_run_planned
    (s : GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym)) :
    (oracleSendBrleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
      (if plannedExposure s.stB ∩ s.challenged ≠ ∅ then pure (none, s) else do
        let out ← sendBrleak rkem ecEk ecCt leak s.stB
        match out with
        | none => pure (none, s)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendBUpdate s key msg epoch st with
              exposed := s.exposed ∪ plannedExposure s.stB })) := by
  by_cases hc : plannedExposure s.stB ∩ s.challenged ≠ ∅
  · rw [ite_eq_left hc]
    exact SCKAScheme.oracleSendBrleak_rejected_evalDistEq
      (scheme rkem hDet ecEk ecCt leak) vulnRleak s (plannedExposure s.stB)
      (sendRleak_exposure_eq .B rkem ecEk ecCt leak s.stB) hc
  · rw [ite_eq_right hc]
    rw [SCKAScheme.oracleSendBrleak_run_eq, map_eq_bind_pure_comp]
    dsimp only [scheme, Function.comp_def]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have hv := sendRleak_exposure_eq .B rkem ecEk ecCt leak s.stB
        key msg epoch st coins hout
      simp only [hv, hc, ↓reduceIte]
      exact EvalDistEq.refl _

end oppRkemCKA
