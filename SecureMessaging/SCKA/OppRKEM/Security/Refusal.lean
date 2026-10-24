/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Basic
import SecureMessaging.SCKA.Correctness

/-!
# Deciding leaking-send exposure before sampling

For every successful send, the epochs exposed by its coins are determined by the input state.
The exposure check therefore cannot select candidates according to their sampled values.
In particular, an exposure conflict makes the leaking-send oracle return `none` and preserve
the entire game state; its random choices can be omitted altogether.
-/

namespace oppRkemCKA

open OracleComp SCKAScheme

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Epochs that a successful leaking send from `st` will expose, determined before sampling. -/
def plannedExposure (st : State Par EK DK CT Sym) : Finset ℕ :=
  if canAdvance st then roundExposure (st.res.resEpoch + 2)
  else if canEncaps st then roundExposure st.res.resEpoch else ∅

/-- On every successful send, the leakage exposure depends only on the input state. -/
theorem sendWith_exposure_eq
    (keygen : Par → ProbComp ((EK × DK) × RKey))
    (encaps : Par → EK → DK → ProbComp ((CT × K × DK) × REnc))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State Par EK DK CT Sym) (coins : SendRand RKey REnc)
    (hout : some (key, msg, epoch, st', coins) ∈
      support (sendWith keygen encaps ecEk ecCt st)) :
    vulnRleak st coins = plannedExposure st := by
  simp only [sendWith, mem_support_bind_iff] at hout
  obtain ⟨⟨fresh, keyCoins⟩, hgen, out, henc, hout⟩ := hout
  cases out with
  | none => simp at hout
  | some out =>
    rcases out with ⟨emittedKey, ready, encCoins⟩
    simp only [mem_support_pure_iff] at hout
    cases hemit : emitSend ecEk ecCt emittedKey ready with
    | none => simp [hemit] at hout
    | some out =>
      rcases out with ⟨key', msg', epoch', ready'⟩
      simp only [hemit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hout
      have hcoins := hout.2.2.2.2
      subst coins
      cases ha : canAdvance st with
      | true =>
        simp only [prepareSendWith, ha, ↓reduceIte, mem_support_bind_iff,
          mem_support_pure_iff, Prod.mk.injEq] at hgen
        obtain ⟨⟨keys, r⟩, _, _, hcoins⟩ := hgen
        simp [vulnRleak, plannedExposure, ha, hcoins]
      | false =>
        simp only [prepareSendWith, ha, Bool.false_eq_true, ↓reduceIte,
          mem_support_pure_iff, Prod.mk.injEq] at hgen
        have hf := hgen.1
        subst fresh
        have hk := hgen.2
        subst keyCoins
        cases hc : canEncaps st with
        | false =>
          simp only [prepareEncapsWith, hc, Bool.false_eq_true, ↓reduceIte,
            mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at henc
          have he := henc.2.2
          subst encCoins
          simp [vulnRleak, plannedExposure, ha, hc]
        | true =>
          cases hek : st.res.ekPeer st.res.resEpoch with
          | none => simp [prepareEncapsWith, hc, hek] at henc
          | some ek =>
            cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
            | none => simp [prepareEncapsWith, hc, hek, hdk] at henc
            | some dk =>
              simp only [prepareEncapsWith, hc, ↓reduceIte, hek, hdk,
                mem_support_bind_iff, mem_support_pure_iff, Option.some.injEq,
                Prod.mk.injEq] at henc
              obtain ⟨⟨⟨ct, k, dk'⟩, r⟩, _, _, _, hcoins⟩ := henc
              simp [vulnRleak, plannedExposure, ha, hc, hcoins]

/-- A's leaking-send exposure is fixed by A's input state. -/
theorem sendArleak_exposure_eq (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : State Par EK DK CT Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State Par EK DK CT Sym) (coins : SendRand leak.KeygenRand leak.EncRand)
    (hout : some (key, msg, epoch, st', coins) ∈
      support (sendArleak rkem ecEk ecCt leak st)) :
    vulnRleak st coins = plannedExposure st :=
  sendWith_exposure_eq _ _ _ _ _ _ _ _ _ _ hout

/-- B's leaking-send exposure is fixed by B's input state. -/
theorem sendBrleak_exposure_eq (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : State Par EK DK CT Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State Par EK DK CT Sym) (coins : SendRand leak.KeygenRand leak.EncRand)
    (hout : some (key, msg, epoch, st', coins) ∈
      support (sendBrleak rkem ecEk ecCt leak st)) :
    vulnRleak st coins = plannedExposure st :=
  sendWith_exposure_eq _ _ _ _ _ _ _ _ _ _ hout

/-- An exposure conflict in A's leaking send can be refused before any random choices, without
changing the joint distribution of the answer and game state. -/
theorem oracleSendArleak_refuse_before_sampling
    (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K] [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak)
    (s : GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym))
    (hconflict : plannedExposure s.stA ∩ s.challenged ≠ ∅) :
    (oracleSendArleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
      (pure (none, s) : ProbComp _) := by
  have hrun :
      (oracleSendArleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
        (do
          let _ ← sendArleak rkem ecEk ecCt leak s.stA
          pure (none, s) : ProbComp _) := by
    simp only [oracleSendArleak, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_monadLift, monadLift_self, bind_assoc, scheme]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, state, coins⟩
      have hv := sendArleak_exposure_eq rkem ecEk ecCt leak s.stA
        key msg epoch state coins hout
      simp only [hv]
      rw [ite_eq_left hconflict]
      exact EvalDistEq.refl _
  exact hrun.trans (OracleComp.EvalDistEq.bind_const _ _)

/-- The version of `oracleSendArleak_refuse_before_sampling` for B. -/
theorem oracleSendBrleak_refuse_before_sampling
    (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K] [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak)
    (s : GameState (State Par EK DK CT Sym) (State Par EK DK CT Sym) K (Message Sym))
    (hconflict : plannedExposure s.stB ∩ s.challenged ≠ ∅) :
    (oracleSendBrleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
      (pure (none, s) : ProbComp _) := by
  have hrun :
      (oracleSendBrleak vulnRleak (scheme rkem hDet ecEk ecCt leak) ()).run s =ᵈ
        (do
          let _ ← sendBrleak rkem ecEk ecCt leak s.stB
          pure (none, s) : ProbComp _) := by
    simp only [oracleSendBrleak, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_monadLift, monadLift_self, bind_assoc, scheme]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, state, coins⟩
      have hv := sendBrleak_exposure_eq rkem ecEk ecCt leak s.stB
        key msg epoch state coins hout
      simp only [hv]
      rw [ite_eq_left hconflict]
      exact EvalDistEq.refl _
  exact hrun.trans (OracleComp.EvalDistEq.bind_const _ _)


/-- The joint reply and state of A's leaking send, with the exposure conflict decided before
sampling and the successful exposure set determined by the input state. -/
theorem oracleSendArleak_run_planned
    (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K] [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak)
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
    exact oracleSendArleak_refuse_before_sampling rkem hDet ecEk ecCt leak s hc
  · rw [ite_eq_right hc]
    simp only [oracleSendArleak, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_monadLift, monadLift_self, bind_assoc, scheme]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have hv := sendArleak_exposure_eq rkem ecEk ecCt leak s.stA
        key msg epoch st coins hout
      simp only [hv, hc, ↓reduceIte]
      cases key <;> simp [sendAUpdate, knownPrefix, StateT.run_set]


/-- The joint reply and state of B's leaking send, with the exposure conflict decided before
sampling and the successful exposure set determined by the input state. -/
theorem oracleSendBrleak_run_planned
    (rkem : RKEMScheme ProbComp Par EK DK CT K) [DecidableEq K] [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak)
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
    exact oracleSendBrleak_refuse_before_sampling rkem hDet ecEk ecCt leak s hc
  · rw [ite_eq_right hc]
    simp only [oracleSendBrleak, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_monadLift, monadLift_self, bind_assoc, scheme]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun out hout => ?_
    cases out with
    | none => exact EvalDistEq.refl _
    | some out =>
      rcases out with ⟨key, msg, epoch, st, coins⟩
      have hv := sendBrleak_exposure_eq rkem ecEk ecCt leak s.stB
        key msg epoch st coins hout
      simp only [hv, hc, ↓reduceIte]
      cases key <;> simp [sendBUpdate, knownPrefix, StateT.run_set]

end oppRkemCKA
