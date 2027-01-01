/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Replacement.Game

/-!
# Security queries under key replacement

Fix an epoch `t` on a tape with matching sender and receiver keys. When the game answers
challenges at `t` with a supplied key and stops at the first exposure of `t`, changing the
stored key of epoch `t` preserves the adversary's output (`fixedTarget_stopped_replaceKeys`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace Security

/-- Selecting a party's local state ignores replacement in the key tables. -/
theorem partyState_replaceKeys (role : Role) (t : ℕ) (key : K)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    partyState role (replaceProtocolKeys t key s) = partyState role s := by
  cases role <;> rfl

/-- A leaking send preserves its reply, including all coins, under key replacement. -/
theorem leakingSendReply_replaceKeys [DecidableEq K] (role : Role) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (out : SendOutput Par EK DK CT K Sym RKey REnc)
    (hk : ∀ result e k, out = some result → result.1 = some (e, k) →
      tapeKey tape e = some k) :
    leakingSendReply role (replaceProtocolKeys t key s) (replaceSendOutputKeys t key out) =
      let w := leakingSendReply role s out
      (w.1, replaceProtocolKeys t key w.2) := by
  rcases out with _ | ⟨report, msg, epoch, st, coins⟩
  · rfl
  · have hr := ordinarySendReply_replaceKeys role t key tape s hs
      (some (report, msg, epoch, st, coins)) hk
    change ordinarySendReply role (replaceProtocolKeys t key s)
      (some (replaceKeyReport t key report, msg, epoch, st, coins)) = _ at hr
    simp only [leakingSendReply, replaceSendOutputKeys, Option.map_some,
      replaceKeyReport_epoch, partyState_replaceKeys]
    rw [hr]
    rfl

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Non-target recorded queries commute with key replacement under tape provenance. -/
theorem recordedGame_query_replaceKeys
    (b : Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (query : (securitySpec leak Sym).Domain)
    (hne : query ≠ Sum.inl (Sum.inl (Sum.inr t)))
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    (recordedGameImpl leak hDet ecEk ecCt b query).run (replaceGameKeys t key z) =
      (fun w => (w.1, replaceGameKeys t key w.2)) <$>
        (recordedGameImpl leak hDet ecEk ecCt b query).run z := by
  have hs (st : State Par EK DK CT Sym)
      (w : SendOutput Par EK DK CT K Sym leak.KeygenRand leak.EncRand ×
        CompletedSamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
      (hw : w ∈ support ((simulateQ completedSamplerFullImpl
        (sampledSend ecEk ecCt st)).run z.2)) :
      ∀ result e k, w.1 = some result → result.1 = some (e, k) → tapeKey tape e = some k := by
    intro result e k hr hk
    rw [← hz.1]
    exact sampledSend_tapeKey ecEk ecCt st z.2 w.2 result (hr ▸ hw) hk
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · rw [recordedGame_unif_run, recordedGame_unif_run]
      simp only [Functor.map_map]
    · cases u
      rw [recordedGame_sendA_run, recordedGame_sendA_run]
      change (fun w => let out := ordinarySendReply .A (replaceProtocolKeys t key z.1) w.1
        (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run
          (replaceCompletedKeys t key z.2) = _
      rw [sampledSend_replaceKeys]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro w hw
      have hr := ordinarySendReply_replaceKeys .A t key tape z.1 hz.2 w.1
        (hs z.1.stA w hw)
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key w.2))
        : ProbComp _)) hr
    · cases u
      rw [recordedGame_sendB_run, recordedGame_sendB_run]
      change (fun w => let out := ordinarySendReply .B (replaceProtocolKeys t key z.1) w.1
        (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run
          (replaceCompletedKeys t key z.2) = _
      rw [sampledSend_replaceKeys]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro w hw
      have hr := ordinarySendReply_replaceKeys .B t key tape z.1 hz.2 w.1
        (hs z.1.stB w hw)
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key w.2))
        : ProbComp _)) hr
    · simp only [recordedGameImpl, StateT.run, map_pure]
      have hr := recordedReceiveStep_replaceKeys .A t key ecEk ecCt n z.1 tape hz.2
        z.2 hz.1 ha
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key z.2))
        : ProbComp _)) hr
    · simp only [recordedGameImpl, StateT.run, map_pure]
      have hr := recordedReceiveStep_replaceKeys .B t key ecEk ecCt n z.1 tape hz.2
        z.2 hz.1 ha
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key z.2))
        : ProbComp _)) hr
  · cases u
    rw [recordedGame_leakA_map, recordedGame_leakA_map]
    have hp : (replaceGameKeys t key z).1.stA = z.1.stA := rfl
    have hc : (replaceGameKeys t key z).1.challenged = z.1.challenged := rfl
    rw [hp, hc]
    by_cases href : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
    · simp [href]
    · simp only [href, ite_false]
      change (fun w => let out := leakingSendReply .A (replaceProtocolKeys t key z.1) w.1
        (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run
          (replaceCompletedKeys t key z.2) = _
      rw [sampledSend_replaceKeys]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro w hw
      have hr := leakingSendReply_replaceKeys .A t key tape z.1 hz.2 w.1
        (hs z.1.stA w hw)
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key w.2))
        : ProbComp _)) hr
  · cases u
    rw [recordedGame_leakB_map, recordedGame_leakB_map]
    have hp : (replaceGameKeys t key z).1.stB = z.1.stB := rfl
    have hc : (replaceGameKeys t key z).1.challenged = z.1.challenged := rfl
    rw [hp, hc]
    by_cases href : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
    · simp [href]
    · simp only [href, ite_false]
      change (fun w => let out := leakingSendReply .B (replaceProtocolKeys t key z.1) w.1
        (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run
          (replaceCompletedKeys t key z.2) = _
      rw [sampledSend_replaceKeys]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro w hw
      have hr := leakingSendReply_replaceKeys .B t key tape z.1 hz.2 w.1
        (hs z.1.stB w hw)
      exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t key w.2))
        : ProbComp _)) hr
  · have he : e ≠ t := fun h => hne (h ▸ rfl)
    have hleft := recordedGame_bookkeeping_run leak hDet ecEk ecCt b (.challenge e)
      (replaceGameKeys t key z)
    have hright := recordedGame_bookkeeping_run leak hDet ecEk ecCt b (.challenge e) z
    simp only [BookkeepingQuery.index] at hleft hright
    rw [hleft, hright]
    change (fun w => (w.1, (w.2, replaceCompletedKeys t key z.2))) <$>
      (oracleChall b _ _ _ _ e).run (replaceProtocolKeys t key z.1) = _
    rw [oracleChall_replaceKeys b t e key he z.1]
    simp only [Functor.map_map]
    rfl
  · cases u
    have hleft := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptA
      (replaceGameKeys t key z)
    have hright := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptA z
    simp only [BookkeepingQuery.index] at hleft hright
    rw [hleft, hright]
    change (fun w => (w.1, (w.2, replaceCompletedKeys t key z.2))) <$>
      (oracleCorruptA vuln _ _ _ ()).run (replaceProtocolKeys t key z.1) = _
    rw [oracleCorruptA_replaceKeys t key z.1]
    simp only [Functor.map_map]
    rfl
  · cases u
    have hleft := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptB
      (replaceGameKeys t key z)
    have hright := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptB z
    simp only [BookkeepingQuery.index] at hleft hright
    rw [hleft, hright]
    change (fun w => (w.1, (w.2, replaceCompletedKeys t key z.2))) <$>
      (oracleCorruptB vuln _ _ _ ()).run (replaceProtocolKeys t key z.1) = _
    rw [oracleCorruptB_replaceKeys t key z.1]
    simp only [Functor.map_map]
    rfl

/-- Supplying the selected challenge separately makes every security query commute with
replacement of the stored key of epoch `t`, jointly in answer and successor state. -/
theorem fixedTarget_query_replaceKeys
    (mode : ℕ → Bool) (t : ℕ) (replacement supplied : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    (fixedTargetImpl leak hDet ecEk ecCt mode t supplied query).run
      (replaceGameKeys t replacement z) =
      (fun w => (w.1, replaceGameKeys t replacement w.2)) <$>
        (fixedTargetImpl leak hDet ecEk ecCt mode t supplied query).run z := by
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    simp only [fixedTargetImpl, StateT.run]
    change pure (fixedTargetReply supplied t (replaceGameKeys t replacement z)) = _
    have hr := fixedChallengeReply_replaceKeys t replacement supplied z.1
    exact congrArg (fun out => (pure (out.1, (out.2, replaceCompletedKeys t replacement z.2))
      : ProbComp _)) hr
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t supplied query hq]
    exact recordedGame_query_replaceKeys leak hDet ecEk ecCt
      (challengeBit (Function.update mode t true) query) t replacement tape ha query hq z hz

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialization from the replaced tape changes only the selected key records in its sampler. -/
theorem recordedTapeState_replaceKeys (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    recordedTapeState (Sym := Sym) (replaceTapeKeys t key tape) =
      replaceGameKeys t key (recordedTapeState tape) := by
  simp [recordedTapeState, replaceGameKeys, replaceProtocolKeys,
    replaceTapeKeys, replaceCompletedKeys, replaceSamplerKeys, replaceRoundsKeys,
    completedFromTape, initialSamplerState, initGameState]
  rfl

/-! ## Stopping at exposure -/

/-- A supplied-key execution stopped at the target's first exposure is independent of the
stored key of epoch `t`. The map preserves exposure and every other game field. -/
theorem fixedTarget_stopped_replaceKeys
    (mode : ℕ → Bool) (t : ℕ) (replacement supplied : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t supplied)
      (fun z => decide (t ∈ z.1.exposed)) adv (replaceGameKeys t replacement z) =
      stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t supplied)
        (fun z => decide (t ∈ z.1.exposed)) adv z := by
  apply stoppedRun_eq_of_state_map _ _ (replaceGameKeys t replacement) (TapeKeyInv tape)
    _ _ ?_ ?_ (fun _ _ => rfl) adv z hz
  · exact fixedTarget_preserves_keys leak hDet ecEk ecCt mode t supplied tape ha
  · intro query z hz
    exact fixedTarget_query_replaceKeys leak hDet ecEk ecCt mode t replacement supplied
      tape ha query z hz

end Security

end oppRkemCKA
