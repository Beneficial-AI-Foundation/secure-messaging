/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedGame
public import SecureMessaging.SCKA.OppRKEM.Security.MaskedSend

/-!
# Explicit query equations for the recorded security game

The completed sampler handles only primitive reads. Ambient randomness is independent of
its state; challenges and corruptions use the original game handlers. Ordinary sends erase
the coins from the same indexed send used by leaking sends.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Running ambient randomness under the completed interpreter preserves its entire tape. -/
theorem probImpl_completed_run {α : Type} (oa : ProbComp α)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (simulateQ probImpl oa)).run c =
      (fun a => (a, c)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, probImpl]
    change (do
      let answer ← (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t))
      (simulateQ completedSamplerFullImpl (simulateQ probImpl (oa answer))).run c) =
        (fun a => (a, c)) <$>
          ((liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) >>= oa)
    rw [map_bind]
    exact bind_congr fun answer => ih answer c

/-- The completed game is the product-state form of protocol queries interpreted on a tape. -/
theorem completedGameImpl_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (completedGameImpl leak hDet ecEk ecCt b t).run z =
      (fun w => (w.1.1, (w.1.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl
          ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1)).run z.2 := rfl

/-- An adversary's randomness query changes neither protocol state nor the completed tape. -/
theorem recordedGame_unif_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (n : ℕ)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.OUnif n))).run z =
      (fun a => (a, z)) <$> (unifSpec.query n : ProbComp _) := by
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl (simulateQ forgetImpl
      ((oppRkemCKA.sampledOracleUnif n).run z.1))).run z.2 = _
  simp only [oppRkemCKA.sampledOracleUnif, StateT.run,
    simulateQ_spec_query, forgetImpl, simulateQ_map,
    completedSamplerFullImpl, Functor.map_map, bind_pure_comp]
  rfl

/-- Recorded-game challenges and corruptions use the actual bookkeeping operations and
leave the completed primitive chain unchanged. -/
theorem recordedGame_bookkeeping_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : BookkeepingQuery)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b t.index).run z =
      (fun w => (w.1, (w.2, z.2))) <$>
        (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak) t.index).run
          z.1 := by
  cases t with
  | challenge e =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleChall b _ _ _ _ e).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl
  | corruptA =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleCorruptA vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl
  | corruptB =>
    change (fun w => (w.1.1, (w.1.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (simulateQ probImpl
        ((oracleCorruptB vuln _ _ _ ()).run z.1))).run z.2 = _
    rw [probImpl_completed_run]
    simp only [Functor.map_map]
    rfl

/-- The ordinary reply and protocol update obtained by discarding an indexed send's coins. -/
def ordinarySendReply [DecidableEq K] (role : Role)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    SendOutput Par EK DK CT K Sym RKey REnc →
      Option (ℕ × Option ℕ × Message Sym) × ProtocolGameState Par EK DK CT K Sym
  | none => (none, s)
  | some (key, msg, epoch, st, _) =>
    (some (epoch, key.map Prod.fst, msg),
      match role with
      | .A => sendAUpdate s key msg epoch st
      | .B => sendBUpdate s key msg epoch st)

/-- A's ordinary query is the coin-erasing projection of its indexed leaking send algorithm. -/
theorem sampledSecurity_sendA_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (s : ProtocolGameState Par EK DK CT K Sym) :
    (sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run s =
      ordinarySendReply .A s <$> (sampledSend (RKey := leak.KeygenRand)
        (REnc := leak.EncRand) ecEk ecCt s.stA) := by
  change simulateQ forgetImpl ((oppRkemCKA.sampledOracleSendA ecEk ecCt ()).run s) = _
  simp only [oppRkemCKA.sampledOracleSendA, StateT.run, simulateQ_bind]
  rw [← sampledSend_forget, bind_map_left]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro out
  cases out <;> rfl

/-- The version of `sampledSecurity_sendA_run` for B. -/
theorem sampledSecurity_sendB_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (s : ProtocolGameState Par EK DK CT K Sym) :
    (sampledSecurityImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run s =
      ordinarySendReply .B s <$> (sampledSend (RKey := leak.KeygenRand)
        (REnc := leak.EncRand) ecEk ecCt s.stB) := by
  change simulateQ forgetImpl ((oppRkemCKA.sampledOracleSendB ecEk ecCt ()).run s) = _
  simp only [oppRkemCKA.sampledOracleSendB, StateT.run, simulateQ_bind]
  rw [← sampledSend_forget, bind_map_left]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro out
  cases out <;> rfl

/-- A's ordinary query reads one indexed send result and discards only its returned coins. -/
theorem recordedGame_sendA_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run z =
      (fun w => let out := ordinarySendReply .A z.1 w.1; (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2 := by
  change (completedGameImpl leak hDet ecEk ecCt b
    (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run z = _
  rw [completedGameImpl_run, sampledSecurity_sendA_run, simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]

/-- The version of `recordedGame_sendA_run` for B. -/
theorem recordedGame_sendB_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run z =
      (fun w => let out := ordinarySendReply .B z.1 w.1; (out.1, (out.2, w.2))) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2 := by
  change (completedGameImpl leak hDet ecEk ecCt b
    (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run z = _
  rw [completedGameImpl_run, sampledSecurity_sendB_run, simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]

/-- Product-state execution of A's leaking send, with exposure checked before sampling. -/
theorem recordedGame_leakA_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA }, result.2))) := by
  change (completedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z = _
  rw [completedGameImpl_run]
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      ((sampledOracleSendArleak ecEk ecCt ()).run z.1)).run z.2 = _
  have hrun : (sampledOracleSendArleak (RKey := leak.KeygenRand)
      (REnc := leak.EncRand) ecEk ecCt ()).run z.1 =
      (if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z.1) else do
        let out ← sampledSend ecEk ecCt z.1.stA
        match out with
        | none => pure (none, z.1)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendAUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stA })) := by
    simp only [sampledOracleSendArleak, StateT.run]
    split
    · rfl
    · apply bind_congr
      intro out
      cases out <;> rfl
  rw [hrun]
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc, simulateQ_pure, StateT.run_pure]
  · simp only [hc, ite_false, simulateQ_bind, StateT.run_bind, map_bind]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> simp [simulateQ_pure, StateT.run_pure]

/-- Product-state execution of B's leaking send, with exposure checked before sampling. -/
theorem recordedGame_leakB_run {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z) else do
        let result ← (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2
        match result.1 with
        | none => pure (none, (z.1, result.2))
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            ({ sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB }, result.2))) := by
  change (completedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z = _
  rw [completedGameImpl_run]
  change (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl
      ((sampledOracleSendBrleak ecEk ecCt ()).run z.1)).run z.2 = _
  have hrun : (sampledOracleSendBrleak (RKey := leak.KeygenRand)
      (REnc := leak.EncRand) ecEk ecCt ()).run z.1 =
      (if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z.1) else do
        let out ← sampledSend ecEk ecCt z.1.stB
        match out with
        | none => pure (none, z.1)
        | some (key, msg, epoch, st, coins) =>
          pure (some (epoch, key.map Prod.fst, msg, coins),
            { sendBUpdate z.1 key msg epoch st with
              exposed := z.1.exposed ∪ plannedExposure z.1.stB })) := by
    simp only [sampledOracleSendBrleak, StateT.run]
    split
    · rfl
    · apply bind_congr
      intro out
      cases out <;> rfl
  rw [hrun]
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc, simulateQ_pure, StateT.run_pure]
  · simp only [hc, ite_false, simulateQ_bind, StateT.run_bind, map_bind]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> simp [simulateQ_pure, StateT.run_pure]

/-- Every completed-game query preserves suffix length, even on a tape that is not sampled
from the honest RKEM distribution. -/
theorem completedGame_preserves_length {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl.PreservesInv (completedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.2.1.length = z.2.1.remaining) := by
  intro t z hz w hw
  rw [completedGameImpl_run, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact simulateQ_run_preservesInv completedSamplerFullImpl _
    completedSamplerFull_preserves_length
    ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1) z.2 hz v hv

/-- Recorded receives and all other security queries preserve the completed suffix length
on arbitrary tapes. This invariant can therefore be used in the masked replay games. -/
theorem recordedGame_preserves_length {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) :
    QueryImpl.PreservesInv (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.2.1.length = z.2.1.remaining) := by
  intro t z hz w hw
  rcases t with (((((t | u) | u) | e) | u) | u)
  · rcases t with ((((n | u) | u) | n) | n)
    · exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
    · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
    · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
  · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
  · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
  · exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
  · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw
  · cases u; exact completedGame_preserves_length leak hDet ecEk ecCt b _ z hz w hw

end oppRkemCKA.rleakSampler
