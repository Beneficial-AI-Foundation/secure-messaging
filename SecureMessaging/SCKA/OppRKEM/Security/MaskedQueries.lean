/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedBookkeeping
public import SecureMessaging.SCKA.OppRKEM.Security.MaskedCoins

/-!
# Security queries on a target-masked chain

Ordinary sends, recorded receives, and challenges retain their responses under the mask.
Corruptions and leaking sends retain their responses as long as they do not expose the target.
The stopped interpreter suppresses an exposing response before the adversary can use it.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Suppress a full-game response whose successor exposes the selected target. -/
def stopGameOutput {α : Type} (t : ℕ)
    (w : α × CompletedGameState Par EK DK CT K Sym RKey REnc) :
    Option α × CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (if t ∈ w.2.1.exposed then none else some w.1, w.2)

/-- The stopping decision is unchanged when both parties and the tape are masked. -/
theorem stopGameOutput_mask {α : Type} (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (w : α × CompletedGameState Par EK DK CT K Sym RKey REnc) :
    stopGameOutput t (w.1, maskGame t fill w.2) =
      ((stopGameOutput t w).1, maskGame t fill (stopGameOutput t w).2) := rfl

/-- Erasing a send's coins leaves an unchanged ordinary reply and the masked successor state. -/
theorem ordinarySendReply_mask [DecidableEq K] (role : Role) (t e : ℕ)
    (fill : MaskFillers DK RKey REnc) (s : ProtocolGameState Par EK DK CT K Sym)
    (out : SendOutput Par EK DK CT K Sym RKey REnc) :
    ordinarySendReply role (maskProtocol t fill.secret s) (maskSendOutput t fill e out) =
      let w := ordinarySendReply role s out
      (w.1, maskProtocol t fill.secret w.2) := by
  cases out with
  | none => rfl
  | some out =>
    rcases out with ⟨key, msg, epoch, st, coins⟩
    cases role <;>
      simp only [maskSendOutput, Option.map_some, ordinarySendReply,
        sendAUpdate_mask, sendBUpdate_mask]

/-- A's ordinary send has the same reply and masked successor distribution. -/
theorem recordedGame_sendA_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$>
        (recordedGameImpl leak hDet ecEk ecCt b
          (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendA)).run z := by
  rw [recordedGame_sendA_run, recordedGame_sendA_run]
  have hm := EvalDistEq.map
    (sampledSend_mask ecEk ecCt z.1.stA t fill z.2 hlen)
    (fun w => let out := ordinarySendReply .A (maskProtocol t fill.secret z.1) w.1
      (out.1, (out.2, w.2)))
  simp only [Functor.map_map, ordinarySendReply_mask] at hm ⊢
  exact hm

/-- The version of `recordedGame_sendA_mask` for B. -/
theorem recordedGame_sendB_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$>
        (recordedGameImpl leak hDet ecEk ecCt b
          (sckaSecuritySpec.OCorrectness sckaCorrectnessSpec.OSendB)).run z := by
  rw [recordedGame_sendB_run, recordedGame_sendB_run]
  have hm := EvalDistEq.map
    (sampledSend_mask ecEk ecCt z.1.stB t fill z.2 hlen)
    (fun w => let out := ordinarySendReply .B (maskProtocol t fill.secret z.1) w.1
      (out.1, (out.2, w.2)))
  simp only [Functor.map_map, ordinarySendReply_mask] at hm ⊢
  exact hm

/-- Select a party's local state from the protocol security game. -/
def partyState (role : Role) (s : ProtocolGameState Par EK DK CT K Sym) : State Par EK DK CT Sym :=
  match role with
  | .A => s.stA
  | .B => s.stB

/-- Selecting a party commutes with target masking. -/
theorem partyState_mask (role : Role) (t : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    partyState role (maskProtocol t filler s) = (partyState role s).maskSecrets t filler := by
  cases role <;> rfl

/-- The leaking reply and exposure update obtained from a successful indexed send. -/
def leakingSendReply [DecidableEq K] (role : Role)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    SendOutput Par EK DK CT K Sym RKey REnc →
      Option (ℕ × Option ℕ × Message Sym × SendRand RKey REnc) ×
        ProtocolGameState Par EK DK CT K Sym
  | none => (none, s)
  | some (key, msg, epoch, st, coins) =>
    (some (epoch, key.map Prod.fst, msg, coins),
      { (ordinarySendReply role s (some (key, msg, epoch, st, coins))).2 with
        exposed := s.exposed ∪ plannedExposure (partyState role s) })

/-- A leaking reply retains its ordinary fields while masking the returned coins and
successor state. -/
theorem leakingSendReply_mask [DecidableEq K] (role : Role) (t e : ℕ)
    (fill : MaskFillers DK RKey REnc) (s : ProtocolGameState Par EK DK CT K Sym)
    (out : SendOutput Par EK DK CT K Sym RKey REnc) :
    leakingSendReply role (maskProtocol t fill.secret s) (maskSendOutput t fill e out) =
      let w := leakingSendReply role s out
      (w.1.map (fun (epoch, key, msg, coins) => (epoch, key, msg, maskCoins t fill e coins)),
        maskProtocol t fill.secret w.2) := by
  cases out with
  | none => rfl
  | some out =>
    rcases out with ⟨key, msg, epoch, st, coins⟩
    cases role with
    | A =>
      simp only [leakingSendReply, maskSendOutput, Option.map_some, ordinarySendReply,
        partyState]
      rw [sendAUpdate_mask]
      rfl
    | B =>
      simp only [leakingSendReply, maskSendOutput, Option.map_some, ordinarySendReply,
        partyState]
      rw [sendBUpdate_mask]
      rfl

/-- A supported leaking reply is unchanged by masking until it exposes the target; that
exposing reply is suppressed before reaching the adversary. -/
theorem leakingSendReply_stopped_mask [DecidableEq K] (role : Role)
    {t : ℕ} (ht : 0 < t) (fill : MaskFillers DK RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining)
    (out : SendOutput Par EK DK CT K Sym RKey REnc)
    (c' : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : (out, c') ∈ support ((simulateQ completedSamplerFullImpl
      (sampledSend ecEk ecCt (partyState role s))).run c)) :
    stopProtocolOutput t (leakingSendReply role (maskProtocol t fill.secret s)
      (maskSendOutput t fill (sendPrimitiveEpoch (partyState role s)) out)) =
      let w := stopProtocolOutput t (leakingSendReply role s out)
      (w.1, maskProtocol t fill.secret w.2) := by
  cases out with
  | none => rfl
  | some out =>
    rcases out with ⟨key, msg, epoch, st, coins⟩
    rw [leakingSendReply_mask]
    by_cases he : t ∈ s.exposed ∪ plannedExposure (partyState role s)
    · simp only [leakingSendReply, Option.map_some, stopProtocolOutput, maskProtocol,
        he, ite_true]
    · have hv : t ∉ plannedExposure (partyState role s) :=
        fun h => he (Finset.mem_union_right _ h)
      have hm := sampledSend_nonexposing_coins ecEk ecCt (partyState role s)
        ht fill hv c hlen (key, msg, epoch, st, coins) c' hw
      simp only [leakingSendReply, Option.map_some, stopProtocolOutput, maskProtocol,
        he, ite_false, hm]

/-- A's leaking query applies its refusal test before mapping the indexed send result. -/
theorem recordedGame_leakA_map {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z =
      if plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅ then pure (none, z) else
        (fun w => let reply := leakingSendReply .A z.1 w.1; (reply.1, (reply.2, w.2))) <$>
          (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stA)).run z.2 := by
  rw [recordedGame_leakA_run]
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false, map_eq_bind_pure_comp]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> rfl

/-- A's leaking query commutes with masking when an exposing reply is suppressed. -/
theorem recordedGame_leakA_stopped_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    stopGameOutput t <$>
      (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run
        (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendArleak).run z) := by
  rw [recordedGame_leakA_map, recordedGame_leakA_map]
  have hp : plannedExposure (maskGame t fill z).1.stA = plannedExposure z.1.stA := rfl
  have hC : (maskGame t fill z).1.challenged = z.1.challenged := rfl
  rw [hp, hC]
  by_cases hc : plannedExposure z.1.stA ∩ z.1.challenged ≠ ∅
  · simp [hc, stopGameOutput, maskGame, maskProtocol]
  · simp only [hc, ite_false, Functor.map_map]
    have hm := EvalDistEq.map
      (sampledSend_mask ecEk ecCt z.1.stA t fill z.2 hlen)
      (fun w => let reply := leakingSendReply .A (maskProtocol t fill.secret z.1) w.1
        stopGameOutput t (reply.1, (reply.2, w.2)))
    simp only [Functor.map_map] at hm
    refine hm.trans ?_
    simp only [map_eq_bind_pure_comp]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨out, sampler⟩ hout => ?_
    have hr := leakingSendReply_stopped_mask .A ht fill z.1 ecEk ecCt z.2 hlen
      out sampler hout
    have he := congrArg (fun w => (w.1, (w.2, maskCompleted t fill sampler))) hr
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      congrArg (fun w => Pr{let x ← (pure w : ProbComp _)}[p x]) he

/-- B's leaking query applies its refusal test before mapping the indexed send result. -/
theorem recordedGame_leakB_map {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z =
      if plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅ then pure (none, z) else
        (fun w => let reply := leakingSendReply .B z.1 w.1; (reply.1, (reply.2, w.2))) <$>
          (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt z.1.stB)).run z.2 := by
  rw [recordedGame_leakB_run]
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc]
  · simp only [hc, ite_false, map_eq_bind_pure_comp]
    apply bind_congr
    rintro ⟨out, sampler⟩
    cases out <;> rfl

/-- B's leaking query commutes with masking when an exposing reply is suppressed. -/
theorem recordedGame_leakB_stopped_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    stopGameOutput t <$>
      (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run
        (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b sckaSecuritySpec.OSendBrleak).run z) := by
  rw [recordedGame_leakB_map, recordedGame_leakB_map]
  have hp : plannedExposure (maskGame t fill z).1.stB = plannedExposure z.1.stB := rfl
  have hC : (maskGame t fill z).1.challenged = z.1.challenged := rfl
  rw [hp, hC]
  by_cases hc : plannedExposure z.1.stB ∩ z.1.challenged ≠ ∅
  · simp [hc, stopGameOutput, maskGame, maskProtocol]
  · simp only [hc, ite_false, Functor.map_map]
    have hm := EvalDistEq.map
      (sampledSend_mask ecEk ecCt z.1.stB t fill z.2 hlen)
      (fun w => let reply := leakingSendReply .B (maskProtocol t fill.secret z.1) w.1
        stopGameOutput t (reply.1, (reply.2, w.2)))
    simp only [Functor.map_map] at hm
    refine hm.trans ?_
    simp only [map_eq_bind_pure_comp]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨out, sampler⟩ hout => ?_
    have hr := leakingSendReply_stopped_mask .B ht fill z.1 ecEk ecCt z.2 hlen
      out sampler hout
    have he := congrArg (fun w => (w.1, (w.2, maskCompleted t fill sampler))) hr
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      congrArg (fun w => Pr{let x ← (pure w : ProbComp _)}[p x]) he

end oppRkemCKA.rleakSampler
