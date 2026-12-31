/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Game
public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Send

/-!
# Masked security queries before exposure

For target epoch `t > 0`, `stopGameOutput` suppresses a reply if the resulting game state
exposes `t`.

Assume the tape suffix length equals the sampler's remaining round count. Each security
query preserves this equality (`recordedGame_preserves_length`). Masking the state before
the query preserves the distribution of the stopped reply and masks the successor state
(`recordedGame_query_stopped_mask`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-! ## Challenges and corruptions of protocol states -/

/-- Suppress a protocol response as soon as its successor exposes the target. -/
def stopProtocolOutput {α : Type} (t : ℕ) (w : α × ProtocolGameState Par EK DK CT K Sym) :
    Option α × ProtocolGameState Par EK DK CT K Sym :=
  (if t ∈ w.2.exposed then none else some w.1, w.2)

/-- Challenges commute with masking because their key tables and refusal conditions are
unchanged. This applies to both real and random challenge keys. -/
private theorem oracleChall_mask [SampleableType K] (b : Bool) (t e : ℕ) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    (oracleChall b _ _ _ _ e).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (oracleChall b _ _ _ _ e).run s := by
  by_cases hc : e ∈ s.exposed ∨ e ∈ s.challenged
  · simp [oracleChall, maskProtocol, hc]
  · cases hA : s.keyA e <;> cases hB : s.keyB e <;> cases b <;>
      simp [oracleChall, maskProtocol, hc, hA, hB, Functor.map_map]

/-- A's corruption commutes with masking when an exposing response is suppressed. -/
private theorem oracleCorruptA_stopped_mask {t : ℕ} (ht : 0 < t) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    stopProtocolOutput t <$>
      (oracleCorruptA vuln _ _ _ ()).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (stopProtocolOutput t <$> (oracleCorruptA vuln _ _ _ ()).run s) := by
  by_cases hc : vuln s.stA ∩ s.challenged ≠ ∅
  · simp [oracleCorruptA_run, maskProtocol, hc, stopProtocolOutput]
  · by_cases he : t ∈ s.exposed ∪ vuln s.stA
    · simp [oracleCorruptA_run, maskProtocol, hc, he, stopProtocolOutput]
    · have hv : t ∉ vuln s.stA := fun h => he (Finset.mem_union_right _ h)
      have hm := s.stA.maskSecrets_eq_of_not_vulnerable ht hv filler
      simp [oracleCorruptA_run, maskProtocol, hc, he, stopProtocolOutput, hm]

/-- B's corruption commutes with masking when an exposing response is suppressed. -/
private theorem oracleCorruptB_stopped_mask {t : ℕ} (ht : 0 < t) (filler : DK)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    stopProtocolOutput t <$>
      (oracleCorruptB vuln _ _ _ ()).run (maskProtocol t filler s) =
      (fun w => (w.1, maskProtocol t filler w.2)) <$>
        (stopProtocolOutput t <$> (oracleCorruptB vuln _ _ _ ()).run s) := by
  by_cases hc : vuln s.stB ∩ s.challenged ≠ ∅
  · simp [oracleCorruptB_run, maskProtocol, hc, stopProtocolOutput]
  · by_cases he : t ∈ s.exposed ∪ vuln s.stB
    · simp [oracleCorruptB_run, maskProtocol, hc, he, stopProtocolOutput]
    · have hv : t ∉ vuln s.stB := fun h => he (Finset.mem_union_right _ h)
      have hm := s.stB.maskSecrets_eq_of_not_vulnerable ht hv filler
      simp [oracleCorruptB_run, maskProtocol, hc, he, stopProtocolOutput, hm]

/-! ## Ordinary and leaking sends -/

/-- Suppress a full-game response whose successor exposes the selected target. -/
def stopGameOutput {α : Type} (t : ℕ)
    (w : α × CompletedGameState Par EK DK CT K Sym RKey REnc) :
    Option α × CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (if t ∈ w.2.1.exposed then none else some w.1, w.2)

/-- The stopping decision is unchanged when both parties and the tape are masked. -/
private theorem stopGameOutput_mask {α : Type} (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (w : α × CompletedGameState Par EK DK CT K Sym RKey REnc) :
    stopGameOutput t (w.1, maskGame t fill w.2) =
      ((stopGameOutput t w).1, maskGame t fill (stopGameOutput t w).2) := rfl

/-- Erasing a send's coins leaves an unchanged ordinary reply and the masked successor state. -/
private theorem ordinarySendReply_mask [DecidableEq K] (role : Role) (t e : ℕ)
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

/-- A leaking reply retains its ordinary fields while masking the returned coins and
successor state. -/
private theorem leakingSendReply_mask [DecidableEq K] (role : Role) (t e : ℕ)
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
    cases role <;>
      simp only [leakingSendReply, maskSendOutput, Option.map_some, ordinarySendReply,
        partyState, sendAUpdate_mask, sendBUpdate_mask] <;> rfl

/-- Masking preserves the stopped reply of every possible leaking send. -/
private theorem leakingSendReply_stopped_mask [DecidableEq K] (role : Role)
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

/-- If masking preserves a reply, it also preserves the decision to suppress it. -/
private theorem stopped_mask_of_mask {α : Type} (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (p q : ProbComp (α × CompletedGameState Par EK DK CT K Sym RKey REnc))
    (h : p =ᵈ (fun w => (w.1, maskGame t fill w.2)) <$> q) :
    stopGameOutput t <$> p =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$> q) := by
  have hm := EvalDistEq.map h (stopGameOutput t)
  simp only [Functor.map_map, stopGameOutput_mask] at hm ⊢
  exact hm

/-- The reply and successor of an ordinary send by `role` on a completed tape. -/
private def ordinarySendStep [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :=
  (fun w => let reply := ordinarySendReply role z.1 w.1; (reply.1, (reply.2, w.2))) <$>
    (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt (partyState role z.1))).run z.2

/-- An ordinary send preserves its reply and masks the successor state. -/
private theorem ordinarySendStep_mask [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    ordinarySendStep role ecEk ecCt (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> ordinarySendStep role ecEk ecCt z := by
  have hm := EvalDistEq.map
    (sampledSend_mask ecEk ecCt (partyState role z.1) t fill z.2 hlen)
    (fun w => let out := ordinarySendReply role (maskProtocol t fill.secret z.1) w.1
      (out.1, (out.2, w.2)))
  simp only [ordinarySendStep, Functor.map_map, ordinarySendReply_mask] at hm ⊢
  cases role <;> exact hm

/-- A leaking send rejects the query before sampling if it would expose a challenge. -/
private def leakingSendStep [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :=
  if plannedExposure (partyState role z.1) ∩ z.1.challenged ≠ ∅ then pure (none, z) else
    (fun w => let reply := leakingSendReply role z.1 w.1; (reply.1, (reply.2, w.2))) <$>
      (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt (partyState role z.1))).run z.2

/-- A leaking send commutes with masking when the first exposing reply is suppressed. -/
private theorem leakingSendStep_stopped_mask [DecidableEq K] (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    {t : ℕ} (ht : 0 < t) (fill : MaskFillers DK RKey REnc)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    stopGameOutput t <$> leakingSendStep role ecEk ecCt (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$>
        (stopGameOutput t <$> leakingSendStep role ecEk ecCt z) := by
  have hp : partyState role (maskGame t fill z).1 =
      (partyState role z.1).maskSecrets t fill.secret := by cases role <;> rfl
  have he : plannedExposure ((partyState role z.1).maskSecrets t fill.secret) =
      plannedExposure (partyState role z.1) := rfl
  have hC : (maskGame t fill z).1.challenged = z.1.challenged := rfl
  simp only [leakingSendStep, hp, he, hC]
  by_cases hc : plannedExposure (partyState role z.1) ∩ z.1.challenged ≠ ∅
  · simp [hc, stopGameOutput, maskGame, maskProtocol]
  · simp only [hc, ite_false, Functor.map_map]
    have hm := EvalDistEq.map
      (sampledSend_mask ecEk ecCt (partyState role z.1) t fill z.2 hlen)
      (fun w => let reply := leakingSendReply role (maskProtocol t fill.secret z.1) w.1
        stopGameOutput t (reply.1, (reply.2, w.2)))
    simp only [Functor.map_map] at hm
    refine hm.trans ?_
    simp only [map_eq_bind_pure_comp]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨out, sampler⟩ hout => ?_
    have hr := leakingSendReply_stopped_mask role ht fill z.1 ecEk ecCt z.2 hlen out sampler hout
    have hreply := congrArg (fun w => (w.1, (w.2, maskCompleted t fill sampler))) hr
    exact EvalDistEq.of_forall_prEvent_eq fun p =>
      congrArg (fun w => Pr{let x ← (pure w : ProbComp _)}[p x]) hreply

/-! ## Challenges and corruptions on a completed tape -/

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
  (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
  (ecCt : ErasureCodePayload CT Sym) (b : Bool)

/-- Challenges and corruptions commute with target masking in the stopped full game. -/
private theorem recordedGame_bookkeeping_stopped_mask {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (query : BookkeepingQuery)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    stopGameOutput t <$>
      (recordedGameImpl leak hDet ecEk ecCt b query.index).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b query.index).run z) := by
  have lift {α : Type} {p q : ProbComp (α × ProtocolGameState Par EK DK CT K Sym)}
      (h : p = q) :
      (fun w => (w.1, (w.2, maskCompleted t fill z.2))) <$> p =ᵈ
      (fun w => (w.1, (w.2, maskCompleted t fill z.2))) <$> q := by rw [h]
  cases query with
  | challenge e =>
    apply stopped_mask_of_mask
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := lift (oracleChall_mask b t e fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm
  | corruptA =>
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := lift (oracleCorruptA_stopped_mask ht fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm
  | corruptB =>
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := lift (oracleCorruptB_stopped_mask ht fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm

/-! ## All security queries -/

/-- In the completed game, the suffix length stays equal to the remaining round count. -/
private theorem completedGame_preserves_length :
    QueryImpl.PreservesInv (completedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.2.1.length = z.2.1.remaining) := by
  intro t z hz w hw
  rw [completedGameImpl_run, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact simulateQ_run_preservesInv completedSamplerFullImpl _
    completedSamplerFull_preserves_length
    ((sampledSecurityImpl leak hDet ecEk ecCt b t).run z.1) z.2 hz v hv

/-- In the recorded game, the suffix length stays equal to the remaining round count. -/
theorem recordedGame_preserves_length :
    QueryImpl.PreservesInv (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => z.2.2.1.length = z.2.1.remaining) := by
  intro t z hz w hw
  have hp := completedGame_preserves_length leak hDet ecEk ecCt b
  rcases t with (((((t | ⟨⟩) | ⟨⟩) | e) | ⟨⟩) | ⟨⟩)
  · rcases t with ((((n | ⟨⟩) | ⟨⟩) | n) | n)
    · exact hp _ z hz w hw
    · exact hp _ z hz w hw
    · exact hp _ z hz w hw
    all_goals
      simp only [recordedGameImpl, QueryImpl.mk_apply, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
  all_goals exact hp _ z hz w hw

/-- Masking preserves the joint distribution of each stopped reply and masked successor state. -/
theorem recordedGame_query_stopped_mask {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hlen : z.2.2.1.length = z.2.1.remaining) :
    stopGameOutput t <$> (recordedGameImpl leak hDet ecEk ecCt b query).run
      (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b query).run z) := by
  rcases query with (((((query | ⟨⟩) | ⟨⟩) | e) | ⟨⟩) | ⟨⟩)
  · rcases query with ((((n | ⟨⟩) | ⟨⟩) | n) | n)
    · apply stopped_mask_of_mask
      rw [recordedGame_unif_run, recordedGame_unif_run]
      simp only [Functor.map_map, EvalDistEq.refl]
    · rw [recordedGame_sendA_run, recordedGame_sendA_run]
      exact stopped_mask_of_mask _ _ _ _ (ordinarySendStep_mask .A ecEk ecCt t fill z hlen)
    · rw [recordedGame_sendB_run, recordedGame_sendB_run]
      exact stopped_mask_of_mask _ _ _ _ (ordinarySendStep_mask .B ecEk ecCt t fill z hlen)
    all_goals
      apply stopped_mask_of_mask
      simp only [recordedGameImpl, StateT.run, maskGame, maskCompleted, map_pure]
      rw [recordedReceiveStep_mask]
  · rw [recordedGame_leakA_map, recordedGame_leakA_map]
    exact leakingSendStep_stopped_mask .A ecEk ecCt ht fill z hlen
  · rw [recordedGame_leakB_map, recordedGame_leakB_map]
    exact leakingSendStep_stopped_mask .B ecEk ecCt ht fill z hlen
  · exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill (.challenge e) z
  · exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill .corruptA z
  · exact recordedGame_bookkeeping_stopped_mask leak hDet ecEk ecCt b ht fill .corruptB z

end oppRkemCKA.rleakSampler
