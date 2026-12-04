/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.TapeKeys

/-!
# Key provenance throughout the recorded security game

For every agreeing tape, each stored session key equals the sender key at the corresponding
positive tape epoch. This invariant holds under all security queries, including randomness
leaks, corruptions, and supplied-key challenges. It does not require the tape to be an honest
RKEM execution or the protocol's correctness flag to remain true.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Every entry in either party's key table is the key at that epoch in `tape`. -/
def KeysInTape (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) : Prop :=
  (∀ e k, s.keyA e = some k → tapeKey tape e = some k) ∧
  (∀ e k, s.keyB e = some k → tapeKey tape e = some k)

/-- Inserting a tape key preserves provenance of the entire key table. -/
private theorem table_update {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {table : ℕ → Option K} (h : ∀ e k, table e = some k → tapeKey tape e = some k)
    {e : ℕ} {k : K} (hk : tapeKey tape e = some k) :
    ∀ n key, Function.update table e (some k) n = some key → tapeKey tape n = some key := by
  intro n key hn
  by_cases he : n = e
  · subst n
    rw [Function.update_self] at hn
    exact hk.trans hn
  · rw [Function.update_of_ne he] at hn
    exact h n key hn

variable [DecidableEq K]

/-- Recording A's optional send key preserves provenance when that key belongs to the tape. -/
theorem KeysInTape.sendA {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, key = some (e, k) → tapeKey tape e = some k) :
    KeysInTape tape (sendAUpdate s key msg epoch st) := by
  rcases key with _ | ⟨e, k⟩
  · exact hs
  · exact ⟨table_update hs.1 (hk e k rfl), hs.2⟩

/-- The version of `KeysInTape.sendA` for B. -/
theorem KeysInTape.sendB {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, key = some (e, k) → tapeKey tape e = some k) :
    KeysInTape tape (sendBUpdate s key msg epoch st) := by
  rcases key with _ | ⟨e, k⟩
  · exact hs
  · exact ⟨hs.1, table_update hs.2 (hk e k rfl)⟩

/-- Recording A's optional receive key preserves provenance when it belongs to the tape. -/
theorem KeysInTape.recvA {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    (sent : ℕ) (key : Option (ℕ × K)) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, key = some (e, k) → tapeKey tape e = some k) :
    KeysInTape tape (recvAUpdate s sent key epoch st) := by
  rcases key with _ | ⟨e, k⟩
  · exact hs
  · exact ⟨table_update hs.1 (hk e k rfl), hs.2⟩

/-- The version of `KeysInTape.recvA` for B. -/
theorem KeysInTape.recvB {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    (sent : ℕ) (key : Option (ℕ × K)) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, key = some (e, k) → tapeKey tape e = some k) :
    KeysInTape tape (recvBUpdate s sent key epoch st) := by
  rcases key with _ | ⟨e, k⟩
  · exact hs
  · exact ⟨hs.1, table_update hs.2 (hk e k rfl)⟩

/-- A completed indexed send followed by ordinary bookkeeping preserves key provenance. -/
theorem ordinarySendReply_keys (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (s : ProtocolGameState Par EK DK CT K Sym)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (hs : KeysInTape tape s)
    (c c' : CompletedSamplerState Par EK DK CT K RKey REnc) (ht : completedTape c = tape)
    (out : SendOutput Par EK DK CT K Sym RKey REnc)
    (hw : (out, c') ∈ support
      ((simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run c)) :
    KeysInTape tape (ordinarySendReply role s out).2 := by
  rcases out with _ | ⟨key, msg, epoch, st', coins⟩
  · exact hs
  · have hk : ∀ e k, key = some (e, k) → tapeKey tape e = some k := by
      intro e k he
      rw [← ht]
      exact sampledSend_tapeKey ecEk ecCt st c c' _ hw he
    cases role
    · exact hs.sendA key msg epoch st' hk
    · exact hs.sendB key msg epoch st' hk

variable [DecidableEq Sym] [SampleableType K]

omit [SampleableType K] in
/-- Recorded receive bookkeeping preserves provenance on every agreeing tape. -/
theorem recordedReceiveStep_keys (role : Role)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (n : ℕ) (s : ProtocolGameState Par EK DK CT K Sym)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (hs : KeysInTape tape s)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) (ht : completedTape c = tape)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    KeysInTape tape (recordedReceiveStep role c.1.forget.transcript ecEk ecCt n s).2 := by
  have hk (st : State Par EK DK CT Sym) (msg : Message Sym)
      (key : Option (ℕ × K)) (epoch : ℕ) (st' : State Par EK DK CT Sym)
      (hr : recvRecorded c.1.forget.transcript ecEk ecCt st msg = some (key, epoch, st')) :
      ∀ e k, key = some (e, k) → tapeKey tape e = some k := by
    intro e k he
    subst key
    rw [← ht]
    exact recvRecorded_tapeKey ecEk ecCt st msg c (ht ▸ ha) hr
  cases role <;> simp only [recordedReceiveStep]
  · split
    · exact hs
    · split
      · exact hs
      · rename_i key epoch st' hr
        exact hs.recvA _ key epoch st' (hk _ _ _ _ _ hr)
  · split
    · exact hs
    · split
      · exact hs
      · rename_i key epoch st' hr
        exact hs.recvB _ key epoch st' (hk _ _ _ _ _ hr)

/-- Fixed complete tape together with provenance of the two protocol key tables. -/
def TapeKeyInv (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) : Prop :=
  completedTape z.2 = tape ∧ KeysInTape tape z.1

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialization has empty session-key tables and retains the supplied complete tape. -/
theorem recordedTapeState_keys (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    TapeKeyInv tape (recordedTapeState (Sym := Sym) tape) := by
  constructor
  · simp [recordedTapeState]
  · constructor <;> intro e k h <;> cases h

/-- Every security query preserves key provenance on an agreeing completed tape. -/
theorem recordedGame_preserves_keys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    QueryImpl.PreservesInv (recordedGameImpl leak hDet ecEk ecCt b) (TapeKeyInv tape) := by
  intro query z hz w hw
  refine ⟨recordedGame_preserves_tape leak hDet ecEk ecCt b tape query z hz.1 w hw, ?_⟩
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · rw [recordedGame_unif_run, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact hz.2
    · cases u
      rw [recordedGame_sendA_run, support_map] at hw
      obtain ⟨⟨out, c⟩, hout, rfl⟩ := hw
      exact ordinarySendReply_keys .A ecEk ecCt z.1.stA z.1 tape hz.2 z.2 c hz.1 out hout
    · cases u
      rw [recordedGame_sendB_run, support_map] at hw
      obtain ⟨⟨out, c⟩, hout, rfl⟩ := hw
      exact ordinarySendReply_keys .B ecEk ecCt z.1.stB z.1 tape hz.2 z.2 c hz.1 out hout
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact recordedReceiveStep_keys .A ecEk ecCt n z.1 tape hz.2 z.2 hz.1 ha
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact recordedReceiveStep_keys .B ecEk ecCt n z.1 tape hz.2 z.2 hz.1 ha
  · cases u
    rw [recordedGame_leakA_run] at hw
    split_ifs at hw with hc
    · obtain rfl := (mem_support_pure_iff _ _).mp hw
      exact hz.2
    · rw [mem_support_bind_iff] at hw
      obtain ⟨⟨out, c⟩, hout, hw⟩ := hw
      rcases out with _ | ⟨key, msg, epoch, st, coins⟩
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        exact hz.2
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        apply hz.2.sendA key msg epoch st
        intro e k he
        rw [← hz.1]
        exact sampledSend_tapeKey ecEk ecCt z.1.stA z.2 c _ hout he
  · cases u
    rw [recordedGame_leakB_run] at hw
    split_ifs at hw with hc
    · obtain rfl := (mem_support_pure_iff _ _).mp hw
      exact hz.2
    · rw [mem_support_bind_iff] at hw
      obtain ⟨⟨out, c⟩, hout, hw⟩ := hw
      rcases out with _ | ⟨key, msg, epoch, st, coins⟩
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        exact hz.2
      · obtain rfl := (mem_support_pure_iff _ _).mp hw
        apply hz.2.sendB key msg epoch st
        intro e k he
        rw [← hz.1]
        exact sampledSend_tapeKey ecEk ecCt z.1.stB z.2 c _ hout he
  · have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b (.challenge e) z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleChall_support b z.1 e (answer, state) hs with ⟨h, _⟩ | ⟨_, _, hs⟩
    · cases h
      exact hz.2
    · dsimp only at hs ⊢
      rw [hs]
      exact hz.2
  · cases u
    have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptA z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleCorruptA_support vuln z.1 (answer, state) hs with h | ⟨_, h⟩ <;>
      cases h <;> exact hz.2
  · cases u
    have hr := recordedGame_bookkeeping_run leak hDet ecEk ecCt b .corruptB z
    simp only [BookkeepingQuery.index] at hr
    rw [hr, support_map] at hw
    obtain ⟨⟨answer, state⟩, hs, rfl⟩ := hw
    rcases oracleCorruptB_support vuln z.1 (answer, state) hs with h | ⟨_, h⟩ <;>
      cases h <;> exact hz.2

/-- Per-epoch real/random challenge modes preserve the same tape-key invariant. -/
theorem recordedMode_preserves_keys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (mode : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode) (TapeKeyInv tape) := by
  intro query z hz w hw
  exact recordedGame_preserves_keys leak hDet ecEk ecCt (challengeBit mode query)
    tape ha query z hz w hw

/-- A supplied challenge key changes no stored session key, so provenance is preserved. -/
theorem fixedTarget_preserves_keys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    QueryImpl.PreservesInv (fixedTargetImpl leak hDet ecEk ecCt mode t key)
      (TapeKeyInv tape) := by
  intro query z hz w hw
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    simp only [fixedTargetImpl, StateT.run] at hw
    subst w
    refine ⟨hz.1, ?_⟩
    change KeysInTape tape (fixedChallengeReply key t z.1).2
    unfold fixedChallengeReply
    split <;> exact hz.2
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq] at hw
    exact recordedMode_preserves_keys leak hDet ecEk ecCt _ tape ha query z hz w hw

/-- Every adaptive recorded execution on an agreeing tape retains session-key provenance. -/
theorem recordedMode_run_keys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (mode : ℕ → Bool)
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (recordedModeImpl leak hDet ecEk ecCt mode) adv).run
      (recordedTapeState tape))) : TapeKeyInv tape w.2 := by
  exact simulateQ_run_preservesInv _ _
    (recordedMode_preserves_keys leak hDet ecEk ecCt mode tape ha) adv _
    (recordedTapeState_keys tape) w hw

/-- The supplied-key game also preserves key provenance throughout adaptive execution. -/
theorem fixedTarget_run_keys {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run
      (recordedTapeState tape))) : TapeKeyInv tape w.2 := by
  exact simulateQ_run_preservesInv _ _
    (fixedTarget_preserves_keys leak hDet ecEk ecCt mode t key tape ha) adv _
    (recordedTapeState_keys tape) w hw

end oppRkemCKA.rleakSampler
