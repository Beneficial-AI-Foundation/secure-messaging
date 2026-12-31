/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Tape.History

/-!
# Session keys in the recorded game

`KeysInTape` requires every session key in either party's table to equal the sender key
of the corresponding round. `TapeKeyInv` also requires the sampler to retain the same tape.

If the keys agree in every round, all queries preserve this invariant
(`recordedMode_preserves_keys`). Supplying the recorded key for an eligible real challenge
therefore preserves the adversary's output distribution (`fixedTargetTapeRun_real`).
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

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

section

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
    (c c' : CompletedSamplerState Par EK DK CT K RKey REnc) (ht : c.tape = tape)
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
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) (ht : c.tape = tape)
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
  z.2.tape = tape ∧ KeysInTape tape z.1

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- Initialization has empty session-key tables and retains the supplied complete tape. -/
theorem recordedTapeState_keys (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    TapeKeyInv tape (recordedTapeState (Sym := Sym) tape) := by
  constructor
  · simp [recordedTapeState]
  · constructor <;> intro e k h <;> cases h

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Every security query preserves key provenance on an agreeing completed tape. -/
theorem recordedGame_preserves_keys (b : Bool)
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
theorem recordedMode_preserves_keys (mode : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode) (TapeKeyInv tape) := by
  intro query z hz w hw
  exact recordedGame_preserves_keys leak hDet ecEk ecCt (challengeBit mode query)
    tape ha query z hz w hw

/-- A supplied challenge key changes no stored session key, so provenance is preserved. -/
theorem fixedTarget_preserves_keys
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    QueryImpl.PreservesInv (fixedTargetImpl leak hDet ecEk ecCt mode t key)
      (TapeKeyInv tape) := by
  intro query z hz w hw
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    simp only [fixedTargetImpl, QueryImpl.mk_apply, ite_true, StateT.run,
        mem_support_pure_iff] at hw
    subst w
    refine ⟨hz.1, ?_⟩
    change KeysInTape tape (fixedChallengeReply key t z.1).2
    unfold fixedChallengeReply
    split <;> exact hz.2
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq] at hw
    exact recordedMode_preserves_keys leak hDet ecEk ecCt _ tape ha query z hz w hw

/-- Every adaptive recorded execution on an agreeing tape retains session-key provenance. -/
theorem recordedMode_run_keys (mode : ℕ → Bool)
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
theorem fixedTarget_run_keys
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run
      (recordedTapeState tape))) : TapeKeyInv tape w.2 := by
  exact simulateQ_run_preservesInv _ _
    (fixedTarget_preserves_keys leak hDet ecEk ecCt mode t key tape ha) adv _
    (recordedTapeState_keys tape) w hw

end

/-! ## Supplying the recorded challenge key -/

/-- Each party's key at epoch `t` agrees with the corresponding tape entry. -/
theorem KeysInTape.key_eq {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    {t : ℕ} {key k : K} (ht : tapeKey tape t = some key)
    (hk : s.keyA t = some k ∨ s.keyB t = some k) : k = key := by
  have h : tapeKey tape t = some k := hk.elim (hs.1 t k) (hs.2 t k)
  exact Option.some.inj (h.symm.trans ht)

/-- Neither party has a session key outside the positive epoch interval of its tape. -/
theorem KeysInTape.unavailable {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {s : ProtocolGameState Par EK DK CT K Sym} (hs : KeysInTape tape s)
    {t : ℕ} (ht : ¬(0 < t ∧ t ≤ tape.rounds.length)) :
    s.keyA t = none ∧ s.keyB t = none := by
  constructor
  · cases hk : s.keyA t with
    | none => rfl
    | some k => exact (ht (tapeKey_some_bounds tape (hs.1 t k hk))).elim
  · cases hk : s.keyB t with
    | none => rfl
    | some k => exact (ht (tapeKey_some_bounds tape (hs.2 t k hk))).elim

/-- Real challenges return the supplied tape key whenever the challenge is eligible. -/
theorem oracleChall_real_tapeKey [SampleableType K]
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (t : ℕ) (key : K) (ht : tapeKey tape t = some key) :
    (oracleChall false _ _ _ _ t).run s = pure (fixedChallengeReply key t s) := by
  by_cases he : eligibleChallenge s t
  · have hc := he.1
    cases hA : s.keyA t with
    | none =>
      cases hB : s.keyB t with
      | none => simp [eligibleChallenge, hA, hB] at he
      | some k =>
        have hk := hs.key_eq ht (Or.inr hB)
        subst k
        simp [oracleChall, hA, hB, hc, fixedChallengeReply_accepted key t s he]
    | some k =>
      have hk := hs.key_eq ht (Or.inl hA)
      subst k
      simp [oracleChall, hA, hc, fixedChallengeReply_accepted key t s he]
  · rw [oracleChall_ineligible false t s he, fixedChallengeReply_refused key t s he]

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]
variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- Supplying the real tape key gives the same response and successor state as the real
selected challenge, while leaving every other epoch's challenge mode unchanged. -/
theorem fixedTarget_query_eq_real
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ht : tapeKey tape t = some key) (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : KeysInTape tape z.1) :
    (fixedTargetImpl leak hDet ecEk ecCt mode t key query).run z =
      (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t false) query).run z := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · by_cases he : e = t
    · subst e
      rw [recordedMode_challenge_run]
      simp only [Function.update_self]
      rw [oracleChall_real_tapeKey tape z.1 hz t key ht, map_pure]
      simp [fixedTargetImpl, StateT.run, fixedTargetReply]
    · simp only [fixedTargetImpl, he, ite_false, recordedModeImpl, challengeBit,
        Function.update_of_ne he]
  · rfl
  · rfl

/-- Supplying the real tape key also preserves execution stopped by any fixed state test. -/
theorem fixedTarget_stopped_eq_real
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) (ht : tapeKey tape t = some key)
    (stop : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand → Bool)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : TapeKeyInv tape z) :
    stoppedRun (fixedTargetImpl leak hDet ecEk ecCt mode t key) stop adv z =
      stoppedRun (recordedModeImpl leak hDet ecEk ecCt (Function.update mode t false))
        stop adv z := by
  symm
  apply stoppedRun_eq_of_state_map _ _ id (TapeKeyInv tape) stop stop
    ?_ ?_ (fun _ _ => rfl) adv z hz
  · exact fixedTarget_preserves_keys leak hDet ecEk ecCt mode t key tape ha
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      (fixedTarget_query_eq_real leak hDet ecEk ecCt mode t key tape ht query z hz.2).symm

/-- Adaptive recorded execution with a supplied key for the selected epoch's challenge. -/
def fixedTargetTapeRun
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool :=
  (simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run' (recordedTapeState tape)

/-- The real-target game selects its challenge key from the initialized tape. -/
theorem fixedTargetTapeRun_real
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (ht : tapeKey tape t = some key) :
    fixedTargetTapeRun leak hDet ecEk ecCt mode t key adv tape =
      recordedTapeRun leak hDet ecEk ecCt (Function.update mode t false) adv tape := by
  simpa only [stoppedRun_false, fixedTargetTapeRun, recordedTapeRun] using
    fixedTarget_stopped_eq_real leak hDet ecEk ecCt mode t key adv tape ha ht
      (fun _ => false) _ (recordedTapeState_keys tape)

/-- The random-target game supplies one independent uniform key before adaptive execution. -/
theorem fixedTargetTapeRun_random
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do
      let key ← $ᵗ K
      fixedTargetTapeRun leak hDet ecEk ecCt mode t key adv tape) =ᵈ
      recordedTapeRun leak hDet ecEk ecCt (Function.update mode t true) adv tape := by
  exact fixedTarget_presample_evalDist leak hDet ecEk ecCt mode t adv (recordedTapeState tape)

/-- Two challenge modes that agree on the tape's positive epochs answer each query identically
whenever the key tables have tape provenance. -/
theorem recordedMode_query_eq_on_tape
    (left right : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (hm : ∀ e, 0 < e → e ≤ tape.rounds.length → left e = right e)
    (query : (securitySpec leak Sym).Domain)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hz : KeysInTape tape z.1) :
    (recordedModeImpl leak hDet ecEk ecCt left query).run z =
      (recordedModeImpl leak hDet ecEk ecCt right query).run z := by
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n) <;> rfl
  · rfl
  · rfl
  · rw [recordedMode_challenge_run, recordedMode_challenge_run]
    by_cases he : 0 < e ∧ e ≤ tape.rounds.length
    · rw [hm e he.1 he.2]
    · obtain ⟨hA, hB⟩ := hz.unavailable he
      rw [oracleChall_unavailable _ _ e hA hB, oracleChall_unavailable _ _ e hA hB]
  · rfl
  · rfl

/-- An adaptive execution on an agreeing tape is independent of challenge modes at unavailable
zero or out-of-range epochs. -/
theorem recordedTapeRun_eq_on_tape
    (left right : ℕ → Bool) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (hm : ∀ e, 0 < e → e ≤ tape.rounds.length → left e = right e) :
    recordedTapeRun leak hDet ecEk ecCt left adv tape =
      recordedTapeRun leak hDet ecEk ecCt right adv tape := by
  apply run'_simulateQ_eq_of_query_map_eq_inv' _ _ (TapeKeyInv tape)
    id _ _ adv (recordedTapeState tape) (recordedTapeState_keys tape)
  · exact recordedMode_preserves_keys leak hDet ecEk ecCt left tape ha
  · intro query z hz
    simpa only [id_eq, Prod.map_id, id_map] using
      recordedMode_query_eq_on_tape leak hDet ecEk ecCt left right tape hm query z hz.2

end rleakSampler

end oppRkemCKA
