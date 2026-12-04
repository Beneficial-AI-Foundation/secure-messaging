/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.ReplacedOperations

/-!
# Game bookkeeping under session-key replacement

Replace each present session key at the selected epoch, preserving its presence flag. On
states satisfying tape provenance, replacing a newly recorded key and the existing key tables
preserves the correctness checks as well as the public responses. The security game's exposure
and challenge sets are unchanged.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Replace a present key at the selected epoch, retaining all absence flags. -/
def replaceKeyTable (t : ℕ) (key : K) (table : ℕ → Option K) : ℕ → Option K :=
  fun e => (table e).map fun k => if e = t then key else k

/-- Shared-key replacement preserves whether each table entry is present. -/
@[simp] theorem replaceKeyTable_isSome (t : ℕ) (key : K) (table : ℕ → Option K) (e : ℕ) :
    (replaceKeyTable t key table e).isSome = (table e).isSome := by
  unfold replaceKeyTable
  cases table e <;> rfl

/-- Shared-key replacement preserves whether each table entry is absent. -/
@[simp] theorem replaceKeyTable_isNone (t : ℕ) (key : K) (table : ℕ → Option K) (e : ℕ) :
    (replaceKeyTable t key table e).isNone = (table e).isNone := by
  unfold replaceKeyTable
  cases table e <;> rfl

/-- Inserting a shared key commutes with simultaneous replacement of table and inserted key. -/
theorem replaceKeyTable_update (t : ℕ) (key : K) (table : ℕ → Option K) (e : ℕ) (k : K) :
    replaceKeyTable t key (Function.update table e (some k)) =
      Function.update (replaceKeyTable t key table) e (some (if e = t then key else k)) := by
  funext n
  by_cases he : n = e <;> simp [replaceKeyTable, he, Function.update_of_ne]

/-- Shared-key replacement leaves every known-prefix check unchanged. -/
@[simp] theorem knownPrefix_replaceKeys (t : ℕ) (key : K) (table : ℕ → Option K) (n : ℕ) :
    knownPrefix (replaceKeyTable t key table) n = knownPrefix table n := by
  simp [knownPrefix]

/-- Replace the selected key in both protocol tables, preserving the correctness flag. -/
def replaceProtocolKeys (t : ℕ) (key : K) (s : ProtocolGameState Par EK DK CT K Sym) :
    ProtocolGameState Par EK DK CT K Sym :=
  { s with keyA := replaceKeyTable t key s.keyA, keyB := replaceKeyTable t key s.keyB }

/-- Apply the same shared-key replacement to protocol tables and completed primitive tape. -/
def replaceGameKeys (t : ℕ) (key : K)
    (z : CompletedGameState Par EK DK CT K Sym RKey REnc) :
    CompletedGameState Par EK DK CT K Sym RKey REnc :=
  (replaceProtocolKeys t key z.1, replaceCompletedKeys t key z.2)

variable [DecidableEq K]

/-- Agreement checks are unchanged when any present old value equals the incoming key. -/
private theorem agreement_check_replace (t : ℕ) (key : K) (table : ℕ → Option K)
    (e : ℕ) (k : K) (h : ∀ old, table e = some old → old = k) :
    ((replaceKeyTable t key table e).isNone ||
      replaceKeyTable t key table e == some (if e = t then key else k)) =
      ((table e).isNone || table e == some k) := by
  cases hv : table e with
  | none => simp [replaceKeyTable, hv]
  | some old =>
    have he := h old hv
    subst old
    simp [replaceKeyTable, hv]

omit [DecidableEq K] in
/-- Tape provenance identifies every present peer key with a newly recorded tape key. -/
private theorem table_agrees {tape : ChainTapeRleak Par EK DK CT K RKey REnc}
    {table : ℕ → Option K} (h : ∀ e k, table e = some k → tapeKey tape e = some k)
    {e : ℕ} {k : K} (hk : tapeKey tape e = some k) :
    ∀ old, table e = some old → old = k := by
  intro old ho
  exact Option.some.inj ((h e old ho).symm.trans hk)

/-- A's send bookkeeping commutes with replacement when the recorded key has tape provenance. -/
theorem sendAUpdate_replaceKeys (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (report : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, report = some (e, k) → tapeKey tape e = some k) :
    sendAUpdate (replaceProtocolKeys t key s) (replaceKeyReport t key report) msg epoch st =
      replaceProtocolKeys t key (sendAUpdate s report msg epoch st) := by
  rcases report with _ | ⟨e, k⟩
  · simp only [sendAUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_none,
      knownPrefix_replaceKeys]
    rfl
  · have ha := agreement_check_replace t key s.keyB e k
      (table_agrees hs.2 (hk e k rfl))
    simp only [replaceKeyTable_isNone] at ha
    simp only [sendAUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_some,
      replaceKeyTable_isNone, ha, ← replaceKeyTable_update, knownPrefix_replaceKeys]
    rfl

/-- B's send bookkeeping commutes with replacement when the recorded key has tape provenance. -/
theorem sendBUpdate_replaceKeys (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (report : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, report = some (e, k) → tapeKey tape e = some k) :
    sendBUpdate (replaceProtocolKeys t key s) (replaceKeyReport t key report) msg epoch st =
      replaceProtocolKeys t key (sendBUpdate s report msg epoch st) := by
  rcases report with _ | ⟨e, k⟩
  · simp only [sendBUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_none,
      knownPrefix_replaceKeys]
    rfl
  · have ha := agreement_check_replace t key s.keyA e k
      (table_agrees hs.1 (hk e k rfl))
    simp only [replaceKeyTable_isNone] at ha
    simp only [sendBUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_some,
      replaceKeyTable_isNone, ha, ← replaceKeyTable_update, knownPrefix_replaceKeys]
    rfl

/-- A's recv bookkeeping commutes with replacement when the recorded key has tape provenance. -/
theorem recvAUpdate_replaceKeys (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (report : Option (ℕ × K)) (sent : ℕ) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, report = some (e, k) → tapeKey tape e = some k) :
    recvAUpdate (replaceProtocolKeys t key s) sent (replaceKeyReport t key report) epoch st =
      replaceProtocolKeys t key (recvAUpdate s sent report epoch st) := by
  rcases report with _ | ⟨e, k⟩
  · simp [recvAUpdate, replaceProtocolKeys, replaceKeyReport]
  · have ha := agreement_check_replace t key s.keyB e k
      (table_agrees hs.2 (hk e k rfl))
    simp only [replaceKeyTable_isNone] at ha
    simp only [recvAUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_some,
      replaceKeyTable_isNone, ha, ← replaceKeyTable_update, knownPrefix_replaceKeys]

/-- B's recv bookkeeping commutes with replacement when the recorded key has tape provenance. -/
theorem recvBUpdate_replaceKeys (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (report : Option (ℕ × K)) (sent : ℕ) (epoch : ℕ) (st : State Par EK DK CT Sym)
    (hk : ∀ e k, report = some (e, k) → tapeKey tape e = some k) :
    recvBUpdate (replaceProtocolKeys t key s) sent (replaceKeyReport t key report) epoch st =
      replaceProtocolKeys t key (recvBUpdate s sent report epoch st) := by
  rcases report with _ | ⟨e, k⟩
  · simp [recvBUpdate, replaceProtocolKeys, replaceKeyReport]
  · have ha := agreement_check_replace t key s.keyA e k
      (table_agrees hs.1 (hk e k rfl))
    simp only [replaceKeyTable_isNone] at ha
    simp only [recvBUpdate, replaceProtocolKeys, replaceKeyReport, Option.map_some,
      replaceKeyTable_isNone, ha, ← replaceKeyTable_update, knownPrefix_replaceKeys]

/-- Ordinary sends reveal the same message and epoch after shared-key replacement. -/
theorem ordinarySendReply_replaceKeys (role : Role) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (s : ProtocolGameState Par EK DK CT K Sym) (hs : KeysInTape tape s)
    (out : SendOutput Par EK DK CT K Sym RKey REnc)
    (hk : ∀ result e k, out = some result → result.1 = some (e, k) →
      tapeKey tape e = some k) :
    ordinarySendReply role (replaceProtocolKeys t key s) (replaceSendOutputKeys t key out) =
      let w := ordinarySendReply role s out
      (w.1, replaceProtocolKeys t key w.2) := by
  rcases out with _ | ⟨report, msg, epoch, st, coins⟩
  · rfl
  · have hr : ∀ e k, report = some (e, k) → tapeKey tape e = some k := by
      intro e k he
      exact hk _ e k rfl he
    cases role <;>
      simp only [ordinarySendReply, replaceSendOutputKeys, Option.map_some,
        replaceKeyReport_epoch]
    · rw [sendAUpdate_replaceKeys t key tape s hs report msg epoch st hr]
    · rw [sendBUpdate_replaceKeys t key tape s hs report msg epoch st hr]

variable [DecidableEq Sym]

/-- Recorded receive queries preserve their entire public response under key replacement. -/
theorem recordedReceiveStep_replaceKeys (role : Role) (t : ℕ) (key : K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (n : ℕ) (s : ProtocolGameState Par EK DK CT K Sym)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (hs : KeysInTape tape s)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) (ht : completedTape c = tape)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    recordedReceiveStep role (replaceSamplerKeys t key c.1).forget.transcript ecEk ecCt n
      (replaceProtocolKeys t key s) =
      let w := recordedReceiveStep role c.1.forget.transcript ecEk ecCt n s
      (w.1, replaceProtocolKeys t key w.2) := by
  have hk (st : State Par EK DK CT Sym) (msg : Message Sym)
      (report : Option (ℕ × K)) (epoch : ℕ) (st' : State Par EK DK CT Sym)
      (hr : recvRecorded c.1.forget.transcript ecEk ecCt st msg = some (report, epoch, st')) :
      ∀ e k, report = some (e, k) → tapeKey tape e = some k := by
    intro e k he
    subst report
    rw [← ht]
    exact recvRecorded_tapeKey ecEk ecCt st msg c (ht ▸ ha) hr
  cases role with
  | A =>
    simp only [recordedReceiveStep, replaceProtocolKeys]
    cases hm : s.msgB n with
    | none => rfl
    | some msg =>
      rcases msg with ⟨msg, sent⟩
      dsimp only
      rw [recvRecorded_replaceKeys]
      cases hr : recvRecorded c.1.forget.transcript ecEk ecCt s.stA msg with
      | none => rfl
      | some out =>
        rcases out with ⟨report, epoch, st⟩
        simp only [Option.map_some, replaceKeyReport_epoch]
        exact congrArg (fun state => (some (epoch, report.map Prod.fst), state))
          (recvAUpdate_replaceKeys t key tape s hs report sent epoch st (hk _ _ _ _ _ hr))
  | B =>
    simp only [recordedReceiveStep, replaceProtocolKeys]
    cases hm : s.msgA n with
    | none => rfl
    | some msg =>
      rcases msg with ⟨msg, sent⟩
      dsimp only
      rw [recvRecorded_replaceKeys]
      cases hr : recvRecorded c.1.forget.transcript ecEk ecCt s.stB msg with
      | none => rfl
      | some out =>
        rcases out with ⟨report, epoch, st⟩
        simp only [Option.map_some, replaceKeyReport_epoch]
        exact congrArg (fun state => (some (epoch, report.map Prod.fst), state))
          (recvBUpdate_replaceKeys t key tape s hs report sent epoch st (hk _ _ _ _ _ hr))

variable [SampleableType K]

omit [DecidableEq K] [DecidableEq Sym] in
/-- Challenges at other epochs observe unchanged keys and commute with replacement. -/
theorem oracleChall_replaceKeys (b : Bool) (t e : ℕ) (key : K) (hne : e ≠ t)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    (oracleChall b _ _ _ _ e).run (replaceProtocolKeys t key s) =
      (fun w => (w.1, replaceProtocolKeys t key w.2)) <$>
        (oracleChall b _ _ _ _ e).run s := by
  by_cases hc : e ∈ s.exposed ∨ e ∈ s.challenged
  · simp [oracleChall, replaceProtocolKeys, hc]
  · cases hA : s.keyA e <;> cases hB : s.keyB e <;> cases b <;>
      simp [oracleChall, replaceProtocolKeys, replaceKeyTable, hc, hA, hB, hne, Functor.map_map]

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- The supplied target reply depends on key presence but not on the stored key values. -/
theorem fixedChallengeReply_replaceKeys (t : ℕ) (replacement supplied : K)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    fixedChallengeReply supplied t (replaceProtocolKeys t replacement s) =
      let w := fixedChallengeReply supplied t s
      (w.1, replaceProtocolKeys t replacement w.2) := by
  have he : eligibleChallenge (replaceProtocolKeys t replacement s) t ↔
      eligibleChallenge s t := by
    simp [eligibleChallenge, replaceProtocolKeys]
  simp only [fixedChallengeReply, he]
  split <;> rfl

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- A's corruption reveals local primitive state, which shared-key replacement preserves. -/
theorem oracleCorruptA_replaceKeys (t : ℕ) (key : K)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    (oracleCorruptA vuln _ _ _ ()).run (replaceProtocolKeys t key s) =
      (fun w => (w.1, replaceProtocolKeys t key w.2)) <$>
        (oracleCorruptA vuln _ _ _ ()).run s := by
  by_cases hc : vuln s.stA ∩ s.challenged ≠ ∅
  · simp [oracleCorruptA_run, replaceProtocolKeys, hc]
  · simp [oracleCorruptA_run, replaceProtocolKeys, hc]

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- B's corruption reveals local primitive state, which shared-key replacement preserves. -/
theorem oracleCorruptB_replaceKeys (t : ℕ) (key : K)
    (s : ProtocolGameState Par EK DK CT K Sym) :
    (oracleCorruptB vuln _ _ _ ()).run (replaceProtocolKeys t key s) =
      (fun w => (w.1, replaceProtocolKeys t key w.2)) <$>
        (oracleCorruptB vuln _ _ _ ()).run s := by
  by_cases hc : vuln s.stB ∩ s.challenged ≠ ∅
  · simp [oracleCorruptB_run, replaceProtocolKeys, hc]
  · simp [oracleCorruptB_run, replaceProtocolKeys, hc]

end oppRkemCKA.rleakSampler
