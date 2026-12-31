/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Tape.Keys

/-!
# Replacing one session key

`replaceTapeKeys t key` sets both session keys in round `t` to `key`. It leaves the RKEM
key pairs, ciphertexts and coins unchanged.

After replacement, sends and receives differ only in the session key reported for epoch `t`
(`sampledSend_replaceKeys`, `recvRecorded_replaceKeys`).
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

/-- Replace both session-key records at epoch `t`, retaining the rest of the round. -/
def replaceRoundKeys (t : ℕ) (key : K) (e : ℕ)
    (r : ChainRoundRleak EK DK CT K RKey REnc) : ChainRoundRleak EK DK CT K RKey REnc :=
  { r with senderKey := if e = t then key else r.senderKey
           receiverKey := if e = t then key else r.receiverKey }

/-- Replace shared keys in consecutive round records starting at epoch `e`. -/
def replaceRoundsKeys (t : ℕ) (key : K) (e : ℕ) :
    List (ChainRoundRleak EK DK CT K RKey REnc) → List (ChainRoundRleak EK DK CT K RKey REnc)
  | [] => []
  | r :: rest => replaceRoundKeys t key e r :: replaceRoundsKeys t key (e + 1) rest

/-- Shared-key replacement leaves the number of rounds unchanged. -/
@[simp] theorem replaceRoundsKeys_length (t : ℕ) (key : K) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (replaceRoundsKeys t key e rounds).length = rounds.length := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih => simp [replaceRoundsKeys, ih]

/-- Replacement respects concatenation when the suffix starts after the prefix epochs. -/
theorem replaceRoundsKeys_append (t : ℕ) (key : K) (e : ℕ)
    (xs ys : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    replaceRoundsKeys t key e (xs ++ ys) =
      replaceRoundsKeys t key e xs ++ replaceRoundsKeys t key (e + xs.length) ys := by
  induction xs generalizing e with
  | nil => simp [replaceRoundsKeys]
  | cons r rest ih =>
    simp only [List.cons_append, replaceRoundsKeys, ih, List.length_cons]
    rw [show e + 1 + rest.length = e + (rest.length + 1) by omega]

/-- Replace the selected shared key in the history of the online sampler. -/
def replaceSamplerKeys (t : ℕ) (key : K) (s : SamplerState Par EK DK CT K RKey REnc) :
    SamplerState Par EK DK CT K RKey REnc :=
  { s with history := replaceRoundsKeys t key 1 s.history }

/-- Replace shared keys in the history and suffix at their absolute epochs. -/
def replaceCompletedKeys (t : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (replaceSamplerKeys t key c.1, (replaceRoundsKeys t key (c.1.history.length + 1) c.2.1, c.2.2))

/-- Replace the selected session-key records throughout an initialized tape. -/
def replaceTapeKeys (t : ℕ) (key : K) (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with rounds := replaceRoundsKeys t key 1 tape.rounds }

/-- Completing the transformed sampler yields exactly the transformed complete tape. -/
theorem completedTape_replaceKeys (t : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    CompletedSamplerState.tape (replaceCompletedKeys t key c) = replaceTapeKeys t key (c.tape) := by
  simp [CompletedSamplerState.tape, replaceCompletedKeys, replaceSamplerKeys, replaceTapeKeys,
    replaceRoundsKeys_append, Nat.add_comm]

/-- Advancing the sampler commutes with replacing the next completed round's shared keys. -/
theorem replaceSamplerKeys_advance (t : ℕ) (key : K)
    (s : SamplerState Par EK DK CT K RKey REnc) (r : ChainRoundRleak EK DK CT K RKey REnc) :
    replaceSamplerKeys t key (s.advance r) =
      (replaceSamplerKeys t key s).advance (replaceRoundKeys t key (s.history.length + 1) r) := by
  simp [replaceSamplerKeys, SamplerState.advance, replaceRoundsKeys_append,
    replaceRoundsKeys, replaceRoundKeys, Nat.add_comm]

/-- Shared-key replacement has no effect on the next fresh pair or its coins. -/
theorem suffixFresh_replaceKeys (t : ℕ) (key : K) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixFresh (replaceRoundsKeys t key e suffix.1, suffix.2) = suffixFresh suffix := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds <;> rfl

/-- Shared-key replacement also preserves the following fresh pair and its coins. -/
theorem suffixNextFresh_replaceKeys (t : ℕ) (key : K) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixNextFresh (replaceRoundsKeys t key e suffix.1, suffix.2) = suffixNextFresh suffix := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds with
  | nil => rfl
  | cons r rest => exact suffixFresh_replaceKeys t key (e + 1) (rest, fresh)

/-- Transform a successful encapsulation's shared key, leaving ciphertext, secret, and coins. -/
def replaceEncapsKey (t : ℕ) (key : K) (e : ℕ) (enc : (CT × K × DK) × REnc) :
    (CT × K × DK) × REnc :=
  ((enc.1.1, if e = t then key else enc.1.2.1, enc.1.2.2), enc.2)

/-- Shared-key replacement in the response to a primitive query at current prefix length `n`. -/
def replaceAnswerKey (t : ℕ) (key : K) (n : ℕ) :
    (query : SamplerQuery) → (samplerSpec EK DK CT K RKey REnc).Range query →
      (samplerSpec EK DK CT K RKey REnc).Range query
  | .position, pos => pos
  | .current, fresh => fresh
  | .next, fresh => fresh
  | .encaps, enc => enc.map (replaceEncapsKey t key (n + 1))

/-- Completed primitive queries commute with replacement jointly in their answer and state. -/
theorem completedSampler_replaceKeys (t : ℕ) (key : K) (query : SamplerQuery)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (completedSamplerImpl query).run (replaceCompletedKeys t key c) =
      (fun w => (replaceAnswerKey t key c.1.history.length query w.1,
        replaceCompletedKeys t key w.2)) <$> (completedSamplerImpl query).run c := by
  rcases c with ⟨s, rounds, fresh⟩
  cases query with
  | position =>
    simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
      StateT.run]
  | current =>
    simp only [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, StateT.run,
      map_pure, replaceAnswerKey]
    rw [suffixFresh_replaceKeys t key (s.history.length + 1) (rounds, fresh)]
  | next =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
        StateT.run, hz]
    · simp only [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, StateT.run,
        hz, ite_false, map_pure, replaceAnswerKey]
      rw [suffixNextFresh_replaceKeys t key (s.history.length + 1) (rounds, fresh)]
  | encaps =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
        StateT.run, hz]
    · cases hs : s.current <;> cases rounds <;>
        simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
          replaceEncapsKey, replaceRoundsKeys, replaceRoundKeys, StateT.run, hz, hs,
          SamplerState.advance, replaceRoundsKeys_append, Nat.add_comm]

/-- Indexed generation is unchanged by replacement of session-key records. -/
theorem requestFresh_replaceKeys (t e : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestFresh e)).run (replaceCompletedKeys t key c) =
      (fun w => (w.1, replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestFresh e)).run c := by
  have hn : (replaceCompletedKeys t key c).1.history.length = c.1.history.length := by
    simp [replaceCompletedKeys, replaceSamplerKeys]
  simp only [requestFresh_completed, hn]
  by_cases hc : e = c.1.history.length + 1
  · simp only [hc, ite_true]
    rw [completedSampler_replaceKeys t key .current c]
    simp [Functor.map_map, replaceAnswerKey]
  · simp only [hc, ite_false]
    by_cases he : e = c.1.history.length + 2
    · simp only [he, ite_true]
      exact completedSampler_replaceKeys t key .next c
    · simp [he]

/-- Indexed encapsulation replaces exactly the requested epoch's shared key. -/
theorem requestEncaps_replaceKeys (t e : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestEncaps e)).run (replaceCompletedKeys t key c) =
      (fun w => (w.1.map (replaceEncapsKey t key e), replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestEncaps e)).run c := by
  have hn : (replaceCompletedKeys t key c).1.history.length = c.1.history.length := by
    simp [replaceCompletedKeys, replaceSamplerKeys]
  simp only [requestEncaps_completed, hn]
  by_cases he : e = c.1.history.length + 1
  · simp only [he, ite_true]
    exact completedSampler_replaceKeys t key .encaps c
  · simp [he]

/-! ## Sends and receives -/

/-- Replace the shared key in an optional epoch/key report precisely at epoch `t`. -/
def replaceKeyReport (t : ℕ) (key : K) : Option (ℕ × K) → Option (ℕ × K) :=
  Option.map fun (e, k) => (e, if e = t then key else k)

/-- Shared-key replacement leaves an optional epoch report unchanged. -/
@[simp] theorem replaceKeyReport_epoch (t : ℕ) (key : K) (out : Option (ℕ × K)) :
    (replaceKeyReport t key out).map Prod.fst = out.map Prod.fst := by
  cases out <;> rfl

/-- Replace the optional shared-key result of a send, retaining every observable field. -/
def replaceSendOutputKeys (t : ℕ) (key : K) :
    SendOutput Par EK DK CT K Sym RKey REnc → SendOutput Par EK DK CT K Sym RKey REnc :=
  Option.map fun (k, msg, epoch, st, coins) => (replaceKeyReport t key k, msg, epoch, st, coins)

/-- Message emission returns the supplied optional key without inspecting it. -/
theorem emitSend_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (key : K) (report : Option (ℕ × K)) :
    emitSend ecEk ecCt (replaceKeyReport t key report) st =
      (emitSend ecEk ecCt report st).map fun (k, msg, epoch, next) =>
        (replaceKeyReport t key k, msg, epoch, next) := by
  unfold emitSend
  split
  · cases st.req.ek <;> rfl
  · split <;> rfl

/-- Attaching primitive coins commutes with session-key replacement. -/
theorem emitWithCoins_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (key : K) (report : Option (ℕ × K))
    (keyCoins : Option RKey) (encCoins : Option REnc) :
    emitWithCoins ecEk ecCt (replaceKeyReport t key report) st keyCoins encCoins =
      replaceSendOutputKeys t key (emitWithCoins ecEk ecCt report st keyCoins encCoins) := by
  simp only [emitWithCoins, emitSend_replaceKeys, replaceSendOutputKeys, Option.map_map]
  rfl

/-- Encapsulation installation uses the unchanged ciphertext and updated secret key. -/
theorem emitEncapsulation_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (key : K) (keyCoins : Option RKey) (enc : (CT × K × DK) × REnc) :
    emitEncapsulation ecEk ecCt st keyCoins
      (replaceEncapsKey t key st.res.resEpoch.toNat enc) =
      replaceSendOutputKeys t key (emitEncapsulation ecEk ecCt st keyCoins enc) := by
  simpa only [emitEncapsulation, replaceEncapsKey, replaceKeyReport, Option.map_some] using
    emitWithCoins_replaceKeys ecEk ecCt (installEncaps st enc.1.1 enc.1.2.2) t key
      (some (st.res.resEpoch.toNat, enc.1.2.1)) keyCoins (some enc.2)

/-- Final send stages commute with replacement jointly in their result and sampler state. -/
theorem sampledFinish_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (key : K) (keyCoins : Option RKey)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (sampledFinish ecEk ecCt st keyCoins)).run
      (replaceCompletedKeys t key c) =
      (fun w => (replaceSendOutputKeys t key w.1, replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (sampledFinish ecEk ecCt st keyCoins)).run c := by
  unfold sampledFinish
  by_cases hc : canEncaps st = true
  · simp only [hc, ite_true]
    cases hek : st.res.ekPeer st.res.resEpoch with
    | none => simp [simulateQ_pure, replaceSendOutputKeys]
    | some ek =>
      cases hdk : st.req.dk.lookup (st.res.resEpoch + 1) with
      | none => simp [simulateQ_pure, replaceSendOutputKeys]
      | some dk =>
        simp only [simulateQ_bind, StateT.run_bind]
        rw [requestEncaps_replaceKeys]
        simp only [bind_map_left, map_bind]
        apply bind_congr
        rintro ⟨enc, next⟩
        cases enc with
        | none => simp [simulateQ_pure, replaceSendOutputKeys]
        | some enc =>
          simp only [Option.map_some, Option.bind_some, simulateQ_pure,
            StateT.run_pure, map_pure, emitEncapsulation_replaceKeys]
  · have he := emitWithCoins_replaceKeys (REnc := REnc) ecEk ecCt st t key none keyCoins none
    simp only [replaceKeyReport, Option.map_none] at he
    simp only [hc]
    exact congrArg (fun out => (pure (out, replaceCompletedKeys t key c) : ProbComp _)) he

/-- Complete sends commute with replacement, including speculative generation and refusal. -/
theorem sampledSend_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym)
    (t : ℕ) (key : K) (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run
      (replaceCompletedKeys t key c) =
      (fun w => (replaceSendOutputKeys t key w.1, replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (sampledSend ecEk ecCt st)).run c := by
  unfold sampledSend
  by_cases ha : canAdvance st = true
  · simp only [ha, ite_true, simulateQ_bind, StateT.run_bind]
    rw [requestFresh_replaceKeys]
    simp only [bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨fresh, next⟩
    cases fresh with
    | none => simp [simulateQ_pure, replaceSendOutputKeys]
    | some fresh => exact sampledFinish_replaceKeys ecEk ecCt _ t key _ next
  · simp only [ha]
    exact sampledFinish_replaceKeys ecEk ecCt st t key none c

/-- Reading the `n`th transformed round applies replacement at absolute epoch `e + n`. -/
theorem replaceRoundsKeys_getElem? (t : ℕ) (key : K) (e n : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (replaceRoundsKeys t key e rounds)[n]? =
      (rounds[n]?).map (replaceRoundKeys t key (e + n)) := by
  induction rounds generalizing e n with
  | nil => simp [replaceRoundsKeys]
  | cons r rest ih =>
    cases n with
    | zero => simp [replaceRoundsKeys]
    | succ n =>
      simp only [replaceRoundsKeys, List.getElem?_cons_succ, ih]
      rw [show e + 1 + n = e + (n + 1) by omega]

/-- Recorded decapsulation returns the replaced key and the original updated public key. -/
theorem transcript_decaps_replaceKeys (t : ℕ) (key : K)
    (s : SamplerState Par EK DK CT K RKey REnc) (e : ℤ) :
    (((replaceSamplerKeys t key s).forget.transcript e).enc.map
      fun r => (r.receiverKey, r.updated.1)) =
    ((s.forget.transcript e).enc.map
      fun r => (if e.toNat = t then key else r.receiverKey, r.updated.1)) := by
  change ((if 0 < e then ((replaceRoundsKeys t key 1 s.history).map
    ChainRoundRleak.toChainRound)[e.toNat - 1]? else none).map _) = _
  by_cases he : 0 < e
  · simp only [he, ite_true, List.getElem?_map, replaceRoundsKeys_getElem?,
      Option.map_map, oppRkemCKA.SamplerState.transcript, SamplerState.forget]
    rw [show 1 + (e.toNat - 1) = e.toNat by omega]
    rfl
  · simp [he, oppRkemCKA.SamplerState.transcript]

variable [DecidableEq Sym]

/-- Shared-key replacement in a decapsulation callback changes only the optional key report. -/
theorem recvFrom_replaceKeys
    (decaps : ℤ → Par → DK → CT → EK → Option (K × EK))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (msg : Message Sym) (t : ℕ) (key : K) :
    recvFrom (fun e par dk ct ek => (decaps e par dk ct ek).map
      fun (k, pk) => (if e.toNat = t then key else k, pk)) ecEk ecCt st msg =
      (recvFrom decaps ecEk ecCt st msg).map fun (k, epoch, next) =>
        (replaceKeyReport t key k, epoch, next) := by
  unfold recvFrom
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split
        · rfl
        · cases hd : st.req.dk.lookup (recvReq st msg) <;>
            cases hp : st.res.ekPeer (recvReq st msg + 1) <;>
            simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.map_none]
          simp only [Option.bind_map, Option.map_bind]
          rfl
      · rfl

/-- Recorded receives preserve all observable output fields when tape shared keys are replaced. -/
theorem recvRecorded_replaceKeys (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (st : State Par EK DK CT Sym) (msg : Message Sym)
    (t : ℕ) (key : K) (s : SamplerState Par EK DK CT K RKey REnc) :
    recvRecorded (replaceSamplerKeys t key s).forget.transcript ecEk ecCt st msg =
      (recvRecorded s.forget.transcript ecEk ecCt st msg).map fun (k, epoch, next) =>
        (replaceKeyReport t key k, epoch, next) := by
  unfold recvRecorded
  simp only [transcript_decaps_replaceKeys]
  have h := recvFrom_replaceKeys
    (fun e _ _ _ _ => (s.forget.transcript e).enc.map fun r => (r.receiverKey, r.updated.1))
    ecEk ecCt st msg t key
  simpa only [Option.map_map, Function.comp_def] using h

end rleakSampler

end oppRkemCKA
