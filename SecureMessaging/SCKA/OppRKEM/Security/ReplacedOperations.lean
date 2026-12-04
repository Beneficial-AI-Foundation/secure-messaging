/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SessionKeyReplacement

/-!
# Protocol operations under shared-key replacement

Replacing the selected tape's shared key changes only the optional session-key result of a
send or receive. Messages, epoch reports, local protocol state, and returned primitive coins
are identical. In particular, the replacement cannot change a ratchet transition or turn a
refused operation into a successful one.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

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

end oppRkemCKA.rleakSampler
