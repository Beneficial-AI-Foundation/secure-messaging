/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Construction
public import SecureMessaging.RKEM.Correctness.Chain

/-!
# Opp-RKEM execution transcripts

A transcript records key pairs at their receiving epochs and complete RKEM rounds at their
encapsulation epochs. Round `e` uses the fresh pair at `e + 1`, and produces the updated pair
for that same index. The bootstrap pair at index `1` is already updated.
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp

@[simp] theorem Role.peer_peer (role : Role) : role.peer.peer = role := by
  cases role <;> rfl

/-- Select the initial state for a proof that treats both parties uniformly. -/
def initialState {Par EK DK CT Sym : Type} (role : Role) (ik : InitKey Par EK DK) :
    State Par EK DK CT Sym :=
  match role with
  | .A => initA ik
  | .B => initB ik

/-- Parity of the epochs at which the party receives a ciphertext. -/
def Role.reqParity : Role → ℤ
  | .A => 0
  | .B => 1

/-- Parity of the epochs at which the party encapsulates. -/
def Role.resParity : Role → ℤ
  | .A => 1
  | .B => 0

/-- The peer's requester parity is the party's responder parity. -/
@[simp] theorem Role.peer_reqParity (role : Role) : role.peer.reqParity = role.resParity := by
  cases role <;> rfl

/-- The peer's responder parity is the party's requester parity. -/
@[simp] theorem Role.peer_resParity (role : Role) : role.peer.resParity = role.reqParity := by
  cases role <;> rfl

/-- The sender in the canonical RKEM chain corresponding to a protocol role. -/
def Role.chainRole : Role → RKEMScheme.ChainRole
  | .A => .A
  | .B => .B

/-- A transcript entry contains the pair used for this receiving epoch and the round performed
at this encapsulation epoch. Their key-generation events are different. -/
structure EpochTranscript (EK DK CT K : Type) where
  /-- Fresh key pair, except at bootstrap index `1`, which contains B's updated pair. -/
  keypair : Option (EK × DK)
  /-- Complete encapsulation round, including the receiver's deterministic output. -/
  enc : Option (RKEMScheme.ChainRound EK DK CT K)

/-- Transcript entries indexed by integer protocol epochs. -/
abbrev Transcript (EK DK CT K : Type) := ℤ → EpochTranscript EK DK CT K

variable {EK DK CT K : Type}

/-- The shared key produced by encapsulation at an epoch. -/
def EpochTranscript.key (entry : EpochTranscript EK DK CT K) : Option K :=
  entry.enc.map (·.senderKey)

/-- The shared key recovered by decapsulation at an epoch. -/
def EpochTranscript.receivedKey (entry : EpochTranscript EK DK CT K) : Option K :=
  entry.enc.map (·.receiverKey)

/-- Updated pair for receiving epoch `e`; the bootstrap pair is already updated. -/
def Transcript.updatedPair (T : Transcript EK DK CT K) (e : ℤ) : Option (EK × DK) :=
  if e = 1 then (T e).keypair else (T (e - 1)).enc.map (·.updated)

/-- The secret key retained at index `e`, after its own encapsulation if that occurred. -/
def Transcript.secret (T : Transcript EK DK CT K) (e : ℤ) : Option DK :=
  if e = 1 ∨ (T (e - 1)).enc.isSome then (T.updatedPair e).map Prod.snd
  else (T e).keypair.map Prod.snd

/-- The peer public key at `e`, fresh before receiving ciphertext `e - 1` and updated afterward. -/
def Transcript.public (T : Transcript EK DK CT K) (ctRec : Finset ℤ) (e : ℤ) : Option EK :=
  if e = 1 ∨ e - 1 ∈ ctRec then (T.updatedPair e).map Prod.fst
  else (T e).keypair.map Prod.fst

/-- Every recorded round agrees on its shared key. -/
def Transcript.Agrees (T : Transcript EK DK CT K) : Prop :=
  ∀ e round, (T e).enc = some round → round.senderKey = round.receiverKey

/-- Bootstrap transcript: only B's initial updated pair has been sampled. -/
def Transcript.initial (keys : EK × DK) : Transcript EK DK CT K :=
  fun e => ⟨if e = 1 then some keys else none, none⟩

/-- Add a freshly sampled pair at its receiving epoch. -/
def Transcript.setKeypair (T : Transcript EK DK CT K) (e : ℤ) (keys : EK × DK) :
    Transcript EK DK CT K :=
  Function.update T e { T e with keypair := some keys }

/-- Add a complete encapsulation round. -/
def Transcript.setEnc (T : Transcript EK DK CT K) (e : ℤ)
    (round : RKEMScheme.ChainRound EK DK CT K) : Transcript EK DK CT K :=
  Function.update T e { T e with enc := some round }

/-- Primitive computations recorded by a transcript use their actual sampled inputs. -/
structure Transcript.Valid {Par : Type} (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (T : Transcript EK DK CT K) : Prop where
  /-- The bootstrap pair is B's initially shared updated pair. -/
  bootstrap : (T 1).keypair = some ik.2
  /-- Pairs are stored only at positive receiving epochs. -/
  keypair_pos : ∀ e keys, (T e).keypair = some keys → 0 < e
  /-- Each non-bootstrap pair was sampled by its owner's fresh-key generator. -/
  fresh_mem : ∀ e keys, 1 < e → (T e).keypair = some keys →
    keys ∈ support ((if e % 2 = 0 then Role.A else Role.B).keygen rkem ik.1)
  /-- Complete rounds have positive encapsulation epochs. -/
  enc_pos : ∀ e round, (T e).enc = some round → 0 < e
  /-- A round uses the fresh pair indexed by the following receiving epoch. -/
  enc_fresh : ∀ e round, (T e).enc = some round → (T (e + 1)).keypair = some round.fresh
  /-- Every complete round uses the preceding round's updated pair. -/
  enc_inputs : ∀ e round, (T e).enc = some round → ∃ peer,
    T.updatedPair e = some peer ∧
    (round.ciphertext, round.senderKey, round.updated.2) ∈
      support ((if e % 2 = 1 then Role.A else Role.B).encaps rkem ik.1 peer.1 round.fresh.2) ∧
    (if e % 2 = 1 then Role.B else Role.A).decaps rkem hDet
        ik.1 peer.2 round.ciphertext round.fresh.1 = (round.receiverKey, round.updated.1)

/-- In an agreeing transcript the two round keys coincide. -/
theorem Transcript.receivedKey_eq_key (T : Transcript EK DK CT K) (h : T.Agrees) (e : ℤ) :
    (T e).receivedKey = (T e).key := by
  cases he : (T e).enc with
  | none => simp [EpochTranscript.receivedKey, EpochTranscript.key, he]
  | some round => simp [EpochTranscript.receivedKey, EpochTranscript.key, he, h e round he]

end oppRkemCKA
