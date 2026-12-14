/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Basic
public import SecureMessaging.SCKA.Defs

/-!
# ML-KEM Braid as an SCKA scheme

`scheme` packages the transitions from `MLKEMBraid.Basic` as an `SCKAScheme`. The SCKA game draws
a shared initial key from `sampleInitKey` and passes it to both party initializers, `initA` and
`initB`. Both parties run the same `send` and `receive`.

`sendRleak` discloses key-generation or first-stage encapsulation randomness through
`KEMScheme.IncrementalRandLeak`; the other branches reuse `send`. `recvSCKA` refuses a
delivery when `receive` returns a `Failure` and reports the message-derived epoch required
by SCKA. `Basic.receive` keeps the state-derived report from Braid §2.5.

The exposure policy `vuln P irl AuthState` of the SCKA security game gives the epochs exposed by
corrupting a protocol state and by a leaking send from it, through the state predicates
`holdsSecret`, `authUpdated`, and `samplesRand`.
-/

@[expose] public section

open ErasureCodePayload.Streaming

universe u

namespace Braid

variable {m : Type → Type u} [Monad m] {P : Parameters m} {InitKey AuthState : Type}

/-- The randomness disclosed by a send. The second stage runs through `encaps2Det`, so the
transition system never discloses `IncrementalRandLeak.Encaps2Rand`. -/
-- ANCHOR: Braid_SendRand
inductive SendRand (KeygenRand Encaps1Rand : Type) where
  /-- The send ran neither `KeyGen` nor `Encaps1`. -/
  | none
  /-- The send ran `KeyGen`. -/
  | keygen (r : KeygenRand)
  /-- The send ran `Encaps1`. -/
  | encaps1 (r : Encaps1Rand)
-- ANCHOR_END: Braid_SendRand

/-- The send transition paired with its disclosed randomness. -/
-- ANCHOR: Braid_sendRleak
def sendRleak (P : Parameters m) (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    m (SendResult P AuthState × SendRand irl.KeygenRand irl.Encaps1Rand) :=
  match st with
  | .keysUnsampled e a => do
      let ((pk, sk), r) ← irl.keygenRleak
      let hdr := P.inc.toHeader pk
      let vec := P.inc.toVector pk
      let tag := auth.macHeader a e hdr
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure ({ msg := { epoch := e, type := .hdr, data := some chunk },
              sendingEpoch := e - 1, outputKey := none,
              state := .keysSampled e a sk vec enc }, .keygen r)
  | .headerReceived e a hdr ekDecoder => do
      let ((encapsState, ct1, k), r) ← irl.encaps1Rleak hdr
      let ik := P.kdfOK k e
      let (chunk, enc) := (EncoderState.init P.ecpCt1 ct1).nextChunk
      pure ({ msg := { epoch := e, type := .ct1, data := some chunk },
              sendingEpoch := e - 1, outputKey := some (e, ik),
              state := .ct1Sampled e (auth.update a e ik) hdr encapsState ct1 enc ekDecoder },
            .encaps1 r)
  | st => (fun r => (r, .none)) <$> send P auth st
-- ANCHOR_END: Braid_sendRleak

/-- Discarding the randomness disclosed by `sendRleak` gives `send`. -/
-- ANCHOR: Braid_send_eq_map_sendRleak
theorem send_eq_map_sendRleak [LawfulMonad m] (P : Parameters m)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    send P auth st = Prod.fst <$> sendRleak P irl auth st
-- ANCHOR_END: Braid_send_eq_map_sendRleak
    := by
  cases st
  case keysUnsampled e a =>
    simp only [send, sendRleak, ← irl.keygen_fst, map_eq_pure_bind, bind_assoc, pure_bind]
  case headerReceived e a hdr ekDecoder =>
    simp only [send, sendRleak, ← irl.encaps1_fst, map_eq_pure_bind, bind_assoc, pure_bind]
  all_goals simp [send, sendRleak]

/-- The randomness disclosed by `sendRleak` is `SendRand.keygen` of the key-generation leak from
`keysUnsampled`, `SendRand.encaps1` of the first-stage encapsulation leak from `headerReceived`,
and `SendRand.none` from every other state. -/
-- ANCHOR: Braid_map_snd_sendRleak
theorem map_snd_sendRleak [LawfulMonad m] (P : Parameters m)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    Prod.snd <$> sendRleak P irl auth st =
      match st with
      | .keysUnsampled .. =>
          (fun out => SendRand.keygen out.2) <$> irl.keygenRleak
      | .headerReceived _ _ hdr _ =>
          (fun out => SendRand.encaps1 out.2) <$> irl.encaps1Rleak hdr
      | _ => pure .none
-- ANCHOR_END: Braid_map_snd_sendRleak
    := by
  cases st
  case keysUnsampled e a =>
    simp only [sendRleak, map_eq_pure_bind, bind_assoc, pure_bind]
  case headerReceived e a hdr ekDecoder =>
    simp only [sendRleak, map_eq_pure_bind, bind_assoc, pure_bind]
  all_goals simp [send, sendRleak]

/-- Adapt `receive` to SCKA. Failures refuse delivery; successes report the sender's epoch. -/
-- ANCHOR: Braid_recvSCKA
def recvSCKA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × State P AuthState) :=
  match receive P auth st msg with
  | .error _ =>
      -- N.B. The Braid spec starts a new session after MAC verification fails.
      -- SCKA has no termination result. Here `none` refuses delivery and makes the
      -- correctness oracle reject the trace; it does not model renegotiation.
      none
  | .ok r =>
      -- N.B. For ignored off-epoch messages, this differs from literal §2.5.
      -- SCKA requires the receive epoch to match the message's recorded send epoch.
      -- Accepted transitions already report `msg.epoch - 1` under §2.5.
      some (r.outputKey, msg.epoch - 1, r.state)
-- ANCHOR_END: Braid_recvSCKA

/-- ML-KEM Braid as an `SCKAScheme`. Both parties run the same algorithms and differ
only in their initial state. -/
-- ANCHOR: Braid_scheme
def scheme (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc) (sampleInitKey : m InitKey) :
    SCKAScheme m InitKey (State P AuthState) (State P AuthState)
      P.EpochKey (Message P.Sym) (SendRand irl.KeygenRand irl.Encaps1Rand)
    :=
  let sendSCKA (st : State P AuthState) := do
    let r ← send P auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA (st : State P AuthState) := do
    let (r, rand) ← sendRleak P irl auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state, rand))
  { initKeyGen := sampleInitKey
    initA := fun ik => pure (initA P auth ik)
    initB := fun ik => pure (initB P auth ik)
    sendA := sendSCKA
    sendArleak := sendRleakSCKA
    recvA := recvSCKA P auth
    sendB := sendSCKA
    sendBrleak := sendRleakSCKA
    recvB := recvSCKA P auth }
-- ANCHOR_END: Braid_scheme

/-! ### Exposure policy -/

/-- Whether a state stores a decapsulation key or a first-stage encapsulation state: the four
states of the key generator after key generation and the three states of the encapsulator between
the first and the second stage of encapsulation. -/
-- ANCHOR: Braid_holdsSecret
def State.holdsSecret : State P AuthState → Bool
  | .keysSampled .. | .headerSent .. | .ct1Received .. | .ekSentCt1Received ..
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. => true
  | _ => false
-- ANCHOR_END: Braid_holdsSecret

/-- Whether the authenticator state stored in a state has already been updated with the epoch key
of its epoch: the four states of the encapsulator after first-stage encapsulation. -/
-- ANCHOR: Braid_authUpdated
def State.authUpdated : State P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
-- ANCHOR_END: Braid_authUpdated

/-- Whether a send from this state draws fresh coins for key generation or first-stage
encapsulation. -/
-- ANCHOR: Braid_samplesRand
def State.samplesRand : State P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
-- ANCHOR_END: Braid_samplesRand

/-- The exposure policy of ML-KEM Braid, for a party state `st` of the epoch `e := st.epoch`.

Corrupting `st` exposes `e` and `e + 1` if `st` holds a decapsulation key or a first-stage
encapsulation state. Otherwise it exposes the epoch at whose start the party holds the stored
authenticator state: `e + 1` if that state has been updated with the epoch key of `e`, and `e`
otherwise.

A leaking send from `st` exposes `e` and `e + 1` if it draws fresh coins, and no epoch
otherwise. -/
-- ANCHOR: Braid_vuln
def vuln (P : Parameters m) (irl : P.kem.IncrementalRandLeak P.inc) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (State P AuthState)
      (SendRand irl.KeygenRand irl.Encaps1Rand) where
  corrupt st :=
    if st.holdsSecret then {st.epoch, st.epoch + 1}
    else if st.authUpdated then {st.epoch + 1}
    else {st.epoch}
  rleak st _ := if st.samplesRand then {st.epoch, st.epoch + 1} else ∅
-- ANCHOR_END: Braid_vuln

end Braid
