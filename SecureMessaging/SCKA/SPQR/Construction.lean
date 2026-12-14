/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Construction
public import SecureMessaging.SCKA.SPQR.Chunked

/-! # SPQR as an SCKA scheme

`SPQR.scheme` presents SPQR, given by the chunked transitions of `SPQR.Chunked`, as an
`SCKAScheme`, the interface of the SCKA correctness and security games. Both parties run the same
algorithms from different initial states:

- `initKeyGen := sampleInitKey` supplies the shared initial key `ik`. Both `initA ik` and
  `initB ik` initialize the authenticator with `auth.init ik 1`.
- `sendA` and `sendB` are `send`, the chunked send `Chunked.send`;
- `sendArleak` and `sendBrleak` are `sendRleak`, which runs `send` with `sendHeader` and `sendCt1`
  replaced by `sendHeaderRleak` and `sendCt1Rleak` and also returns their coins: key-generation
  coins from `keysUnsampled`, first-stage encapsulation coins from `headerReceived`, and none from
  every other state (`map_snd_sendRleak`);
- `recvA` and `recvB` are `recvSCKA`, the chunked receive with every error mapped to `none`.

The SCKA receive oracles `SCKAScheme.oracleRecvA` and `SCKAScheme.oracleRecvB` treat `none` on a
sent message as a correctness violation: they keep the receiver's state and set `correct` to
`false`, so `SCKAScheme.correctnessExp` returns `false`.

The model fixes protocol version 1. Signal's Rust implementation,
[SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet), also negotiates
the version at the start of a session and may downgrade it once to the peer's version, including
version 0, which disables SPQR.

The exposure policy `vuln P AuthState` of the SCKA security game gives the epochs exposed by the
corruption of a party state and by a leaking send from it. It is defined through three predicates
on party states: `holdsSecret`, `authUpdated`, and `samplesRand`.
-/

@[expose] public section

open ErasureCodePayload.Streaming
open Braid (SendRand)

universe u

namespace SPQR

open Chunked

variable {m : Type → Type u} [Monad m] {InitKey AuthState : Type}

/-- The send transition. -/
-- ANCHOR: SPQR_send
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) : m (SendResult P AuthState) :=
  Chunked.send P auth st
-- ANCHOR_END: SPQR_send

/-- The send transition with `sendHeader` and `sendCt1` replaced by `sendHeaderRleak` and
`sendCt1Rleak`, which also return the coins they draw. -/
-- ANCHOR: SPQR_sendRleak
def sendRleak (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    m (SendResult P AuthState × SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  match st with
  | .keysUnsampled core => do
      let ((core', hdr, tag), r) ← EkSender.sendHeaderRleak P auth core
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core' enc⟩, .keygen r)
  | .headerReceived core dec => do
      let ((core', c1, key), r) ← CtSender.sendCt1Rleak P auth core
      let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
      pure (⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, some key, .ct1Sampled core' enc dec⟩, .encaps1 r)
  | st => (·, .none) <$> send P auth st
-- ANCHOR_END: SPQR_sendRleak

/-- Discarding the coins returned by `sendRleak` gives `send`. -/
-- ANCHOR: SPQR_send_eq_map_sendRleak
theorem send_eq_map_sendRleak [LawfulMonad m] (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    send P auth st = Prod.fst <$> sendRleak P auth st
-- ANCHOR_END: SPQR_send_eq_map_sendRleak
    := by
  cases st <;>
    simp only [sendRleak, send, Chunked.send, EkSender.sendHeader, CtSender.sendCt1,
      EkSender.sendHeaderRleak, CtSender.sendCt1Rleak, Parameters.generate, Parameters.encaps1,
      Parameters.generateRleak, Parameters.encaps1Rleak, map_eq_pure_bind, bind_assoc, pure_bind]

/-- `sendRleak` returns key-generation coins in `keysUnsampled`, first-stage coins in
`headerReceived`, and no coins in every other state. -/
-- ANCHOR: SPQR_map_snd_sendRleak
theorem map_snd_sendRleak [LawfulMonad m] (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    Prod.snd <$> sendRleak P auth st =
      match st with
      | .keysUnsampled _ => SendRand.keygen <$> P.det.sampleKeygen
      | .headerReceived _ _ => SendRand.encaps1 <$> P.det.sampleEncaps1
      | _ => pure .none
-- ANCHOR_END: SPQR_map_snd_sendRleak
    := by
  cases st <;>
    simp only [sendRleak, send, Chunked.send, EkSender.sendHeaderRleak, CtSender.sendCt1Rleak,
      Parameters.generateRleak, Parameters.encaps1Rleak, map_eq_pure_bind, bind_assoc, pure_bind]

/-- Adapt `Chunked.recv` to SCKA; an error refuses delivery and a success forwards its report. -/
-- ANCHOR: SPQR_recvSCKA
def recvSCKA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × PartyState P AuthState) := match recv P auth st msg with
  | .error _ => none
  | .ok r => some (r.outputKey, r.receivingEpoch, r.state)
-- ANCHOR_END: SPQR_recvSCKA

/-- SPQR as an `SCKAScheme`; both parties use the same algorithms and distinct initial states. -/
-- ANCHOR: SPQR_scheme
def scheme (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : m InitKey) :
    SCKAScheme m InitKey (PartyState P AuthState) (PartyState P AuthState)
      P.EpochKey (Message P.Sym) (SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  let sendSCKA (st : PartyState P AuthState) := do
    let r ← send P auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA (st : PartyState P AuthState) := do
    let (r, rand) ← sendRleak P auth st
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
-- ANCHOR_END: SPQR_scheme

/-! ### Exposure policy

The epochs that the SCKA security game marks as exposed when a party state is corrupted, or when
a leaking send reveals its coins. -/

variable {P : Parameters m}

/-- The decapsulation key stored in a party state, if any. -/
def Chunked.PartyState.sk? : PartyState P AuthState → Option P.SK
  | .keysSampled core _ => some core.sk
  | .headerSent core _ _ => some core.sk
  | .ct1Received core _ => some core.sk
  | .ekSentCt1Received core _ => some core.sk
  | _ => none

/-- The first-stage encapsulation state stored in a party state, if any. -/
def Chunked.PartyState.encapsSt? : PartyState P AuthState → Option P.det.St
  | .ct1Sampled core _ _ => some core.encapsSt
  | .ekReceivedCt1Sampled core _ => some core.encapsSt
  | .ct1Acknowledged core _ => some core.encapsSt
  | _ => none

/-- Whether a state stores a decapsulation key or a first-stage encapsulation state: the four
encapsulation-key-sender states after key generation and the three ciphertext-sender states between
the first and the second stage of encapsulation. -/
-- ANCHOR: SPQR_holdsSecret
def Chunked.PartyState.holdsSecret (st : PartyState P AuthState) : Bool :=
  st.sk?.isSome || st.encapsSt?.isSome
-- ANCHOR_END: SPQR_holdsSecret

/-- Whether the authenticator state stored in a state has already been updated with the epoch key
of its epoch: the four ciphertext-sender states after first-stage encapsulation. -/
-- ANCHOR: SPQR_authUpdated
def Chunked.PartyState.authUpdated : PartyState P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
-- ANCHOR_END: SPQR_authUpdated

/-- Whether a send from this state draws fresh coins for key generation or first-stage
encapsulation. -/
-- ANCHOR: SPQR_samplesRand
def Chunked.PartyState.samplesRand : PartyState P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
-- ANCHOR_END: SPQR_samplesRand

/-- The exposure policy of SPQR, for a party state `st` of the epoch `e := st.epoch`.

Corrupting `st` exposes `e` and `e + 1` if `st` holds a decapsulation key or a first-stage
encapsulation state. Otherwise it exposes the epoch at whose start the party holds the stored
authenticator state: `e + 1` if that state has been updated with the epoch key of `e`, and `e`
otherwise.

A leaking send from `st` exposes `e` and `e + 1` if it draws fresh coins, and no epoch
otherwise. -/
-- ANCHOR: SPQR_vuln
def vuln (P : Parameters m) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (PartyState P AuthState)
      (SendRand P.det.KeygenRand P.det.Encaps1Rand) where
  corrupt st :=
    if st.holdsSecret then {st.epoch, st.epoch + 1}
    else if st.authUpdated then {st.epoch + 1}
    else {st.epoch}
  rleak st _ := if st.samplesRand then {st.epoch, st.epoch + 1} else ∅
-- ANCHOR_END: SPQR_vuln

end SPQR
