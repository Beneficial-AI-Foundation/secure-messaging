/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Ideal

/-!
# Authenticator maps in the stopped Braid game

Let `A₁` and `A₂` be ratcheted authenticators. An *authenticator map* `π` (`AuthMap`) assigns
to each epoch `t` a map `π t` from states of `A₁` to states of `A₂`. These maps preserve tags
and verification results and commute with updates. For each party, `authMapState π` applies
`π t` to its stored authenticator state, where `t` is the epoch of its next update.

Fix an epoch `e` and an SCKA adversary. Let `S(A, s)` be the ideal Braid game with authenticator
`A` and initial game state `s`. It returns `false` at the first exposure of `e` and otherwise
returns the adversary's output bit.

**Main results.**

- *Transport* (`prEvent_stoppedRun_authMap`). Suppose `π t` is the identity for every `t ≠ e`
  and the challenge oracle commutes with `authMapState π`. Then for every game state `s`,
  `Pr[S(A₁, s) = true] = Pr[S(A₂, authMapState π s) = true]`.
- *Hidden state* (`prEvent_stoppedRun_withHidden`). Let `e > 0` and fix a challenge key at
  `e` in both games. One game delegates operations on the state of `e` to the key-hiding
  experiment at `e - 1`. The other applies the experiment's update keys directly at `e` and,
  for `e ≥ 2`, at `e - 1`. Let `hiddenMap` replace only the state of `e` by the hidden state.
  If `hiddenMap` relates the initial states, the games accept with equal probability.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open RatchetedAuthenticator (AuthMap authAt authMap_withHidden hiddenAuth hiddenMap hiddenMap_of_ne
  hiddenState withHidden)

/-- The party state with its stored authenticator state `a` replaced by `f a`. -/
def Braid.State.mapAuth {m : Type → Type} [Monad m] {P : Braid.Parameters m} {AuthState : Type}
    (f : AuthState → AuthState) : Braid.State P AuthState → Braid.State P AuthState
  | .keysUnsampled e a => .keysUnsampled e (f a)
  | .keysSampled e a sk vec enc => .keysSampled e (f a) sk vec enc
  | .headerSent e a sk dec enc => .headerSent e (f a) sk dec enc
  | .ct1Received e a sk ct1 enc => .ct1Received e (f a) sk ct1 enc
  | .ekSentCt1Received e a sk ct1 dec => .ekSentCt1Received e (f a) sk ct1 dec
  | .noHeaderReceived e a dec => .noHeaderReceived e (f a) dec
  | .headerReceived e a hdr dec => .headerReceived e (f a) hdr dec
  | .ct1Sampled e a hdr es ct1 enc dec => .ct1Sampled e (f a) hdr es ct1 enc dec
  | .ekReceivedCt1Sampled e a es ct1 hdr vec enc =>
      .ekReceivedCt1Sampled e (f a) es ct1 hdr vec enc
  | .ct1Acknowledged e a hdr es ct1 dec => .ct1Acknowledged e (f a) hdr es ct1 dec
  | .ct2Sampled e a enc => .ct2Sampled e (f a) enc

namespace Braid.Security

variable {P : Config} {InitKey AuthState : Type}

/-! ### Mapping authenticator states -/

/-- For a party state `st`, apply `π st.authEpoch` to its stored authenticator state. The epoch
`st.authEpoch` is the one whose update consumes that state. -/
def authMapSt (π : ℕ → AuthState → AuthState) (st : PartyState P AuthState) :
    PartyState P AuthState :=
  st.mapAuth (π st.authEpoch)

/-- The send result `r` with its successor state mapped by `authMapSt π`. -/
def authMapSendRes (π : ℕ → AuthState → AuthState) (r : SendResult P.toParameters AuthState) :
    SendResult P.toParameters AuthState :=
  ⟨r.msg, r.sendingEpoch, r.outputKey, authMapSt π r.state⟩

/-- The receive result `r` with its successor state mapped by `authMapSt π`. -/
def authMapRecvRes (π : ℕ → AuthState → AuthState) (r : RecvResult P.toParameters AuthState) :
    RecvResult P.toParameters AuthState :=
  ⟨r.receivingEpoch, r.outputKey, authMapSt π r.state⟩

/-- The game state `s` with both party states mapped by `authMapSt π`. -/
@[simps -fullyApplied]
def authMapState (π : ℕ → AuthState → AuthState) (s : GameState P AuthState) :
    GameState P AuthState :=
  { s with stA := authMapSt π s.stA, stB := authMapSt π s.stB }

variable (π : ℕ → AuthState → AuthState)

/-- Mapping the authenticator state preserves the stored epoch. -/
@[simp] private theorem mapAuth_epoch (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).epoch = st.epoch := by
  cases st <;> rfl

/-- Mapping the authenticator state preserves `holdsSecret`. -/
@[simp] private theorem mapAuth_holdsSecret (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).holdsSecret = st.holdsSecret := by
  cases st <;> rfl

/-- Mapping the authenticator state preserves `authUpdated`. -/
@[simp] private theorem mapAuth_authUpdated (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).authUpdated = st.authUpdated := by
  cases st <;> rfl

/-- Mapping the authenticator state preserves `samplesRand`. -/
@[simp] private theorem mapAuth_samplesRand (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).samplesRand = st.samplesRand := by
  cases st <;> rfl

/-- Mapping the authenticator state preserves `authEpoch`. -/
@[simp] private theorem mapAuth_authEpoch (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).authEpoch = st.authEpoch := by
  simp only [State.authEpoch, mapAuth_authUpdated, mapAuth_epoch]

/-- Mapping the authenticator state by the identity leaves the party state unchanged. -/
@[simp] private theorem mapAuth_id (st : PartyState P AuthState) :
    st.mapAuth id = st := by
  cases st <;> rfl

/-- `authMapSt π` preserves the stored epoch. -/
@[simp] private theorem authMapSt_epoch (st : PartyState P AuthState) :
    (authMapSt π st).epoch = st.epoch := mapAuth_epoch _ st

/-- `authMapSt π` preserves `authEpoch`. -/
@[simp] private theorem authMapSt_authEpoch (st : PartyState P AuthState) :
    (authMapSt π st).authEpoch = st.authEpoch := mapAuth_authEpoch _ st

/-- `authMapSt π` preserves `authUpdated`. -/
@[simp] private theorem authMapSt_authUpdated (st : PartyState P AuthState) :
    (authMapSt π st).authUpdated = st.authUpdated := mapAuth_authUpdated _ st

/-- `authMapSt π` preserves `samplesRand`. -/
@[simp] private theorem authMapSt_samplesRand (st : PartyState P AuthState) :
    (authMapSt π st).samplesRand = st.samplesRand := mapAuth_samplesRand _ st

/-- `authMapSt π` preserves `holdsSecret`. -/
@[simp] private theorem authMapSt_holdsSecret (st : PartyState P AuthState) :
    (authMapSt π st).holdsSecret = st.holdsSecret := mapAuth_holdsSecret _ st

/-- If `π` is the identity at `st.authEpoch`, then `authMapSt π` leaves `st` unchanged. -/
private theorem authMapSt_eq_self {st : PartyState P AuthState} (h : π st.authEpoch = id) :
    authMapSt π st = st := by
  rw [authMapSt, h, mapAuth_id]

/-- Corrupting `authMapSt π st` exposes the same epochs as corrupting `st`. -/
@[simp] private theorem vuln_corrupt_authMapSt (st : PartyState P AuthState) :
    (vuln P AuthState).corrupt (authMapSt π st) = (vuln P AuthState).corrupt st := by
  simp only [vuln, authMapSt_holdsSecret, authMapSt_epoch, authMapSt_authUpdated]

/-- A leaking send from `authMapSt π st` exposes the same epochs as one from `st`. -/
@[simp] private theorem vuln_rleak_authMapSt (st : PartyState P AuthState)
    (rand : SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :
    (vuln P AuthState).rleak (authMapSt π st) rand = (vuln P AuthState).rleak st rand := by
  simp only [vuln, authMapSt_samplesRand, authMapSt_epoch]

/-- Selecting the state of `party` commutes with `authMapState π`. -/
private theorem authMapState_stateAt (s : GameState P AuthState) (party : Bool) :
    (authMapState π s).stateAt party = authMapSt π (s.stateAt party) := by
  cases party <;> rfl

/-- Mapping authenticator states preserves the recorded messages of `party`. -/
private theorem authMapState_messagesAt (s : GameState P AuthState) (party : Bool) :
    (authMapState π s).messagesAt party = s.messagesAt party := by
  cases party <;> rfl

/-! ### Naturality of the transitions -/

section Transitions

variable {A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac} {π}

/-- Leaking sends commute with the authenticator map and disclose the same coins. -/
theorem sendRleakWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) :
    sendRleakWith A₂ ops (authMapSt π st) =
      Prod.map (authMapSendRes π) id <$> sendRleakWith A₁ ops st := by
  cases st
  case keysUnsampled e a =>
    simp only [sendRleakWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
      State.epoch, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def, hmap.macHeader]
    refine bind_congr fun x => ?_
    simp only [Prod.map_apply, authMapSendRes, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch, id_eq]
  case headerReceived e a hdr dec =>
    simp only [sendRleakWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
      State.epoch, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def, ← hmap.update]
    refine bind_congr fun x => ?_
    simp only [Prod.map_apply, authMapSendRes, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, ↓reduceIte, State.epoch, id_eq]
  all_goals
    simp only [sendRleakWith, Braid.send, authMapSt, State.mapAuth, State.authEpoch,
      State.authUpdated, State.epoch, map_pure, Prod.map, authMapSendRes, id]
  all_goals rfl

/-- Ordinary sends commute with the authenticator map. -/
theorem sendWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) :
    sendWith A₂ ops (authMapSt π st) = authMapSendRes π <$> sendWith A₁ ops st := by
  simp only [sendWith, sendRleakWith_authMap hmap, Functor.map_map, Prod.map_fst]

/-- Completing the second ciphertext component commutes with the authenticator map. -/
private theorem completeCt2With_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (e : ℕ) (a : AuthState) (es : P.inc.St) (hdr : P.inc.PKheader) (vec : P.inc.PKvector)
    (ct1 : P.inc.C₁) :
    completeCt2With A₂ ops e (π (e + 1) a) es hdr vec ct1 =
      authMapRecvRes π (completeCt2With A₁ ops e a es hdr vec ct1) := by
  simp only [completeCt2With, hmap.macCiphertext, authMapRecvRes, authMapSt, State.mapAuth,
      State.authEpoch, State.authUpdated, ↓reduceIte, State.epoch]

/-- Receiving the second ciphertext component commutes with the authenticator map. -/
private theorem recvCt2With_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (e : ℕ) (a : AuthState) (sk : P.SK) (c1 : P.inc.C₁) (c2 : P.inc.C₂) (tag : P.Mac) :
    recvCt2With A₂ ops e (π e a) sk c1 c2 tag =
      Except.map (authMapRecvRes π) (recvCt2With A₁ ops e a sk c1 c2 tag) := by
  simp only [recvCt2With]
  cases ops.completeKey e sk c1 c2 with
  | none => rfl
  | some ik =>
    simp only [← hmap.update, hmap.verifyCiphertext]
    split_ifs <;>
      simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]

/-- Braid's receive transition commutes with the authenticator map. -/
theorem receive_authMap (hmap : AuthMap A₁ A₂ π) (st : PartyState P AuthState)
    (msg : Message P.Sym) :
    Braid.receive P.toParameters A₂ (authMapSt π st) msg =
      Except.map (authMapRecvRes π) (Braid.receive P.toParameters A₁ st msg) := by
  obtain ⟨me, ty, data⟩ := msg
  cases st
  case ekSentCt1Received e a sk ct1 dec =>
    cases ty <;> cases data
    case ct2.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
        | some v =>
          obtain ⟨ct2, tag⟩ := v
          dsimp only
          cases P.hDet.decapsDet sk (P.inc.splitC.symm (ct1, ct2)) with
          | none => rfl
          | some k =>
            simp only [← hmap.update, hmap.verifyCiphertext]
            split_ifs <;>
              simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
                  State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  case noHeaderReceived e a dec =>
    cases ty <;> cases data
    case hdr.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
        | some v =>
          obtain ⟨hdr, tag⟩ := v
          simp only [hmap.verifyHeader]
          split_ifs <;>
            simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
                State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  case ct1Sampled e a hdr es ct1 enc dec =>
    cases ty <;> cases data
    case ek.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, ↓reduceIte, State.epoch]
        | some vec =>
          dsimp only
          split_ifs <;>
            simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
                State.authUpdated, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, ↓reduceIte, State.epoch]
    case ekCt1Ack.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, ↓reduceIte, State.epoch]
        | some vec =>
          dsimp only
          split_ifs <;>
            simp only [hmap.macCiphertext, Except.map, authMapRecvRes, authMapSt, State.mapAuth,
                State.authEpoch, State.authUpdated, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  case ekReceivedCt1Sampled e a es ct1 hdr vec enc =>
    cases ty <;> cases data
    case ekCt1Ack.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs <;>
        simp only [hmap.macCiphertext, Except.map, authMapRecvRes, authMapSt, State.mapAuth,
            State.authEpoch, State.authUpdated, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  case ct1Acknowledged e a hdr es ct1 dec =>
    cases ty <;> cases data
    case ekCt1Ack.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, ↓reduceIte, State.epoch]
        | some vec =>
          dsimp only
          split_ifs <;>
            simp only [hmap.macCiphertext, Except.map, authMapRecvRes, authMapSt, State.mapAuth,
                State.authEpoch, State.authUpdated, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  case headerSent e a sk dec enc =>
    cases ty <;> cases data
    case ct1.some chunk =>
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch]
      split_ifs with hme
      · cases P.decCt1.decodedPayload (P.decCt1.addChunk dec chunk) <;>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
      · simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
    all_goals
      simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated, State.epoch,
          Except.map, authMapRecvRes, Option.isNone_some, Bool.not_false, Option.isSome_none,
          Option.isSome_some]
  all_goals
    cases ty <;> cases data <;>
      simp only [Braid.receive, Message.wellFormed, Option.isNone_none, Option.isNone_some,
        Option.isSome_none, Option.isSome_some, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, authMapSt, State.mapAuth, State.authEpoch,
        State.authUpdated, State.epoch] <;>
      (try split_ifs) <;>
      simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
          State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]

/-- The receive transition commutes with the authenticator map for any KEM operations. -/
theorem recvWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π st) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops st msg) := by
  obtain ⟨me, ty, data⟩ := msg
  cases st
  case ekSentCt1Received e a sk ct1 dec =>
    cases ty <;> cases data
    case ct2.some chunk =>
      simp only [recvWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
        State.epoch, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hme
      · cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch]
        | some v =>
          obtain ⟨c2, tag⟩ := v
          exact recvCt2With_authMap hmap ops e a sk ct1 c2 tag
      · exact receive_authMap hmap (.ekSentCt1Received e a sk ct1 dec) _
    all_goals exact receive_authMap hmap _ _
  case ct1Sampled e a hdr es ct1 enc dec =>
    cases ty <;> cases data
    case ekCt1Ack.some chunk =>
      simp only [recvWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
        State.epoch, ↓reduceIte]
      split_ifs with hme
      · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, ↓reduceIte, State.epoch]
        | some vec =>
          dsimp only
          split_ifs <;> simp only [completeCt2With_authMap hmap, Except.map]
      · exact receive_authMap hmap (.ct1Sampled e a hdr es ct1 enc dec) _
    all_goals exact receive_authMap hmap _ _
  case ekReceivedCt1Sampled e a es ct1 hdr vec enc =>
    cases ty <;> cases data
    case ekCt1Ack.some chunk =>
      simp only [recvWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
        State.epoch, ↓reduceIte]
      split_ifs with hme
      · simp only [completeCt2With_authMap hmap, Except.map]
      · exact receive_authMap hmap (.ekReceivedCt1Sampled e a es ct1 hdr vec enc) _
    all_goals exact receive_authMap hmap _ _
  case ct1Acknowledged e a hdr es ct1 dec =>
    cases ty <;> cases data
    case ekCt1Ack.some chunk =>
      simp only [recvWith, authMapSt, State.mapAuth, State.authEpoch, State.authUpdated,
        State.epoch, ↓reduceIte]
      split_ifs with hme
      · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
        | none =>
          simp only [Except.map, authMapRecvRes, authMapSt, State.mapAuth, State.authEpoch,
              State.authUpdated, ↓reduceIte, State.epoch]
        | some vec =>
          dsimp only
          split_ifs <;> simp only [completeCt2With_authMap hmap, Except.map]
      · exact receive_authMap hmap (.ct1Acknowledged e a hdr es ct1 dec) _
    all_goals exact receive_authMap hmap _ _
  all_goals exact receive_authMap hmap _ _

end Transitions

/-! ### Transport of the stopped games -/

section Transport

variable {A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac} {π}

section Updates

variable [DecidableEq P.EpochKey]

/-- The send update of `party` commutes with `authMapState π`. -/
private theorem sendUpdate_authMapState (s : GameState P AuthState) (party : Bool)
    (r : SendResult P.toParameters AuthState) :
    sendUpdate (authMapState π s) party (authMapSendRes π r) =
      authMapState π (sendUpdate s party r) := by
  obtain ⟨ρ, tsnd, keyOpt, st'⟩ := r
  cases party <;> rcases keyOpt with _ | ⟨tI, key⟩ <;> rfl

/-- The receive update of `party` commutes with `authMapState π`. -/
private theorem recvUpdate_authMapState (s : GameState P AuthState) (party : Bool) (tsnd : ℕ)
    (r : RecvResult P.toParameters AuthState) (trcv : ℕ) :
    recvUpdate (authMapState π s) party tsnd (authMapRecvRes π r) trcv =
      authMapState π (recvUpdate s party tsnd r trcv) := by
  obtain ⟨trcv', keyOpt, st'⟩ := r
  cases party <;> rcases keyOpt with _ | ⟨tI, key⟩ <;> rfl

end Updates

section Oracles

variable [DecidableEq P.EpochKey]
  (ops : Ops P) (sampleInitKey : ProbComp InitKey)

/-- The ideal send oracle commutes with the authenticator map. -/
private theorem oracleSend_authMap (party : Bool) (hmap : AuthMap A₁ A₂ π)
    (s : GameState P AuthState) :
    (SCKAScheme.oracleSend (schemeWith A₂ (idealOps ops (authMapState π s)) sampleInitKey)
        party ()).run (authMapState π s) =
      Prod.map id (authMapState π) <$>
        (SCKAScheme.oracleSend (schemeWith A₁ (idealOps ops s) sampleInitKey) party ()).run s := by
  rw [oracleSend_schemeWith_run, oracleSend_schemeWith_run, authMapState_stateAt,
    sendWith_idealOps, sendWith_idealOps, sendWith_authMap hmap, Functor.map_map, Functor.map_map]
  congr 1
  funext r
  simp only [sendUpdate_authMapState]
  rfl

/-- The ideal receive oracle commutes with the authenticator map. -/
private theorem oracleRecv_authMap (party : Bool) (hmap : AuthMap A₁ A₂ π)
    (s : GameState P AuthState) (n : ℕ) :
    (SCKAScheme.oracleRecv (schemeWith A₂ (idealOps ops (authMapState π s)) sampleInitKey)
        party n).run (authMapState π s) =
      Prod.map id (authMapState π) <$>
        (SCKAScheme.oracleRecv (schemeWith A₁ (idealOps ops s) sampleInitKey) party n).run s := by
  have hops : idealOps ops (authMapState π s) = idealOps ops s := rfl
  rw [oracleRecv_schemeWith_run, oracleRecv_schemeWith_run, map_pure, authMapState_stateAt,
    authMapState_messagesAt, hops]
  rcases s.messagesAt (!party) n with _ | ⟨ρ, tsnd⟩
  · rfl
  · dsimp only
    rw [recvWith_authMap hmap (idealOps ops s) (s.stateAt party) ρ]
    rcases recvWith A₁ (idealOps ops s) (s.stateAt party) ρ with err | r
    · rfl
    · simp only [Except.map, recvUpdate_authMapState]
      rfl

/-- The ideal leaking-send oracle commutes with the authenticator map. -/
private theorem oracleSendRleak_authMap (party : Bool) (hmap : AuthMap A₁ A₂ π)
    (s : GameState P AuthState) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
        (schemeWith A₂ (idealOps ops (authMapState π s)) sampleInitKey) party ()).run
        (authMapState π s) =
      Prod.map id (authMapState π) <$>
        (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
          (schemeWith A₁ (idealOps ops s) sampleInitKey) party ()).run s := by
  rw [oracleSendRleak_schemeWith_run, oracleSendRleak_schemeWith_run, authMapState_stateAt,
    sendRleakWith_idealOps, sendRleakWith_idealOps, sendRleakWith_authMap hmap,
    Functor.map_map, Functor.map_map]
  congr 1
  funext ⟨r, coins⟩
  simp only [Prod.map, id, vuln_rleak_authMapSt, authMapState_challenged, authMapState_exposed,
    sendUpdate_authMapState]
  split_ifs <;> rfl

omit [DecidableEq P.EpochKey] in
/-- The pinned challenge oracle commutes with `authMapState π`. -/
private theorem pinnedChallenge_run_authMapState [SampleableType P.EpochKey] (e : ℕ)
    (kStar : P.EpochKey) (t : ℕ) (s : GameState P AuthState) :
    (SCKAScheme.pinnedChallenge e kStar t).run (authMapState π s) =
      Prod.map id (authMapState π) <$> (SCKAScheme.pinnedChallenge e kStar t).run s := by
  by_cases hg : t ∈ s.exposed ∨ t ∈ s.challenged
  · simp only [SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith, bind_pure_comp, id_eq,
      pure_bind, QueryImpl.mk_apply, StateT.run_bind, StateT.run_get, authMapState_exposed,
      authMapState_challenged, hg, ↓reduceIte, StateT.run_pure, map_pure, Prod.map_apply]
  · cases hA : s.keyA t <;> cases hB : s.keyB t <;> by_cases hr : 0 < t ∧ t < e <;>
      simp only [SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith, bind_pure_comp, id_eq,
          pure_bind, QueryImpl.mk_apply, hr, and_self, ↓reduceIte, authMapState, StateT.run_bind,
          StateT.run_get, hg, hA, hB, StateT.run_pure, map_pure, Prod.map_apply,
          StateT.run_monadLift, monadLift_self, StateT.run_map, StateT.run_set, Functor.map_map]

omit [DecidableEq P.EpochKey] in
/-- Under the keyed policy, if `π` is the identity outside epoch `e`, corruption commutes with
`authMapState π` when the answer is suppressed on exposure of `e`. -/
private theorem oracleCorrupt_authMap (hk : P.keyed = true) (party : Bool) (e : ℕ)
    (hπ : ∀ t, t ≠ e → π t = id)
    (s : GameState P AuthState) :
    (fun y : Option (PartyState P AuthState) × GameState P AuthState =>
        (if SCKAScheme.isExposed e y.2 then none else some y.1, y.2)) <$>
      (SCKAScheme.oracleCorrupt (vuln P AuthState).corrupt P.EpochKey (Message P.Sym) party
        ()).run (authMapState π s) =
    (fun y : Option (PartyState P AuthState) × GameState P AuthState =>
        (if SCKAScheme.isExposed e y.2 then none else some y.1, authMapState π y.2)) <$>
      (SCKAScheme.oracleCorrupt (vuln P AuthState).corrupt P.EpochKey (Message P.Sym) party
        ()).run s := by
  rw [oracleCorrupt_vuln_run, oracleCorrupt_vuln_run, authMapState_stateAt,
    authMapState_challenged, vuln_corrupt_authMapSt]
  split_ifs with hg
  · simp only [map_pure, SCKAScheme.isExposed, authMapState_exposed]
  · simp only [map_pure, authMapState_exposed, SCKAScheme.isExposed]
    by_cases he : e ∈ s.exposed ∪ (vuln P AuthState).corrupt (s.stateAt party)
    · simp only [he, decide_true, ↓reduceIte, authMapState_stA, authMapState_stB, authMapState_keyA,
        authMapState_keyB, authMapState_msgA, authMapState_msgB, authMapState_nA, authMapState_nB,
        authMapState_tcurA, authMapState_tcurB, authMapState_correct, PFunctor.FreeM.pure_inj,
        Prod.mk.injEq, true_and]
      rfl
    · have hne : (s.stateAt party).authEpoch ≠ e := fun h => he (Finset.mem_union_right _
        ((mem_vuln_corrupt hk).mpr (Or.inl h.symm)))
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, authMapSt_eq_self π (hπ _ hne),
          authMapState]

/-- If the authenticator map is the identity outside epoch `e` and commutes with challenges,
each stopped query commutes with the map in distribution. -/
private theorem oracle_authMap (hk : P.keyed = true) (hmap : AuthMap A₁ A₂ π) (e : ℕ)
    (hπ : ∀ t, t ≠ e → π t = id)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hchall : ∀ t s, (chall t).run (authMapState π s) =
      Prod.map id (authMapState π) <$> (chall t).run s)
    (t : (securitySpec P AuthState).Domain) (s : GameState P AuthState) :
    ((stopOnState (securityImpl (fun u => schemeWith A₂ (idealOps ops u) sampleInitKey) chall)
      (SCKAScheme.isExposed e) t).run).run (authMapState π s) =ᵈ
    Prod.map id (authMapState π) <$>
      ((stopOnState (securityImpl (fun u => schemeWith A₁ (idealOps ops u) sampleInitKey) chall)
        (SCKAScheme.isExposed e) t).run).run s := by
  have hstop : ∀ u : GameState P AuthState,
      SCKAScheme.isExposed e (authMapState π u) = SCKAScheme.isExposed e u := fun _ => rfl
  rcases t with (((((t | u) | u) | t) | u) | u)
  · apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    rcases t with ((((n | u) | u) | n) | n)
    · simp only [SCKAScheme.sckaCorrectnessImpl]
      exact ToVCVio.evalDistEq_of_eq (SCKAScheme.oracleUnif_run_map _ n s)
    · cases u
      simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq (oracleSend_authMap ops sampleInitKey true hmap s)
    · cases u
      simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq (oracleSend_authMap ops sampleInitKey false hmap s)
    · simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq (oracleRecv_authMap ops sampleInitKey true hmap s n)
    · simp only [SCKAScheme.sckaCorrectnessImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      exact ToVCVio.evalDistEq_of_eq (oracleRecv_authMap ops sampleInitKey false hmap s n)
  · cases u
    apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    exact ToVCVio.evalDistEq_of_eq (oracleSendRleak_authMap ops sampleInitKey true hmap s)
  · cases u
    apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    exact ToVCVio.evalDistEq_of_eq (oracleSendRleak_authMap ops sampleInitKey false hmap s)
  · apply evalDistEq_stopOnState_of_map _ _ _ _ _ hstop
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    exact ToVCVio.evalDistEq_of_eq (hchall t s)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf]
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_authMap hk true e hπ s)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inr]
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_authMap hk false e hπ s)

/-- Let `π` be an authenticator map from `A₁` to `A₂`, equal to the identity outside epoch `e`.
If `authMapState π` commutes with the challenge oracle, the ideal games from states related by
`authMapState π` accept with equal probability when stopped at the first exposure of `e`. -/
theorem prEvent_stoppedRun_authMap (hk : P.keyed = true) (hmap : AuthMap A₁ A₂ π) (e : ℕ)
    (hπ : ∀ t, t ≠ e → π t = id)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp))
    (hchall : ∀ t s, (chall t).run (authMapState π s) =
      Prod.map id (authMapState π) <$> (chall t).run s)
    (adv : SecurityAdversary P AuthState) (s₀ : GameState P AuthState) :
    Pr{let x ← stoppedRun
        (securityImpl (fun u => schemeWith A₂ (idealOps ops u) sampleInitKey) chall)
        (SCKAScheme.isExposed e) adv (authMapState π s₀)}[x = true] =
      Pr{let x ← stoppedRun
          (securityImpl (fun u => schemeWith A₁ (idealOps ops u) sampleInitKey) chall)
          (SCKAScheme.isExposed e) adv s₀}[x = true] := by
  unfold stoppedRun
  exact prEvent_optionRun_eq_of_state_map _ _ (authMapState π) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial)
    (fun t s _ => oracle_authMap ops sampleInitKey hk hmap e hπ chall hchall t s) adv s₀ trivial

end Oracles

end Transport

/-! ### Stopping the game over the hidden authenticator -/

/-- A map relating the initial authenticator states also relates the initial game states. -/
private theorem authMapState_initState {π}
    (A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (ik₁ ik₂ : InitKey)
    (h : π 1 (A₁.init ik₁ 1) = A₂.init ik₂ 1) :
    authMapState π (initState A₁ ik₁) = initState A₂ ik₂ := by
  simp only [authMapState, authMapSt, State.mapAuth, initState, SCKAScheme.initGameState, initA,
      initB, State.authEpoch, State.authUpdated, Bool.false_eq_true, ↓reduceIte, State.epoch, h]

/-- For epoch `e > 0`, let `h` be the hidden authenticator of the key-hiding experiment at
`e - 1`. It uses update key `u` at `e` and, if `e ≥ 2`, key `κ` at `e - 1`. If `hiddenMap` relates
the initial states, the stopped games using `h` and using these keys directly accept with
equal probability for any common challenge key `y` pinned at `e`. -/
theorem prEvent_stoppedRun_withHidden [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ops : Ops P) (sampleInitKey : ProbComp InitKey) (adv : SecurityAdversary P AuthState)
    (hk : P.keyed = true) {e : ℕ} (he : 0 < e) (ik : InitKey) (κ u y : P.EpochKey)
    (ik₁ ik₂ : InitKey)
    (hinit : hiddenMap e (hiddenState auth e ik κ) 1 (auth.init ik₁ 1) = auth.init ik₂ 1) :
    Pr{let x ← stoppedGame (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e)
        (securityImpl (fun s => schemeWith
          (authAt (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e) e
            (fun a => (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e).update a e y))
          (idealOps ops s) sampleInitKey) (SCKAScheme.pinnedChallenge e y)) e adv ik₁}[x = true] =
      Pr{let x ← stoppedGame (authAt auth (e - 1) (hiddenState auth e ik κ))
          (securityImpl (fun s => schemeWith
            (authAt (authAt auth (e - 1) (hiddenState auth e ik κ)) e
              (fun a => (authAt auth (e - 1) (hiddenState auth e ik κ)).update a e u))
            (idealOps ops s) sampleInitKey) (SCKAScheme.pinnedChallenge e y))
          e adv ik₂}[x = true] := by
  have hs : authMapState (hiddenMap e (hiddenState auth e ik κ))
      (initState (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e) ik₁) =
      initState (authAt auth (e - 1) (hiddenState auth e ik κ)) ik₂ :=
    authMapState_initState _ _ ik₁ ik₂ hinit
  unfold stoppedGame
  rw [← hs]
  exact (prEvent_stoppedRun_authMap ops sampleInitKey hk (authMap_withHidden auth he ik κ u y) e
    (fun t ht => hiddenMap_of_ne (hiddenState auth e ik κ) ht)
    (SCKAScheme.pinnedChallenge e y)
    (fun t s => pinnedChallenge_run_authMapState (π := hiddenMap e (hiddenState auth e ik κ)) e y
      t s) adv _).symm

end Braid.Security
