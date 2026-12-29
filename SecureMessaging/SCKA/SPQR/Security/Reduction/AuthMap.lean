/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Ideal
public import SecureMessaging.SCKA.RatchetedAuthenticator.Hidden

/-!
# Authenticator maps in the stopped SPQR game

Let `A₁` and `A₂` be ratcheted authenticators. An *authenticator map* `π` (`AuthMap`) assigns
to each epoch `t` a map `π t` from states of `A₁` to states of `A₂`. These maps preserve tags
and verification results and commute with updates. For each party, `authMapState π` applies
`π t` to its stored authenticator state, where `t` is the epoch of its next update.

Fix an epoch `e` and an SCKA adversary. Let `S(A, s)` be the ideal SPQR game with authenticator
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

namespace SPQR

open Chunked
open RatchetedAuthenticator (hiddenAuth)

export RatchetedAuthenticator (AuthMap hiddenState withHidden hiddenMap authMap_withHidden)
open RatchetedAuthenticator (hiddenMap_of_ne)

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-! ### Mapping authenticator states -/

/-- The party state with its authenticator state `a` replaced by `f a`. -/
def Chunked.PartyState.mapAuth (f : AuthState → AuthState) :
    PartyState P AuthState → PartyState P AuthState
  | .keysUnsampled core => .keysUnsampled { core with authSt := f core.authSt }
  | .keysSampled core enc => .keysSampled { core with authSt := f core.authSt } enc
  | .headerSent core enc dec => .headerSent { core with authSt := f core.authSt } enc dec
  | .ct1Received core enc => .ct1Received { core with authSt := f core.authSt } enc
  | .ekSentCt1Received core dec => .ekSentCt1Received { core with authSt := f core.authSt } dec
  | .noHeaderReceived core dec => .noHeaderReceived { core with authSt := f core.authSt } dec
  | .headerReceived core dec => .headerReceived { core with authSt := f core.authSt } dec
  | .ct1Sampled core enc dec => .ct1Sampled { core with authSt := f core.authSt } enc dec
  | .ekReceivedCt1Sampled core enc =>
      .ekReceivedCt1Sampled { core with authSt := f core.authSt } enc
  | .ct1Acknowledged core dec => .ct1Acknowledged { core with authSt := f core.authSt } dec
  | .ct2Sampled core enc => .ct2Sampled { core with authSt := f core.authSt } enc

/-- For a party state `st`, apply `π st.authEpoch` to its stored authenticator state. The epoch
`st.authEpoch` is the one whose update consumes that state. -/
def authMapSt (π : ℕ → AuthState → AuthState) (st : PartyState P AuthState) :
    PartyState P AuthState :=
  st.mapAuth (π st.authEpoch)

/-- A send result with its state mapped by `authMapSt π`. -/
def authMapSendRes (π : ℕ → AuthState → AuthState) (r : SendResult P AuthState) :
    SendResult P AuthState :=
  ⟨r.msg, r.sendingEpoch, r.outputKey, authMapSt π r.state⟩

/-- A receive result with its state mapped by `authMapSt π`. -/
def authMapRecvRes (π : ℕ → AuthState → AuthState) (r : RecvResult P AuthState) :
    RecvResult P AuthState :=
  ⟨r.receivingEpoch, r.outputKey, authMapSt π r.state⟩

/-- The game state with both party states mapped by `authMapSt π`. -/
@[simps -fullyApplied]
def authMapState (π : ℕ → AuthState → AuthState) (s : GameState P AuthState) :
    GameState P AuthState :=
  { s with stA := authMapSt π s.stA, stB := authMapSt π s.stB }

variable (π : ℕ → AuthState → AuthState)

/-- Mapping the authenticator state keeps the epoch. -/
@[simp] private theorem PartyState.mapAuth_epoch (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).epoch = st.epoch := by
  cases st <;> rfl

/-- Mapping the authenticator state keeps whether the state holds a secret. -/
@[simp] private theorem PartyState.mapAuth_holdsSecret (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).holdsSecret = st.holdsSecret := by
  cases st <;> rfl

/-- Mapping the authenticator state keeps whether it has been updated with the key of the
current epoch. -/
@[simp] private theorem PartyState.mapAuth_authUpdated (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).authUpdated = st.authUpdated := by
  cases st <;> rfl

/-- Mapping the authenticator state keeps whether a send draws fresh coins. -/
@[simp] private theorem PartyState.mapAuth_samplesRand (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).samplesRand = st.samplesRand := by
  cases st <;> rfl

/-- Mapping the authenticator state keeps the epoch whose update consumes it. -/
@[simp] private theorem PartyState.mapAuth_authEpoch (f : AuthState → AuthState)
    (st : PartyState P AuthState) : (st.mapAuth f).authEpoch = st.authEpoch := by
  simp only [PartyState.authEpoch, mapAuth_authUpdated, mapAuth_epoch]

/-- Mapping the authenticator state by the identity changes nothing. -/
@[simp] private theorem PartyState.mapAuth_id (st : PartyState P AuthState) :
    st.mapAuth id = st := by
  cases st <;> rfl

/-- `authMapSt π` keeps the epoch. -/
@[simp] private theorem authMapSt_epoch (st : PartyState P AuthState) :
    (authMapSt π st).epoch = st.epoch := PartyState.mapAuth_epoch _ st

/-- `authMapSt π` keeps the epoch whose update consumes the authenticator state. -/
@[simp] private theorem authMapSt_authEpoch (st : PartyState P AuthState) :
    (authMapSt π st).authEpoch = st.authEpoch := PartyState.mapAuth_authEpoch _ st

/-- `authMapSt π` keeps whether the authenticator state has been updated. -/
@[simp] private theorem authMapSt_authUpdated (st : PartyState P AuthState) :
    (authMapSt π st).authUpdated = st.authUpdated := PartyState.mapAuth_authUpdated _ st

/-- `authMapSt π` keeps whether a send draws fresh coins. -/
@[simp] private theorem authMapSt_samplesRand (st : PartyState P AuthState) :
    (authMapSt π st).samplesRand = st.samplesRand := PartyState.mapAuth_samplesRand _ st

/-- `authMapSt π` keeps whether the state holds a secret. -/
@[simp] private theorem authMapSt_holdsSecret (st : PartyState P AuthState) :
    (authMapSt π st).holdsSecret = st.holdsSecret := PartyState.mapAuth_holdsSecret _ st

/-- A state whose authenticator state is consumed by the update of an epoch where `π` is the
identity is unchanged by `authMapSt π`. -/
private theorem authMapSt_eq_self {st : PartyState P AuthState} (h : π st.authEpoch = id) :
    authMapSt π st = st := by
  rw [authMapSt, h, PartyState.mapAuth_id]

/-- Corrupting a state exposes the same epochs before and after `authMapSt π`. -/
@[simp] private theorem vuln_corrupt_authMapSt (st : PartyState P AuthState) :
    (vuln P AuthState).corrupt (authMapSt π st) = (vuln P AuthState).corrupt st := by
  simp only [vuln, authMapSt_holdsSecret, authMapSt_epoch, authMapSt_authUpdated]

/-- A leaking send exposes the same epochs before and after `authMapSt π`. -/
@[simp] private theorem vuln_rleak_authMapSt (st : PartyState P AuthState)
    (rand : Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :
    (vuln P AuthState).rleak (authMapSt π st) rand = (vuln P AuthState).rleak st rand := by
  simp only [vuln, authMapSt_samplesRand, authMapSt_epoch]

/-- The state of `party` in a mapped game state is its mapped state. -/
private theorem authMapState_stateAt (s : GameState P AuthState) (party : Bool) :
    (authMapState π s).stateAt party = authMapSt π (s.stateAt party) := by
  cases party <;> rfl

/-- The authenticator map keeps the messages recorded by `party`. -/
private theorem authMapState_messagesAt (s : GameState P AuthState) (party : Bool) :
    (authMapState π s).messagesAt party = s.messagesAt party := by
  cases party <;> rfl

/-! ### Naturality of the transitions -/

section Transitions

variable {A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac} {π}

/-- The leaking send over `A₂` from a mapped state is the leaking send over `A₁` followed by the
map, with the coins unchanged. -/
theorem sendRleakWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) :
    sendRleakWith A₂ ops (authMapSt π st) =
      Prod.map (authMapSendRes π) id <$> sendRleakWith A₁ ops st := by
  cases st
  case keysUnsampled core =>
    simp only [sendRleakWith, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
      PartyState.authUpdated, PartyState.epoch, Bool.false_eq_true, ↓reduceIte,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, hmap.macHeader]
    refine bind_congr fun x => ?_
    simp only [Prod.map_apply, authMapSendRes, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
        PartyState.authUpdated, Bool.false_eq_true, ↓reduceIte, PartyState.epoch, id_eq]
  case headerReceived core dec =>
    simp only [sendRleakWith, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
      PartyState.authUpdated, PartyState.epoch, Bool.false_eq_true, ↓reduceIte,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, ← hmap.update]
    refine bind_congr fun x => ?_
    simp only [Prod.map_apply, authMapSendRes, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
        PartyState.authUpdated, ↓reduceIte, PartyState.epoch, id_eq]
  all_goals
    simp only [sendRleakWith, SPQR.send, Chunked.send, authMapSt,
      PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated, PartyState.epoch,
      map_pure, Prod.map, authMapSendRes, id]
  all_goals rfl

/-- The ordinary send over `A₂` from a mapped state is the send over `A₁` followed by the map. -/
theorem sendWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) :
    sendWith A₂ ops (authMapSt π st) = authMapSendRes π <$> sendWith A₁ ops st := by
  simp only [sendWith, sendRleakWith_authMap hmap, Functor.map_map, Prod.map_fst]

/-- The header verification over `A₂` from a state whose authenticator state is mapped by `π`
at its epoch is the verification over `A₁` followed by the map. -/
private theorem recvHeader_authMap (hmap : AuthMap A₁ A₂ π) (core : CtSender.NoHeaderReceived
  AuthState)
    (hdr : P.det.PKheader) (tag : P.Mac) :
    CtSender.recvHeader P A₂ { core with authSt := π core.ep core.authSt } hdr tag =
      (CtSender.recvHeader P A₁ core hdr tag).map
        (fun c => { c with authSt := π c.ep c.authSt }) := by
  simp only [CtSender.recvHeader, hmap.verifyHeader]
  split_ifs <;> rfl

/-- The receive of `ct₂` with decapsulation over `A₂`, from a mapped state of the generator, is
the receive over `A₁` followed by the map at the next epoch. -/
private theorem recvCt2_authMap (hmap : AuthMap A₁ A₂ π) (core : EkSender.EkSentCt1Received P
  AuthState)
    (c2 : P.det.C₂) (tag : P.Mac) :
    EkSender.recvCt2 P A₂ { core with authSt := π core.ep core.authSt } c2 tag =
      (EkSender.recvCt2 P A₁ core c2 tag).map
        (fun r => ({ r.1 with authSt := π r.1.ep r.1.authSt }, r.2)) := by
  simp only [EkSender.recvCt2]
  cases P.decaps core.sk core.c1 c2 with
  | none => rfl
  | some k =>
    simp only [← hmap.update, hmap.verifyCiphertext]
    split_ifs <;> rfl

/-- The version of `recvCt2_authMap` for `recvCt2With`. -/
private theorem recvCt2With_authMap (hmap : AuthMap A₁ A₂ π)
    (completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey)
    (core : EkSender.EkSentCt1Received P AuthState) (c2 : P.det.C₂) (tag : P.Mac) :
    recvCt2With A₂ completeKey { core with authSt := π core.ep core.authSt } c2 tag =
      (recvCt2With A₁ completeKey core c2 tag).map
        (fun r => ({ r.1 with authSt := π r.1.ep r.1.authSt }, r.2)) := by
  simp only [recvCt2With]
  cases completeKey core.ep core.sk core.c1 c2 with
  | none => rfl
  | some ik =>
    simp only [← hmap.update, hmap.verifyCiphertext]
    split_ifs <;> rfl

/-- `completeCt2` over `A₂` from a mapped state is `completeCt2` over `A₁` followed by the
map. -/
private theorem completeCt2_authMap (hmap : AuthMap A₁ A₂ π)
    (core : CtSender.Ct1SentEkReceived P AuthState) :
    completeCt2 P A₂ { core with authSt := π (core.ep + 1) core.authSt } =
      authMapSt π (completeCt2 P A₁ core) := by
  simp only [completeCt2, hmap.macCiphertext, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
      PartyState.authUpdated, ↓reduceIte, PartyState.epoch]

/-- The version of `completeCt2_authMap` for `completeCt2With`. -/
private theorem completeCt2With_authMap (hmap : AuthMap A₁ A₂ π)
    (encaps2 : ℕ → P.det.St → P.det.PKheader → P.det.PKvector → P.det.C₂)
    (core : CtSender.Ct1SentEkReceived P AuthState) :
    completeCt2With A₂ encaps2 { core with authSt := π (core.ep + 1) core.authSt } =
      authMapSt π (completeCt2With A₁ encaps2 core) := by
  simp only [completeCt2With, hmap.macCiphertext, authMapSt, PartyState.mapAuth,
      PartyState.authEpoch, PartyState.authUpdated, ↓reduceIte, PartyState.epoch]


set_option hygiene false in
/-- The tactic that closes a case of a receive by simplification with the local hypotheses. -/
local macro "amap_close" : tactic => `(tactic|
  simp [Except.map, authMapRecvRes, authMapSt, PartyState.mapAuth, PartyState.authEpoch,
    PartyState.authUpdated, PartyState.epoch, EkSender.sendEk, EkSender.recvCt1,
    CtSender.recvNextEpoch, *])

set_option hygiene false in
/-- The tactic that unfolds `recv` and the map on a party state given by its constructor. -/
local macro "amap_unfold" : tactic => `(tactic|
  simp only [recv, authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
    PartyState.epoch, Bool.false_eq_true, ↓reduceIte, Message.epoch, Message.payload])

set_option hygiene false in
/-- The version of `amap_unfold` for `recvWith`. -/
local macro "amap_with" : tactic => `(tactic|
  simp only [recvWith, authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
    PartyState.epoch, Bool.false_eq_true, ↓reduceIte])

/-- The receive in `keysUnsampled` commutes with the authenticator map. -/
private theorem recv_authMap_keysUnsampled (core : EkSender.KeysUnsampled AuthState)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.keysUnsampled core)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.keysUnsampled core) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `keysSampled` commutes with the authenticator map. -/
private theorem recv_authMap_keysSampled (core : EkSender.HeaderSent P AuthState)
    (enc : EncoderState (P.det.PKheader × P.Mac) P.Sym)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.keysSampled core enc)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.keysSampled core enc) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `headerSent` commutes with the authenticator map. -/
private theorem recv_authMap_headerSent (core : EkSender.EkSent P AuthState)
    (enc : EncoderState P.det.PKvector P.Sym) (dec : P.decCt1.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.headerSent core enc dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.headerSent core enc dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ct1 chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decCt1.decodedPayload (P.decCt1.addChunk dec chunk) <;> amap_close
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ct1Received` commutes with the authenticator map. -/
private theorem recv_authMap_ct1Received (core : EkSender.EkSentCt1Received P AuthState)
    (enc : EncoderState P.det.PKvector P.Sym)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ct1Received core enc)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ct1Received core enc) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ekSentCt1Received` commutes with the authenticator map. -/
private theorem recv_authMap_ekSentCt1Received (hmap : AuthMap A₁ A₂ π)
    (core : EkSender.EkSentCt1Received P AuthState)
    (dec : P.decCt2.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ekSentCt1Received core dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ekSentCt1Received core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ct2 chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | none => amap_close
      | some ct =>
        obtain ⟨c2, tag⟩ := ct
        simp only [recvCt2_authMap hmap]
        cases EkSender.recvCt2 P A₁ core c2 tag <;> amap_close
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `noHeaderReceived` commutes with the authenticator map. -/
private theorem recv_authMap_noHeaderReceived (hmap : AuthMap A₁ A₂ π)
    (core : CtSender.NoHeaderReceived AuthState)
    (dec : P.decHdr.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.noHeaderReceived core dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.noHeaderReceived core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case hdr chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) with
      | none => amap_close
      | some ht =>
        obtain ⟨hdr, tag⟩ := ht
        simp only [recvHeader_authMap hmap]
        cases CtSender.recvHeader P A₁ core hdr tag <;> amap_close
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `headerReceived` commutes with the authenticator map. -/
private theorem recv_authMap_headerReceived (core : CtSender.HeaderReceived P AuthState)
    (dec : P.decEk.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.headerReceived core dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.headerReceived core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ct1Sampled` commutes with the authenticator map. -/
private theorem recv_authMap_ct1Sampled (hmap : AuthMap A₁ A₂ π)
    (core : CtSender.Ct1Sent P AuthState)
    (enc : EncoderState P.det.C₁ P.Sym) (dec : P.decEk.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ct1Sampled core enc dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ct1Sampled core enc dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ek chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;> amap_close
  case ekCt1Ack chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ekReceivedCt1Sampled` commutes with the authenticator map. -/
private theorem recv_authMap_ekReceivedCt1Sampled (hmap : AuthMap A₁ A₂ π)
    (core : CtSender.Ct1SentEkReceived P AuthState)
    (enc : EncoderState P.det.C₁ P.Sym)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ekReceivedCt1Sampled core enc)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ekReceivedCt1Sampled core enc) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ct1Ack =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · simp only [completeCt2_authMap hmap, Except.map, ↓reduceIte, authMapRecvRes, *]
  case ekCt1Ack chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · simp only [completeCt2_authMap hmap, Except.map, ↓reduceIte, authMapRecvRes, *]
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ct1Acknowledged` commutes with the authenticator map. -/
private theorem recv_authMap_ct1Acknowledged (hmap : AuthMap A₁ A₂ π)
    (core : CtSender.Ct1Sent P AuthState)
    (dec : P.decEk.D)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ct1Acknowledged core dec)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ct1Acknowledged core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ek chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
  case ekCt1Ack chunk =>
    amap_unfold
    split_ifs
    · amap_close
    · amap_close
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
  all_goals (amap_unfold; split_ifs <;> amap_close)

/-- The receive in `ct2Sampled` commutes with the authenticator map. -/
private theorem recv_authMap_ct2Sampled (core : CtSender.Ct2Sent AuthState)
    (enc : EncoderState (P.det.C₂ × P.Mac) P.Sym)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π (.ct2Sampled core enc)) msg =
      Except.map (authMapRecvRes π) (recv P A₁ (.ct2Sampled core enc) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  all_goals
    amap_unfold
    simp only [CtSender.recvNextEpoch]
    split_ifs <;> amap_close

/-- The receive over `A₂` from a mapped state is the receive over `A₁` followed by the map. -/
theorem recv_authMap (hmap : AuthMap A₁ A₂ π) (st : PartyState P AuthState)
    (msg : Message P.Sym) :
    recv P A₂ (authMapSt π st) msg = Except.map (authMapRecvRes π) (recv P A₁ st msg) := by
  cases st
  · exact recv_authMap_keysUnsampled _ msg
  · exact recv_authMap_keysSampled _ _ msg
  · exact recv_authMap_headerSent _ _ _ msg
  · exact recv_authMap_ct1Received _ _ msg
  · exact recv_authMap_ekSentCt1Received hmap _ _ msg
  · exact recv_authMap_noHeaderReceived hmap _ _ msg
  · exact recv_authMap_headerReceived _ _ msg
  · exact recv_authMap_ct1Sampled hmap _ _ _ msg
  · exact recv_authMap_ekReceivedCt1Sampled hmap _ _ msg
  · exact recv_authMap_ct1Acknowledged hmap _ _ msg
  · exact recv_authMap_ct2Sampled _ _ msg

/-- `recvWith` in `ekSentCt1Received` commutes with the authenticator map. -/
private theorem recvWith_authMap_ekSentCt1Received (hmap : AuthMap A₁ A₂ π)
    (ops : Ops P) (core : EkSender.EkSentCt1Received P AuthState)
    (dec : P.decCt2.D) (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π (.ekSentCt1Received core dec)) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops (.ekSentCt1Received core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ct2 chunk =>
    amap_with
    split_ifs with hme
    · subst hme
      cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | none => amap_close
      | some ct =>
        obtain ⟨c2, tag⟩ := ct
        simp only [recvCt2With_authMap hmap]
        cases recvCt2With A₁ ops.completeKey core c2 tag <;> amap_close
    · exact recv_authMap_ekSentCt1Received hmap core dec _
  all_goals exact recv_authMap_ekSentCt1Received hmap core dec _

/-- `recvWith` in `ct1Sampled` commutes with the authenticator map. -/
private theorem recvWith_authMap_ct1Sampled (hmap : AuthMap A₁ A₂ π)
    (ops : Ops P) (core : CtSender.Ct1Sent P AuthState)
    (enc : EncoderState P.det.C₁ P.Sym) (dec : P.decEk.D)
    (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π (.ct1Sampled core enc dec)) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops (.ct1Sampled core enc dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ekCt1Ack chunk =>
    amap_with
    split_ifs with hme
    · subst hme
      cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2With, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
    · exact recv_authMap_ct1Sampled hmap core enc dec _
  all_goals exact recv_authMap_ct1Sampled hmap core enc dec _

/-- `recvWith` in `ekReceivedCt1Sampled` commutes with the authenticator map. -/
private theorem recvWith_authMap_ekReceivedCt1Sampled (hmap : AuthMap A₁ A₂ π)
    (ops : Ops P) (core : CtSender.Ct1SentEkReceived P AuthState)
    (enc : EncoderState P.det.C₁ P.Sym) (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π (.ekReceivedCt1Sampled core enc)) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops (.ekReceivedCt1Sampled core enc) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ct1Ack =>
    amap_with
    split_ifs with hme
    · simp only [completeCt2With_authMap hmap, Except.map, authMapRecvRes]
    · exact recv_authMap_ekReceivedCt1Sampled hmap core enc _
  case ekCt1Ack chunk =>
    amap_with
    split_ifs with hme
    · simp only [completeCt2With_authMap hmap, Except.map, authMapRecvRes]
    · exact recv_authMap_ekReceivedCt1Sampled hmap core enc _
  all_goals exact recv_authMap_ekReceivedCt1Sampled hmap core enc _

/-- `recvWith` in `ct1Acknowledged` commutes with the authenticator map. -/
private theorem recvWith_authMap_ct1Acknowledged (hmap : AuthMap A₁ A₂ π)
    (ops : Ops P) (core : CtSender.Ct1Sent P AuthState)
    (dec : P.decEk.D) (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π (.ct1Acknowledged core dec)) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops (.ct1Acknowledged core dec) msg) := by
  obtain ⟨me, payload⟩ := msg
  cases payload
  case ek chunk =>
    amap_with
    split_ifs with hme
    · subst hme
      cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2With, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
    · exact recv_authMap_ct1Acknowledged hmap core dec _
  case ekCt1Ack chunk =>
    amap_with
    split_ifs with hme
    · subst hme
      cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => amap_close
      | some vec =>
        simp only [CtSender.recvEk, Parameters.ekMatchesHeader]
        split_ifs <;>
          simp only [↓reduceIte, completeCt2With, hmap.macCiphertext, Except.map, authMapRecvRes,
              authMapSt, PartyState.mapAuth, PartyState.authEpoch, PartyState.authUpdated,
              PartyState.epoch, *, Bool.false_eq_true]
    · exact recv_authMap_ct1Acknowledged hmap core dec _
  all_goals exact recv_authMap_ct1Acknowledged hmap core dec _

/-- The receive `recvWith` over `A₂` from a mapped state is the receive over `A₁` followed by the
map, for all operations `ops`. -/
theorem recvWith_authMap (hmap : AuthMap A₁ A₂ π) (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    recvWith A₂ ops (authMapSt π st) msg =
      Except.map (authMapRecvRes π) (recvWith A₁ ops st msg) := by
  cases st
  case ekSentCt1Received core dec => exact recvWith_authMap_ekSentCt1Received hmap ops core dec msg
  case ct1Sampled core enc dec => exact recvWith_authMap_ct1Sampled hmap ops core enc dec msg
  case ekReceivedCt1Sampled core enc =>
    exact recvWith_authMap_ekReceivedCt1Sampled hmap ops core enc msg
  case ct1Acknowledged core dec => exact recvWith_authMap_ct1Acknowledged hmap ops core dec msg
  all_goals exact recv_authMap hmap _ msg

end Transitions


section Transport

variable {A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac} {π}

/-! ### Transport of the stopped games -/

section Updates

variable [DecidableEq P.EpochKey]

/-- The send update of `party` commutes with the authenticator map. -/
private theorem sendUpdate_authMapState (s : GameState P AuthState) (party : Bool)
    (r : SendResult P AuthState) :
    sendUpdate (authMapState π s) party (authMapSendRes π r) =
      authMapState π (sendUpdate s party r) := by
  obtain ⟨ρ, tsnd, keyOpt, st'⟩ := r
  cases party <;> rcases keyOpt with _ | ⟨tI, key⟩ <;> rfl

/-- The receive update of `party` commutes with the authenticator map. -/
private theorem recvUpdate_authMapState (s : GameState P AuthState) (party : Bool) (tsnd : ℕ)
    (r : RecvResult P AuthState) (trcv : ℕ) :
    recvUpdate (authMapState π s) party tsnd (authMapRecvRes π r) trcv =
      authMapState π (recvUpdate s party tsnd r trcv) := by
  obtain ⟨trcv', keyOpt, st'⟩ := r
  cases party <;> rcases keyOpt with _ | ⟨tI, key⟩ <;> rfl

end Updates

section Oracles

variable [DecidableEq P.EpochKey]
  (ops : Ops P) (sampleInitKey : ProbComp InitKey)

/-- The send query of `party` over `A₂` from a mapped game state is its send query over `A₁`
followed by the map. -/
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

/-- The receive query of `party` over `A₂` from a mapped game state is its receive query over
`A₁` followed by the map. -/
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

/-- The leaking-send query of `party` over `A₂` from a mapped game state is its leaking-send
query over `A₁` followed by the map, with the same coins and exposed epochs. -/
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
/-- `pinnedChallenge` commutes with `authMapState π`. -/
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
/-- The corruption query of `party`, with its answer masked when `e` is exposed, commutes with
`authMapState π`, if `π t` is the identity for `t ≠ e`. -/
private theorem oracleCorrupt_authMap (party : Bool) (e : ℕ) (hπ : ∀ t, t ≠ e → π t = id)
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
        (mem_vuln_corrupt.mpr (Or.inl h.symm)))
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, authMapSt_eq_self π (hπ _ hne),
          authMapState]

/-- A query of the game over `A₂` from `authMapState π s` has the distribution of the query of the
game over `A₁` from `s` with its successor state mapped, when both games stop at `e`. -/
private theorem oracle_authMap (hmap : AuthMap A₁ A₂ π) (e : ℕ) (hπ : ∀ t, t ≠ e → π t = id)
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
      SCKAScheme.isExposed e (authMapState π u) = SCKAScheme.isExposed e u := fun u => rfl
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
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_authMap true e hπ s)
  · cases u
    rw [stopOnState_run_eq_map, stopOnState_run_eq_map, Functor.map_map]
    rw [SCKAScheme.securityImplAt_run, SCKAScheme.securityImplAt_run]
    simp only [SCKAScheme.securityImplOf, QueryImpl.add_apply_inr]
    exact ToVCVio.evalDistEq_of_eq (oracleCorrupt_authMap false e hπ s)

/-- Let `π` be an authenticator map from `A₁` to `A₂`, equal to the identity outside epoch `e`.
If `authMapState π` commutes with the challenge oracle, the ideal games from states related by
`authMapState π` accept with equal probability when stopped at the first exposure of `e`. -/
theorem prEvent_stoppedRun_authMap (hmap : AuthMap A₁ A₂ π) (e : ℕ)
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
    (fun t s _ => oracle_authMap ops sampleInitKey hmap e hπ chall hchall t s) adv s₀ trivial

end Oracles

end Transport

/-! ### Stopping the game over the hidden authenticator -/

/-- If `π 1` maps the initial authenticator state of `A₁` for `ik₁` to that of `A₂` for `ik₂`,
then `authMapState π` maps the initial game state of `A₁` for `ik₁` to that of `A₂` for `ik₂`. -/
private theorem authMapState_initState {π}
    (A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (ik₁ ik₂ : InitKey)
    (h : π 1 (A₁.init ik₁ 1) = A₂.init ik₂ 1) :
    authMapState π (initState A₁ ik₁) = initState A₂ ik₂ := by
  simp only [authMapState, authMapSt, PartyState.mapAuth, initState, SCKAScheme.initGameState,
      initA, initB, PartyState.authEpoch, PartyState.authUpdated, Bool.false_eq_true, ↓reduceIte,
      PartyState.epoch, h]

/-- For epoch `e > 0`, let `h` be the hidden authenticator of the key-hiding experiment at
`e - 1`. It uses update key `u` at `e` and, if `e ≥ 2`, key `κ` at `e - 1`. If `hiddenMap` relates
the initial states, the stopped games using `h` and using these keys directly accept with
equal probability for any common challenge key `y` pinned at `e`. -/
theorem prEvent_stoppedRun_withHidden [DecidableEq P.EpochKey] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (ops : Ops P) (sampleInitKey : ProbComp InitKey) (adv : SecurityAdversary P AuthState)
    {e : ℕ} (he : 0 < e) (ik : InitKey) (κ u y : P.EpochKey) (ik₁ ik₂ : InitKey)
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
  exact (prEvent_stoppedRun_authMap ops sampleInitKey (authMap_withHidden auth he ik κ u y) e
    (fun t ht => hiddenMap_of_ne (hiddenState auth e ik κ) ht)
    (SCKAScheme.pinnedChallenge e y)
    (fun t s => pinnedChallenge_run_authMapState (π := hiddenMap e (hiddenState auth e ik κ)) e y
      t s) adv _).symm

end SPQR
