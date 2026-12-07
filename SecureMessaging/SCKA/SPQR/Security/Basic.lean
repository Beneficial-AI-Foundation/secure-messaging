/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Correctness.Relation
public import SecureMessaging.SCKA.Security.Hybrids

/-!
# The security oracles of SPQR and its variable operations

This module contains the shared definitions used by the modules of the SPQR security proof.

- The predicate `P.DecodersSound` states that each of the four stream decoders of the parameter
  set `P` is sound for its erasure code (`StreamDecoder.Sound`).
- The *security oracles* `securityImpl schemeOf chall` are the state-dependent oracles of
  `SCKA.Security.Hybrids` under the exposure policy `vuln P AuthState` of `SPQR.Construction`.
- The authenticator `authAt auth e upd` is `auth` with its update at the epoch `e` replaced by
  the function `upd`.
- The *variable operations* `ops : Ops P` are the four operations that the proof games replace:
  key generation, the two stages of encapsulation, and the derivation of the epoch key by the
  encapsulation-key sender. The scheme `schemeWith auth ops sampleInitKey` is SPQR over `ops`,
  and `Ops.real P` are the operations of SPQR itself.
- The *ideal operations* `idealOps ops s` are `ops` with the key derivation replaced by a lookup
  of the key that the peer recorded in the game state `s`.

`Security.Invariant` proves the invariant that the transitions over `idealOps ops s` preserve.
-/

@[expose] public section

open OracleSpec OracleComp

namespace SPQR

open Chunked

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-! ### Sound stream decoders -/

/-- The four stream decoders of `P` are sound for their erasure codes. This is the assumption on
`P` of the SPQR security results. -/
structure Parameters.DecodersSound (P : SPQR.Parameters ProbComp) : Prop where
  /-- The decoder of the header stream is sound. -/
  hdr : P.decHdr.Sound P.ecpHdr
  /-- The decoder of the encapsulation-key-vector stream is sound. -/
  ek : P.decEk.Sound P.ecpEk
  /-- The decoder of the `ct₁` stream is sound. -/
  ct1 : P.decCt1.Sound P.ecpCt1
  /-- The decoder of the `ct₂` stream is sound. -/
  ct2 : P.decCt2.Sound P.ecpCt2

/-! ### Interface and security oracles -/

/-- The oracle interface of the SCKA security game of SPQR. -/
abbrev securitySpec (P : SPQR.Parameters ProbComp) (AuthState : Type) :=
  SCKAScheme.sckaSecuritySpec (PartyState P AuthState) (PartyState P AuthState) P.EpochKey
    (Message P.Sym) (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand)

/-- An SCKA adversary against SPQR: a computation over `securitySpec P AuthState` that outputs a
bit. -/
abbrev SecurityAdversary (P : SPQR.Parameters ProbComp) (AuthState : Type) :=
  SCKAScheme.SCKAAdversary (PartyState P AuthState) (PartyState P AuthState) P.EpochKey
    (Message P.Sym) (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand)

/-- The epoch of the authenticator state stored in `st`: `st.epoch + 1` if `st.authUpdated`, and
`st.epoch` otherwise. -/
def Chunked.PartyState.authEpoch (st : PartyState P AuthState) : ℕ :=
  if st.authUpdated then st.epoch + 1 else st.epoch

/-- An epoch `t` is exposed by corrupting `st` exactly when it is `st.authEpoch`, or `st` holds a
secret and `t` is `st.epoch` or `st.epoch + 1`. -/
theorem mem_vuln_corrupt {st : PartyState P AuthState} {t : ℕ} :
    t ∈ (vuln P AuthState).corrupt st ↔
      t = st.authEpoch ∨ (st.holdsSecret = true ∧ (t = st.epoch ∨ t = st.epoch + 1)) := by
  cases h : st.holdsSecret <;> cases ha : st.authUpdated <;>
    simp [vuln, PartyState.authEpoch, h, ha]
  omega

/-- Corrupting a state that holds a secret of its epoch exposes that epoch and the next one. -/
theorem mem_vuln_corrupt_of_holdsSecret {st : PartyState P AuthState}
    (h : st.holdsSecret = true) :
    st.epoch ∈ (vuln P AuthState).corrupt st ∧ st.epoch + 1 ∈ (vuln P AuthState).corrupt st :=
  ⟨mem_vuln_corrupt.mpr (Or.inr ⟨h, Or.inl rfl⟩), mem_vuln_corrupt.mpr (Or.inr ⟨h, Or.inr rfl⟩)⟩

/-- The security oracles of SPQR, under the exposure policy `vuln P AuthState`. -/
abbrev securityImpl [DecidableEq P.EpochKey]
    (schemeOf : GameState P AuthState → SCKAScheme ProbComp InitKey (PartyState P AuthState)
      (PartyState P AuthState) P.EpochKey (Message P.Sym)
      (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand))
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp)) :
    QueryImpl (securitySpec P AuthState) (StateT (GameState P AuthState) ProbComp) :=
  SCKAScheme.securityImplAt schemeOf chall (vuln P AuthState) (vuln P AuthState)

/-- The *generator* of the epoch `t`, that is, its encapsulation-key sender: A (`true`) if `t` is
odd, and B (`false`) otherwise. -/
def generatorOf (t : ℕ) : Bool := decide (t % 2 = 1)

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)

/-! ### The authenticator with one update replaced -/

/-- The authenticator `auth` with its update at the epoch `e` replaced by the function `upd`. The
other operations are unchanged. -/
@[simps -fullyApplied init macHeader verifyHeader macCiphertext verifyCiphertext]
def authAt (e : ℕ) (upd : AuthState → AuthState) :
    RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac :=
  { auth with update := fun a t ik => if t = e then upd a else auth.update a t ik }

/-- At epoch `e`, `authAt auth e upd` updates with `upd`. -/
@[simp] theorem authAt_update_self (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) (ik : P.EpochKey) : (authAt auth e upd).update a e ik = upd a := by
  simp [authAt]

/-- At an epoch `t ≠ e`, `authAt auth e upd` updates as `auth`. -/
@[simp] theorem authAt_update_of_ne (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) {t : ℕ} (ht : t ≠ e) (ik : P.EpochKey) :
    (authAt auth e upd).update a t ik = auth.update a t ik := by
  simp [authAt, ht]

/-- Replacing the update at `e` twice keeps the second replacement. -/
@[simp] theorem authAt_authAt (e : ℕ) (upd upd' : AuthState → AuthState) :
    authAt (authAt auth e upd) e upd' = authAt auth e upd' := by
  unfold authAt
  congr 1
  funext a t ik
  by_cases h : t = e <;> simp [h]

end SPQR

open ErasureCodePayload.Streaming

namespace SPQR.Chunked

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-! ### Variable operations -/

/-- The variable operations of SPQR: the four operations that the proof games replace. Each takes
the epoch of the party that runs it. -/
structure Ops (P : SPQR.Parameters ProbComp) where
  /-- Key generation with its coins, at the given epoch. -/
  keygenRleak : ℕ → ProbComp ((P.PK × P.SK) × P.det.KeygenRand)
  /-- First-stage encapsulation with its coins, at the given epoch. -/
  encaps1Rleak : ℕ → P.det.PKheader →
    ProbComp ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand)
  /-- Second-stage encapsulation at the given epoch, from the encapsulation state, header and
  vector. -/
  encaps2 : ℕ → P.det.St → P.det.PKheader → P.det.PKvector → P.det.C₂
  /-- The epoch key that the generator of the epoch `t` derives from its decapsulation key `sk`
  and the ciphertext `(ct1, ct2)`, or `none` to refuse the ciphertext. -/
  completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey

/-- The variable operations of SPQR itself: those of `P`, with `P.kdfOK` after decapsulation. -/
def Ops.real (P : SPQR.Parameters ProbComp) :
    Ops P where
  keygenRleak _ := P.generateRleak
  encaps1Rleak _ := P.encaps1Rleak
  encaps2 _ := P.det.encaps2Det
  completeKey t sk c1 c2 := (P.decaps sk c1 c2).map (P.kdfOK · t)

/-- The second-stage encapsulation of `Ops.real P` is that of `P`. -/
@[simp] theorem Ops.real_encaps2 (t : ℕ) : (Ops.real P).encaps2 t = P.det.encaps2Det := rfl

/-- The ideal operations: `ops` with the key derivation replaced by a lookup. The generator of the
epoch `t` obtains the key that its peer recorded at `t` in the game state `s`. -/
def idealOps (ops : Ops P) (s : GameState P AuthState) :
    Ops P :=
  { ops with completeKey := fun t _ _ _ => s.keysAt (!generatorOf t) t }

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)

/-- The leaking send of SPQR over `ops`: `SPQR.sendRleak` with the key generation and the
first-stage encapsulation of `ops`. -/
def sendRleakWith (ops : Ops P) (st : PartyState P AuthState) :
    ProbComp (SendResult P AuthState × Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  match st with
  | .keysUnsampled core => do
      let ((pk, sk), r) ← ops.keygenRleak core.ep
      let hdr := P.det.toHeader pk
      let tag := auth.macHeader core.authSt core.ep hdr
      let core' : EkSender.HeaderSent P AuthState :=
        ⟨core.ep, core.authSt, pk, sk⟩
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core' enc⟩, .keygen r)
  | .headerReceived core dec => do
      let ((encapsSt, c1, k), r) ← ops.encaps1Rleak core.ep core.hdr
      let ik := P.kdfOK k core.ep
      let core' : CtSender.Ct1Sent P AuthState :=
        ⟨core.ep, auth.update core.authSt core.ep ik, core.hdr, encapsSt, c1⟩
      let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
      pure (⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, some (core.ep, ik),
        .ct1Sampled core' enc dec⟩, .encaps1 r)
  | st => (fun r => (r, .none)) <$> SPQR.send P auth st

/-- The ordinary send of SPQR over `ops`: `sendRleakWith` with the coins discarded. -/
def sendWith (ops : Ops P) (st : PartyState P AuthState) :
    ProbComp (SendResult P AuthState) :=
  Prod.fst <$> sendRleakWith auth ops st

/-- The leaking send over `Ops.real P` is `SPQR.sendRleak`. -/
theorem sendRleakWith_real (st : PartyState P AuthState) :
    sendRleakWith auth (Ops.real P) st = sendRleak P auth st := by
  cases st <;>
    simp only [sendRleakWith, Ops.real, SPQR.sendRleak, EkSender.sendHeaderRleak,
      CtSender.sendCt1Rleak, Parameters.generateRleak, Parameters.encaps1Rleak,
      map_eq_pure_bind, bind_assoc, pure_bind]

/-- The ordinary send over `Ops.real P` is `SPQR.send`. -/
theorem sendWith_real (st : PartyState P AuthState) :
    sendWith auth (Ops.real P) st = SPQR.send P auth st := by
  rw [sendWith, sendRleakWith_real, ← send_eq_map_sendRleak]

/-- The leaking send does not use the key derivation: over `idealOps ops s`, it is the leaking
send over `ops`. -/
theorem sendRleakWith_idealOps (ops : Ops P) (s : GameState P AuthState)
    (st : PartyState P AuthState) :
    sendRleakWith auth (idealOps ops s) st = sendRleakWith auth ops st := by
  cases st <;> rfl

/-- The version of `sendRleakWith_idealOps` for the ordinary send. -/
theorem sendWith_idealOps (ops : Ops P) (s : GameState P AuthState)
    (st : PartyState P AuthState) :
    sendWith auth (idealOps ops s) st = sendWith auth ops st := by
  rw [sendWith, sendRleakWith_idealOps, ← sendWith]

/-- `EkSender.recvCt2` with the derivation of the epoch key replaced by `completeKey`. -/
def recvCt2With (completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey)
    (st : EkSender.EkSentCt1Received P AuthState) (c2 : P.det.C₂) (tag : P.Mac) :
    Option (CtSender.NoHeaderReceived AuthState × (ℕ × P.EpochKey)) :=
  match completeKey st.ep st.sk st.c1 c2 with
  | none => none
  | some ik =>
    let authSt' := auth.update st.authSt st.ep ik
    if auth.verifyCiphertext authSt' st.ep (st.c1, c2) tag then
      some (⟨st.ep + 1, authSt'⟩, (st.ep, ik))
    else none

/-- `recvCt2With` is `EkSender.recvCt2` if `completeKey` is decapsulation followed by
`P.kdfOK`. -/
private theorem recvCt2With_decaps (st : EkSender.EkSentCt1Received P AuthState) (c2 : P.det.C₂)
    (tag : P.Mac) (completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey)
    (h : completeKey st.ep st.sk st.c1 c2 =
      (P.det.decapsDet st.sk (P.det.splitC.symm (st.c1, c2))).map (fun k => P.kdfOK k st.ep)) :
    recvCt2With auth completeKey st c2 tag =
      EkSender.recvCt2 P auth st c2 tag := by
  simp only [recvCt2With, EkSender.recvCt2, Parameters.decaps, h]
  cases P.det.decapsDet st.sk (P.det.splitC.symm (st.c1, c2)) <;> rfl

/-- `Chunked.completeCt2` with the second-stage encapsulation replaced by `encaps2`. -/
def completeCt2With (encaps2 : ℕ → P.det.St → P.det.PKheader → P.det.PKvector → P.det.C₂)
    (core : CtSender.Ct1SentEkReceived P AuthState) : PartyState P AuthState :=
  let c2 := encaps2 core.ep core.encapsSt core.hdr core.ek
  let tag := auth.macCiphertext core.authSt core.ep (core.c1, c2)
  .ct2Sampled ⟨core.ep, core.authSt⟩ (EncoderState.init P.ecpCt2 (c2, tag))

/-- `completeCt2With` with the second-stage encapsulation of `P` is `Chunked.completeCt2`. -/
private theorem completeCt2With_det :
    completeCt2With auth (fun _ => P.det.encaps2Det) = completeCt2 P auth := rfl

/-- The receive of SPQR over `ops`: `Chunked.recv` with the second-stage encapsulation and the key
derivation of `ops` (`completeCt2With`, `recvCt2With`). -/
def recvWith (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    Except Error (RecvResult P AuthState) :=
  match st, msg with
  | .ekSentCt1Received core dec, ⟨e, .ct2 chunk⟩ =>
      if e = core.ep then
        let dec' := P.decCt2.addChunk dec chunk
        match P.decCt2.decodedPayload dec' with
        | some (c2, tag) =>
            match recvCt2With auth ops.completeKey core c2 tag with
            | some (next, key) =>
                .ok ⟨e - 1, some key, .noHeaderReceived next (P.decHdr.empty)⟩
            | none => .error .macVerifyFailed
        | none => .ok ⟨e - 1, none, .ekSentCt1Received core dec'⟩
      else recv P auth st msg
  | .ct1Sampled core _ dec, ⟨e, .ekCt1Ack chunk⟩ =>
      if e = core.ep then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => .ok ⟨e - 1, none, completeCt2With auth ops.encaps2 core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨e - 1, none, .ct1Acknowledged core dec'⟩
      else recv P auth st msg
  | .ekReceivedCt1Sampled core _, ⟨e, .ct1Ack⟩ =>
      if e = core.ep then .ok ⟨e - 1, none, completeCt2With auth ops.encaps2 core⟩
      else recv P auth st msg
  | .ekReceivedCt1Sampled core _, ⟨e, .ekCt1Ack _⟩ =>
      if e = core.ep then .ok ⟨e - 1, none, completeCt2With auth ops.encaps2 core⟩
      else recv P auth st msg
  | .ct1Acknowledged core dec, ⟨e, .ek chunk⟩ =>
      if e = core.ep then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => .ok ⟨e - 1, none, completeCt2With auth ops.encaps2 core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨e - 1, none, .ct1Acknowledged core dec'⟩
      else recv P auth st msg
  | .ct1Acknowledged core dec, ⟨e, .ekCt1Ack chunk⟩ =>
      if e = core.ep then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => .ok ⟨e - 1, none, completeCt2With auth ops.encaps2 core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨e - 1, none, .ct1Acknowledged core dec'⟩
      else recv P auth st msg
  | _, _ => recv P auth st msg


/-- If `ops.encaps2` is that of `P`, then `recvWith auth ops` and `recv P auth` agree except on a
`ct₂` chunk of the current epoch in the state `ekSentCt1Received`. -/
theorem recvWith_eq_recv_of_real (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym)
    (h2 : ∀ t, ops.encaps2 t = P.det.encaps2Det)
    (h : ∀ core dec chunk, st = .ekSentCt1Received core dec → msg ≠ ⟨core.ep, .ct2 chunk⟩) :
    recvWith auth ops st msg = recv P auth st msg := by
  have hc : completeCt2With auth ops.encaps2 = completeCt2 P auth := by
    rw [show ops.encaps2 = fun _ => P.det.encaps2Det from funext h2, completeCt2With_det]
  obtain ⟨e, payload⟩ := msg
  cases st <;> cases payload <;> try rfl
  case ekSentCt1Received.ct2 core dec chunk =>
    simp only [recvWith]
    rw [ite_eq_right]
    exact fun he => h core dec chunk rfl (by rw [he])
  case ekReceivedCt1Sampled.ct1Ack core enc | ekReceivedCt1Sampled.ekCt1Ack core enc _ =>
    simp only [recvWith, hc]
    split_ifs with he
    · subst he
      simp only [recv, PartyState.epoch, lt_self_iff_false, ↓reduceIte]
    · rfl
  case ct1Sampled.ekCt1Ack core _ dec chunk | ct1Acknowledged.ek core dec chunk |
      ct1Acknowledged.ekCt1Ack core dec chunk =>
    simp only [recvWith, hc]
    split_ifs with he
    · subst he
      simp only [recv, PartyState.epoch, lt_self_iff_false, ↓reduceIte]
      generalize P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = decoded
      cases decoded with
      | none => rfl
      | some vec =>
        dsimp only
        cases CtSender.recvEk P core vec <;> rfl
    · rfl

/-- On a `ct₂` chunk of the current epoch in the state `ekSentCt1Received`, `recvWith auth ops`
derives the key with `recvCt2With ops.completeKey` once the stream is complete. -/
theorem recvWith_ekSentCt1Received_ct2 (ops : Ops P)
    (core : EkSender.EkSentCt1Received P AuthState)
    (dec : P.decCt2.D) (chunk : ℕ × P.Sym) :
    recvWith auth ops (.ekSentCt1Received core dec) ⟨core.ep, .ct2 chunk⟩ =
      match P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | some (c2, tag) =>
          match recvCt2With auth ops.completeKey core c2 tag with
          | some (next, key) =>
              .ok ⟨core.ep - 1, some key, .noHeaderReceived next (P.decHdr.empty)⟩
          | none => .error .macVerifyFailed
      | none => .ok ⟨core.ep - 1, none, .ekSentCt1Received core (P.decCt2.addChunk dec chunk)⟩ := by
  simp [recvWith]

/-- The version of `recvWith_ekSentCt1Received_ct2` for `recv`, which derives the key with
`EkSender.recvCt2`. -/
private theorem recv_ekSentCt1Received_ct2 (core : EkSender.EkSentCt1Received P AuthState)
    (dec : P.decCt2.D) (chunk : ℕ × P.Sym) :
    recv P auth (.ekSentCt1Received core dec) ⟨core.ep, .ct2 chunk⟩ =
      match P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | some (c2, tag) =>
          match EkSender.recvCt2 P auth core c2 tag with
          | some (next, key) =>
              .ok ⟨core.ep - 1, some key, .noHeaderReceived next (P.decHdr.empty)⟩
          | none => .error .macVerifyFailed
      | none => .ok ⟨core.ep - 1, none, .ekSentCt1Received core (P.decCt2.addChunk dec chunk)⟩ := by
  simp only [recv, PartyState.epoch, lt_self_iff_false, ↓reduceIte]
  generalize P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = decoded
  cases decoded with
  | none => rfl
  | some ct =>
    obtain ⟨c2, tag⟩ := ct
    dsimp only
    cases EkSender.recvCt2 P auth core c2 tag <;> rfl

/-- `recvWith auth ops st msg = recv P auth st msg` if `ops.encaps2` is that of `P` and
`ops.completeKey` is decapsulation followed by `P.kdfOK` on the ciphertext that `msg` completes. -/
theorem recvWith_eq_recv_of_completeKey (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym)
    (h2 : ∀ t, ops.encaps2 t = P.det.encaps2Det)
    (h : ∀ core dec chunk c2 tag, st = .ekSentCt1Received core dec → msg = ⟨core.ep, .ct2 chunk⟩ →
      P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = some (c2, tag) →
      ops.completeKey core.ep core.sk core.c1 c2 =
        (P.det.decapsDet core.sk (P.det.splitC.symm (core.c1, c2))).map
          (fun k => P.kdfOK k core.ep)) :
    recvWith auth ops st msg = recv P auth st msg := by
  by_cases hcell : ∃ core dec chunk, st = .ekSentCt1Received core dec ∧
      msg = ⟨core.ep, .ct2 chunk⟩
  · obtain ⟨core, dec, chunk, rfl, rfl⟩ := hcell
    rw [recvWith_ekSentCt1Received_ct2, recv_ekSentCt1Received_ct2]
    generalize hdec : P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = decoded
    cases decoded with
    | none => rfl
    | some ct =>
      obtain ⟨c2, tag⟩ := ct
      dsimp only
      rw [recvCt2With_decaps auth core c2 tag _ (h core dec chunk c2 tag rfl rfl hdec)]
  · exact recvWith_eq_recv_of_real auth ops st msg h2
      (fun core dec chunk hst hmsg => hcell ⟨core, dec, chunk, hst, hmsg⟩)

/-- The SCKA receive of SPQR over `ops`: an error of `recvWith` refuses the delivery, and a
success returns its report. -/
def recvSCKAWith (ops : Ops P) (st : PartyState P AuthState)
    (msg : Message P.Sym) : Option (Option (ℕ × P.EpochKey) × ℕ × PartyState P AuthState) :=
  match recvWith auth ops st msg with
  | .error _ => none
  | .ok r => some (r.outputKey, r.receivingEpoch, r.state)

/-- If `recvWith auth ops` and `recv` agree on `st` and `msg`, then so do the SCKA receives. -/
theorem recvSCKAWith_eq_recvSCKA (ops : Ops P)
    (st : PartyState P AuthState) (msg : Message P.Sym)
    (h : recvWith auth ops st msg = recv P auth st msg) :
    recvSCKAWith auth ops st msg = recvSCKA P auth st msg := by
  unfold recvSCKAWith recvSCKA
  rw [h]
  cases recv P auth st msg <;> rfl

/-- The SCKA scheme of SPQR over `ops`. Both parties run the same algorithms. -/
def schemeWith (ops : Ops P) (sampleInitKey : ProbComp InitKey) :
    SCKAScheme ProbComp InitKey (PartyState P AuthState) (PartyState P AuthState)
      P.EpochKey (Message P.Sym) (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  let sendSCKA (st : PartyState P AuthState) := do
    let r ← sendWith auth ops st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA (st : PartyState P AuthState) := do
    let (r, rand) ← sendRleakWith auth ops st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state, rand))
  { initKeyGen := sampleInitKey
    initA := fun ik => pure (initA P auth ik)
    initB := fun ik => pure (initB P auth ik)
    sendA := sendSCKA
    sendArleak := sendRleakSCKA
    recvA := recvSCKAWith auth ops
    sendB := sendSCKA
    sendBrleak := sendRleakSCKA
    recvB := recvSCKAWith auth ops }

variable (ops : Ops P) (sampleInitKey : ProbComp InitKey)

/-- Discarding the coins of a leaking send of `schemeWith auth ops sampleInitKey` gives its
ordinary send. -/
theorem schemeWith_sendArleak_forget (st : PartyState P AuthState) :
    (do
      let out ← (schemeWith auth ops sampleInitKey).sendArleak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
      (schemeWith auth ops sampleInitKey).sendA st := by
  simp only [schemeWith, sendWith, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-! ### Queries of a party

Both parties of `schemeWith auth ops sampleInitKey` run the same algorithms, so each query is
stated once, for the party `party` that issues it (`true` denotes A and `false` denotes B). -/

/-- The corruption query of `party` under `vuln P AuthState` is rejected if it exposes a challenged
epoch. Otherwise it returns the state of `party` and adds the exposed epochs to `exposed`. -/
theorem oracleCorrupt_vuln_run (party : Bool) (s : GameState P AuthState) :
    (SCKAScheme.oracleCorrupt (vuln P AuthState).corrupt P.EpochKey (Message P.Sym) party ()).run
        s =
      if (vuln P AuthState).corrupt (s.stateAt party) ∩ s.challenged ≠ ∅ then pure (none, s)
      else pure (some (s.stateAt party),
        { s with exposed := s.exposed ∪ (vuln P AuthState).corrupt (s.stateAt party) }) :=
  SCKAScheme.oracleCorrupt_run _ party s

section Queries

variable [DecidableEq P.EpochKey]

/-- The send query of `party` runs `sendWith auth ops` on the state of `party`, records the
result with `sendUpdate`, and returns its report. -/
theorem oracleSend_schemeWith_run (party : Bool) (s : GameState P AuthState) :
    (SCKAScheme.oracleSend (schemeWith auth ops sampleInitKey) party ()).run s =
      (fun r => (some (r.sendingEpoch, r.outputKey.map Prod.fst, r.msg), sendUpdate s party r)) <$>
        sendWith auth ops (s.stateAt party) := by
  rw [SCKAScheme.oracleSend_run_eq _ s rfl party]
  simp only [schemeWith, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-- The leaking-send query of `party` runs `sendRleakWith auth ops` on the state of `party`. It is
rejected if the coins expose a challenged epoch, and recorded with `sendUpdate` otherwise. -/
theorem oracleSendRleak_schemeWith_run (party : Bool) (s : GameState P AuthState) :
    (SCKAScheme.oracleSendRleak (vuln P AuthState).rleak (schemeWith auth ops sampleInitKey)
        party ()).run s =
      (fun out =>
        let E := (vuln P AuthState).rleak (s.stateAt party) out.2
        if E ∩ s.challenged ≠ ∅ then (none, s)
        else (some (out.1.sendingEpoch, out.1.outputKey.map Prod.fst, out.1.msg, out.2),
          { sendUpdate s party out.1 with exposed := s.exposed ∪ E })) <$>
        sendRleakWith auth ops (s.stateAt party) := by
  rw [SCKAScheme.oracleSendRleak_run_eq _ _ rfl party s]
  simp only [schemeWith, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-- The receive query of `party` runs `recvWith auth ops` on the message of index `n` of its peer,
if any. An error clears the correctness flag, and a result is recorded with `recvUpdate`. -/
theorem oracleRecv_schemeWith_run (party : Bool) (n : ℕ) (s : GameState P AuthState) :
    (SCKAScheme.oracleRecv (schemeWith auth ops sampleInitKey) party n).run s =
      pure (match s.messagesAt (!party) n with
        | none => (none, s)
        | some (msg, tsnd) =>
          match recvWith auth ops (s.stateAt party) msg with
          | .error _ => (none, { s with correct := false })
          | .ok r => (some (r.receivingEpoch, r.outputKey.map Prod.fst),
              recvUpdate s party tsnd r r.receivingEpoch)) := by
  rcases hm : s.messagesAt (!party) n with _ | ⟨msg, tsnd⟩
  · exact SCKAScheme.oracleRecv_run_eq_of_none _ _ hm
  · dsimp only
    rcases hr : recvWith auth ops (s.stateAt party) msg with err | r
    · exact SCKAScheme.oracleRecv_run_eq_of_refuse (schemeWith auth ops sampleInitKey) s rfl hm
        (show recvSCKAWith auth ops (s.stateAt party) msg = none by simp [recvSCKAWith, hr])
    · exact SCKAScheme.oracleRecv_run_eq_of_accept (schemeWith auth ops sampleInitKey) s rfl hm
        (show recvSCKAWith auth ops (s.stateAt party) msg =
          some (r.outputKey, r.receivingEpoch, r.state) by simp [recvSCKAWith, hr])

end Queries

end SPQR.Chunked

namespace SPQR

open Chunked

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)

/-! ### Sends of the scheme -/

section Sends

/-- Discarding the coins of a leaking send of `scheme P auth sampleInitKey` gives its ordinary
send. -/
theorem scheme_sendArleak_forget (st : PartyState P AuthState) :
    (do
      let out ← (scheme P auth sampleInitKey).sendArleak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
      (scheme P auth sampleInitKey).sendA st := by
  simp only [scheme, send_eq_map_sendRleak P auth st, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]
  rfl

end Sends

end SPQR
