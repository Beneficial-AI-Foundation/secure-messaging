/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Config

/-!
# Braid with the KEM operations of a proof game

The proof games vary key generation, the two stages of encapsulation, and how the key generator
obtains its epoch key at ciphertext completion. The real operations give the native Braid
scheme. The ideal receiver uses the epoch key recorded by its peer and still verifies the tag
under its updated authenticator state.
-/

@[expose] public section

open OracleComp OracleSpec ErasureCodePayload.Streaming

namespace Braid.Auth.Proof

/-- The KEM operations that a proof game supplies at each epoch. -/
structure Ops (P : Config) where
  /-- Key generation together with the disclosed coins. -/
  keygenRleak : ℕ → ProbComp ((P.PK × P.SK) × P.irl.KeygenRand)
  /-- First-stage encapsulation on a header, together with the disclosed coins. -/
  encaps1Rleak : ℕ → P.inc.PKheader → ProbComp ((P.inc.St × P.inc.C₁ × P.K) × P.irl.Encaps1Rand)
  /-- The second ciphertext component. -/
  encaps2 : ℕ → P.inc.St → P.inc.PKheader → P.inc.PKvector → P.inc.C₂
  /-- The epoch key obtained on completing a ciphertext, or `none` on rejection. -/
  completeKey : ℕ → P.SK → P.inc.C₁ → P.inc.C₂ → Option P.EpochKey

/-- The native KEM operations, with decapsulation followed by epoch-key derivation. -/
def Ops.real (P : Config) : Ops P where
  keygenRleak _ := P.irl.keygenRleak
  encaps1Rleak _ := P.irl.encaps1Rleak
  encaps2 _ := P.hEnc2.encaps2Det
  completeKey e sk c₁ c₂ :=
    (P.hDet.decapsDet sk (P.inc.splitC.symm (c₁, c₂))).map (P.kdfOK · e)

variable {P : Config} {InitKey AuthState : Type}

/-- The second stage of real encapsulation is the deterministic second stage of the protocol. -/
@[simp] theorem Ops.real_encaps2 (e : ℕ) : (Ops.real P).encaps2 e = P.hEnc2.encaps2Det := rfl

/-- The ideal receiver obtains the epoch key recorded by the encapsulator of that epoch. -/
def idealOps (ops : Ops P) (s : GameState P AuthState) : Ops P :=
  { ops with completeKey := fun e _ _ _ => s.keysAt (!generatorOf e) e }

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
  (P.inc.C₁ × P.inc.C₂) P.Mac)

/-- Leaking send with the key generation and first-stage encapsulation of `ops`. -/
def sendRleakWith (ops : Ops P) (st : PartyState P AuthState) :
    ProbComp (SendResult P.toParameters AuthState × SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :=
  match st with
  | .keysUnsampled e a => do
      let ((pk, sk), r) ← ops.keygenRleak e
      let hdr := P.inc.toHeader pk
      let vec := P.inc.toVector pk
      let tag := auth.macHeader a e hdr
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨e, .hdr, some chunk⟩, e - 1, none, .keysSampled e a sk vec enc⟩, .keygen r)
  | .headerReceived e a hdr dec => do
      let ((es, ct1, k), r) ← ops.encaps1Rleak e hdr
      let ik := P.kdfOK k e
      let (chunk, enc) := (EncoderState.init P.ecpCt1 ct1).nextChunk
      pure (⟨⟨e, .ct1, some chunk⟩, e - 1, some (e, ik),
        .ct1Sampled e (auth.update a e ik) hdr es ct1 enc dec⟩, .encaps1 r)
  | st => (fun r => (r, .none)) <$> Braid.send P.toParameters auth st

/-- Ordinary send with the same operations, discarding the coins. -/
def sendWith (ops : Ops P) (st : PartyState P AuthState) :
    ProbComp (SendResult P.toParameters AuthState) :=
  Prod.fst <$> sendRleakWith auth ops st

/-- The real leaking send is Braid's leaking send, including its coins. -/
theorem sendRleakWith_real (st : PartyState P AuthState) :
    sendRleakWith auth (Ops.real P) st = Braid.sendRleak P.toParameters P.irl auth st := by
  cases st <;> rfl

/-- The real ordinary send is Braid's ordinary send. -/
theorem sendWith_real (st : PartyState P AuthState) :
    sendWith auth (Ops.real P) st = Braid.send P.toParameters auth st := by
  rw [sendWith, sendRleakWith_real, ← Braid.send_eq_map_sendRleak]

/-- A leaking send is independent of the receiver's epoch-key lookup. -/
theorem sendRleakWith_idealOps (ops : Ops P) (s : GameState P AuthState)
    (st : PartyState P AuthState) :
    sendRleakWith auth (idealOps ops s) st = sendRleakWith auth ops st := by cases st <;> rfl

/-- An ordinary send is independent of the receiver's epoch-key lookup. -/
theorem sendWith_idealOps (ops : Ops P) (s : GameState P AuthState) (st : PartyState P AuthState) :
    sendWith auth (idealOps ops s) st = sendWith auth ops st := by
  rw [sendWith, sendRleakWith_idealOps, ← sendWith]

/-- Start streaming the authenticated second ciphertext component once the public vector and
the acknowledgement have both arrived. -/
def completeCt2With (ops : Ops P) (e : ℕ) (a : AuthState) (es : P.inc.St) (hdr : P.inc.PKheader)
    (vec : P.inc.PKvector) (ct1 : P.inc.C₁) : RecvResult P.toParameters AuthState :=
  let c2 := ops.encaps2 e es hdr vec
  let tag := auth.macCiphertext a e (ct1, c2)
  ⟨e - 1, none, .ct2Sampled e a (EncoderState.init P.ecpCt2 (c2, tag))⟩

/-- On receipt of a complete ciphertext, derive its key, update the authenticator, and verify
the ciphertext tag before returning the key. -/
def recvCt2With (ops : Ops P) (e : ℕ) (a : AuthState) (sk : P.SK) (c1 : P.inc.C₁)
    (c2 : P.inc.C₂) (tag : P.Mac) : Except Failure (RecvResult P.toParameters AuthState) :=
  match ops.completeKey e sk c1 c2 with
  | none => .error .decapsReject
  | some ik =>
    let a' := auth.update a e ik
    if auth.verifyCiphertext a' e (c1, c2) tag then
      .ok ⟨e - 1, some (e, ik), .noHeaderReceived (e + 1) a' P.decHdr.empty⟩
    else .error .ciphertextMac

/-- Receive with the second-stage encapsulation and the receiver's key derivation of `ops`.
All other deliveries use the native receive, including late plain vector chunks. -/
def recvWith (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    Except Failure (RecvResult P.toParameters AuthState) :=
  match st, msg with
  | .ekSentCt1Received e a sk ct1 dec, ⟨t, .ct2, some chunk⟩ =>
    if t = e then
      let dec' := P.decCt2.addChunk dec chunk
      match P.decCt2.decodedPayload dec' with
      | some (c2, tag) => recvCt2With auth ops e a sk ct1 c2 tag
      | none => .ok ⟨e - 1, none, .ekSentCt1Received e a sk ct1 dec'⟩
    else Braid.receive P.toParameters auth st msg
  | .ct1Sampled e a hdr es ct1 _ dec, ⟨t, .ekCt1Ack, some chunk⟩
  | .ct1Acknowledged e a hdr es ct1 dec, ⟨t, .ekCt1Ack, some chunk⟩ =>
    if t = e then
      let dec' := P.decEk.addChunk dec chunk
      match P.decEk.decodedPayload dec' with
      | some vec =>
        if P.inc.validPK hdr vec then .ok (completeCt2With auth ops e a es hdr vec ct1)
        else .error .ekIntegrity
      | none => .ok ⟨e - 1, none, .ct1Acknowledged e a hdr es ct1 dec'⟩
    else Braid.receive P.toParameters auth st msg
  | .ekReceivedCt1Sampled e a es ct1 hdr vec _, ⟨t, .ekCt1Ack, some _⟩ =>
    if t = e then .ok (completeCt2With auth ops e a es hdr vec ct1)
    else Braid.receive P.toParameters auth st msg
  | _, _ => Braid.receive P.toParameters auth st msg

/-- On a delivery, replacing the KEM operations does not change the receive if the second
stage agrees and the complete ciphertext, when present, gives the same epoch key. -/
theorem recvWith_eq_recv_of_completeKey (ops : Ops P) (st : PartyState P AuthState)
    (msg : Message P.Sym) (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    (h : ∀ e a sk c1 dec chunk c2 tag,
      st = .ekSentCt1Received e a sk c1 dec → msg = ⟨e, .ct2, some chunk⟩ →
      P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = some (c2, tag) →
      ops.completeKey e sk c1 c2 = (Ops.real P).completeKey e sk c1 c2) :
    recvWith auth ops st msg = Braid.receive P.toParameters auth st msg := by
  obtain ⟨t, ty, data⟩ := msg
  cases st <;> cases ty <;> cases data <;> try rfl
  all_goals rename_i chunk
  all_goals simp only [recvWith, Braid.receive, Message.wellFormed, Option.isSome_some,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs with he <;> try rfl
  all_goals subst t
  case pos e a sk ct1 dec =>
    cases hd : P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
    | none => rfl
    | some v =>
      obtain ⟨c2, tag⟩ := v
      simp only [recvCt2With, h e a sk ct1 dec chunk c2 tag rfl rfl hd, Ops.real]
      cases P.hDet.decapsDet sk (P.inc.splitC.symm (ct1, c2)) <;> rfl
  all_goals simp only [completeCt2With, h2]
  all_goals
    rename_i dec
    cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) <;> rfl

/-- The real receive uses exactly the Braid transition, including its failure reason. -/
theorem recvWith_real (st : PartyState P AuthState) (msg : Message P.Sym) :
    recvWith auth (Ops.real P) st msg = Braid.receive P.toParameters auth st msg :=
  recvWith_eq_recv_of_completeKey auth _ _ _ (fun _ => rfl) (by intros; rfl)

/-- With the native second stage, the receive is unchanged outside a final ciphertext delivery
to the key generator. -/
theorem recvWith_eq_recv_of_real (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym)
    (h2 : ∀ t, ops.encaps2 t = P.hEnc2.encaps2Det)
    (h : ∀ e a sk c1 dec chunk, st = .ekSentCt1Received e a sk c1 dec →
      msg ≠ ⟨e, .ct2, some chunk⟩) :
    recvWith auth ops st msg = Braid.receive P.toParameters auth st msg :=
  recvWith_eq_recv_of_completeKey auth ops st msg h2 fun _ _ _ _ _ _ _ _ hs hm _ =>
    (h _ _ _ _ _ _ hs hm).elim

/-- A current `ct₂` chunk in the final generator state completes the key exactly when the
decoder returns the authenticated component. -/
theorem recvWith_ekSentCt1Received_ct2 (ops : Ops P) (e : ℕ) (a : AuthState) (sk : P.SK)
    (c1 : P.inc.C₁) (dec : P.decCt2.D) (chunk : ℕ × P.Sym) :
    recvWith auth ops (.ekSentCt1Received e a sk c1 dec) ⟨e, .ct2, some chunk⟩ =
      match P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | some (c2, tag) => recvCt2With auth ops e a sk c1 c2 tag
      | none => .ok ⟨e - 1, none, .ekSentCt1Received e a sk c1 (P.decCt2.addChunk dec chunk)⟩ := by
  simp [recvWith]

/-- SCKA receive: refuse on failure and use the recorded message's epoch on success. -/
def recvSCKAWith (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × PartyState P AuthState) :=
  match recvWith auth ops st msg with
  | .error _ => none
  | .ok r => some (r.outputKey, msg.epoch - 1, r.state)

/-- Equal receive transitions give equal SCKA replies. -/
theorem recvSCKAWith_eq_recvSCKA (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym)
    (h : recvWith auth ops st msg = Braid.receive P.toParameters auth st msg) :
    recvSCKAWith auth ops st msg = Braid.recvSCKA P.toParameters auth st msg := by
  rw [recvSCKAWith, Braid.recvSCKA, h]
  cases Braid.receive P.toParameters auth st msg <;> rfl

/-- The scheme that uses the operations `ops` for both parties. -/
def schemeWith (ops : Ops P) (sampleInitKey : ProbComp InitKey) :
    SCKAScheme ProbComp InitKey (PartyState P AuthState) (PartyState P AuthState) P.EpochKey
      (Message P.Sym) (SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :=
  let sendSCKA st := do
    let r ← sendWith auth ops st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA st := do
    let (r, coins) ← sendRleakWith auth ops st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state, coins))
  { initKeyGen := sampleInitKey
    initA := fun ik => pure (Braid.initA P.toParameters auth ik)
    initB := fun ik => pure (Braid.initB P.toParameters auth ik)
    sendA := sendSCKA
    sendB := sendSCKA
    sendArleak := sendRleakSCKA
    sendBrleak := sendRleakSCKA
    recvA := recvSCKAWith auth ops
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

Both Braid parties of `schemeWith auth ops sampleInitKey` run the same algorithms, so each query is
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
          | .ok r => (some (msg.epoch - 1, r.outputKey.map Prod.fst),
              recvUpdate s party tsnd r (msg.epoch - 1))) := by
  rcases hm : s.messagesAt (!party) n with _ | ⟨msg, tsnd⟩
  · exact SCKAScheme.oracleRecv_run_eq_of_none _ _ hm
  · dsimp only
    rcases hr : recvWith auth ops (s.stateAt party) msg with err | r
    · exact SCKAScheme.oracleRecv_run_eq_of_refuse (schemeWith auth ops sampleInitKey) s rfl hm
        (show recvSCKAWith auth ops (s.stateAt party) msg = none by simp [recvSCKAWith, hr])
    · exact SCKAScheme.oracleRecv_run_eq_of_accept (schemeWith auth ops sampleInitKey) s rfl hm
        (show recvSCKAWith auth ops (s.stateAt party) msg =
          some (r.outputKey, msg.epoch - 1, r.state) by simp [recvSCKAWith, hr])

end Queries

/-- Discarding the coins of a leaking send of `scheme P auth sampleInitKey` gives its ordinary
send. -/
theorem scheme_sendArleak_forget (st : PartyState P AuthState) :
    (do
      let out ← (scheme P auth sampleInitKey).sendArleak st
      pure (out.map fun (key, msg, epoch, state, _) => (key, msg, epoch, state))) =
      (scheme P auth sampleInitKey).sendA st := by
  simp only [scheme, Braid.scheme, Braid.send_eq_map_sendRleak P.toParameters P.irl auth st,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

end Braid.Auth.Proof
