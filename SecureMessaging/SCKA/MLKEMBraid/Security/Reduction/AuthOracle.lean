/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.AuthMap
public import ToVCVio.OracleComp.SimSemantics.StateT.StopBase

/-!
# Braid security oracles for the key-hiding reduction

Fix a ratcheted authenticator `auth` and an epoch `e > 0`. The reduction simulates the Braid
security oracles (`securityImplQ`) using queries for operations on the hidden state of `e`.
These operations are the update at `e`, header tagging and verification at `e`, and ciphertext
tagging and verification at `e - 1`.

Let `h` be a hidden authenticator. The authenticator `withHidden auth h e` delegates these
operations to `h`.

**Main result** (`mapStateTBase_securityImplQ`). For any choice of KEM operations and
challenge oracle, answering the queries of `securityImplQ` with `h` yields exactly the
Braid security oracles for `withHidden auth h e`.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming
open RatchetedAuthenticator (HiddenAuth authHideOracleSpec withHidden updateQ macHeaderQ
  verifyHeaderQ macCiphertextQ verifyCiphertextQ)

namespace Braid.Security

variable {P : Config} {InitKey AuthState : Type}

/-- Uniform sampling and the five key-hiding oracles for Braid. -/
abbrev HideSpec (P : Config) (AuthState : Type) :=
  unifSpec + authHideOracleSpec AuthState P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac

/-- Computations of the Braid key-hiding reduction over `HideSpec`. -/
abbrev HideComp (P : Config) (AuthState : Type) :=
  OracleComp (HideSpec P AuthState)

section Transitions

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (e : ℕ)

/-! ### Sends -/

/-- Leaking send using the header tag and update oracles at epoch `e`. -/
def sendRleakWithQ (ops : Ops P) (st : PartyState P AuthState) :
    HideComp P AuthState
      (SendResult P.toParameters AuthState × SendRand P.irl.KeygenRand P.irl.Encaps1Rand) :=
  match st with
  | .keysUnsampled t a => do
      let ((pk, sk), r) ← (liftM (ops.keygenRleak t) : HideComp P AuthState _)
      let hdr := P.inc.toHeader pk
      let vec := P.inc.toVector pk
      let tag ← macHeaderQ auth e a t hdr
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨t, .hdr, some chunk⟩, t - 1, none, .keysSampled t a sk vec enc⟩, .keygen r)
  | .headerReceived t a hdr dec => do
      let ((es, ct1, k), r) ← (liftM (ops.encaps1Rleak t hdr) : HideComp P AuthState _)
      let ik := P.kdfOK k t
      let a' ← updateQ auth e a t ik
      let (chunk, enc) := (EncoderState.init P.ecpCt1 ct1).nextChunk
      pure (⟨⟨t, .ct1, some chunk⟩, t - 1, some (t, ik),
        .ct1Sampled t a' hdr es ct1 enc dec⟩, .encaps1 r)
  | st => (liftM ((fun r => (r, .none)) <$> Braid.send P.toParameters auth st) :
      HideComp P AuthState _)

/-! ### Receives -/

/-- Second-stage encapsulation using the ciphertext tag oracle when `t + 1 = e`. -/
def completeCt2WithQ (ops : Ops P) (t : ℕ) (a : AuthState) (es : P.inc.St) (hdr : P.inc.PKheader)
    (vec : P.inc.PKvector) (ct1 : P.inc.C₁) :
    HideComp P AuthState (RecvResult P.toParameters AuthState) := do
  let c2 := ops.encaps2 t es hdr vec
  let tag ← macCiphertextQ auth e a t (ct1, c2)
  pure ⟨t - 1, none, .ct2Sampled t a (EncoderState.init P.ecpCt2 (c2, tag))⟩

/-- Receipt of the second ciphertext component using the update oracle at `t = e` and the
ciphertext verification oracle at `t + 1 = e`. -/
def recvCt2WithQ (ops : Ops P) (t : ℕ) (a : AuthState) (sk : P.SK) (c1 : P.inc.C₁)
    (c2 : P.inc.C₂) (tag : P.Mac) :
    HideComp P AuthState (Except Failure (RecvResult P.toParameters AuthState)) :=
  match ops.completeKey t sk c1 c2 with
  | none => pure (.error .decapsReject)
  | some ik => do
    let a' ← updateQ auth e a t ik
    let ok ← verifyCiphertextQ auth e a' t (c1, c2) tag
    pure (if ok then .ok ⟨t - 1, some (t, ik), .noHeaderReceived (t + 1) a' P.decHdr.empty⟩
      else .error .ciphertextMac)

/-- Receive transition using key-hiding queries for operations on the state of epoch `e`. -/
def recvWithQ (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    HideComp P AuthState (Except Failure (RecvResult P.toParameters AuthState)) :=
  match st, msg with
  | .ekSentCt1Received t a sk ct1 dec, ⟨e', .ct2, some chunk⟩ =>
      if e' = t then
        let dec' := P.decCt2.addChunk dec chunk
        match P.decCt2.decodedPayload dec' with
        | some (c2, tag) => recvCt2WithQ auth e ops t a sk ct1 c2 tag
        | none => pure (.ok ⟨t - 1, none, .ekSentCt1Received t a sk ct1 dec'⟩)
      else pure (Braid.receive P.toParameters auth st msg)
  | .noHeaderReceived t a dec, ⟨e', .hdr, some chunk⟩ =>
      if e' = t then
        let dec' := P.decHdr.addChunk dec chunk
        match P.decHdr.decodedPayload dec' with
        | some (hdr, tag) => do
            let ok ← verifyHeaderQ auth e a t hdr tag
            pure (if ok then .ok ⟨t - 1, none, .headerReceived t a hdr P.decEk.empty⟩
              else .error .headerMac)
        | none => pure (.ok ⟨t - 1, none, .noHeaderReceived t a dec'⟩)
      else pure (Braid.receive P.toParameters auth st msg)
  | .ct1Sampled t a hdr es ct1 _ dec, ⟨e', .ekCt1Ack, some chunk⟩
  | .ct1Acknowledged t a hdr es ct1 dec, ⟨e', .ekCt1Ack, some chunk⟩ =>
      if e' = t then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            if P.inc.validPK hdr vec then .ok <$> completeCt2WithQ auth e ops t a es hdr vec ct1
            else pure (.error .ekIntegrity)
        | none => pure (.ok ⟨t - 1, none, .ct1Acknowledged t a hdr es ct1 dec'⟩)
      else pure (Braid.receive P.toParameters auth st msg)
  | .ekReceivedCt1Sampled t a es ct1 hdr vec _, ⟨e', .ekCt1Ack, some _⟩ =>
      if e' = t then .ok <$> completeCt2WithQ auth e ops t a es hdr vec ct1
      else pure (Braid.receive P.toParameters auth st msg)
  | _, _ => pure (Braid.receive P.toParameters auth st msg)

variable (h : HiddenAuth AuthState P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)

/-- Answered by the hidden authenticator `h`, `sendRleakWithQ` equals the leaking send over
`withHidden auth h e`. -/
theorem simulateQ_sendRleakWithQ (ops : Ops P) (st : PartyState P AuthState) :
    simulateQ h.queryImpl (sendRleakWithQ auth e ops st) =
      sendRleakWith (withHidden auth h e) ops st := by
  cases st with
  | keysUnsampled t a =>
      simp only [sendRleakWithQ, sendRleakWith, simulateQ_bind,
        RatchetedAuthenticator.simulateQ_queryImpl_liftM]
      refine bind_congr fun x => ?_
      obtain ⟨⟨pk, sk⟩, r⟩ := x
      simp only [RatchetedAuthenticator.simulateQ_macHeaderQ, simulateQ_pure, bind_pure_comp,
          map_pure]
  | headerReceived t a hdr dec =>
      simp only [sendRleakWithQ, sendRleakWith, simulateQ_bind,
        RatchetedAuthenticator.simulateQ_queryImpl_liftM]
      refine bind_congr fun x => ?_
      obtain ⟨⟨es, ct1, k⟩, r⟩ := x
      simp only [RatchetedAuthenticator.simulateQ_updateQ, simulateQ_pure, bind_pure_comp, map_pure]
  | _ =>
      simp only [sendRleakWithQ, sendRleakWith,
        RatchetedAuthenticator.simulateQ_queryImpl_liftM]
      rfl

/-- Answered by the hidden authenticator `h`, `completeCt2WithQ` equals `completeCt2With` over
`withHidden auth h e`. -/
@[simp] theorem simulateQ_completeCt2WithQ (ops : Ops P) (t : ℕ) (a : AuthState) (es : P.inc.St)
    (hdr : P.inc.PKheader) (vec : P.inc.PKvector) (ct1 : P.inc.C₁) :
    simulateQ h.queryImpl (completeCt2WithQ auth e ops t a es hdr vec ct1) =
      pure (completeCt2With (withHidden auth h e) ops t a es hdr vec ct1) := by
  simp only [completeCt2WithQ, bind_pure_comp, simulateQ_map,
      RatchetedAuthenticator.simulateQ_macCiphertextQ, map_pure, completeCt2With]

/-- Answered by the hidden authenticator `h`, `recvCt2WithQ` equals `recvCt2With` over
`withHidden auth h e`. -/
@[simp] theorem simulateQ_recvCt2WithQ (ops : Ops P) (t : ℕ) (a : AuthState) (sk : P.SK)
    (c1 : P.inc.C₁) (c2 : P.inc.C₂) (tag : P.Mac) :
    simulateQ h.queryImpl (recvCt2WithQ auth e ops t a sk c1 c2 tag) =
      pure (recvCt2With (withHidden auth h e) ops t a sk c1 c2 tag) := by
  unfold recvCt2WithQ recvCt2With
  rcases ops.completeKey t sk c1 c2 with _ | ik <;> simp only [simulateQ_pure, bind_pure_comp,
      simulateQ_bind, RatchetedAuthenticator.simulateQ_updateQ, simulateQ_map,
      RatchetedAuthenticator.simulateQ_verifyCiphertextQ, map_pure]

/-- Off the stored epoch, `Braid.receive` is independent of the authenticator. -/
private theorem receive_auth_eq_of_ne (A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) (hne : msg.epoch ≠ st.epoch) :
    Braid.receive P.toParameters A₁ st msg = Braid.receive P.toParameters A₂ st msg := by
  obtain ⟨e', ty, data⟩ := msg
  cases st <;> cases ty <;> cases data <;>
    simp only [State.epoch] at hne <;>
    simp only [receive, Message.wellFormed, Option.isNone_none, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.isNone_some, Bool.not_false, Option.isSome_none, Option.isSome_some, hne]

/-- Answered by the hidden authenticator `h`, `recvWithQ` equals `recvWith` over
`withHidden auth h e`. -/
theorem simulateQ_recvWithQ (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    simulateQ h.queryImpl (recvWithQ auth e ops st msg) =
      pure (recvWith (withHidden auth h e) ops st msg) := by
  obtain ⟨e', ty, data⟩ := msg
  cases st <;> cases ty <;> cases data
  case ekSentCt1Received.ct2.some t a sk ct1 dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · cases P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) with
      | none => simp only [simulateQ_pure]
      | some v => obtain ⟨c2, tag⟩ := v; simp only [simulateQ_recvCt2WithQ]
    · simp only [simulateQ_pure]
      exact congrArg pure (receive_auth_eq_of_ne _ _ _ _ he)
  case noHeaderReceived.hdr.some t a dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · subst he
      simp only [Braid.receive, Message.wellFormed, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      cases P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) with
      | none => simp only [simulateQ_pure]
      | some v => obtain ⟨hdr, tag⟩ := v; simp only [bind_pure_comp, simulateQ_map,
          RatchetedAuthenticator.simulateQ_verifyHeaderQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (receive_auth_eq_of_ne _ _ _ _ he)
  case ct1Sampled.ekCt1Ack.some t a hdr es ct1 enc dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => simp only [simulateQ_pure]
      | some vec => dsimp only; split_ifs <;> simp only [simulateQ_map, simulateQ_completeCt2WithQ,
          map_pure, simulateQ_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (receive_auth_eq_of_ne _ _ _ _ he)
  case ekReceivedCt1Sampled.ekCt1Ack.some t a es ct1 hdr vec enc chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · simp only [simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (receive_auth_eq_of_ne _ _ _ _ he)
  case ct1Acknowledged.ekCt1Ack.some t a hdr es ct1 dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · cases P.decEk.decodedPayload (P.decEk.addChunk dec chunk) with
      | none => simp only [simulateQ_pure]
      | some vec => dsimp only; split_ifs <;> simp only [simulateQ_map, simulateQ_completeCt2WithQ,
          map_pure, simulateQ_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (receive_auth_eq_of_ne _ _ _ _ he)
  all_goals
    simp only [recvWithQ, recvWith, simulateQ_pure]
    rfl

end Transitions

/-! ### The security oracles with queries -/

section Oracles

variable [DecidableEq P.EpochKey]
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac) (e : ℕ)

/-- The send oracle of `party` using `sendRleakWithQ` and discarding the coins. -/
@[simps -isSimp]
def oracleSendQ (opsOf : GameState P AuthState → Ops P) (party : Bool) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message P.Sym))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  ⟨fun _ => StateT.mk fun s =>
    (fun r => (some (r.1.sendingEpoch, r.1.outputKey.map Prod.fst, r.1.msg),
      sendUpdate s party r.1)) <$> sendRleakWithQ auth e (opsOf s) (s.stateAt party)⟩

/-- The leaking-send oracle of `party` using `sendRleakWithQ`. -/
@[simps -isSimp]
def oracleSendRleakQ (opsOf : GameState P AuthState → Ops P) (party : Bool) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message P.Sym ×
        SendRand P.irl.KeygenRand P.irl.Encaps1Rand))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  ⟨fun _ => StateT.mk fun s =>
    (fun out =>
      let E := (vuln P AuthState).rleak (s.stateAt party) out.2
      if E ∩ s.challenged ≠ ∅ then (none, s)
      else (some (out.1.sendingEpoch, out.1.outputKey.map Prod.fst, out.1.msg, out.2),
        { sendUpdate s party out.1 with exposed := s.exposed ∪ E })) <$>
      sendRleakWithQ auth e (opsOf s) (s.stateAt party)⟩

/-- The receive oracle of `party` using `recvWithQ`, reporting `msg.epoch - 1` on acceptance. -/
@[simps -isSimp]
def oracleRecvQ (opsOf : GameState P AuthState → Ops P) (party : Bool) :
    QueryImpl (ℕ →ₒ Option (ℕ × Option ℕ))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  ⟨fun n => StateT.mk fun s =>
    match s.messagesAt (!party) n with
    | none => pure (none, s)
    | some (msg, tsnd) =>
        (fun res => match res with
          | .error _ => (none, { s with correct := false })
          | .ok r => (some (msg.epoch - 1, r.outputKey.map Prod.fst),
              recvUpdate s party tsnd r (msg.epoch - 1))) <$>
          recvWithQ auth e (opsOf s) (s.stateAt party) msg⟩

/-- The Braid security oracles using `sendRleakWithQ` and `recvWithQ`. Uniform sampling,
challenges and corruptions are unchanged. -/
def securityImplQ (opsOf : GameState P AuthState → Ops P)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp)) :
    QueryImpl (securitySpec P AuthState)
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  let base : QueryImpl (SCKAScheme.sckaCorrectnessSpec (Message P.Sym))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
    QueryImpl.add (QueryImpl.add (QueryImpl.add (QueryImpl.add
      (QueryImpl.liftStateTBase (n := HideComp P AuthState)
        (SCKAScheme.oracleUnif (PartyState P AuthState) (PartyState P AuthState) P.EpochKey
          (Message P.Sym)))
      (oracleSendQ auth e opsOf true)) (oracleSendQ auth e opsOf false))
      (oracleRecvQ auth e opsOf true)) (oracleRecvQ auth e opsOf false)
  QueryImpl.add (QueryImpl.add (QueryImpl.add (QueryImpl.add (QueryImpl.add base
    (oracleSendRleakQ auth e opsOf true)) (oracleSendRleakQ auth e opsOf false))
    (QueryImpl.liftStateTBase (n := HideComp P AuthState) chall))
    (QueryImpl.liftStateTBase (n := HideComp P AuthState)
      (SCKAScheme.oracleCorruptA (vuln P AuthState).corrupt (PartyState P AuthState) P.EpochKey
        (Message P.Sym))))
    (QueryImpl.liftStateTBase (n := HideComp P AuthState)
      (SCKAScheme.oracleCorruptB (vuln P AuthState).corrupt (PartyState P AuthState) P.EpochKey
        (Message P.Sym)))

variable (h : HiddenAuth AuthState P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
  (sampleInitKey : ProbComp InitKey)

/-- Answering the key-hiding queries of `securityImplQ` with the hidden authenticator `h` recovers
the Braid security oracles over `withHidden auth h e`. -/
theorem mapStateTBase_securityImplQ (opsOf : GameState P AuthState → Ops P)
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp)) :
    h.queryImpl.mapStateTBase (securityImplQ auth e opsOf chall) =
      securityImpl (fun s => schemeWith (withHidden auth h e) (opsOf s) sampleInitKey) chall := by
  have hlift : ∀ {α : Type} (x : ProbComp α),
      simulateQ h.queryImpl (liftM x : HideComp P AuthState α) = x :=
    fun x => RatchetedAuthenticator.simulateQ_queryImpl_liftM h x
  refine QueryImpl.ext fun t => ?_
  apply StateT.ext
  intro s
  change simulateQ h.queryImpl ((securityImplQ auth e opsOf chall t).run s) = _
  rw [SCKAScheme.securityImplAt_run]
  rcases t with (((((t | u) | u) | t) | u) | u)
  · rcases t with ((((n | u) | u) | n) | n)
    · exact hlift _
    · cases u
      simp only [securityImplQ, SCKAScheme.securityImplOf, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      rw [show SCKAScheme.oracleSendA (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          () = SCKAScheme.oracleSend (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          true () from rfl, oracleSend_schemeWith_run]
      simp only [oracleSendQ, StateT.run_mk, simulateQ_map, simulateQ_sendRleakWithQ, sendWith,
        Functor.map_map]
    · cases u
      simp only [securityImplQ, SCKAScheme.securityImplOf, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      rw [show SCKAScheme.oracleSendB (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          () = SCKAScheme.oracleSend (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          false () from rfl, oracleSend_schemeWith_run]
      simp only [oracleSendQ, StateT.run_mk, simulateQ_map, simulateQ_sendRleakWithQ, sendWith,
        Functor.map_map]
    · simp only [securityImplQ, SCKAScheme.securityImplOf, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      rw [show SCKAScheme.oracleRecvA (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          n = SCKAScheme.oracleRecv (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          true n from rfl, oracleRecv_schemeWith_run]
      simp only [oracleRecvQ, StateT.run_mk]
      rcases s.messagesAt (!true) n with _ | ⟨msg, tsnd⟩
      · simp only [add_apply_inl, add_apply_inr, simulateQ_pure]
      · simp only [simulateQ_map, simulateQ_recvWithQ, map_pure]
        rcases recvWith (withHidden auth h e) (opsOf s) (s.stateAt true) msg <;> rfl
    · simp only [securityImplQ, SCKAScheme.securityImplOf, SCKAScheme.sckaCorrectnessImpl,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      rw [show SCKAScheme.oracleRecvB (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          n = SCKAScheme.oracleRecv (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey)
          false n from rfl, oracleRecv_schemeWith_run]
      simp only [oracleRecvQ, StateT.run_mk]
      rcases s.messagesAt (!false) n with _ | ⟨msg, tsnd⟩
      · simp only [add_apply_inl, add_apply_inr, simulateQ_pure]
      · simp only [simulateQ_map, simulateQ_recvWithQ, map_pure]
        rcases recvWith (withHidden auth h e) (opsOf s) (s.stateAt false) msg <;> rfl
  · cases u
    simp only [securityImplQ, SCKAScheme.securityImplOf, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    rw [show SCKAScheme.oracleSendArleak (vuln P AuthState).rleak
          (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey) () =
        SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
          (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey) true () from rfl,
      oracleSendRleak_schemeWith_run]
    simp only [oracleSendRleakQ, StateT.run_mk, simulateQ_map, simulateQ_sendRleakWithQ]
  · cases u
    simp only [securityImplQ, SCKAScheme.securityImplOf, QueryImpl.add_eq_hAdd,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    rw [show SCKAScheme.oracleSendBrleak (vuln P AuthState).rleak
          (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey) () =
        SCKAScheme.oracleSendRleak (vuln P AuthState).rleak
          (schemeWith (withHidden auth h e) (opsOf s) sampleInitKey) false () from rfl,
      oracleSendRleak_schemeWith_run]
    simp only [oracleSendRleakQ, StateT.run_mk, simulateQ_map, simulateQ_sendRleakWithQ]
  · exact hlift _
  · exact hlift _
  · exact hlift _

end Oracles

end Braid.Security
