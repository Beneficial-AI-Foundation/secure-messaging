/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.SPQR.Security.Reduction.AuthMap
public import ToVCVio.OracleComp.SimSemantics.StateT.StopBase

/-!
# SPQR security oracles for the key-hiding reduction

Fix a ratcheted authenticator `auth` and an epoch `e > 0`. The reduction simulates the SPQR
security oracles (`securityImplQ`) using queries for operations on the hidden state of `e`.
These operations are the update at `e`, header tagging and verification at `e`, and ciphertext
tagging and verification at `e - 1`.

Let `h` be a hidden authenticator. The authenticator `withHidden auth h e` delegates these
operations to `h`.

**Main result** (`mapStateTBase_securityImplQ`). For any choice of KEM operations and
challenge oracle, answering the queries of `securityImplQ` with `h` yields exactly the
SPQR security oracles for `withHidden auth h e`.
-/

@[expose] public section

open OracleSpec OracleComp ErasureCodePayload.Streaming

namespace SPQR

open Chunked
open RatchetedAuthenticator (HiddenAuth authHideOracleSpec)

export RatchetedAuthenticator (authAt_withHidden_update)

variable {P : SPQR.Parameters ProbComp} {InitKey AuthState : Type}

/-- Uniform sampling and the five key-hiding oracles for SPQR. -/
abbrev HideSpec (P : SPQR.Parameters ProbComp) (AuthState : Type) :=
  unifSpec + authHideOracleSpec AuthState P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac

/-- Computations of the SPQR key-hiding reduction over `HideSpec`. -/
abbrev HideComp (P : SPQR.Parameters ProbComp) (AuthState : Type) :=
  OracleComp (HideSpec P AuthState)

namespace Chunked

export RatchetedAuthenticator (updateQ macHeaderQ verifyHeaderQ macCiphertextQ verifyCiphertextQ
  simulateQ_updateQ simulateQ_macHeaderQ simulateQ_verifyHeaderQ simulateQ_macCiphertextQ
  simulateQ_verifyCiphertextQ)

variable (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (e : ℕ)

variable (h : HiddenAuth AuthState P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)

/-! ### Sends -/

/-- Leaking send using the header tag and update oracles at epoch `e`. -/
def sendRleakWithQ (ops : Ops P) (st : PartyState P AuthState) :
    HideComp P AuthState
      (SendResult P AuthState × Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  match st with
  | .keysUnsampled core => do
      let ((pk, sk), r) ← (liftM (ops.keygenRleak core.ep) : HideComp P AuthState _)
      let hdr := P.det.toHeader pk
      let tag ← macHeaderQ auth e core.authSt core.ep hdr
      let core' : EkSender.HeaderSent P AuthState := ⟨core.ep, core.authSt, pk, sk⟩
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core' enc⟩, .keygen r)
  | .headerReceived core dec => do
      let ((encapsSt, c1, k), r) ← (liftM (ops.encaps1Rleak core.ep core.hdr) :
        HideComp P AuthState _)
      let ik := P.kdfOK k core.ep
      let authSt' ← updateQ auth e core.authSt core.ep ik
      let core' : CtSender.Ct1Sent P AuthState := ⟨core.ep, authSt', core.hdr, encapsSt, c1⟩
      let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
      pure (⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, some (core.ep, ik),
        .ct1Sampled core' enc dec⟩, .encaps1 r)
  | st => (liftM ((fun r => (r, .none)) <$> SPQR.send P auth st) : HideComp P AuthState _)

/-- Answered by the hidden authenticator `h`, `sendRleakWithQ` is the leaking send over
`withHidden auth h e`. -/
theorem simulateQ_sendRleakWithQ (ops : Ops P) (st : PartyState P AuthState) :
    simulateQ h.queryImpl (sendRleakWithQ auth e ops st) =
      sendRleakWith (withHidden auth h e) ops st := by
  cases st with
  | keysUnsampled core =>
      simp only [sendRleakWithQ, sendRleakWith, simulateQ_bind,
        RatchetedAuthenticator.simulateQ_queryImpl_liftM]
      refine bind_congr fun x => ?_
      obtain ⟨⟨pk, sk⟩, r⟩ := x
      simp only [simulateQ_macHeaderQ, simulateQ_pure, bind_pure_comp, map_pure]
  | headerReceived core dec =>
      simp only [sendRleakWithQ, sendRleakWith, simulateQ_bind,
        RatchetedAuthenticator.simulateQ_queryImpl_liftM]
      refine bind_congr fun x => ?_
      obtain ⟨⟨encapsSt, c1, k⟩, r⟩ := x
      simp only [simulateQ_updateQ, simulateQ_pure, bind_pure_comp, map_pure]
  | _ => simp only [sendRleakWithQ, sendRleakWith,
      RatchetedAuthenticator.simulateQ_queryImpl_liftM]; rfl

/-! ### Receives -/

/-- Header reception using the header verification oracle at epoch `e`. -/
def recvHeaderQ (st : CtSender.NoHeaderReceived AuthState) (hdr : P.det.PKheader) (tag : P.Mac) :
    HideComp P AuthState (Option (CtSender.HeaderReceived P AuthState)) := do
  let ok ← verifyHeaderQ auth e st.authSt st.ep hdr tag
  pure (if ok then some ⟨st.ep, st.authSt, hdr⟩ else none)

/-- Answered by the hidden authenticator `h`, `recvHeaderQ` is `CtSender.recvHeader` over
`withHidden auth h e`. -/
@[simp] theorem simulateQ_recvHeaderQ (st : CtSender.NoHeaderReceived AuthState)
    (hdr : P.det.PKheader) (tag : P.Mac) :
    simulateQ h.queryImpl (recvHeaderQ auth e st hdr tag) =
      pure (CtSender.recvHeader P (withHidden auth h e) st hdr tag) := by
  simp only [recvHeaderQ, bind_pure_comp, simulateQ_map, simulateQ_verifyHeaderQ, map_pure,
      CtSender.recvHeader]

/-- Receipt of the second ciphertext component using the update oracle when `st.ep = e`
and the ciphertext verification oracle when `st.ep + 1 = e`. -/
def recvCt2WithQ (completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey)
    (st : EkSender.EkSentCt1Received P AuthState) (c2 : P.det.C₂) (tag : P.Mac) :
    HideComp P AuthState (Option (CtSender.NoHeaderReceived AuthState × (ℕ × P.EpochKey))) :=
  match completeKey st.ep st.sk st.c1 c2 with
  | none => pure none
  | some ik => do
    let authSt' ← updateQ auth e st.authSt st.ep ik
    let ok ← verifyCiphertextQ auth e authSt' st.ep (st.c1, c2) tag
    pure (if ok then some (⟨st.ep + 1, authSt'⟩, (st.ep, ik)) else none)

/-- Answered by the hidden authenticator `h`, `recvCt2WithQ` is `recvCt2With` over
`withHidden auth h e`. -/
@[simp] theorem simulateQ_recvCt2WithQ
    (completeKey : ℕ → P.SK → P.det.C₁ → P.det.C₂ → Option P.EpochKey)
    (st : EkSender.EkSentCt1Received P AuthState) (c2 : P.det.C₂) (tag : P.Mac) :
    simulateQ h.queryImpl (recvCt2WithQ auth e completeKey st c2 tag) =
      pure (recvCt2With (withHidden auth h e) completeKey st c2 tag) := by
  unfold recvCt2WithQ recvCt2With
  rcases completeKey st.ep st.sk st.c1 c2 with _ | ik <;> simp only [simulateQ_pure, bind_pure_comp,
      simulateQ_bind, simulateQ_updateQ, simulateQ_map, simulateQ_verifyCiphertextQ, map_pure]

/-- Second-stage encapsulation using the ciphertext tag oracle when `core.ep + 1 = e`. -/
def completeCt2WithQ (encaps2 : ℕ → P.det.St → P.det.PKheader → P.det.PKvector → P.det.C₂)
    (core : CtSender.Ct1SentEkReceived P AuthState) :
    HideComp P AuthState (PartyState P AuthState) := do
  let c2 := encaps2 core.ep core.encapsSt core.hdr core.ek
  let tag ← macCiphertextQ auth e core.authSt core.ep (core.c1, c2)
  pure (.ct2Sampled ⟨core.ep, core.authSt⟩ (EncoderState.init P.ecpCt2 (c2, tag)))

/-- Answered by the hidden authenticator `h`, `completeCt2WithQ` is `completeCt2With` over
`withHidden auth h e`. -/
@[simp] theorem simulateQ_completeCt2WithQ
    (encaps2 : ℕ → P.det.St → P.det.PKheader → P.det.PKvector → P.det.C₂)
    (core : CtSender.Ct1SentEkReceived P AuthState) :
    simulateQ h.queryImpl (completeCt2WithQ auth e encaps2 core) =
      pure (completeCt2With (withHidden auth h e) encaps2 core) := by
  simp only [completeCt2WithQ, bind_pure_comp, simulateQ_map, simulateQ_macCiphertextQ, map_pure,
      completeCt2With]

/-- Receive transition using key-hiding queries for operations on the state of epoch `e`. -/
def recvWithQ (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    HideComp P AuthState (Except Error (RecvResult P AuthState)) :=
  match st, msg with
  | .ekSentCt1Received core dec, ⟨e', .ct2 chunk⟩ =>
      if e' = core.ep then
        let dec' := P.decCt2.addChunk dec chunk
        match P.decCt2.decodedPayload dec' with
        | some (c2, tag) => do
            let r ← recvCt2WithQ auth e ops.completeKey core c2 tag
            pure (match r with
              | some (next, key) =>
                  .ok ⟨e' - 1, some key, .noHeaderReceived next (P.decHdr.empty)⟩
              | none => .error .macVerifyFailed)
        | none => pure (.ok ⟨e' - 1, none, .ekSentCt1Received core dec'⟩)
      else pure (recv P auth st msg)
  | .noHeaderReceived core dec, ⟨e', .hdr chunk⟩ =>
      if e' = core.ep then
        let dec' := P.decHdr.addChunk dec chunk
        match P.decHdr.decodedPayload dec' with
        | some (hdr, tag) => do
            let r ← recvHeaderQ auth e core hdr tag
            pure (match r with
              | some core' => .ok ⟨e' - 1, none, .headerReceived core' P.decEk.empty⟩
              | none => .error .macVerifyFailed)
        | none => pure (.ok ⟨e' - 1, none, .noHeaderReceived core dec'⟩)
      else pure (recv P auth st msg)
  | .ct1Sampled core _ dec, ⟨e', .ekCt1Ack chunk⟩ =>
      if e' = core.ep then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => do
                let st' ← completeCt2WithQ auth e ops.encaps2 core'
                pure (.ok ⟨e' - 1, none, st'⟩)
            | none => pure (.error .erroneousDataReceived)
        | none => pure (.ok ⟨e' - 1, none, .ct1Acknowledged core dec'⟩)
      else pure (recv P auth st msg)
  | .ekReceivedCt1Sampled core _, ⟨e', .ct1Ack⟩
  | .ekReceivedCt1Sampled core _, ⟨e', .ekCt1Ack _⟩ =>
      if e' = core.ep then do
        let st' ← completeCt2WithQ auth e ops.encaps2 core
        pure (.ok ⟨e' - 1, none, st'⟩)
      else pure (recv P auth st msg)
  | .ct1Acknowledged core dec, ⟨e', .ek chunk⟩
  | .ct1Acknowledged core dec, ⟨e', .ekCt1Ack chunk⟩ =>
      if e' = core.ep then
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some vec =>
            match CtSender.recvEk P core vec with
            | some core' => do
                let st' ← completeCt2WithQ auth e ops.encaps2 core'
                pure (.ok ⟨e' - 1, none, st'⟩)
            | none => pure (.error .erroneousDataReceived)
        | none => pure (.ok ⟨e' - 1, none, .ct1Acknowledged core dec'⟩)
      else pure (recv P auth st msg)
  | _, _ => pure (recv P auth st msg)

/-- Off the current epoch, `recv` uses no authenticator: it ignores a stale delivery and refuses
or follows a future one. -/
private theorem recv_auth_eq_of_ne (A₁ A₂ : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) (hne : msg.epoch ≠ st.epoch) :
    recv P A₁ st msg = recv P A₂ st msg := by
  simp only [recv]
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · omega

/-- Answered by the hidden authenticator `h`, `recvWithQ` is the receive `recvWith` over
`withHidden auth h e`. -/
theorem simulateQ_recvWithQ (ops : Ops P) (st : PartyState P AuthState) (msg : Message P.Sym) :
    simulateQ h.queryImpl (recvWithQ auth e ops st msg) =
      pure (recvWith (withHidden auth h e) ops st msg) := by
  obtain ⟨e', payload⟩ := msg
  cases st <;> cases payload
  case ekSentCt1Received.ct2 core dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · generalize P.decCt2.decodedPayload (P.decCt2.addChunk dec chunk) = decoded
      rcases decoded with _ | ⟨c2, tag⟩
      · simp only [simulateQ_pure]
      · simp only [simulateQ_bind, simulateQ_recvCt2WithQ, pure_bind, simulateQ_pure]
        rfl
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case noHeaderReceived.hdr core dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · subst he
      simp only [recv, PartyState.epoch, lt_self_iff_false, ↓reduceIte]
      generalize P.decHdr.decodedPayload (P.decHdr.addChunk dec chunk) = decoded
      rcases decoded with _ | ⟨hdr, tag⟩
      · simp only [simulateQ_pure]
      · simp only [simulateQ_bind, simulateQ_recvHeaderQ, pure_bind, simulateQ_pure]
        rcases CtSender.recvHeader P (withHidden auth h e) core hdr tag with _ | core' <;> simp only
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case ct1Sampled.ekCt1Ack core enc dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · generalize P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = decoded
      rcases decoded with _ | vec
      · simp only [simulateQ_pure]
      · dsimp only
        rcases CtSender.recvEk P core vec with _ | core'
        · simp only [simulateQ_pure]
        · simp only [bind_pure_comp, simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case ekReceivedCt1Sampled.ct1Ack core enc =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · simp only [bind_pure_comp, simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case ekReceivedCt1Sampled.ekCt1Ack core enc chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · simp only [bind_pure_comp, simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case ct1Acknowledged.ek core dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · generalize P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = decoded
      rcases decoded with _ | vec
      · simp only [simulateQ_pure]
      · dsimp only
        rcases CtSender.recvEk P core vec with _ | core'
        · simp only [simulateQ_pure]
        · simp only [bind_pure_comp, simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  case ct1Acknowledged.ekCt1Ack core dec chunk =>
    simp only [recvWithQ, recvWith]
    split_ifs with he
    · generalize P.decEk.decodedPayload (P.decEk.addChunk dec chunk) = decoded
      rcases decoded with _ | vec
      · simp only [simulateQ_pure]
      · dsimp only
        rcases CtSender.recvEk P core vec with _ | core'
        · simp only [simulateQ_pure]
        · simp only [bind_pure_comp, simulateQ_map, simulateQ_completeCt2WithQ, map_pure]
    · simp only [simulateQ_pure]
      exact congrArg pure (recv_auth_eq_of_ne _ _ _ _ (by simpa only [PartyState.epoch,
          ne_eq] using he))
  all_goals (simp only [recvWithQ, recvWith, simulateQ_pure]; rfl)

end Chunked

/-! ### The security oracles with queries -/

section Oracles

variable [DecidableEq P.EpochKey]
  (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
    P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (e : ℕ)

/-- The send oracle of `party` with `sendRleakWithQ`, discarding the coins. -/
@[simps -isSimp]
def oracleSendQ (opsOf : GameState P AuthState → Ops P) (party : Bool) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message P.Sym))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  ⟨fun _ => StateT.mk fun s =>
    (fun r => (some (r.1.sendingEpoch, r.1.outputKey.map Prod.fst, r.1.msg),
      sendUpdate s party r.1)) <$> sendRleakWithQ auth e (opsOf s) (s.stateAt party)⟩

/-- The leaking-send oracle of `party` with `sendRleakWithQ`. -/
@[simps -isSimp]
def oracleSendRleakQ (opsOf : GameState P AuthState → Ops P) (party : Bool) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Message P.Sym ×
        Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand))
      (StateT (GameState P AuthState) (HideComp P AuthState)) :=
  ⟨fun _ => StateT.mk fun s =>
    (fun out =>
      let E := (vuln P AuthState).rleak (s.stateAt party) out.2
      if E ∩ s.challenged ≠ ∅ then (none, s)
      else (some (out.1.sendingEpoch, out.1.outputKey.map Prod.fst, out.1.msg, out.2),
        { sendUpdate s party out.1 with exposed := s.exposed ∪ E })) <$>
      sendRleakWithQ auth e (opsOf s) (s.stateAt party)⟩

/-- The receive oracle of `party` with `recvWithQ`. -/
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
          | .ok r => (some (r.receivingEpoch, r.outputKey.map Prod.fst),
              recvUpdate s party tsnd r r.receivingEpoch)) <$>
          recvWithQ auth e (opsOf s) (s.stateAt party) msg⟩

/-- The SPQR security oracles using `sendRleakWithQ` and `recvWithQ`. Uniform sampling,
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

variable (h : HiddenAuth AuthState P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
  (sampleInitKey : ProbComp InitKey)

/-- Answering the queries of `securityImplQ` with the hidden authenticator `h` gives the security
oracles of SPQR over `withHidden auth h e`. -/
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

end SPQR
