/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Defs
public import SecureMessaging.RKEM.Defs
public import SecureMessaging.ErasureCode.Defs

/-!
# Opp-RKEM-CKA

The construction of Figure 19 of [SCKA], with one public parameter and an initially updated
key pair for B. A encapsulates at odd epochs and B at even epochs. Each party transmits its
fresh public key before encapsulating; encapsulation updates its retained secret key, and
decapsulation updates the peer's public key.

The algorithms share the same indexing for both roles: an encapsulation at responder epoch
`t` uses the party's secret key at `t + 1`, and reception at requester epoch `t` uses the peer's
public key at `t + 1`. Public-key acknowledgements also use requester epoch plus one.

We fill in the omitted initialization fields in Figure 19, mark B's initial secret key as
updated, use the RKEM interface's `(public key, secret key)` output order and decapsulation
argument order, and include the payload selector in the parsed message. Reception reports
the sending epoch carried by the message. An absent chunk leaves the buffer unchanged without
attempting decoding. Missing required keys reject the operation transactionally.

[SCKA] https://eprint.iacr.org/2025/2267.pdf
-/

@[expose] public section

namespace oppRkemCKA

universe u

/-- The two parties in Opp-RKEM-CKA. -/
inductive Role where
  | A
  | B
  deriving DecidableEq

/-- The peer of a party. -/
def Role.peer : Role → Role
  | .A => .B
  | .B => .A

/-- Taking the peer twice recovers the original role. -/
@[simp] theorem Role.peer_peer (role : Role) : role.peer.peer = role := by
  cases role <;> rfl

/-- Receipt flags carried by one message. -/
structure Ack where
  /-- The sender has received the peer's public key for its requester epoch plus one. -/
  ekRec : Bool
  /-- The sender has received the ciphertext for its requester epoch. -/
  ctRec : Bool

/-- Locally recorded and peer-reported receipt acknowledgements. -/
structure Acknowledgements where
  /-- Epochs of acknowledged public keys. -/
  ekRec : Finset ℤ
  /-- Epochs of acknowledged ciphertexts. -/
  ctRec : Finset ℤ

/-- The greatest nonnegative epoch whose ciphertext and predecessor are acknowledged. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat

/-- Payload selector: zero for a public key and one for a ciphertext. -/
abbrev Bit := Fin 2

-- ANCHOR: message
/-- An optional erasure-code chunk with epoch indices and receipt acknowledgements. -/
structure Message (Sym : Type) where
  /-- The indexed chunk, absent while waiting for the peer. -/
  ch : Option (ℕ × Sym)
  /-- The sender's responder epoch. -/
  tRes : ℤ
  /-- The sender's requester epoch. -/
  tReq : ℤ
  /-- The sending epoch reported to the SCKA game. -/
  sendingEpoch : ℕ
  /-- Receipt flags for public key `tReq + 1` and ciphertext `tReq`. -/
  ack : Ack
  /-- The payload selector, absent when neither payload is pending. -/
  bit : Option Bit
-- ANCHOR_END: message

/-- Outgoing ciphertext, decoded peer keys, and the outgoing chunk counter. -/
structure ResponderState (EK CT : Type) where
  /-- Current responder epoch. -/
  resEpoch : ℤ
  /-- Decoded or ratcheted peer public keys, indexed by epoch. -/
  ekPeer : ℤ → Option EK
  /-- Ciphertext retained until acknowledged. -/
  ct : Option CT
  /-- Last emitted chunk index. -/
  ich : ℕ

/-- Retained secret keys, the pending public key, and the incoming chunk buffer. -/
structure RequesterState (EK DK Sym : Type) where
  /-- Current requester epoch. -/
  reqEpoch : ℤ
  /-- Retained secret keys, indexed by epoch. -/
  dk : List (ℤ × DK)
  /-- Fresh public key retained until acknowledged. -/
  ek : Option EK
  /-- Accumulated incoming chunks. -/
  receivedChunks : Finset (ℕ × Sym)
  /-- Secret-key epochs whose keys have been updated by encapsulation. -/
  updated : Finset ℤ

-- ANCHOR: state
/-- A party's public parameter, requester and responder states, and acknowledgements. -/
structure State (Par EK DK CT Sym : Type) where
  /-- Public parameter sampled once for the entire execution. -/
  par : Par
  /-- Requester substate. -/
  req : RequesterState EK DK Sym
  /-- Responder substate. -/
  res : ResponderState EK CT
  /-- Receipt acknowledgements. -/
  ack : Acknowledgements
-- ANCHOR_END: state

/-- A's local state space. -/
abbrev StA := State
/-- B's local state space. -/
abbrev StB := State

/-- Shared initialization material: parameter and B's updated public/secret key pair. -/
abbrev InitKey (Par EK DK : Type) := Par × EK × DK

/-- Coins used by fresh key generation and encapsulation during one send. -/
structure SendRand (KeygenRand EncRand : Type) where
  /-- Fresh-key-generation coins, absent if no key was generated. -/
  keygenRand : Option KeygenRand
  /-- Encapsulation coins, absent if no encapsulation was performed. -/
  encapsRand : Option EncRand

section Construction

variable {m : Type → Type u} [Monad m] {Par EK DK CT K Sym : Type}

/-- Fresh key generation for the selected party. -/
def Role.keygen (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAFresh
  | .B => rkem.rkeygenBFresh

/-- Encapsulation for the selected party. -/
def Role.encaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rencA
  | .B => rkem.rencB

/-- Deterministic decapsulation for the selected receiving party. -/
def Role.decaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) :=
  match role with
  | .A => hDet.rdecADet
  | .B => hDet.rdecBDet

-- ANCHOR: initKeyGen
/-- Sample the public parameter and B's updated key pair. -/
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  pure (par, ekB, dkB)
-- ANCHOR_END: initKeyGen

-- ANCHOR: initialState
/-- Initial state for a party, with bootstrap epochs `-1` and `0` acknowledged. -/
def initialState (role : Role) (ik : InitKey Par EK DK) : State Par EK DK CT Sym :=
  { par := ik.1
    req := { reqEpoch := if role = .A then 0 else -1
             dk := if role = .A then [] else [(1, ik.2.2)]
             ek := none, receivedChunks := ∅
             updated := if role = .A then ∅ else {1} }
    res := { resEpoch := if role = .A then -1 else 0
             ekPeer := if role = .A then Function.update (fun _ => none) 1 (some ik.2.1)
               else fun _ => none
             ct := none, ich := 0 }
    ack := { ekRec := {0, 1}, ctRec := {-1, 0} } }
-- ANCHOR_END: initialState

/-- Initialize the selected party from shared initialization material. -/
def init (role : Role) (ik : InitKey Par EK DK) : m (State Par EK DK CT Sym) :=
  pure (initialState role ik)

/-- Initialize A. -/
def initA : InitKey Par EK DK → m (StA Par EK DK CT Sym) := init .A

/-- Initialize B. -/
def initB : InitKey Par EK DK → m (StB Par EK DK CT Sym) := init .B

-- ANCHOR: vuln
/-- Positive retained secret-key epochs, together with their predecessors for fresh keys. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset
  let fresh := stored.filter fun t => t ∉ st.req.updated
  ((stored ∪ fresh.image (fun t => t - 1)).filter fun t => 0 < t).image Int.toNat
-- ANCHOR_END: vuln

/-- Epochs vulnerable to exposing A's local state. -/
def vulnA (st : StA Par EK DK CT Sym) : Finset ℕ := vuln st

/-- Epochs vulnerable to exposing B's local state. -/
def vulnB (st : StB Par EK DK CT Sym) : Finset ℕ := vuln st

section Exposure

variable {RKey REnc : Type}

-- ANCHOR: vulnRleak
/-- The positive epochs associated with encapsulation at integer epoch `e`. -/
def roundExposure (e : ℤ) : Finset ℕ :=
  (({e, e + 1} : Finset ℤ).filter fun t => 0 < t).image Int.toNat

/-- Epochs exposed by the returned coins of a send from `st`. Fresh key generation advances
the responder by two; otherwise encapsulation uses its existing responder epoch. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  if coins.keygenRand.isSome then roundExposure (st.res.resEpoch + 2)
  else if coins.encapsRand.isSome then roundExposure st.res.resEpoch else ∅
-- ANCHOR_END: vulnRleak

/-- Corruption and send-randomness exposure for either role. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

end Exposure

/-- Replace the secret key at an epoch, retaining every other secret key. -/
def setSecret (keys : List (ℤ × DK)) (t : ℤ) (dk : DK) : List (ℤ × DK) :=
  (t, dk) :: keys.filter (fun p => p.1 != t)

/-- Whether a send starts a fresh epoch. -/
def canAdvance (st : State Par EK DK CT Sym) : Bool :=
  st.req.ek.isNone && decide (st.res.resEpoch ∈ st.ack.ctRec ∧
    st.res.resEpoch + 1 ∈ st.ack.ekRec)

/-- Install a fresh pair for the next responder epoch. -/
def installFresh (st : State Par EK DK CT Sym) (keys : EK × DK) : State Par EK DK CT Sym :=
  let t := st.res.resEpoch + 2
  { st with
    res := { st.res with resEpoch := t, ich := 0 }
    req := { st.req with
      dk := setSecret st.req.dk (t + 1) keys.2
      ek := some keys.1
      updated := st.req.updated.erase (t + 1) } }

/-- Advance when the previous ciphertext and current public key are acknowledged. -/
def prepareSendWith {RKey : Type} (keygen : Par → m ((EK × DK) × RKey))
    (st : State Par EK DK CT Sym) : m (State Par EK DK CT Sym × Option RKey) := do
  if canAdvance st then
    let (keys, coins) ← keygen st.par
    pure (installFresh st keys, some coins)
  else
    pure (st, none)

/-- Whether a send performs a new encapsulation. -/
def canEncaps (st : State Par EK DK CT Sym) : Bool :=
  decide (st.res.resEpoch + 1 ∈ st.ack.ekRec ∧ st.res.resEpoch ∉ st.ack.ctRec) &&
    st.res.ct.isNone &&
    decide (st.res.resEpoch ∈ st.ack.ekRec ∧ st.res.resEpoch - 1 ∈ st.ack.ctRec)

/-- Install a ciphertext and the updated secret key returned by encapsulation. -/
def installEncaps (st : State Par EK DK CT Sym) (ct : CT) (dk : DK) :
    State Par EK DK CT Sym :=
  { st with
    res := { st.res with ct := some ct, ich := 0 }
    req := { st.req with
      dk := setSecret st.req.dk (st.res.resEpoch + 1) dk
      updated := insert (st.res.resEpoch + 1) st.req.updated } }

/-- Encapsulate when the peer's updated key and the preceding ciphertext are acknowledged.
Missing required keys reject the send. -/
def prepareEncapsWith {REnc : Type}
    (encaps : Par → EK → DK → m ((CT × K × DK) × REnc))
    (st : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × State Par EK DK CT Sym × Option REnc)) := do
  if canEncaps st then
    let some ek := st.res.ekPeer st.res.resEpoch | return none
    let some dk := st.req.dk.lookup (st.res.resEpoch + 1) | return none
    let ((ct, key, dk'), coins) ← encaps st.par ek dk
    pure (some (some (st.res.resEpoch.toNat, key), installEncaps st ct dk', some coins))
  else
    pure (some (none, st, none))

/-- Finish a message with the current epochs and acknowledgements. -/
def finishMessage (st : State Par EK DK CT Sym) (ch : Option (ℕ × Sym)) (bit : Option Bit) :
    Message Sym :=
  { ch, bit, tRes := st.res.resEpoch, tReq := st.req.reqEpoch
    sendingEpoch := st.ack.sendingHorizon
    ack := { ekRec := decide (st.req.reqEpoch + 1 ∈ st.ack.ekRec)
             ctRec := decide (st.req.reqEpoch ∈ st.ack.ctRec) } }

/-- Emit a public-key chunk, a ciphertext chunk, or an acknowledgement-only message. -/
def emitSend (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (key? : Option (ℕ × K)) (st : State Par EK DK CT Sym) :
    Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym) := do
  if st.res.resEpoch + 1 ∉ st.ack.ekRec then
    let ek ← st.req.ek
    let st := { st with res := { st.res with ich := st.res.ich + 1 } }
    let msg := finishMessage st (some (ecEk.encode ek st.res.ich)) (some 0)
    pure (key?, msg, msg.sendingEpoch, st)
  else if st.res.resEpoch ∉ st.ack.ctRec then
    let st := { st with res := { st.res with ich := st.res.ich + 1 } }
    let msg := finishMessage st (st.res.ct.map fun ct => ecCt.encode ct st.res.ich) (some 1)
    pure (key?, msg, msg.sendingEpoch, st)
  else
    let msg := finishMessage st none none
    pure (key?, msg, msg.sendingEpoch, st)

-- ANCHOR: sendWith
/-- Run a send and retain the coins sampled by fresh key generation and encapsulation. -/
def sendWith {RKey REnc : Type} (keygen : Par → m ((EK × DK) × RKey))
    (encaps : Par → EK → DK → m ((CT × K × DK) × REnc))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand RKey REnc)) := do
  let (st, keygenRand) ← prepareSendWith keygen st
  let some (key?, st, encapsRand) ← prepareEncapsWith encaps st | return none
  pure ((emitSend ecEk ecCt key? st).map fun (key?, msg, epoch, st) =>
    (key?, msg, epoch, st, { keygenRand, encapsRand }))
-- ANCHOR_END: sendWith

/-- Erase the randomness from a leaking send's result. -/
def eraseSendRand {RKey REnc : Type}
    (out : Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand RKey REnc)) :
    Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym) :=
  out.map fun (key?, msg, epoch, st, _) => (key?, msg, epoch, st)

-- ANCHOR: send
/-- Send for the selected role, discarding the internally sampled coins. -/
def send (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :=
  eraseSendRand <$> sendWith
    (fun par => do let keys ← role.keygen rkem par; pure (keys, ()))
    (fun par ek dk => do let out ← role.encaps rkem par ek dk; pure (out, ())) ecEk ecCt st
-- ANCHOR_END: send

/-- A's ordinary send. -/
def sendA (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) := send .A rkem ecEk ecCt st

/-- B's ordinary send. -/
def sendB (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) := send .B rkem ecEk ecCt st

/-- A's send, also returning the coins sampled during this send. -/
-- ANCHOR: sendArleak
def sendArleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :=
  sendWith leak.rkeygenAFreshRleak leak.rencARleak ecEk ecCt st
-- ANCHOR_END: sendArleak

/-- B's send, also returning the coins sampled during this send. -/
-- ANCHOR: sendBrleak
def sendBrleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :=
  sendWith leak.rkeygenBFreshRleak leak.rencBRleak ecEk ecCt st
-- ANCHOR_END: sendBrleak

/-- Insert an incoming chunk and attempt decoding; an absent chunk preserves the buffer. -/
def insertChunkAndDecode {Payload : Type} [DecidableEq Sym]
    (ec : ErasureCodePayload Payload Sym) (chunks : Finset (ℕ × Sym))
    (ch : Option (ℕ × Sym)) : Finset (ℕ × Sym) × Option Payload :=
  match ch with
  | none => (chunks, none)
  | some ch => let chunks := insert ch chunks; (chunks, ec.decode chunks)

/-- Record the explicitly indexed acknowledgements from a message. -/
def incorporateAck (ack : Acknowledgements) (msg : Message Sym) : Acknowledgements :=
  { ctRec := if msg.ack.ctRec then insert msg.tReq ack.ctRec else ack.ctRec
    ekRec := if msg.ack.ekRec then insert (msg.tReq + 1) ack.ekRec else ack.ekRec }

/-- Decode the payload for the current requester epoch. Successful decapsulation updates the
peer's public key and consumes the local secret key. -/
def recvPayload [DecidableEq Sym]
    (decaps : Par → DK → CT → EK → K × EK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (msg : Message Sym) :
    Option (Option (ℕ × K) × State Par EK DK CT Sym) := do
  let t := st.req.reqEpoch
  if (st.res.ekPeer (t + 1)).isNone ∧ msg.bit = some 0 then
    let (chunks, ek?) := insertChunkAndDecode ecEk st.req.receivedChunks msg.ch
    match ek? with
    | none => pure (none, { st with req := { st.req with receivedChunks := chunks } })
    | some ek =>
      pure (none, { st with
        req := { st.req with receivedChunks := ∅ }
        res := { st.res with ekPeer := Function.update st.res.ekPeer (t + 1) (some ek) }
        ack := { st.ack with ekRec := insert (t + 1) st.ack.ekRec } })
  else if t ∉ st.ack.ctRec ∧ msg.bit = some 1 then
    let (chunks, ct?) := insertChunkAndDecode ecCt st.req.receivedChunks msg.ch
    match ct? with
    | none => pure (none, { st with req := { st.req with receivedChunks := chunks } })
    | some ct =>
      let dk ← st.req.dk.lookup t
      let ek ← st.res.ekPeer (t + 1)
      let (key, ek') := decaps st.par dk ct ek
      pure (some (t.toNat, key), { st with
        req := { st.req with receivedChunks := ∅, dk := st.req.dk.filter (fun p => p.1 != t) }
        res := { st.res with ekPeer := Function.update st.res.ekPeer (t + 1) (some ek') }
        ack := { st.ack with ctRec := insert t st.ack.ctRec } })
  else
    pure (none, st)

/-- Delete the local ciphertext and public key once the peer has acknowledged them. -/
def cleanup (st : State Par EK DK CT Sym) : State Par EK DK CT Sym :=
  { st with
    res := { st.res with ct := if st.res.resEpoch ∈ st.ack.ctRec then none else st.res.ct }
    req := { st.req with ek := if st.res.resEpoch + 1 ∈ st.ack.ekRec then none else st.req.ek } }

-- ANCHOR: recv
/-- Receive a message, preserving its reported sending epoch. Stale messages contribute only
their acknowledgements; absent required keys reject the complete receive. -/
def recv (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (msg : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) := do
  let st := { st with ack := incorporateAck st.ack msg }
  if msg.tRes < st.req.reqEpoch then
    return (none, msg.sendingEpoch, st)
  let st := if st.req.reqEpoch < msg.tRes then
      { st with req := { st.req with reqEpoch := st.req.reqEpoch + 2 } }
    else st
  let (key?, st) ← recvPayload (role.decaps rkem hDet) ecEk ecCt st msg
  pure (key?, msg.sendingEpoch, cleanup st)
-- ANCHOR_END: recv

/-- Receive at A. -/
def recvA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) (msg : Message Sym) := recv .A rkem hDet ecEk ecCt st msg

/-- Receive at B. -/
def recvB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) (msg : Message Sym) := recv .B rkem hDet ecEk ecCt st msg

-- ANCHOR: scheme
/-- Opp-RKEM-CKA from an RKEM with deterministic decapsulation and two payload erasure codes. -/
def scheme (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) :
    SCKAScheme m (InitKey Par EK DK) (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym) (SendRand leak.KeygenRand leak.EncRand) where
  initKeyGen := initKeyGen rkem
  initA := initA
  initB := initB
  sendA := sendA rkem ecEk ecCt
  sendB := sendB rkem ecEk ecCt
  sendArleak := sendArleak rkem ecEk ecCt leak
  sendBrleak := sendBrleak rkem ecEk ecCt leak
  recvA := recvA rkem hDet ecEk ecCt
  recvB := recvB rkem hDet ecEk ecCt
-- ANCHOR_END: scheme

end Construction
end oppRkemCKA
