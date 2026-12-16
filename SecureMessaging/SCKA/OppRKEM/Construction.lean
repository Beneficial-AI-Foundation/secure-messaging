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

`oppRkemCKA.scheme` implements Figure 19 of [SCKA] using a ratcheting KEM with deterministic
decapsulation and two erasure codes, one for public keys and one for ciphertexts.

## Party states

Each party stores `(st_res, st_req, ACK, par)`. The responder encapsulates and the requester
decapsulates. A encapsulates in odd epochs and B in even epochs. A party can send its
next public key while receiving the preceding ciphertext. It therefore keeps two epoch
counters, each of which advances by two.

- `resEpoch` tracks outgoing ciphertexts. It advances when the party generates a fresh pair.
- `reqEpoch` tracks incoming ciphertexts. It advances when the peer reports a higher
  responder epoch.

The counters are integers to allow the initial value `-1`. Each party records public-key and
ciphertext acknowledgements in `ACK`. Its messages report the flags for the public key at
`reqEpoch + 1` and the ciphertext at `reqEpoch`, even when they carry no chunk.

## Key updates and exposure

Setup gives A the updated public key for epoch 1 and B the matching secret key.
In an honest epoch `t`, the responder generates a fresh pair for `t + 1`, sets
`UP[t + 1] = 0` and sends the public key. Once the peer acknowledges it and the responder
has the peer's updated public key for `t`, the responder encapsulates. Encapsulation
replaces the secret key in slot `t + 1` with its updated key and sets `UP[t + 1] = 1`.
The requester derives the matching public key during decapsulation and erases its secret
key for `t`. The parties then exchange roles.

Corruption exposes a positive epoch `t` exactly when the party holds a fresh or updated
secret key for `t` or a fresh secret key for `t + 1` (`mem_vuln_iff`).

Key generation produces the fresh secret key for slot `t + 1`. Encapsulation in epoch `t`
uses that key and produces both the epoch key for `t` and the updated secret key for
`t + 1`. The game therefore counts both epochs as exposed when a leaking send returns
the coins of either operation (`vulnRleak`).

## Conventions for Figure 19

Both parties initialize all state fields, including `UP[1] = 1` at B. We use the RKEM
interface's `(public key, secret key)` order and pass the secret key first to decapsulation.
`recv` reads the payload selector and returns the sending epoch carried by the message.
An absent chunk leaves the buffer unchanged. A missing required key rejects the step
without returning a new state.

[SCKA] https://eprint.iacr.org/2025/2267.pdf
-/

@[expose] public section

namespace oppRkemCKA

universe u

/-- The party (A or B) whose initial state and RKEM algorithms to use. -/
inductive Role where
  | A
  | B
  deriving DecidableEq

/-- The peer of a party. -/
def Role.peer : Role → Role
  | .A => .B
  | .B => .A

/-- Taking the peer twice recovers the original party. -/
@[simp] theorem Role.peer_peer (role : Role) : role.peer.peer = role := by
  cases role <;> rfl

-- ANCHOR: message
/-- The two acknowledgement flags `ack` in a message. -/
structure Ack where
  /-- Receipt of the peer's public key for the sender's requester epoch plus one. -/
  ekRec : Bool
  /-- Receipt of the peer's ciphertext for the sender's requester epoch. -/
  ctRec : Bool

/-- Payload selector `b`, zero for a public key and one for a ciphertext. -/
abbrev Bit := Fin 2

/-- A message `ρ = (ch, tRes, tReq, sendingEpoch, ack, b)` sent by either party. -/
structure Message (Sym : Type) where
  /-- One indexed chunk of a public key or ciphertext, or `none` while waiting. -/
  ch : Option (ℕ × Sym)
  /-- Sender's responder epoch counter. -/
  tRes : ℤ
  /-- Sender's requester epoch counter. -/
  tReq : ℤ
  /-- The sending epoch reported to the SCKA game. -/
  sendingEpoch : ℕ
  /-- Acknowledgements for the public key at `tReq + 1` and ciphertext at `tReq`. -/
  ack : Ack
  /-- The selector `b`. It is `some 1` even if the selected ciphertext is still unavailable. -/
  bit : Option Bit
-- ANCHOR_END: message

-- ANCHOR: state
/-- Local table `ACK` of payloads decoded by this party or acknowledged by its peer. -/
structure Acknowledgements where
  /-- Epochs `t` with `ACK[t].ek-rec = 1`. -/
  ekRec : Finset ℤ
  /-- Epochs `t` with `ACK[t].ct-rec = 1`. -/
  ctRec : Finset ℤ

/-- Responder state `(tRes, EK_peer, ct, i_ch)` for encapsulation. -/
structure ResponderState (EK CT : Type) where
  /-- Epoch of the outgoing ciphertext. Advances by two at fresh key generation. -/
  resEpoch : ℤ
  /-- The peer's public key for each epoch, or `none` for an empty slot. -/
  ekPeer : ℤ → Option EK
  /-- Outgoing ciphertext awaiting the peer's acknowledgement. -/
  ct : Option CT
  /-- Outgoing chunk counter, reset to zero for each new public key or ciphertext. -/
  ich : ℕ

/-- Requester state `(tReq, DK, ek, L_ch, UP)` for decapsulation. -/
structure RequesterState (EK DK Sym : Type) where
  /-- Epoch of the incoming ciphertext. Advances by two on a higher peer responder epoch. -/
  reqEpoch : ℤ
  /-- The party's secret keys indexed by epoch. Missing entries are empty slots. -/
  dk : List (ℤ × DK)
  /-- Fresh public key awaiting the peer's acknowledgement. -/
  ek : Option EK
  /-- Indexed chunks collected for the incoming public key or ciphertext. -/
  receivedChunks : Finset (ℕ × Sym)
  /-- Slots `t` with `UP[t] = 1`. Erasing a secret key leaves its update flag unchanged. -/
  updated : Finset ℤ

/-- A party's local state `(st_res, st_req, ACK, par)`. -/
structure State (Par EK DK CT Sym : Type) where
  /-- Responder state for outgoing ciphertexts. -/
  res : ResponderState EK CT
  /-- Requester state for incoming ciphertexts. -/
  req : RequesterState EK DK Sym
  /-- Local acknowledgements for public keys and ciphertexts. -/
  ack : Acknowledgements
  /-- Public parameter shared by both parties. -/
  par : Par
-- ANCHOR_END: state

/-- A's local state space. -/
abbrev StA := State
/-- B's local state space. -/
abbrev StB := State

/-- Common initialization material `(par, ekB, dkB)` with B's updated pair for epoch 1. -/
abbrev InitKey (Par EK DK : Type) := Par × EK × DK

/-- Coins `(r_K, r_E)` returned by a leaking send, with `none` for a skipped operation. -/
structure SendRand (KeygenRand EncRand : Type) where
  /-- Fresh-key-generation coins, absent if no key was generated. -/
  keygenRand : Option KeygenRand
  /-- Encapsulation coins, absent if no encapsulation was performed. -/
  encapsRand : Option EncRand

section Construction

variable {m : Type → Type u} [Monad m] {Par EK DK CT K Sym : Type}

-- ANCHOR: role_keygen
/-- Fresh key generation for the selected party. -/
def Role.keygen (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAFresh
  | .B => rkem.rkeygenBFresh
-- ANCHOR_END: role_keygen

-- ANCHOR: role_encaps
/-- Encapsulation for the selected party. -/
def Role.encaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rencA
  | .B => rkem.rencB
-- ANCHOR_END: role_encaps

-- ANCHOR: role_decaps
/-- Deterministic decapsulation for the selected receiving party. -/
def Role.decaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) :=
  match role with
  | .A => hDet.rdecADet
  | .B => hDet.rdecBDet
-- ANCHOR_END: role_decaps

-- ANCHOR: initKeyGen
/-- Sample the public parameter and B's updated key pair. -/
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  pure (par, ekB, dkB)
-- ANCHOR_END: initKeyGen

-- ANCHOR: initialState
/-- Split B's updated pair for epoch 1 and initialize the two epoch counters.
The initial acknowledgement indices are `{0, 1}` for public keys and `{-1, 0}` for ciphertexts. -/
def initialState (role : Role) (ik : InitKey Par EK DK) : State Par EK DK CT Sym :=
  let (par, ekB, dkB) := ik
  let ack : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  match role with
  | .A =>
    -- A encapsulates in epoch 1 using B's updated public key.
    let ekPeer := Function.update (fun _ : ℤ => none) 1 (some ekB)
    { res := ⟨-1, ekPeer, none, 0⟩
      req := ⟨0, [], none, ∅, ∅⟩
      ack, par }
  | .B =>
    -- B decapsulates in epoch 1 with UP[1] = 1.
    { res := ⟨0, fun _ => none, none, 0⟩
      req := ⟨-1, [(1, dkB)], none, ∅, {1}⟩
      ack, par }
-- ANCHOR_END: initialState

/-- Initialize the selected party from shared initialization material. -/
def init (role : Role) (ik : InitKey Par EK DK) : m (State Par EK DK CT Sym) :=
  pure (initialState role ik)

/-- Initialize A as the responder in epoch 1. -/
def initA : InitKey Par EK DK → m (StA Par EK DK CT Sym) := init .A

/-- Initialize B as the requester in epoch 1. -/
def initB : InitKey Par EK DK → m (StB Par EK DK CT Sym) := init .B

-- ANCHOR: slot_predicates
/-- Slot `t` holds the fresh secret key from key generation. -/
def State.Fresh (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∉ st.req.updated

/-- Slot `t` holds the updated secret key for decapsulation in epoch `t`. -/
def State.Updated (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∈ st.req.updated
-- ANCHOR_END: slot_predicates

-- ANCHOR: vuln
/-- Corruption exposes each stored secret key's epoch `t` and, if `UP[t] = 0`, also `t - 1`.
Only positive epochs count. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset
  let fresh := stored.filter fun t => t ∉ st.req.updated
  ((stored ∪ fresh.image (fun t => t - 1)).filter fun t => 0 < t).image Int.toNat
-- ANCHOR_END: vuln

-- ANCHOR: mem_vuln_iff
/-- Corruption exposes a positive epoch `t` iff the party holds either form of the secret key
for `t` or the fresh secret key for `t + 1`. -/
theorem mem_vuln_iff (st : State Par EK DK CT Sym) (t : ℕ) (ht : 0 < t) :
    t ∈ vuln st ↔ st.Fresh t ∨ st.Updated t ∨ st.Fresh ((t : ℤ) + 1)
-- ANCHOR_END: mem_vuln_iff
    := by
  have stored (i : ℤ) : i ∈ (st.req.dk.map Prod.fst).toFinset ↔ (st.req.dk.lookup i).isSome := by
    simp only [List.mem_toFinset, List.mem_map, List.lookup_isSome_iff, beq_iff_eq]
    simp only [eq_comm]
  have pos (i : ℤ) : 0 < i ∧ i.toNat = t ↔ i = (t : ℤ) := by omega
  simp only [vuln, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
    sub_eq_iff_eq_add, exists_eq_right, stored]
  simp only [and_assoc, pos, exists_eq_right, State.Fresh, State.Updated]
  tauto

/-- Epochs vulnerable to exposing A's local state. -/
def vulnA (st : StA Par EK DK CT Sym) : Finset ℕ := vuln st

/-- Epochs vulnerable to exposing B's local state. -/
def vulnB (st : StB Par EK DK CT Sym) : Finset ℕ := vuln st

section Exposure

variable {RKey REnc : Type}

-- ANCHOR: vulnRleak
/-- The positive epochs among `t` and `t + 1` exposed by a leaking send in epoch `t`. -/
def roundExposure (t : ℤ) : Finset ℕ :=
  (({t, t + 1} : Finset ℤ).filter fun j => 0 < j).image Int.toNat

/-- Let `t` be the responder epoch counter after the send. Leaking the coins of key generation
or encapsulation exposes `t` and `t + 1`. A send without coins exposes nothing. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then roundExposure t else ∅
-- ANCHOR_END: vulnRleak

/-- Exposure from state corruption and send randomness for either party. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

end Exposure

-- ANCHOR: send_helpers
/-- Greatest nonnegative `t` with ciphertexts `t - 1` and `t` acknowledged, or zero by default. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat

/-- Write `DK[t] ← dk`, replacing any previous key in slot `t`. -/
def setSecret (keys : List (ℤ × DK)) (t : ℤ) (dk : DK) : List (ℤ × DK) :=
  (t, dk) :: keys.filter (fun p => p.1 != t)
-- ANCHOR_END: send_helpers

-- ANCHOR: sendWith
/-- Shared send for A and B. Ordinary and leaking sends supply their own RKEM calls.
The result is `(I, ρ, sendingEpoch, st', coins)`, where `I` is `some (t, K)` on encapsulation
and `none` otherwise. Missing required keys reject the send with an outer `none`. -/
def sendWith {RKey REnc : Type} (keygen : Par → m ((EK × DK) × RKey))
    (encaps : Par → EK → DK → m ((CT × K × DK) × REnc))
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand RKey REnc)) := do
  let mut ⟨tRes, ekPeer, ct, ich⟩ := st.res
  let mut ⟨tReq, dk, ek, receivedChunks, updated⟩ := st.req
  let localAck := st.ack
  let mut key? : Option (ℕ × K) := none
  let mut bit? : Option Bit := none
  let mut ch? : Option (ℕ × Sym) := none
  let mut rKey? : Option RKey := none
  let mut rEnc? : Option REnc := none
  -- Advance once the peer has acknowledged both outgoing payloads.
  if ek.isNone ∧ tRes ∈ localAck.ctRec ∧ tRes + 1 ∈ localAck.ekRec then
    tRes := tRes + 2
    ich := 0
    let ((newEk, newDk), rKey) ← keygen st.par
    ek := some newEk
    dk := setSecret dk (tRes + 1) newDk
    updated := updated.erase (tRes + 1)
    rKey? := some rKey
  -- The peer has not yet acknowledged the public key for tRes + 1.
  if tRes + 1 ∉ localAck.ekRec then
    let some localEk := ek | return none
    ich := ich + 1
    bit? := some 0
    ch? := some (ecEk.encode localEk ich)
  else if tRes ∉ localAck.ctRec then
    -- The peer has not yet acknowledged the ciphertext for tRes.
    -- Encapsulate once and update the secret key for tRes + 1.
    if ct.isNone ∧ tRes ∈ localAck.ekRec ∧ tRes - 1 ∈ localAck.ctRec then
      ich := 0
      let keyEpoch := tRes.toNat
      let some peerEk := ekPeer tRes | return none
      let some localDk := dk.lookup (tRes + 1) | return none
      let ((newCt, key, updatedDk), rEnc) ← encaps st.par peerEk localDk
      ct := some newCt
      key? := some (keyEpoch, key)
      dk := setSecret dk (tRes + 1) updatedDk
      rEnc? := some rEnc
      updated := insert (tRes + 1) updated
    -- Advance the counter and select the ciphertext even while waiting to encapsulate.
    ich := ich + 1
    bit? := some 1
    if let some ciphertext := ct then
      ch? := some (ecCt.encode ciphertext ich)
  -- Every message carries the sending epoch and both acknowledgements.
  let sendingEpoch := localAck.sendingHorizon
  let ack : Ack := { ekRec := decide (tReq + 1 ∈ localAck.ekRec)
                     ctRec := decide (tReq ∈ localAck.ctRec) }
  let ρ : Message Sym := ⟨ch?, tRes, tReq, sendingEpoch, ack, bit?⟩
  let st' : State Par EK DK CT Sym :=
    { res := ⟨tRes, ekPeer, ct, ich⟩
      req := ⟨tReq, dk, ek, receivedChunks, updated⟩
      ack := localAck, par := st.par }
  return some (key?, ρ, sendingEpoch, st', ⟨rKey?, rEnc?⟩)
-- ANCHOR_END: sendWith

-- ANCHOR: send
/-- Ordinary send for the selected party. Return `(I, ρ, sendingEpoch, st')` without coins. -/
def send (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  let out ← sendWith
    (fun par => do let keys ← role.keygen rkem par; pure (keys, ()))
    (fun par ek dk => do let result ← role.encaps rkem par ek dk; pure (result, ()))
    ecEk ecCt st
  return out.map fun (key?, ρ, sendingEpoch, st', _) => (key?, ρ, sendingEpoch, st')
-- ANCHOR_END: send

/-- A's ordinary send. -/
-- ANCHOR: sendA
def sendA (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) := send .A rkem ecEk ecCt st
-- ANCHOR_END: sendA

/-- B's ordinary send. -/
-- ANCHOR: sendB
def sendB (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) := send .B rkem ecEk ecCt st
-- ANCHOR_END: sendB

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

-- ANCHOR: recv
/-- Shared receive for A and B. An outdated message contributes only its acknowledgements.
The result is `(I, sendingEpoch, st')`, where `I` is `some (t, K)` on decapsulation and
`none` otherwise. Missing keys after ciphertext decoding reject the receive with an outer
`none`. The sending epoch comes from the message. -/
def recv (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) := do
  let mut ⟨tRes, ekPeer, ct, ich⟩ := st.res
  let mut ⟨tReq, dk, ek, receivedChunks, updated⟩ := st.req
  let ⟨ch?, peerRes, peerReq, sendingEpoch, ack, bit?⟩ := ρ
  let mut localAck := st.ack
  let mut key? : Option (ℕ × K) := none
  -- Incorporate the peer's acknowledgements.
  if ack.ctRec then
    localAck := { localAck with ctRec := insert peerReq localAck.ctRec }
  if ack.ekRec then
    localAck := { localAck with ekRec := insert (peerReq + 1) localAck.ekRec }
  -- An outdated message leaves both role states unchanged.
  if peerRes < tReq then
    return (none, sendingEpoch, { st with ack := localAck })
  -- First message of a new epoch.
  if peerRes > tReq then
    tReq := tReq + 2
  -- A message without a chunk skips decoding.
  if let some ch := ch? then
    -- The peer's public key for tReq + 1 has not yet been recovered.
    if (ekPeer (tReq + 1)).isNone ∧ bit? = some 0 then
      receivedChunks := insert ch receivedChunks
      if let some peerEk := ecEk.decode receivedChunks then
        receivedChunks := ∅
        ekPeer := Function.update ekPeer (tReq + 1) (some peerEk)
        localAck := { localAck with ekRec := insert (tReq + 1) localAck.ekRec }
    else if tReq ∉ localAck.ctRec ∧ bit? = some 1 then
      -- The peer's ciphertext for tReq has not yet been recovered.
      receivedChunks := insert ch receivedChunks
      if let some peerCt := ecCt.decode receivedChunks then
        receivedChunks := ∅
        localAck := { localAck with ctRec := insert tReq localAck.ctRec }
        let keyEpoch := tReq.toNat
        -- A missing key rejects the whole step, including the acknowledgement.
        let some localDk := dk.lookup tReq | none
        let some peerEk := ekPeer (tReq + 1) | none
        -- Update the peer's public key and erase the local secret key, preserving UP.
        let (key, updatedEk) := role.decaps rkem hDet st.par localDk peerCt peerEk
        key? := some (keyEpoch, key)
        ekPeer := Function.update ekPeer (tReq + 1) (some updatedEk)
        dk := dk.filter (fun p => p.1 != tReq)
  -- Delete fully delivered payloads.
  if tRes ∈ localAck.ctRec then
    ct := none
  if tRes + 1 ∈ localAck.ekRec then
    ek := none
  let st' : State Par EK DK CT Sym :=
    { res := ⟨tRes, ekPeer, ct, ich⟩
      req := ⟨tReq, dk, ek, receivedChunks, updated⟩
      ack := localAck, par := st.par }
  return (key?, sendingEpoch, st')
-- ANCHOR_END: recv

-- ANCHOR: recvA
/-- Process B's message at A. -/
def recvA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) (ρ : Message Sym) := recv .A rkem hDet ecEk ecCt st ρ
-- ANCHOR_END: recvA

-- ANCHOR: recvB
/-- Process A's message at B. -/
def recvB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) (ρ : Message Sym) := recv .B rkem hDet ecEk ecCt st ρ
-- ANCHOR_END: recvB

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
