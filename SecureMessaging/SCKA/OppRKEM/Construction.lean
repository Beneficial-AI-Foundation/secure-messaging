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

`oppRkemCKA.scheme` implements [Opp-RKEM-CKA, Fig. 19](https://eprint.iacr.org/2025/2267.pdf).
It uses a ratcheting KEM with deterministic decapsulation and a randomness leakage interface.
Two erasure codes encode public keys and ciphertexts over a common alphabet.

## Party states

The responder encapsulates and the requester decapsulates. A is the responder in odd epochs
and B in even epochs. A party can send its next public key while receiving the preceding
ciphertext, so it keeps one epoch counter per role. Each advances by two.

## Key updates in epoch `t`

1. The responder generates a fresh key pair for `t + 1` and sends the public key in chunks.
2. The responder waits for the acknowledgement and the requester's updated public key for
   `t`. It then encapsulates, updating its secret key for `t + 1`, and sends the ciphertext
   in chunks.
3. The requester decapsulates, derives the matching public key for `t + 1` and erases its
   secret key for `t`.

Both parties use `sendWith` and `recv`. The pseudocode follows `RKEMScheme` and leaves
`par` implicit in encapsulation and decapsulation.
-/

@[expose] public section

namespace oppRkemCKA

universe u

/-- Party A or B in the shared algorithms. -/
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
/-- Acknowledgements sent by a party at requester epoch `tReq`. -/
structure Ack where
  /-- Receipt of the peer's public key for `tReq + 1`. -/
  ekRec : Bool
  /-- Receipt of the peer's ciphertext for `tReq`. -/
  ctRec : Bool

/-- Payload selector `b`, zero for a public key and one for a ciphertext. -/
abbrev Bit := Fin 2

/-- Protocol message `ρ = (ch, tRes, tReq, t_snd, ack, b)`. -/
structure Message (Sym : Type) where
  /-- One indexed public-key or ciphertext chunk, if available. -/
  ch : Option (ℕ × Sym)
  /-- Sender's responder epoch counter. -/
  tRes : ℤ
  /-- Sender's requester epoch counter. -/
  tReq : ℤ
  /-- The sending epoch reported to the SCKA game. -/
  sendingEpoch : ℕ
  /-- The sender's two acknowledgement flags. -/
  ack : Ack
  /-- Payload selector `b`. While waiting to encapsulate, `b = 1` and `ch = ⊥`. -/
  bit : Option Bit
-- ANCHOR_END: message

-- ANCHOR: state
/-- Local table `ACK` of payloads decoded by this party or acknowledged by its peer. -/
structure Acknowledgements where
  /-- Epochs `t` with `ACK[t].ek-rec = 1`. -/
  ekRec : Finset ℤ
  /-- Epochs `t` with `ACK[t].ct-rec = 1`. -/
  ctRec : Finset ℤ

/-- Responder state `(tRes, EK_Q, ct_P, i_ch)` of party `P` with peer `Q`. -/
structure ResponderState (EK CT : Type) where
  /-- Outgoing ciphertext epoch counter. Advances at key generation. -/
  resEpoch : ℤ
  /-- The peer's public keys indexed by epoch. -/
  ekPeer : ℤ → Option EK
  /-- Outgoing ciphertext awaiting the peer's acknowledgement. -/
  ct : Option CT
  /-- Outgoing chunk index. -/
  ich : ℕ

/-- Requester state `(tReq, DK_P, ek_P, L_ch, UP)` of party `P`. -/
structure RequesterState (EK DK Sym : Type) where
  /-- Incoming ciphertext epoch counter. Tracks the peer's responder epoch. -/
  reqEpoch : ℤ
  /-- The party's own secret keys indexed by epoch. -/
  dk : List (ℤ × DK)
  /-- Fresh public key awaiting the peer's acknowledgement. -/
  ek : Option EK
  /-- Indexed chunks collected from the peer. -/
  receivedChunks : Finset (ℕ × Sym)
  /-- Slots `t` with `UP[t] = 1`. Erasure leaves this flag unchanged. -/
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

/-- The public parameter and B's updated key pair for epoch 1. -/
abbrev InitKey (Par EK DK : Type) := Par × EK × DK

/-- Coins `(r_K, r_E)` returned by a leaking send, with `none` for a skipped operation. -/
structure SendRand (KeygenRand EncRand : Type) where
  /-- Fresh key generation coins `r_K`. -/
  keygenRand : Option KeygenRand
  /-- Encapsulation coins `r_E`. -/
  encapsRand : Option EncRand

section Construction

variable {m : Type → Type u} [Monad m] {Par EK DK CT K Sym : Type}

/-! ## RKEM algorithms -/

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

/-! ## Initialization -/

/-- `Init-KeyGen(1^λ)` samples the public parameter and B's updated pair for epoch 1.

```text
par ←$ RSetup(1^λ)
(ek̂_B, dk̂_B) ←$ RKeyGen-B(par, updated)
return (par, ek̂_B, dk̂_B)
``` -/
-- ANCHOR: initKeyGen
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  pure (par, ekB, dkB)
-- ANCHOR_END: initKeyGen

/-- `Init-P(I_CKA)` for party `P` with peer `Q`. B's initial secret key is already updated,
so `UP[1] = 1` at B (Figure 19 correction).

```text
parse (par, ek̂_B, dk̂_B) ← I_CKA
for all t ∈ ℤ do
  (EK_Q[t], DK_P[t], UP[t]) ← (⊥, ⊥, 0)
  ACK[t] ← (0, 0)
ACK[-1].ct-rec ← 1
ACK[0] ← (1, 1)
ACK[1].ek-rec ← 1

if P = A then
  EK_B[1] ← ek̂_B
  (tRes, tReq) ← (-1, 0)
else
  (DK_B[1], UP[1]) ← (dk̂_B, 1)
  (tRes, tReq) ← (0, -1)

st_res ← (tRes, EK_Q, ⊥, 0)
st_req ← (tReq, DK_P, ⊥, ∅, UP)
return (st_res, st_req, ACK, par)
``` -/
-- ANCHOR: initialState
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

/-- `Init-P` from the shared initial key material. -/
def init (role : Role) (ik : InitKey Par EK DK) : m (State Par EK DK CT Sym) :=
  pure (initialState role ik)

/-- Initialize A as the responder in epoch 1. -/
def initA : InitKey Par EK DK → m (StA Par EK DK CT Sym) := init .A

/-- Initialize B as the requester in epoch 1. -/
def initB : InitKey Par EK DK → m (StB Par EK DK CT Sym) := init .B

/-! ## Secret-key slots and vulnerable epochs

The SCKA security game excludes exposed epochs from challenges. Only positive epochs count. -/

-- ANCHOR: slot_predicates
/-- Slot `t` holds the fresh secret key from key generation. -/
def State.Fresh (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∉ st.req.updated

/-- Slot `t` holds the updated secret key for decapsulation in epoch `t`. -/
def State.Updated (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∈ st.req.updated
-- ANCHOR_END: slot_predicates

-- ANCHOR: vuln
/-- Corruption exposes the epoch `t` of each stored secret key and, for a fresh key,
also the encapsulation epoch `t - 1`. Only positive epochs count. -/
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

/-- Epochs exposed by corrupting A. -/
def vulnA (st : StA Par EK DK CT Sym) : Finset ℕ := vuln st

/-- Epochs exposed by corrupting B. -/
def vulnB (st : StB Par EK DK CT Sym) : Finset ℕ := vuln st

section Exposure

variable {RKey REnc : Type}

-- ANCHOR: vulnRleak
/-- The positive epochs in `{t, t + 1}`. -/
def roundExposure (t : ℤ) : Finset ℕ :=
  (({t, t + 1} : Finset ℤ).filter fun j => 0 < j).image Int.toNat

/-- A leaking send exposes the positive epochs in `{t, t + 1}` if it generates a key pair
or encapsulates, and none otherwise. Here `t` is the responder epoch counter after the send. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then roundExposure t else ∅
-- ANCHOR_END: vulnRleak

/-- Exposure from state corruption and send randomness for either party. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

end Exposure

/-! ## Send and receive

Each successful step returns the new state and a local output `I`, either an epoch key
`(t, K)` or `⊥`. A missing required key rejects the step. -/

-- ANCHOR: send_helpers
/-- Greatest nonnegative `t` with ciphertexts `t - 1` and `t` acknowledged, or zero by default. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat

/-- Write `DK[t] ← dk`, replacing any previous key in slot `t`. -/
def setSecret (keys : List (ℤ × DK)) (t : ℤ) (dk : DK) : List (ℤ × DK) :=
  (t, dk) :: keys.filter (fun p => p.1 != t)
-- ANCHOR_END: send_helpers

/-- `Send-P-rleak(st_P)` for party `P` with peer `Q`. Ordinary `Send-P` uses `RKeyGen-P`
and `REnc-P` and omits the coins `(r_K, r_E)` from the result.

```text
parse (st_res, st_req, ACK, par) ← st_P
parse (tRes, EK_Q, ct_P, i_ch) ← st_res
parse (tReq, DK_P, ek_P, L_ch, UP) ← st_req
(I, b, ch) ← (⊥, ⊥, ⊥)
(r_K, r_E) ← (⊥, ⊥)

if ek_P = ⊥ ∧ ACK[tRes].ct-rec ∧ ACK[tRes + 1].ek-rec then
  tRes ← tRes + 2
  i_ch ← 0
  ((ek_P, dk_P), r_K) ←$ RKeyGen-P-rleak(par)
  (DK_P[tRes + 1], UP[tRes + 1]) ← (dk_P, 0)

if ¬ACK[tRes + 1].ek-rec then                 -- awaiting Q's acknowledgement of ek_P
  if ek_P = ⊥ then return ⊥
  i_ch ← i_ch + 1
  b ← 0
  ch ← Encode(ek_P, i_ch)
else if ¬ACK[tRes].ct-rec then               -- awaiting Q's acknowledgement of ct_P
  if ct_P = ⊥ ∧ ACK[tRes].ek-rec ∧ ACK[tRes - 1].ct-rec then
    i_ch ← 0
    t_I ← max(0, tRes)
    (ek, dk) ← (EK_Q[tRes], DK_P[tRes + 1])
    if ek = ⊥ ∨ dk = ⊥ then return ⊥
    ((ct_P, K, dk̂), r_E) ←$ REnc-P-rleak(ek, dk)
    I ← (t_I, K)
    (DK_P[tRes + 1], UP[tRes + 1]) ← (dk̂, 1)
  i_ch ← i_ch + 1
  b ← 1
  if ct_P ≠ ⊥ then ch ← Encode(ct_P, i_ch)

t_snd ← max({0} ∪ {t ≥ 0 | ACK[t - 1].ct-rec ∧ ACK[t].ct-rec})
ack ← (ACK[tReq + 1].ek-rec, ACK[tReq].ct-rec)
ρ ← (ch, tRes, tReq, t_snd, ack, b)

st_res ← (tRes, EK_Q, ct_P, i_ch)
st_req ← (tReq, DK_P, ek_P, L_ch, UP)
st' ← (st_res, st_req, ACK, par)
return (I, ρ, t_snd, st', (r_K, r_E))
``` -/
-- ANCHOR: sendWith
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

/-- `Send-P` uses `sendWith` and returns `(I, ρ, t_snd, st')`. -/
-- ANCHOR: send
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

/-- `Send-A-rleak` also returns A's key generation and encapsulation coins. -/
-- ANCHOR: sendArleak
def sendArleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :=
  sendWith leak.rkeygenAFreshRleak leak.rencARleak ecEk ecCt st
-- ANCHOR_END: sendArleak

/-- `Send-B-rleak` also returns B's key generation and encapsulation coins. -/
-- ANCHOR: sendBrleak
def sendBrleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :=
  sendWith leak.rkeygenBFreshRleak leak.rencBRleak ecEk ecCt st
-- ANCHOR_END: sendBrleak

/-- `Rec-P(st_P, ρ)` processes a message from peer `Q`. The reported epoch is the sending
epoch in `ρ` (Figure 19 correction).

```text
parse (st_res, st_req, ACK, par) ← st_P
parse (tRes, EK_Q, ct_P, i_ch) ← st_res
parse (tReq, DK_P, ek_P, L_ch, UP) ← st_req
parse (ch, tRes_Q, tReq_Q, t_snd, ack, b) ← ρ
I ← ⊥

-- Incorporate Q's acknowledgements
if ack.ct-rec then ACK[tReq_Q].ct-rec ← 1
if ack.ek-rec then ACK[tReq_Q + 1].ek-rec ← 1

if tRes_Q < tReq then                        -- outdated message
  return (⊥, t_snd, (st_res, st_req, ACK, par))
else if tRes_Q > tReq then                   -- first message of a new epoch
  tReq ← tReq + 2

if EK_Q[tReq + 1] = ⊥ ∧ b = 0 ∧ ch ≠ ⊥ then      -- ek_Q not yet recovered
  L_ch ← L_ch ∪ {ch}
  ek_Q ← Decode(L_ch)
  if ek_Q ≠ ⊥ then
    L_ch ← ∅
    EK_Q[tReq + 1] ← ek_Q
    ACK[tReq + 1].ek-rec ← 1
else if ¬ACK[tReq].ct-rec ∧ b = 1 ∧ ch ≠ ⊥ then  -- ct_Q not yet recovered
  L_ch ← L_ch ∪ {ch}
  ct_Q ← Decode(L_ch)
  if ct_Q ≠ ⊥ then
    L_ch ← ∅
    ACK[tReq].ct-rec ← 1
    t_I ← max(0, tReq)
    (dk, ek) ← (DK_P[tReq], EK_Q[tReq + 1])
    if dk = ⊥ ∨ ek = ⊥ then return ⊥
    (K, ek̂) ← RDec-P(dk, ct_Q, ek)
    I ← (t_I, K)
    EK_Q[tReq + 1] ← ek̂
    DK_P[tReq] ← ⊥

-- Delete fully delivered payloads
if ACK[tRes].ct-rec then ct_P ← ⊥
if ACK[tRes + 1].ek-rec then ek_P ← ⊥

st_res ← (tRes, EK_Q, ct_P, i_ch)
st_req ← (tReq, DK_P, ek_P, L_ch, UP)
st' ← (st_res, st_req, ACK, par)
return (I, t_snd, st')
``` -/
-- ANCHOR: recv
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
