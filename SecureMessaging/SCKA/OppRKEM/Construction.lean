/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Defs
public import SecureMessaging.SCKA.EpochTable
public import SecureMessaging.RKEM.Defs
public import SecureMessaging.ErasureCode.Defs

/-!
# Opp-RKEM-CKA

`oppRkemCKA.scheme` implements [Opp-RKEM-CKA, Fig. 19](https://eprint.iacr.org/2025/2267.pdf).
It uses a ratcheting KEM with deterministic decapsulation and a randomness leakage interface.
Two erasure codes encode public keys and ciphertexts over a common alphabet.

## Ratcheting KEM

For a party `P` with peer `Q`, the algorithms of the ratcheting KEM (`RKEMScheme`) are:

* `RSetup(1^λ) → par`: samples the public parameter.
* `RKeyGen-P(par) → (ek_P, dk_P)`: samples a fresh key pair of `P`.
* `RKeyGen-P(par, updated) → (ek̂_P, dk̂_P)`: samples an updated key pair of `P`.
* `REnc-P(ek_Q, dk_P) → (ct_P, K, dk̂_P)`: encapsulates to `Q` and updates `P`'s secret key.
* `RDec-Q(dk_Q, ct_P, ek_P) → (K, ek̂_P)`: decapsulates and updates `P`'s public key.

`REnc-P` and `RDec-Q` also take `par`, which the pseudocode leaves implicit. `RDec-Q` is
deterministic (`DeterministicDecaps`), and `RKeyGen-P-rleak` and `REnc-P-rleak` also return their
coins (`RandLeak`).

## Roles

Parties A and B derive one key per epoch. In each epoch, the *responder* encapsulates and the
*requester* decapsulates:

```text
epoch        1   2   3   4   …
responder    A   B   A   B
requester    B   A   B   A
```

## Key updates in epoch `t`

Let `P` be the responder and `Q` the requester, and let `(ek̂_Q, dk̂_Q)` be the updated key pair
of `Q`.

```text
    responder P                                     requester Q
    ───────────                                     ───────────
1.  (ek_P, dk_P) ←$ RKeyGen-P(par)
                      ────── ek_P in chunks ──────▶
2.  (ct_P, K, dk̂_P) ←$ REnc-P(ek̂_Q, dk_P)
    output (t, K)
                      ────── ct_P in chunks ──────▶
3.                                                  (K, ek̂_P) ← RDec-Q(dk̂_Q, ct_P, ek_P)
                                                    output (t, K), erase dk̂_Q
```

Epoch `t + 1` uses the updated pair `(ek̂_P, dk̂_P)`, as epoch `t` uses `(ek̂_Q, dk̂_Q)`.
`initKeyGen` samples the pair `(ek̂_B, dk̂_B)` for epoch 1.

## Chunks and acknowledgements

Each message carries at most one chunk of its sender's public key or ciphertext. It also
acknowledges the peer's public key and ciphertext once its sender has decoded them. `P` sends
chunks of `ek_P` until `Q` acknowledges it. `P` then waits for `ek̂_Q`, encapsulates, and sends
chunks of `ct_P` until `Q` acknowledges it.

A party can send its next public key while receiving the preceding ciphertext, so it keeps
one epoch counter per role. Each advances by two.

Both parties run the same procedures, selected by a `Role`: `send`, `sendRleak` and `recv`.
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

-- ANCHOR: role_keygenRleak
/-- Fresh key generation for the selected party, also returning its coins. -/
def Role.keygenRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → m ((EK × DK) × leak.KeygenRand) :=
  match role with
  | .A => leak.rkeygenAFreshRleak
  | .B => leak.rkeygenBFreshRleak
-- ANCHOR_END: role_keygenRleak

-- ANCHOR: role_encapsRleak
/-- Encapsulation for the selected party, also returning its coins. -/
def Role.encapsRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → EK → DK → m ((CT × K × DK) × leak.EncRand) :=
  match role with
  | .A => leak.rencARleak
  | .B => leak.rencBRleak
-- ANCHOR_END: role_encapsRleak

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
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  pure (par, ekBHat, dkBHat)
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
  let (par, ekBHat, dkBHat) := ik
  let ack : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  match role with
  | .A =>
    -- A encapsulates in epoch 1 using B's updated public key.
    let ekPeer := Function.update (fun _ : ℤ => none) 1 (some ekBHat)
    { res := ⟨-1, ekPeer, none, 0⟩
      req := ⟨0, [], none, ∅, ∅⟩
      ack, par }
  | .B =>
    -- B decapsulates in epoch 1 with UP[1] = 1.
    { res := ⟨0, fun _ => none, none, 0⟩
      req := ⟨-1, [(1, dkBHat)], none, ∅, {1}⟩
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
/-- The positive epochs in `S`, as natural numbers. -/
def positiveEpochs (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun t => 0 < t).image Int.toNat

/-- Corruption exposes the epoch `t` of each stored secret key and, for a fresh key,
also the encapsulation epoch `t - 1`. Only positive epochs count. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset
  let fresh := stored.filter fun t => t ∉ st.req.updated
  positiveEpochs (stored ∪ fresh.image (fun t => t - 1))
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
  simp only [vuln, positiveEpochs, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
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
/-- A leaking send exposes the positive epochs in `{t, t + 1}` if it generates a key pair
or encapsulates, and none otherwise. Here `t` is the responder epoch counter after the send. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then positiveEpochs {t, t + 1} else ∅
-- ANCHOR_END: vulnRleak

/-- Exposure from state corruption and send randomness for either party. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

end Exposure

/-! ## Send and receive

Each successful step returns the new state and a local output `I`, either an epoch key
`(t, K)` or `⊥`. A missing required key rejects the step.

`send`, `sendRleak` and `recv` follow the pseudocode line by line, with one mutable variable per
component of the state, named as in Figure 19. In Lean, `⊥` is `none`, a present value `v` is
`some v`, and the bits 0 and 1 of `UP` and `ACK` are `false` and `true`. Where a line differs
further, a comment in backticks gives its pseudocode form. -/

-- ANCHOR: sendingHorizon
/-- Greatest nonnegative `t` with ciphertexts `t - 1` and `t` acknowledged, or zero by default. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat
-- ANCHOR_END: sendingHorizon

/-! ### Tables

`P` keeps four epoch tables (`EpochTable`): `T[t]` reads slot `t` and `T[t] := v` writes it.

* The peer's public keys `EK_Q`: `EK_Q[t]` is `Q`'s public key for epoch `t`, or `⊥` (`ekPeer`).
* The party's secret keys `DK_P`: `DK_P[t]` is `P`'s secret key for epoch `t`, or `⊥` (`dk`).
* The update bits `UP`: `UP[t]` is 1 iff `P`'s secret key for epoch `t` was updated (`updated`).
* The acknowledgements `ACK`: `ACK[t] = (ek-rec, ct-rec)` flags the delivered payloads of epoch `t`.
-/

open scoped EpochTable

/-- `ACK[t] = (ek-rec, ct-rec)` reads slot `t` of both flags. -/
scoped instance : GetElem Acknowledgements ℤ Ack (fun _ _ => True) :=
  ⟨fun ACK t _ => ⟨ACK.ekRec[t], ACK.ctRec[t]⟩⟩

/-- `ACK[t]` tests membership of `t` in both sets of acknowledged epochs. -/
@[simp] theorem Acknowledgements.getElem_eq (ACK : Acknowledgements) (t : ℤ) :
    ACK[t] = ⟨decide (t ∈ ACK.ekRec), decide (t ∈ ACK.ctRec)⟩ := rfl

/-- `Send-P(st_P)` for party `P` with peer `Q`. -/
-- ANCHOR: send
def send (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let mut (I, b, ch) : Option (ℕ × K) × Option Bit × Option (ℕ × Sym) := (none, none, none)
  -- Advance once Q has acknowledged both payloads.
  if ek_P = none ∧ ACK[tRes].ctRec ∧ ACK[tRes + 1].ekRec then
    tRes := tRes + 2
    i_ch := 0
    let (ek, dk_P) ← role.keygen rkem par         -- `(ek_P, dk_P) ←$ RKeyGen-P(par)`
    ek_P := some ek
    DK_P[tRes + 1] := some dk_P
    UP[tRes + 1] := false
  -- Send one chunk of the first unacknowledged payload.
  if ¬ACK[tRes + 1].ekRec then                    -- awaiting Q's acknowledgement of ek_P
    let some ek := ek_P | return none             -- `if ek_P = ⊥ then return ⊥`
    i_ch := i_ch + 1
    b := some 0
    ch := some (ecEk.encode ek i_ch)              -- `ch ← Encode(ek_P, i_ch)`
  else if ¬ACK[tRes].ctRec then                   -- awaiting Q's acknowledgement of ct_P
    -- Encapsulate once and update the secret key.
    if ct_P = none ∧ ACK[tRes].ekRec ∧ ACK[tRes - 1].ctRec then
      i_ch := 0
      let t_I := tRes.toNat                       -- `t_I ← max(0, tRes)`
      let (some ek, some dk) := (EK_Q[tRes], DK_P[tRes + 1])
        | return none                             -- `if ek = ⊥ ∨ dk = ⊥ then return ⊥`
      let (ct, k, dkHat) ← role.encaps rkem par ek dk  -- `(ct_P, K, dk̂) ←$ REnc-P(ek, dk)`
      ct_P := some ct
      I := some (t_I, k)
      DK_P[tRes + 1] := some dkHat
      UP[tRes + 1] := true
    -- Advance the counter and select the ciphertext even while waiting to encapsulate.
    i_ch := i_ch + 1
    b := some 1
    if let some ct := ct_P then                   -- `if ct_P ≠ ⊥ then ch ← Encode(ct_P, i_ch)`
      ch := some (ecCt.encode ct i_ch)
  -- Every message carries the sending epoch and both acknowledgements.
  let t_snd := ACK.sendingHorizon  -- `max({0} ∪ {t ≥ 0 | ACK[t - 1].ct-rec ∧ ACK[t].ct-rec})`
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st')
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

/-- `Send-P-rleak(st_P)` for party `P` with peer `Q`: `send` with `RKeyGen-P-rleak` and
`REnc-P-rleak` in place of `RKeyGen-P` and `REnc-P`. It also returns their coins `(r_K, r_E)`. -/
-- ANCHOR: sendRleak
def sendRleak (role : Role) (rkem : RKEMScheme m Par EK DK CT K) (leak : rkem.RandLeak)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand leak.KeygenRand leak.EncRand)) := do
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let mut (I, b, ch) : Option (ℕ × K) × Option Bit × Option (ℕ × Sym) := (none, none, none)
  -- The coins of key generation and encapsulation, `⊥` for an algorithm that does not run.
  let mut (r_K, r_E) : Option leak.KeygenRand × Option leak.EncRand := (none, none)
  -- Advance once Q has acknowledged both payloads.
  if ek_P = none ∧ ACK[tRes].ctRec ∧ ACK[tRes + 1].ekRec then
    tRes := tRes + 2
    i_ch := 0
    -- `((ek_P, dk_P), r_K) ←$ RKeyGen-P-rleak(par)`
    let ((ek, dk_P), r) ← role.keygenRleak leak par
    (ek_P, r_K) := (some ek, some r)
    DK_P[tRes + 1] := some dk_P
    UP[tRes + 1] := false
  -- Send one chunk of the first unacknowledged payload.
  if ¬ACK[tRes + 1].ekRec then                    -- awaiting Q's acknowledgement of ek_P
    let some ek := ek_P | return none             -- `if ek_P = ⊥ then return ⊥`
    i_ch := i_ch + 1
    b := some 0
    ch := some (ecEk.encode ek i_ch)              -- `ch ← Encode(ek_P, i_ch)`
  else if ¬ACK[tRes].ctRec then                   -- awaiting Q's acknowledgement of ct_P
    -- Encapsulate once and update the secret key.
    if ct_P = none ∧ ACK[tRes].ekRec ∧ ACK[tRes - 1].ctRec then
      i_ch := 0
      let t_I := tRes.toNat                       -- `t_I ← max(0, tRes)`
      let (some ek, some dk) := (EK_Q[tRes], DK_P[tRes + 1])
        | return none                             -- `if ek = ⊥ ∨ dk = ⊥ then return ⊥`
      -- `((ct_P, K, dk̂), r_E) ←$ REnc-P-rleak(ek, dk)`
      let ((ct, k, dkHat), r) ← role.encapsRleak leak par ek dk
      (ct_P, r_E) := (some ct, some r)
      I := some (t_I, k)
      DK_P[tRes + 1] := some dkHat
      UP[tRes + 1] := true
    -- Advance the counter and select the ciphertext even while waiting to encapsulate.
    i_ch := i_ch + 1
    b := some 1
    if let some ct := ct_P then                   -- `if ct_P ≠ ⊥ then ch ← Encode(ct_P, i_ch)`
      ch := some (ecCt.encode ct i_ch)
  -- Every message carries the sending epoch and both acknowledgements.
  let t_snd := ACK.sendingHorizon  -- `max({0} ∪ {t ≥ 0 | ACK[t - 1].ct-rec ∧ ACK[t].ct-rec})`
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st', ⟨r_K, r_E⟩)
-- ANCHOR_END: sendRleak

/-- `Send-A-rleak` also returns A's key generation and encapsulation coins. -/
-- ANCHOR: sendArleak
def sendArleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :=
  sendRleak .A rkem leak ecEk ecCt st
-- ANCHOR_END: sendArleak

/-- `Send-B-rleak` also returns B's key generation and encapsulation coins. -/
-- ANCHOR: sendBrleak
def sendBrleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :=
  sendRleak .B rkem leak ecEk ecCt st
-- ANCHOR_END: sendBrleak

/-- `Rec-P(st_P, ρ)` processes a message from peer `Q`. The reported epoch is the sending
epoch in `ρ` (Figure 19 correction). -/
-- ANCHOR: recv
def recv (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) := do
  -- Parse the state and the message. `tRes_Q` and `tReq_Q` are Q's epoch counters.
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let ⟨ch, tRes_Q, tReq_Q, t_snd, ack, b⟩ := ρ
  let mut I : Option (ℕ × K) := none
  -- Incorporate Q's acknowledgements: of P's ciphertext of epoch `tReq_Q` and of P's public key
  -- for epoch `tReq_Q + 1`.
  if ack.ctRec then ACK[tReq_Q].ctRec := true
  if ack.ekRec then ACK[tReq_Q + 1].ekRec := true
  -- Compare Q's responder epoch with P's requester epoch. An outdated message leaves both role
  -- states unchanged.
  if tRes_Q < tReq then
    return (none, t_snd, ⟨st_res, st_req, ACK, par⟩)
  else if tRes_Q > tReq then                      -- first message of a new epoch
    tReq := tReq + 2
  -- Add the chunk to `L_ch` and try to decode. A message without a chunk skips decoding.
  -- `b = 0`: a chunk of Q's public key for epoch `tReq + 1`.
  if EK_Q[tReq + 1] = none ∧ b = some 0 ∧ ch ≠ none then      -- ek_Q not yet recovered
    L_ch := L_ch ∪ ch.toFinset                    -- `L_ch ← L_ch ∪ {ch}`
    if let some ek_Q := ecEk.decode L_ch then     -- `ek_Q ← Decode(L_ch); if ek_Q ≠ ⊥ then`
      -- The public key is complete: store and acknowledge it.
      L_ch := ∅
      EK_Q[tReq + 1] := some ek_Q
      ACK[tReq + 1].ekRec := true
  -- `b = 1`: a chunk of Q's ciphertext of epoch `tReq`.
  else if ¬ACK[tReq].ctRec ∧ b = some 1 ∧ ch ≠ none then      -- ct_Q not yet recovered
    L_ch := L_ch ∪ ch.toFinset                    -- `L_ch ← L_ch ∪ {ch}`
    if let some ct_Q := ecCt.decode L_ch then     -- `ct_Q ← Decode(L_ch); if ct_Q ≠ ⊥ then`
      -- The ciphertext is complete: acknowledge it and decapsulate. The key is that of `tReq`.
      L_ch := ∅
      ACK[tReq].ctRec := true
      let t_I := tReq.toNat                       -- `t_I ← max(0, tReq)`
      -- A missing key rejects the whole step, including the acknowledgement.
      let (some dk, some ek) := (DK_P[tReq], EK_Q[tReq + 1])
        | none                                    -- `if dk = ⊥ ∨ ek = ⊥ then return ⊥`
      -- Update Q's public key and erase P's secret key, preserving UP.
      let (k, ekHat) := role.decaps rkem hDet par dk ct_Q ek  -- `(K, ek̂) ← RDec-P(dk, ct_Q, ek)`
      I := some (t_I, k)
      EK_Q[tReq + 1] := some ekHat
      DK_P[tReq] := none
  -- Delete fully delivered payloads.
  if ACK[tRes].ctRec then ct_P := none
  if ACK[tRes + 1].ekRec then ek_P := none
  -- Return the output, Q's sending epoch from `ρ` and the new state.
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return (I, t_snd, st')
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
