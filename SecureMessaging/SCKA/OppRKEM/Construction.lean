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
Two erasure codes encode encapsulation keys and ciphertexts over a common alphabet.

## Ratcheting KEM

For a party `P` with peer `Q`, the algorithms of the ratcheting KEM (`RKEMScheme`) are:

* `RSetup(1^λ) → par`: samples the shared public parameter.
* `RKeyGen-P(par) → (ek_P, dk_P)`: samples `P`'s *fresh key pair*, with encapsulation key `ek_P`
  and decapsulation key `dk_P`.
* `RKeyGen-P(par, updated) → (ek̂_P, dk̂_P)`: samples `P`'s *updated key pair*.
* `REnc-P(ek_Q, dk_P) → (ct_P, K, dk̂_P)`: encapsulates a shared key `K` for `Q` and updates `P`'s
  decapsulation key.
* `RDec-Q(dk_Q, ct_P, ek_P) → (K, ek̂_P)`: decapsulates `ct_P` to recover `K` and updates `P`'s
  encapsulation key.

Encapsulation and decapsulation take `par` implicitly. As in Figure 19, `ct_P` is the ciphertext
sent by `P`, which `RKEMScheme` names `ct_Q` after its receiver. `RDec-Q` is deterministic
(`DeterministicDecaps`), and `RKeyGen-P-rleak` and `REnc-P-rleak` also return their coins
(`RandLeak`).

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

## Messages

A party `P` with peer `Q` can send its next encapsulation key while receiving the preceding
ciphertext, so it keeps one epoch counter per role, each advancing by two. It sends `ek_P` and
`ct_P` as the responder of epoch `tRes`, and receives `ek_Q` and `ct_Q` as the requester of epoch
`tReq`.

A message of `P` is `ρ = (ch, tRes, tReq, t_snd, ack, b)` (`Message`):

* The payload selector `b`: 0 for `ek_P`, then 1 for `ct_P`, each sent until `Q` acknowledges it.
* The chunk `ch`: one chunk of the selected payload, or `⊥` while `P` waits to encapsulate.
* The acknowledgements `ack = (ek-rec, ct-rec)`: whether `P` has decoded `ek_Q`, resp. `ct_Q`.
* The sending epoch `t_snd`: the greatest `t` such that the ciphertexts of epochs `t - 1` and
  `t` are each decoded by `P` or acknowledged by `Q`.

Both parties run the same procedures, selected by a `Role`: `send`, `sendRleak` and `recv`.

The exposure policy `exposure` of the SCKA security game gives the epochs exposed by the
corruption of a party state (`vuln`) and by a leaking send from it (`vulnRleak`).

## Differences from Figure 19

* **Initial key (correction).** `initB` sets `UP[1] = 1` because B's initial key is already updated.
* **Receiving epoch (correction).** `recv` returns the sender's epoch `t_snd` from the message.
* **No chunk (completion).** While waiting to encapsulate, `send` and `sendRleak` set `b = 1` and
  `ch = ⊥`. Then `recv` processes acknowledgements but skips chunk collection and decoding.
* **Missing keys (explicit checks).** `send` and `sendRleak` return `⊥` if a key needed for encoding
  or encapsulation is absent. `recv` returns `⊥` if a key needed for decapsulation is absent.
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

-- ANCHOR: message
/-- Acknowledgements sent by a party at requester epoch `tReq`. -/
structure Ack where
  /-- Receipt of the peer's encapsulation key for `tReq + 1`. -/
  ekRec : Bool
  /-- Receipt of the peer's ciphertext for `tReq`. -/
  ctRec : Bool

/-- Payload selector `b`, zero for an encapsulation key and one for a ciphertext. -/
abbrev Bit := Fin 2

/-- Protocol message `ρ = (ch, tRes, tReq, t_snd, ack, b)`. -/
structure Message (Sym : Type) where
  /-- One indexed encapsulation-key or ciphertext chunk, if available. -/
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

/-! ## Party states

`P` keeps four epoch tables (`EpochTable`): `T[t]` reads slot `t` and `T[t] := v` writes it.

* The peer's encapsulation keys `EK_Q`: `EK_Q[t]` is `Q`'s key for epoch `t`, or `⊥` (`ekPeer`).
* The party's decapsulation keys `DK_P`: `DK_P[t]` is `P`'s key for epoch `t`, or `⊥` (`dk`).
* The update bits `UP`: `UP[t]` is 1 iff `P`'s key `DK_P[t]` was updated (`updated`).
* The acknowledgements `ACK`: `ACK[t] = (ek-rec, ct-rec)` flags the delivered payloads of epoch `t`.
-/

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
  /-- The peer's encapsulation keys indexed by epoch. -/
  ekPeer : ℤ → Option EK
  /-- Outgoing ciphertext awaiting the peer's acknowledgement. -/
  ct : Option CT
  /-- Outgoing chunk index. -/
  ich : ℕ

/-- Requester state `(tReq, DK_P, ek_P, L_ch, UP)` of party `P`. -/
structure RequesterState (EK DK Sym : Type) where
  /-- Incoming ciphertext epoch counter. Tracks the peer's responder epoch. -/
  reqEpoch : ℤ
  /-- The party's own decapsulation keys indexed by epoch. -/
  dk : List (ℤ × DK)
  /-- Fresh encapsulation key awaiting the peer's acknowledgement. -/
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
  /-- Local acknowledgements for encapsulation keys and ciphertexts. -/
  ack : Acknowledgements
  /-- Public parameter shared by both parties. -/
  par : Par
-- ANCHOR_END: state

open scoped EpochTable

/-- `ACK[t] = (ek-rec, ct-rec)` reads slot `t` of both flags. -/
scoped instance : GetElem Acknowledgements ℤ Ack (fun _ _ => True) :=
  ⟨fun ACK t _ => ⟨ACK.ekRec[t], ACK.ctRec[t]⟩⟩

/-- A's local state space. -/
abbrev StA := State
/-- B's local state space. -/
abbrev StB := State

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

/-- `I_CKA = (par, ek̂_B, dk̂_B)`, the public parameter and B's updated key pair for epoch 1. -/
abbrev InitKey (Par EK DK : Type) := Par × EK × DK

/-- `Init-KeyGen(1^λ) → I_CKA`. Sample `par` and B's updated key pair `(ek̂_B, dk̂_B)`. -/
-- ANCHOR: initKeyGen
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  pure (par, ekBHat, dkBHat)
-- ANCHOR_END: initKeyGen

/-- `Init-A(I_CKA) → st_A`. A starts as the responder in epoch 1 with `EK_B[1] = ek̂_B`. -/
-- ANCHOR: initA
def initA (ik : InitKey Par EK DK) : StA Par EK DK CT Sym :=
  let (par, ekBHat, _) := ik
  let ACK : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  let EK_B : ℤ → Option EK := Function.update (fun _ => none) 1 (some ekBHat)
  let st_res : ResponderState EK CT := ⟨-1, EK_B, none, 0⟩
  let st_req : RequesterState EK DK Sym := ⟨0, [], none, ∅, ∅⟩
  ⟨st_res, st_req, ACK, par⟩
-- ANCHOR_END: initA

/-- `Init-B(I_CKA) → st_B`. B starts as the requester in epoch 1 with `DK_B[1] = dk̂_B`.
The key is already updated, so `UP[1] = 1` (Figure 19 correction). -/
-- ANCHOR: initB
def initB (ik : InitKey Par EK DK) : StB Par EK DK CT Sym :=
  let (par, _, dkBHat) := ik
  let ACK : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  let DK_B : List (ℤ × DK) := [(1, dkBHat)]
  let UP : Finset ℤ := {1}
  let st_res : ResponderState EK CT := ⟨0, fun _ => none, none, 0⟩
  let st_req : RequesterState EK DK Sym := ⟨-1, DK_B, none, ∅, UP⟩
  ⟨st_res, st_req, ACK, par⟩
-- ANCHOR_END: initB

/-! ## Send and receive

On success, each procedure returns the new state `st'` and output `I ∈ (ℕ × K) ∪ {⊥}`.
On failure, it returns `⊥`. -/

/-- `Send-P(st_P) → (I, ρ, t_snd, st')`. `P` sends `ρ` to `Q` at sending epoch `t_snd`. -/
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
    -- Encapsulate once and update the decapsulation key.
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
  -- `t_snd ← max({0} ∪ {t | ACK[t].ct-rec ∧ ACK[t - 1].ct-rec})`
  let t_snd := (ACK.ctRec.filter fun t => t - 1 ∈ ACK.ctRec).sup Int.toNat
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

/-- Coins `(r_K, r_E)` returned by a leaking send, with `none` for a skipped operation. -/
structure SendRand (KeygenRand EncRand : Type) where
  /-- Fresh key generation coins `r_K`. -/
  keygenRand : Option KeygenRand
  /-- Encapsulation coins `r_E`. -/
  encapsRand : Option EncRand

/-- `Send-P-rleak(st_P) → (I, ρ, t_snd, st', (r_K, r_E))`. `P` also returns the coins used for
key generation and encapsulation, respectively, with `⊥` for each skipped operation. -/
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
    -- Encapsulate once and update the decapsulation key.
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
  -- `t_snd ← max({0} ∪ {t | ACK[t].ct-rec ∧ ACK[t - 1].ct-rec})`
  let t_snd := (ACK.ctRec.filter fun t => t - 1 ∈ ACK.ctRec).sup Int.toNat
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st', ⟨r_K, r_E⟩)
-- ANCHOR_END: sendRleak

/-- Discarding the coins returned by `sendRleak` gives `send`. -/
-- ANCHOR: send_eq_map_sendRleak
theorem send_eq_map_sendRleak [LawfulMonad m] (role : Role)
    (rkem : RKEMScheme m Par EK DK CT K) (leak : rkem.RandLeak)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    send role rkem ecEk ecCt st =
      Option.map (fun (I, ρ, t_snd, st', _) => (I, ρ, t_snd, st')) <$>
        sendRleak role rkem leak ecEk ecCt st
-- ANCHOR_END: send_eq_map_sendRleak
    := by
  cases role <;>
    simp only [send, sendRleak, Role.keygen, Role.encaps, Role.keygenRleak, Role.encapsRleak,
      ← leak.rkeygenAFresh_fst, ← leak.rkeygenBFresh_fst, ← leak.rencA_fst, ← leak.rencB_fst,
      map_eq_pure_bind, bind_assoc, pure_bind]
  all_goals
    repeat' first | rfl | simp only [bind_assoc, pure_bind] | (apply bind_congr; intro) | split
    all_goals grind only [= Option.map_some]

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

/-- `Rec-P(st_P, ρ) → (I, t_snd, st')`. As in [SCKA, §4.3], `P` returns `Q`'s sending epoch
from `ρ` to satisfy the matching-epoch condition `t_rcv = t_snd` [SCKA, Appendix B.1].

If both parties send once before delivery, A reports epoch 0. When B receives A's message,
its counters are `(tRes, tReq) = (2, 1)`, so Figure 19 (Rec-B, line 34) gives
`max(2, 1) - 1 = 1 ≠ 0`. -/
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
  -- Incorporate Q's acknowledgements: of P's ciphertext of epoch `tReq_Q` and of P's
  -- encapsulation key for epoch `tReq_Q + 1`.
  if ack.ctRec then ACK[tReq_Q].ctRec := true
  if ack.ekRec then ACK[tReq_Q + 1].ekRec := true
  -- Compare Q's responder epoch with P's requester epoch. An outdated message leaves both role
  -- states unchanged.
  if tRes_Q < tReq then
    return (none, t_snd, ⟨st_res, st_req, ACK, par⟩)
  else if tRes_Q > tReq then                      -- first message of a new epoch
    tReq := tReq + 2
  -- Add the chunk to `L_ch` and try to decode. A message without a chunk skips decoding.
  -- `b = 0`: a chunk of Q's encapsulation key for epoch `tReq + 1`.
  if EK_Q[tReq + 1] = none ∧ b = some 0 ∧ ch ≠ none then      -- ek_Q not yet recovered
    L_ch := L_ch ∪ ch.toFinset                    -- `L_ch ← L_ch ∪ {ch}`
    if let some ek_Q := ecEk.decode L_ch then     -- `ek_Q ← Decode(L_ch); if ek_Q ≠ ⊥ then`
      -- The encapsulation key is complete: store and acknowledge it.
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
      -- Update Q's encapsulation key and erase P's decapsulation key, preserving UP.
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
  initA := fun ik => pure (initA ik)
  initB := fun ik => pure (initB ik)
  sendA := sendA rkem ecEk ecCt
  sendB := sendB rkem ecEk ecCt
  sendArleak := sendArleak rkem ecEk ecCt leak
  sendBrleak := sendBrleak rkem ecEk ecCt leak
  recvA := recvA rkem hDet ecEk ecCt
  recvB := recvB rkem hDet ecEk ecCt
-- ANCHOR_END: scheme

/-! ## Vulnerable epochs

The SCKA security game uses two functions to identify the epochs exposed by a state corruption
(`vuln`) or a leaking send (`vulnRleak`). It rejects any query that would make an epoch both
exposed and challenged. -/

-- ANCHOR: vuln
/-- The positive epochs in `S`, as natural numbers. -/
def positiveEpochs (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun t => 0 < t).image Int.toNat

/-- Each stored decapsulation key exposes its epoch `t`. For `t > 1`, it also exposes
the previous epoch `t - 1` until encapsulation updates the key. Only positive epochs count. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset           -- `{t | DK_P[t] ≠ ⊥}`
  let fresh := stored.filter fun t => t ∉ st.req.updated    -- `{t | DK_P[t] ≠ ⊥ ∧ UP[t] = 0}`
  positiveEpochs (stored ∪ fresh.image (fun t => t - 1))
-- ANCHOR_END: vuln

/-- Epochs exposed by corrupting A. -/
def vulnA (st : StA Par EK DK CT Sym) : Finset ℕ := vuln st

/-- Epochs exposed by corrupting B. -/
def vulnB (st : StB Par EK DK CT Sym) : Finset ℕ := vuln st

section Exposure

variable {RKey REnc : Type}

-- ANCHOR: vulnRleak
/-- Let `t` be the responder epoch after the send. A leaking send exposes the positive epochs
in `{t, t + 1}` if it generates a key pair or encapsulates, and none otherwise. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then positiveEpochs {t, t + 1} else ∅
-- ANCHOR_END: vulnRleak

/-- Exposure from state corruption and send randomness for either party. -/
def exposure : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym) (SendRand RKey REnc) where
  corrupt := vuln
  rleak := vulnRleak

end Exposure

end Construction
end oppRkemCKA
