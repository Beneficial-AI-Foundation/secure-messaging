/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Defs

/-!
# RKEM algorithms by party

## Definitions

* The type `Role` identifies a party `P ∈ {A, B}`. Its peer `P.peer` is the other party.
* The key generators `P.keygen` and `P.keygenUpdated` sample fresh and updated pairs.
* The algorithms `P.encaps` and `P.decapsM` perform encapsulation and decapsulation.
  For deterministic decapsulation, the function `P.decaps` gives the output directly.
* The leakage variants `P.keygenRleak` and `P.encapsRleak` also return the coins they use.

## Results

* For each party `P ∈ {A, B}`, `P.peer.peer = P` (`Role.peer_peer`).
* If decapsulation is deterministic, `P.decapsM` returns the value of `P.decaps` on the
  same inputs (`Role.decapsM_eq`).
-/

@[expose] public section

namespace RKEMScheme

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

/-- The peer of the peer is the party itself. -/
@[simp] theorem Role.peer_peer (role : Role) : role.peer.peer = role := by
  cases role <;> rfl

variable {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}

-- ANCHOR: role_keygen
/-- Fresh key generation for the selected party. -/
def Role.keygen (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAFresh
  | .B => rkem.rkeygenBFresh
-- ANCHOR_END: role_keygen

/-- Updated key generation for the selected party. -/
def Role.keygenUpdated (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAUpdated
  | .B => rkem.rkeygenBUpdated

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

/-- Decapsulation for the selected receiving party. -/
def Role.decapsM (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rdecA
  | .B => rkem.rdecB

-- ANCHOR: role_decaps
/-- Deterministic decapsulation for the selected receiving party. -/
def Role.decaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) :=
  match role with
  | .A => hDet.rdecADet
  | .B => hDet.rdecBDet
-- ANCHOR_END: role_decaps

/-- Decapsulation returns the value of deterministic decapsulation. -/
theorem Role.decapsM_eq (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (par : Par) (dk : DK) (ct : CT) (ek : EK) :
    role.decapsM rkem par dk ct ek = pure (role.decaps rkem hDet par dk ct ek) := by
  cases role
  · exact hDet.rdecA_eq par dk ct ek
  · exact hDet.rdecB_eq par dk ct ek

end RKEMScheme
