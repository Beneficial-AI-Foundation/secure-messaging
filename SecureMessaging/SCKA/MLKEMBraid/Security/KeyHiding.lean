/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Authenticator
public import VCVio.CryptoFoundations.PRG

/-!
# Key hiding of a ratcheted authenticator

Let `auth` be a ratcheted authenticator. For an
epoch `e`, an initial key `ik` and epoch keys `κ` and `u`, the oracle `hiddenAuth auth e ik κ u` of
the key-hiding game, with state `(e, ik, κ, u)`, takes an authenticator state `a` in place of that
of epoch `e - 1` and computes the authenticator state `aₑ` of `e`, `auth.init ik 1` if `e = 1` and
`auth.update a (e - 1) κ` otherwise. It gives the header tag and its verification at `e`, the
ciphertext tag and its verification at `e - 1`, and the update of `aₑ` at `e` with `u`.

Given an initial key `ik`, the experiment `authHideExpWithInitKey auth ik adv real` runs the two
stages of a key-hiding adversary `adv`. The first chooses an epoch `e` and an adversary state.
The second receives that state, the oracle for independent uniform keys `κ` and `u`, and a
challenge key. The challenge is `u` in the real experiment and an independent uniform key in the
ideal experiment. The adversary outputs a bit.

For an initial-key distribution specified by `sampleInitKey`, `authHideExp` draws
`ik ← sampleInitKey` and runs the experiment with that key. The advantage
`authHideAdvantage auth sampleInitKey adv` is the absolute difference in acceptance probability
between its real and ideal branches.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Braid

/-- The operations of an authenticator on a hidden state, as functions of a state `a`:
the header tag and its verification, the ciphertext tag and its verification, and the update. The
verifications accept honest tags. -/
structure HiddenAuth (AuthState Header Ciphertext Mac : Type) where
  /-- The header tag under the hidden state of `a`. -/
  macHeader : AuthState → Header → Mac
  /-- The header verification under the hidden state of `a`. -/
  verifyHeader : AuthState → Header → Mac → Bool
  /-- The ciphertext tag under the hidden state of `a`. -/
  macCiphertext : AuthState → Ciphertext → Mac
  /-- The ciphertext verification under the hidden state of `a`. -/
  verifyCiphertext : AuthState → Ciphertext → Mac → Bool
  /-- The update of the hidden state of `a`. -/
  next : AuthState → AuthState
  /-- Honest header tags verify. -/
  verifyHeader_correct : ∀ a h, verifyHeader a h (macHeader a h) = true
  /-- Honest ciphertext tags verify. -/
  verifyCiphertext_correct : ∀ a c, verifyCiphertext a c (macCiphertext a c) = true

/-- A two-stage key-hiding adversary for a ratcheted authenticator. -/
structure AuthHideAdversary (EpochKey AuthState Header Ciphertext Mac : Type) where
  /-- The adversary state passed from the first stage to the second. -/
  State : Type
  /-- Choose the challenge epoch and return the adversary state. -/
  context : ProbComp (ℕ × State)
  /-- Output a bit given the adversary state, the challenge key, and the oracle. -/
  guess : State → EpochKey → HiddenAuth AuthState Header Ciphertext Mac → ProbComp Bool

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-- The oracle of the key-hiding game, with state `(e, ik, κ, u)`: for an authenticator state `a` in
place of that of epoch `e - 1`, the operations of `auth` on the authenticator state `aₑ` of `e`, the
initial state of `ik` if `e = 1` and the update of `a` with `κ` otherwise; header tags and
verifications at `e`, ciphertext tags and verifications at `e - 1`, and the update of `aₑ` at `e`
keyed by `u`. -/
-- ANCHOR: hiddenAuth
def hiddenAuth (e : ℕ) (ik : InitKey) (κ u : EpochKey) :
    HiddenAuth AuthState Header Ciphertext Mac :=
  let aₑ := fun a => if e = 1 then auth.init ik 1 else auth.update a (e - 1) κ
  { macHeader := fun a => auth.macHeader (aₑ a) e
    verifyHeader := fun a => auth.verifyHeader (aₑ a) e
    macCiphertext := fun a => auth.macCiphertext (aₑ a) (e - 1)
    verifyCiphertext := fun a => auth.verifyCiphertext (aₑ a) (e - 1)
    next := fun a => auth.update (aₑ a) e u
    verifyHeader_correct := fun a => auth.verifyHeader_correct (aₑ a) e
    verifyCiphertext_correct := fun a => auth.verifyCiphertext_correct (aₑ a) (e - 1) }
-- ANCHOR_END: hiddenAuth

/-- The key-hiding experiment with initial key `ik`. At the epoch chosen by `adv`, the oracle
uses the uniform update key `u`. The challenge key is `u` in the real branch and an independent
uniform key in the ideal branch. -/
-- ANCHOR: authHideExpWithInitKey
def authHideExpWithInitKey [SampleableType EpochKey] (ik : InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let (e, st) ← adv.context
  let u ← ($ᵗ EpochKey : ProbComp EpochKey)
  let u' ← ($ᵗ EpochKey : ProbComp EpochKey)
  let κ ← ($ᵗ EpochKey : ProbComp EpochKey)
  adv.guess st (if real then u else u') (hiddenAuth auth e ik κ u)
-- ANCHOR_END: authHideExpWithInitKey

/-- Draw the initial key from `sampleInitKey` and run the key-hiding experiment with it. -/
-- ANCHOR: authHideExp
def authHideExp [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let ik ← sampleInitKey
  authHideExpWithInitKey auth ik adv real
-- ANCHOR_END: authHideExp

/-- The advantage of a key-hiding adversary `adv`: the difference in acceptance probability
between the experiments that hand `adv` the key `u` of the update of the hidden state or an
independent uniform key,
`|Pr[authHideExp … adv true = true] - Pr[authHideExp … adv false = true]|`. -/
noncomputable def authHideAdvantage [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) : ℝ :=
  (𝒟[authHideExp auth sampleInitKey adv true].boolDist
    𝒟[authHideExp auth sampleInitKey adv false]).toReal

end Braid
