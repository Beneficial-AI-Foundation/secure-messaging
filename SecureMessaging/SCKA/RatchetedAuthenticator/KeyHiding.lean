/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.RatchetedAuthenticator.Defs
public import VCVio.CryptoFoundations.PRG

/-!
# Key hiding of a ratcheted authenticator

The key-hiding experiment for a ratcheted authenticator `auth` and a bit `real` captures that
updating a hidden authenticator state with a uniform epoch key reveals nothing about that key:

- an adversary chooses an epoch `e`;
- the experiment draws uniform keys `u₀`, `u₁`, and `κ`, where `u₀` and `κ` model the epoch keys
  of `e` and `e - 1` and `u₁` is independent of them;
- the adversary receives `u₀` if `real` and `u₁` otherwise and may query, any number of times,
  the oracles `hiddenAuth` that, for a state `a` of its choice, compute and verify tags under the
  hidden state of `a` at epoch `e` and return its update at `e` with `u₀`;
- the adversary outputs a bit.

`authHideExpWithInitKey` is the experiment for a fixed initial key; `authHideExp` and
`authHideAdvantage` are the experiment and the advantage for initial keys drawn by
`sampleInitKey`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace RatchetedAuthenticator

/-- The oracles of the key-hiding experiment, as functions of a state `a` chosen by the adversary:
the header tag and its verification and the ciphertext tag and its verification under the hidden
state of `a`, and the update of that hidden state. The verifications accept honest tags. -/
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
  /-- Output a bit given the adversary state, the challenge key, and the oracles. -/
  guess : State → EpochKey → HiddenAuth AuthState Header Ciphertext Mac → ProbComp Bool

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-- The key-hiding oracles for epoch `e`, initial key `ik`, and epoch keys `κ` and `u₀`. For a
state `a`, the hidden state `hidden a` is `auth.init ik 1` if `e = 1` and `auth.update a (e - 1) κ`
otherwise; the oracles compute and verify header tags under it at `e` and ciphertext tags at
`e - 1`, and return its update at `e` with `u₀`. -/
-- ANCHOR: hiddenAuth
def hiddenAuth (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    HiddenAuth AuthState Header Ciphertext Mac :=
  let hidden a := if e = 1 then auth.init ik 1 else auth.update a (e - 1) κ
  { macHeader a h := auth.macHeader (hidden a) e h
    verifyHeader a h τ := auth.verifyHeader (hidden a) e h τ
    macCiphertext a c := auth.macCiphertext (hidden a) (e - 1) c
    verifyCiphertext a c τ := auth.verifyCiphertext (hidden a) (e - 1) c τ
    next a := auth.update (hidden a) e u₀
    verifyHeader_correct a h := auth.verifyHeader_correct (hidden a) e h
    verifyCiphertext_correct a c := auth.verifyCiphertext_correct (hidden a) (e - 1) c }
-- ANCHOR_END: hiddenAuth

/-- The key-hiding experiment for an initial key `ik`. The adversary chooses an epoch `e`; the
experiment draws uniform keys `u₀`, `u₁`, and `κ` (the epoch key of `e`, a key independent of it,
and the epoch key of `e - 1`); the adversary receives `u₀` if `real` and `u₁` otherwise, queries
the oracles `hiddenAuth auth e ik κ u₀`, and outputs a bit. -/
-- ANCHOR: authHideExpWithInitKey
def authHideExpWithInitKey [SampleableType EpochKey] (ik : InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let (e, st) ← adv.context
  let u₀ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let u₁ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let κ ← ($ᵗ EpochKey : ProbComp EpochKey)
  adv.guess st (if real then u₀ else u₁) (hiddenAuth auth e ik κ u₀)
-- ANCHOR_END: authHideExpWithInitKey

/-- The key-hiding experiment for an initial key drawn by `sampleInitKey`. -/
-- ANCHOR: authHideExp
def authHideExp [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let ik ← sampleInitKey
  authHideExpWithInitKey auth ik adv real
-- ANCHOR_END: authHideExp

/-- The key-hiding advantage of `adv` for initial keys drawn by `sampleInitKey`:
`|Pr[authHideExp … true = true] - Pr[authHideExp … false = true]|`. -/
-- ANCHOR: authHideAdvantage
noncomputable def authHideAdvantage [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) : ℝ :=
  (𝒟[authHideExp auth sampleInitKey adv true].boolDist
    𝒟[authHideExp auth sampleInitKey adv false]).toReal
-- ANCHOR_END: authHideAdvantage

end RatchetedAuthenticator
