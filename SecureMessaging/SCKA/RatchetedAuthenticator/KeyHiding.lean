/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.RatchetedAuthenticator.Defs
public import VCVio.CryptoFoundations.PRG
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Key hiding of a ratcheted authenticator

The key-hiding experiment for a ratcheted authenticator `auth` and a bit `real` captures that
updating a hidden authenticator state with a uniform epoch key reveals nothing about that key:

- an adversary chooses an epoch `e`;
- the experiment draws uniform keys `u₀`, `u₁`, and `κ`, where `κ` and `u₀` model the epoch keys
  of `e` and `e + 1` and `u₁` is independent of them;
- the adversary receives `u₀` if `real` and `u₁` otherwise and may query, any number of times,
  the five oracles of `authHideOracles`, each of which takes a state `a` chosen by the adversary,
  derives from it the hidden state of epoch `e + 1`, and computes or verifies a tag under that
  state or returns its update at `e + 1` with `u₀`;
- the adversary outputs a bit.

The adversary has oracle access: `authHideSpec` is the interface of the five oracles, a table
`h : AuthHideOracles` answers their queries through `h.queryImpl`, and `authHideOracles` is the
table of the experiment. `authHideExpWithInitKey` is the experiment for a fixed initial key;
`authHideExp` and `authHideAdvantage` are the experiment and the advantage for initial keys drawn
by `sampleInitKey`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace RatchetedAuthenticator

/-- The five oracles of the key-hiding experiment, one per field. Each takes a state `a` chosen by
the adversary and answers under the hidden state of `a`. The verification oracles accept honest
tags. -/
-- ANCHOR: AuthHideOracles
structure AuthHideOracles (AuthState Header Ciphertext Mac : Type) where
  /-- Oracle for the header tag under the hidden state of `a`. -/
  macHeader : AuthState → Header → Mac
  /-- Oracle for the header verification under the hidden state of `a`. -/
  verifyHeader : AuthState → Header → Mac → Bool
  /-- Oracle for the ciphertext tag under the hidden state of `a`. -/
  macCiphertext : AuthState → Ciphertext → Mac
  /-- Oracle for the ciphertext verification under the hidden state of `a`. -/
  verifyCiphertext : AuthState → Ciphertext → Mac → Bool
  /-- Oracle for the update of the hidden state of `a`. -/
  update : AuthState → AuthState
  /-- Honest header tags verify. -/
  verifyHeader_correct : ∀ a h, verifyHeader a h (macHeader a h) = true
  /-- Honest ciphertext tags verify. -/
  verifyCiphertext_correct : ∀ a c, verifyCiphertext a c (macCiphertext a c) = true
-- ANCHOR_END: AuthHideOracles

/-- The five key-hiding oracles as an oracle interface, one summand per oracle: header tag, header
verification, ciphertext tag, ciphertext verification, and update. Each query carries a state `a`
chosen by the adversary, and the tag and verification queries also carry a header or ciphertext
and a tag. -/
-- ANCHOR: authHideSpec
@[reducible] def authHideSpec (AuthState Header Ciphertext Mac : Type) :=
  (AuthState × Header →ₒ Mac) + (AuthState × Header × Mac →ₒ Bool) +
    (AuthState × Ciphertext →ₒ Mac) + (AuthState × Ciphertext × Mac →ₒ Bool) +
    (AuthState →ₒ AuthState)
-- ANCHOR_END: authHideSpec

section Queries

variable {AuthState Header Ciphertext Mac : Type}

/-- Query the header tag oracle on a state `a` and a header `h`. -/
def macHeaderQuery (a : AuthState) (h : Header) :
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) Mac :=
  (unifSpec + authHideSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (a, h))))))

/-- Query the header verification oracle on a state `a`, a header `h`, and a tag `τ`. -/
def verifyHeaderQuery (a : AuthState) (h : Header) (τ : Mac) :
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) Bool :=
  (unifSpec + authHideSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (a, h, τ))))))

/-- Query the ciphertext tag oracle on a state `a` and a ciphertext `c`. -/
def macCiphertextQuery (a : AuthState) (c : Ciphertext) :
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) Mac :=
  (unifSpec + authHideSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inr (a, c)))))

/-- Query the ciphertext verification oracle on a state `a`, a ciphertext `c`, and a tag `τ`. -/
def verifyCiphertextQuery (a : AuthState) (c : Ciphertext) (τ : Mac) :
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) Bool :=
  (unifSpec + authHideSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inr (a, c, τ))))

/-- Query the update oracle on a state `a`. -/
def updateQuery (a : AuthState) :
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) AuthState :=
  (unifSpec + authHideSpec AuthState Header Ciphertext Mac).query (Sum.inr (Sum.inr a))

/-- The oracles `h` as a query implementation: uniform sampling passes through unchanged, and each
key-hiding oracle answers with the corresponding field of `h`. -/
-- ANCHOR: AuthHideOracles_queryImpl
def AuthHideOracles.queryImpl (h : AuthHideOracles AuthState Header Ciphertext Mac) :
    QueryImpl (unifSpec + authHideSpec AuthState Header Ciphertext Mac) ProbComp :=
  let macH : QueryImpl (AuthState × Header →ₒ Mac) ProbComp :=
    fun x => pure (h.macHeader x.1 x.2)
  let verifyH : QueryImpl (AuthState × Header × Mac →ₒ Bool) ProbComp :=
    fun x => pure (h.verifyHeader x.1 x.2.1 x.2.2)
  let macC : QueryImpl (AuthState × Ciphertext →ₒ Mac) ProbComp :=
    fun x => pure (h.macCiphertext x.1 x.2)
  let verifyC : QueryImpl (AuthState × Ciphertext × Mac →ₒ Bool) ProbComp :=
    fun x => pure (h.verifyCiphertext x.1 x.2.1 x.2.2)
  let upd : QueryImpl (AuthState →ₒ AuthState) ProbComp := fun a => pure (h.update a)
  unifSpec.passthrough + (macH + verifyH + macC + verifyC + upd)
-- ANCHOR_END: AuthHideOracles_queryImpl

variable (h : AuthHideOracles AuthState Header Ciphertext Mac)

/-- The header tag oracle answers with `h.macHeader`. -/
@[simp] lemma simulateQ_queryImpl_macHeaderQuery (a : AuthState) (hdr : Header) :
    simulateQ h.queryImpl (macHeaderQuery a hdr) = pure (h.macHeader a hdr) := by
  rw [macHeaderQuery, simulateQ_spec_query]; rfl

/-- The header verification oracle answers with `h.verifyHeader`. -/
@[simp] lemma simulateQ_queryImpl_verifyHeaderQuery (a : AuthState) (hdr : Header) (τ : Mac) :
    simulateQ h.queryImpl (verifyHeaderQuery a hdr τ) = pure (h.verifyHeader a hdr τ) := by
  rw [verifyHeaderQuery, simulateQ_spec_query]; rfl

/-- The ciphertext tag oracle answers with `h.macCiphertext`. -/
@[simp] lemma simulateQ_queryImpl_macCiphertextQuery (a : AuthState) (c : Ciphertext) :
    simulateQ h.queryImpl (macCiphertextQuery a c) = pure (h.macCiphertext a c) := by
  rw [macCiphertextQuery, simulateQ_spec_query]; rfl

/-- The ciphertext verification oracle answers with `h.verifyCiphertext`. -/
@[simp] lemma simulateQ_queryImpl_verifyCiphertextQuery (a : AuthState) (c : Ciphertext)
    (τ : Mac) :
    simulateQ h.queryImpl (verifyCiphertextQuery a c τ) = pure (h.verifyCiphertext a c τ) := by
  rw [verifyCiphertextQuery, simulateQ_spec_query]; rfl

/-- The update oracle answers with `h.update`. -/
@[simp] lemma simulateQ_queryImpl_updateQuery (a : AuthState) :
    simulateQ h.queryImpl (updateQuery a) = pure (h.update a) := by
  rw [updateQuery, simulateQ_spec_query]; rfl

/-- A computation that only samples is left unchanged by the oracles `h`. -/
@[simp] lemma simulateQ_queryImpl_liftM {α : Type} (x : ProbComp α) :
    simulateQ h.queryImpl (liftM x : OracleComp (unifSpec + authHideSpec AuthState Header
      Ciphertext Mac) α) = x := by
  simp [AuthHideOracles.queryImpl, QueryImpl.simulateQ_add_liftM_left]

end Queries

/-- A two-stage key-hiding adversary for a ratcheted authenticator. -/
-- ANCHOR: AuthHideAdversary
structure AuthHideAdversary (EpochKey AuthState Header Ciphertext Mac : Type) where
  /-- The adversary state passed from the first stage to the second. -/
  State : Type
  /-- Choose the epoch `e`, whose successor `e + 1` is challenged, and return the adversary
  state. -/
  context : ProbComp (ℕ × State)
  /-- Output a bit given the adversary state and the challenge key, with oracle access to
  uniform sampling and the five key-hiding oracles. -/
  guess : State → EpochKey →
    OracleComp (unifSpec + authHideSpec AuthState Header Ciphertext Mac) Bool
-- ANCHOR_END: AuthHideAdversary

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-- The key-hiding oracles for epoch `e`, initial key `ik`, and epoch keys `κ` and `u₀`. For a
state `a`, the hidden state `hidden a` of epoch `e + 1` is `auth.init ik 1` if `e = 0` and
`auth.update a e κ` otherwise; the oracles compute and verify header tags under it at `e + 1` and
ciphertext tags at `e`, and return its update at `e + 1` with `u₀`. -/
-- ANCHOR: authHideOracles
def authHideOracles (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    AuthHideOracles AuthState Header Ciphertext Mac :=
  let hidden a := if e = 0 then auth.init ik 1 else auth.update a e κ
  { macHeader a h := auth.macHeader (hidden a) (e + 1) h
    verifyHeader a h τ := auth.verifyHeader (hidden a) (e + 1) h τ
    macCiphertext a c := auth.macCiphertext (hidden a) e c
    verifyCiphertext a c τ := auth.verifyCiphertext (hidden a) e c τ
    update a := auth.update (hidden a) (e + 1) u₀
    verifyHeader_correct a h := auth.verifyHeader_correct (hidden a) (e + 1) h
    verifyCiphertext_correct a c := auth.verifyCiphertext_correct (hidden a) e c }
-- ANCHOR_END: authHideOracles

/-- The key-hiding experiment for an initial key `ik`. The adversary chooses an epoch `e`; the
experiment draws uniform keys `u₀`, `u₁`, and `κ` (the epoch key of `e + 1`, a key independent of
it, and the epoch key of `e`); the adversary receives `u₀` if `real` and `u₁` otherwise, queries
the oracles `authHideOracles auth e ik κ u₀`, and outputs a bit. -/
-- ANCHOR: authHideExpWithInitKey
def authHideExpWithInitKey [SampleableType EpochKey] (ik : InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let (e, st) ← adv.context
  let u₀ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let u₁ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let κ ← ($ᵗ EpochKey : ProbComp EpochKey)
  simulateQ (authHideOracles auth e ik κ u₀).queryImpl (adv.guess st (if real then u₀ else u₁))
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
