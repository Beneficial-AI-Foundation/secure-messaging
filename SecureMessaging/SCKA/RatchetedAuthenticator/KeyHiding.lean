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
  five oracles, each of which takes an authenticator state `a` chosen by the adversary, derives
  from it the hidden state of epoch `e + 1`, and performs a respective authenticator operation;
- the adversary outputs a bit.

`authHideOracleSpec` is the interface of the five oracles, and `authHideImpl` their implementation
in the experiment. `authHideExpWithInitKey` is the experiment for a fixed initial key;
`authHideExp` and `authHideAdvantage` are the experiment and the advantage for initial keys drawn
by `sampleInitKey`.

A reduction that runs a protocol with the hidden state uses the *hidden authenticator*
`hiddenAuth auth e ik κ u₀`, the five operations of the oracles as functions. Its query
implementation `HiddenAuth.queryImpl` answers like `authHideImpl` (`authHideImpl_eq_queryImpl`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace RatchetedAuthenticator

/-- The five key-hiding oracles as an oracle interface, one summand per oracle: header tag, header
verification, ciphertext tag, ciphertext verification, and update. Each query carries an
authenticator state `a` chosen by the adversary, and the tag and verification queries also carry a
header or ciphertext and a tag. -/
-- ANCHOR: authHideOracleSpec
@[reducible] def authHideOracleSpec (AuthState Header Ciphertext Mac : Type) :=
  (AuthState × Header →ₒ Mac) + (AuthState × Header × Mac →ₒ Bool) +
    (AuthState × Ciphertext →ₒ Mac) + (AuthState × Ciphertext × Mac →ₒ Bool) +
    (AuthState →ₒ AuthState)
-- ANCHOR_END: authHideOracleSpec

section Queries

variable {AuthState Header Ciphertext Mac : Type}

/-- Query the header tag oracle on an authenticator state `a` and a header `h`. -/
def macHeaderQuery (a : AuthState) (h : Header) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (a, h))))))

/-- Query the header verification oracle on an authenticator state `a`, a header `h`, and a tag
`τ`. -/
def verifyHeaderQuery (a : AuthState) (h : Header) (τ : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (a, h, τ))))))

/-- Query the ciphertext tag oracle on an authenticator state `a` and a ciphertext `c`. -/
def macCiphertextQuery (a : AuthState) (c : Ciphertext) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inl (Sum.inr (a, c)))))

/-- Query the ciphertext verification oracle on an authenticator state `a`, a ciphertext `c`, and
a tag `τ`. -/
def verifyCiphertextQuery (a : AuthState) (c : Ciphertext) (τ : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac).query
    (Sum.inr (Sum.inl (Sum.inr (a, c, τ))))

/-- Query the update oracle on an authenticator state `a`. -/
def updateQuery (a : AuthState) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) AuthState :=
  (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac).query (Sum.inr (Sum.inr a))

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
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool
-- ANCHOR_END: AuthHideAdversary

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-! The five oracles of the experiment for epoch `e`, initial key `ik`, and epoch keys `κ` and `u₀`.
Each takes an authenticator state `a` chosen by the adversary and computes the hidden state `s` of
epoch `e + 1`: `auth.init ik 1` if `e = 0`, and `auth.update a e κ` otherwise. -/

/-- The header tag oracle `𝒪^H_Mac`: the header tag under the hidden state at `e + 1`. -/
-- ANCHOR: macHeaderOracle
def macHeaderOracle
    (e : ℕ) (ik : InitKey)
    (κ : EpochKey) :
    QueryImpl
      (AuthState × Header →ₒ Mac)
      ProbComp :=
  fun (a, h) =>
    let s :=
      if e = 0 then auth.init ik 1
      else auth.update a e κ
    pure (auth.macHeader s (e + 1) h)
-- ANCHOR_END: macHeaderOracle

/-- The header verification oracle `𝒪^H_Verify`: the header verification under the hidden state
at `e + 1`. -/
-- ANCHOR: verifyHeaderOracle
def verifyHeaderOracle
    (e : ℕ) (ik : InitKey)
    (κ : EpochKey) :
    QueryImpl
      (AuthState × Header × Mac →ₒ Bool)
      ProbComp :=
  fun (a, h, τ) =>
    let s :=
      if e = 0 then auth.init ik 1
      else auth.update a e κ
    pure (auth.verifyHeader s (e + 1) h τ)
-- ANCHOR_END: verifyHeaderOracle

/-- The ciphertext tag oracle `𝒪^C_Mac`: the ciphertext tag under the hidden state at `e`. -/
-- ANCHOR: macCiphertextOracle
def macCiphertextOracle
    (e : ℕ) (ik : InitKey)
    (κ : EpochKey) :
    QueryImpl
      (AuthState × Ciphertext →ₒ Mac)
      ProbComp :=
  fun (a, c) =>
    let s :=
      if e = 0 then auth.init ik 1
      else auth.update a e κ
    pure (auth.macCiphertext s e c)
-- ANCHOR_END: macCiphertextOracle

/-- The ciphertext verification oracle `𝒪^C_Verify`: the ciphertext verification under the hidden
state at `e`. -/
-- ANCHOR: verifyCiphertextOracle
def verifyCiphertextOracle
    (e : ℕ) (ik : InitKey)
    (κ : EpochKey) :
    QueryImpl
      (AuthState × Ciphertext × Mac →ₒ Bool)
      ProbComp :=
  fun (a, c, τ) =>
    let s :=
      if e = 0 then auth.init ik 1
      else auth.update a e κ
    pure (auth.verifyCiphertext s e c τ)
-- ANCHOR_END: verifyCiphertextOracle

/-- The update oracle `𝒪_Update`: the update of the hidden state at `e + 1` with `u₀`. -/
-- ANCHOR: updateOracle
def updateOracle
    (e : ℕ) (ik : InitKey)
    (κ u₀ : EpochKey) :
    QueryImpl
      (AuthState →ₒ AuthState)
      ProbComp :=
  fun a =>
    let s :=
      if e = 0 then auth.init ik 1
      else auth.update a e κ
    pure (auth.update s (e + 1) u₀)
-- ANCHOR_END: updateOracle

/-- The key-hiding oracles `𝒪_Auth` of the experiment for epoch `e`, initial key `ik`, and epoch
keys `κ` and `u₀`: uniform sampling passes through, and the five oracles answer their queries. -/
-- ANCHOR: authHideImpl
def authHideImpl (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    QueryImpl (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) ProbComp :=
  unifSpec.passthrough +
    (auth.macHeaderOracle e ik κ + auth.verifyHeaderOracle e ik κ + auth.macCiphertextOracle e ik κ
      + auth.verifyCiphertextOracle e ik κ + auth.updateOracle e ik κ u₀)
-- ANCHOR_END: authHideImpl

/-- The key-hiding experiment for an initial key `ik`. The adversary chooses an epoch `e`; the
experiment draws uniform keys `u₀`, `u₁`, and `κ` (the epoch key of `e + 1`, a key independent of
it, and the epoch key of `e`); the adversary receives `u₀` if `real` and `u₁` otherwise, queries
the oracles `authHideImpl auth e ik κ u₀`, and outputs a bit. -/
-- ANCHOR: authHideExpWithInitKey
def authHideExpWithInitKey [SampleableType EpochKey] (ik : InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let (e, st) ← adv.context
  let u₀ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let u₁ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let κ ← ($ᵗ EpochKey : ProbComp EpochKey)
  simulateQ (authHideImpl auth e ik κ u₀) (adv.guess st (if real then u₀ else u₁))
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

/-! ### The hidden authenticator

A reduction that runs a protocol whose authenticator state of one epoch is hidden needs the five
operations of the oracles as functions, together with the correctness of the hidden
verifications. -/

section HiddenAuthenticator

/-- A *hidden authenticator*: the five operations of the key-hiding oracles as functions of an
authenticator state `a`, each applied under the hidden state of `a`. Its verifications accept its
tags. -/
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
  update : AuthState → AuthState
  /-- Honest header tags verify. -/
  verifyHeader_correct : ∀ a h, verifyHeader a h (macHeader a h) = true
  /-- Honest ciphertext tags verify. -/
  verifyCiphertext_correct : ∀ a c, verifyCiphertext a c (macCiphertext a c) = true

/-- The hidden authenticator of the experiment for epoch `e`, initial key `ik`, and epoch keys `κ`
and `u₀`: the operations of `authHideImpl auth e ik κ u₀` as functions. -/
def hiddenAuth (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    HiddenAuth AuthState Header Ciphertext Mac :=
  let hidden a := if e = 0 then auth.init ik 1 else auth.update a e κ
  { macHeader a h := auth.macHeader (hidden a) (e + 1) h
    verifyHeader a h τ := auth.verifyHeader (hidden a) (e + 1) h τ
    macCiphertext a c := auth.macCiphertext (hidden a) e c
    verifyCiphertext a c τ := auth.verifyCiphertext (hidden a) e c τ
    update a := auth.update (hidden a) (e + 1) u₀
    verifyHeader_correct a h := auth.verifyHeader_correct (hidden a) (e + 1) h
    verifyCiphertext_correct a c := auth.verifyCiphertext_correct (hidden a) e c }

/-- The key-hiding oracles answered by a hidden authenticator `h`: uniform sampling passes through,
and each oracle answers with the corresponding operation of `h`. -/
def HiddenAuth.queryImpl (h : HiddenAuth AuthState Header Ciphertext Mac) :
    QueryImpl (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) ProbComp :=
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

/-- The oracles of the experiment are answered by its hidden authenticator. -/
theorem authHideImpl_eq_queryImpl (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    authHideImpl auth e ik κ u₀ = (hiddenAuth auth e ik κ u₀).queryImpl :=
  rfl

variable (h : HiddenAuth AuthState Header Ciphertext Mac)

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

/-- A computation that only samples is left unchanged by the oracles of `h`. -/
@[simp] lemma simulateQ_queryImpl_liftM {α : Type} (x : ProbComp α) :
    simulateQ h.queryImpl (liftM x : OracleComp (unifSpec + authHideOracleSpec AuthState Header
      Ciphertext Mac) α) = x := by
  simp [HiddenAuth.queryImpl, QueryImpl.simulateQ_add_liftM_left]

end HiddenAuthenticator

end RatchetedAuthenticator
