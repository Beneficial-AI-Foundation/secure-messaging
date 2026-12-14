/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding

/-!
# Running a protocol on a hidden authenticator state

A reduction to key hiding runs a protocol in which the authenticator state of one epoch `e` is the
hidden state of the key-hiding experiment at `e - 1`. This module defines the authenticators and
the queries of such a reduction, for any protocol over a ratcheted authenticator `auth`.

- `authAt auth e upd` is `auth` with its update at the epoch `e` replaced by the function `upd`.
- An *authenticator map* `π` is a family of maps on authenticator states, one map `π t` for each
  epoch `t`. For authenticators `A₁` and `A₂`, the predicate `AuthMap A₁ A₂ π` states that `A₂`
  computes on the mapped states what `A₁` computes on the original ones: the same tags and
  verifications, and updates that commute with `π`.
- `withHidden auth h e` is `auth` with the operations on the state of `e` answered by a hidden
  authenticator `h` (`RatchetedAuthenticator.HiddenAuth`). Its update at `e - 1` returns its
  argument, which stands for the hidden state.
- `updateQ`, `macHeaderQ`, `verifyHeaderQ`, `macCiphertextQ`, and `verifyCiphertextQ` are the
  operations of `withHidden auth h e` with every use of `h` replaced by a query to the key-hiding
  oracles.

**Main results.**

- *Hidden state* (`authMap_withHidden`). For `e > 0`, let `H := hiddenState auth e ik κ` map a
  state of `e - 1` to the hidden state of `e`. Then `AuthMap` holds through `hiddenMap e H` from
  `withHidden auth (hiddenAuth auth (e - 1) ik κ u) e` to `auth` with its update at `e - 1`
  replaced by `H` and its update at `e` keyed by `u`.
- *Queries* (`simulateQ_updateQ` and the four lemmas after it). Answered by `h`, the five queries
  are the operations of `withHidden auth h e`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace RatchetedAuthenticator

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-! ### The authenticator with one update replaced -/

/-- The authenticator `auth` with its update at the epoch `e` replaced by the function `upd`. The
other operations are unchanged. -/
@[simps -fullyApplied init macHeader verifyHeader macCiphertext verifyCiphertext]
def authAt (e : ℕ) (upd : AuthState → AuthState) :
    RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac :=
  { auth with update := fun a t ik => if t = e then upd a else auth.update a t ik }

/-- At epoch `e`, `authAt auth e upd` updates with `upd`. -/
@[simp] theorem authAt_update_self (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) (ik : EpochKey) : (authAt auth e upd).update a e ik = upd a := by
  simp [authAt]

/-- At an epoch `t ≠ e`, `authAt auth e upd` updates as `auth`. -/
@[simp] theorem authAt_update_of_ne (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) {t : ℕ} (ht : t ≠ e) (ik : EpochKey) :
    (authAt auth e upd).update a t ik = auth.update a t ik := by
  simp [authAt, ht]

/-- Replacing the update at `e` twice keeps the second replacement. -/
@[simp] theorem authAt_authAt (e : ℕ) (upd upd' : AuthState → AuthState) :
    authAt (authAt auth e upd) e upd' = authAt auth e upd' := by
  unfold authAt
  congr 1
  funext a t ik
  by_cases h : t = e <;> simp [h]

/-! ### Authenticator maps -/

/-- `A₂` computes on the states mapped by `π` what `A₁` computes: the header operations of `A₂` at
`t` on `π t a` and its ciphertext operations at `t` on `π (t + 1) a` are those of `A₁` on `a`, and
`π (t + 1)` sends `A₁.update a t ik` to `A₂.update (π t a) t ik`. -/
structure AuthMap (A₁ A₂ : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)
    (π : ℕ → AuthState → AuthState) : Prop where
  /-- Header tags at `t` agree on states consumed by the update of `t`. -/
  macHeader : ∀ a t h, A₂.macHeader (π t a) t h = A₁.macHeader a t h
  /-- Header verifications at `t` agree on states consumed by the update of `t`. -/
  verifyHeader : ∀ a t h tag, A₂.verifyHeader (π t a) t h tag = A₁.verifyHeader a t h tag
  /-- The update of `t` commutes with the map. -/
  update : ∀ a t ik, π (t + 1) (A₁.update a t ik) = A₂.update (π t a) t ik
  /-- Ciphertext tags at `t` agree on states consumed by the update of `t + 1`. -/
  macCiphertext : ∀ a t c, A₂.macCiphertext (π (t + 1) a) t c = A₁.macCiphertext a t c
  /-- Ciphertext verifications at `t` agree on states consumed by the update of `t + 1`. -/
  verifyCiphertext : ∀ a t c tag,
    A₂.verifyCiphertext (π (t + 1) a) t c tag = A₁.verifyCiphertext a t c tag

/-! ### The authenticator of the hidden state -/

/-- The hidden authenticator state of the epoch `e`, as a function of the state `a` of `e - 1`:
`auth.init ik 1` if `e = 1`, and `auth.update a (e - 1) κ` otherwise. -/
def hiddenState (e : ℕ) (ik : InitKey) (κ : EpochKey) (a : AuthState) : AuthState :=
  if e = 1 then auth.init ik 1 else auth.update a (e - 1) κ

/-- The authenticator `auth` with the hidden state of `e` held by the hidden authenticator `h`: its
update at `e - 1` is the identity, and its operations on the hidden state are those of `h`. -/
def withHidden (h : HiddenAuth AuthState Header Ciphertext Mac) (e : ℕ) :
    RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac where
  init := auth.init
  update a t ik := if t = e then h.update a else if t + 1 = e then a else auth.update a t ik
  macHeader a t hdr := if t = e then h.macHeader a hdr else auth.macHeader a t hdr
  verifyHeader a t hdr tag :=
    if t = e then h.verifyHeader a hdr tag else auth.verifyHeader a t hdr tag
  macCiphertext a t c := if t + 1 = e then h.macCiphertext a c else auth.macCiphertext a t c
  verifyCiphertext a t c tag :=
    if t + 1 = e then h.verifyCiphertext a c tag else auth.verifyCiphertext a t c tag
  verifyHeader_correct a t hdr := by
    by_cases ht : t = e <;> simp [ht, h.verifyHeader_correct, auth.verifyHeader_correct]
  verifyCiphertext_correct a t c := by
    by_cases ht : t + 1 = e <;>
      simp [ht, h.verifyCiphertext_correct, auth.verifyCiphertext_correct]

/-- The authenticator map that applies `hide` to the authenticator states consumed by the update
of `e`, and is the identity at every other epoch. -/
def hiddenMap (e : ℕ) (hide : AuthState → AuthState) : ℕ → AuthState → AuthState :=
  fun t => if t = e then hide else id

/-- `hiddenMap e hide t` is the identity for `t ≠ e`. -/
theorem hiddenMap_of_ne {e t : ℕ} (hide : AuthState → AuthState) (ht : t ≠ e) :
    hiddenMap e hide t = id := by
  simp [hiddenMap, ht]

/-- For `e > 0` and `H := hiddenState auth e ik κ`, `AuthMap` holds through `hiddenMap e H` from
`withHidden auth (hiddenAuth auth (e - 1) ik κ u) e` to `authAt auth (e - 1) H`, keyed by `u` at
`e`. -/
theorem authMap_withHidden {e : ℕ} (he : 0 < e) (ik : InitKey) (κ u k : EpochKey) :
    AuthMap
      (authAt (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e) e
        (fun a => (withHidden auth (hiddenAuth auth (e - 1) ik κ u) e).update a e k))
      (authAt (authAt auth (e - 1) (hiddenState auth e ik κ)) e
        (fun a => (authAt auth (e - 1) (hiddenState auth e ik κ)).update a e u))
      (hiddenMap e (hiddenState auth e ik κ)) := by
  have hne : e ≠ e - 1 := by omega
  have h1 : e - 1 + 1 = e := Nat.sub_add_cancel he
  have h2 : e - 1 = 0 ↔ e = 1 := by omega
  refine ⟨fun a t hdr => ?_, fun a t hdr tag => ?_, fun a t ik => ?_, fun a t c => ?_,
    fun a t c tag => ?_⟩
  · by_cases ht : t = e <;>
      simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, ht]
  · by_cases ht : t = e <;>
      simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, ht]
  · by_cases ht : t = e
    · subst ht
      simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, hne]
    · by_cases ht' : t + 1 = e
      · subst ht'
        simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState]
      · have ht'' : t ≠ e - 1 := by omega
        simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, ht, ht', ht'']
  · by_cases ht : t + 1 = e
    · subst ht
      simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState]
    · simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, ht]
  · by_cases ht : t + 1 = e
    · subst ht
      simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState]
    · simp [authAt, withHidden, hiddenAuth, hiddenMap, hiddenState, h1, h2, ht]

/-- Replacing the update at `e` of `withHidden auth h e` by its own update at `e` with any key
changes nothing: that update is the update oracle of `h`, which takes no key. -/
theorem authAt_withHidden_update (h : HiddenAuth AuthState Header Ciphertext Mac) (e : ℕ)
    (k : EpochKey) :
    authAt (withHidden auth h e) e (fun a => (withHidden auth h e).update a e k) =
      withHidden auth h e := by
  have hf : (fun a t ik => if t = e then (withHidden auth h e).update a e k
      else (withHidden auth h e).update a t ik) = (withHidden auth h e).update := by
    funext a t ik
    by_cases ht : t = e
    · subst ht
      simp [withHidden]
    · simp [ht]
  unfold authAt
  rw [hf]

/-! ### The hidden operations as queries -/

section Queries

variable (e : ℕ)

/-- The update of `withHidden auth h e` as a query: at `e` the update oracle, at `e - 1` the
identity, and otherwise `auth.update`. -/
def updateQ (a : AuthState) (t : ℕ) (k : EpochKey) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) AuthState :=
  if t = e then updateQuery a else pure (if t + 1 = e then a else auth.update a t k)

/-- The header tag of `withHidden auth h e` as a query: at `e` the header tag oracle, and otherwise
`auth.macHeader`. -/
def macHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  if t = e then macHeaderQuery a hdr else pure (auth.macHeader a t hdr)

/-- The header verification of `withHidden auth h e` as a query: at `e` the header verification
oracle, and otherwise `auth.verifyHeader`. -/
def verifyHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) (tag : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  if t = e then verifyHeaderQuery a hdr tag else pure (auth.verifyHeader a t hdr tag)

/-- The ciphertext tag of `withHidden auth h e` as a query: at `e - 1` the ciphertext tag oracle,
and otherwise `auth.macCiphertext`. -/
def macCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  if t + 1 = e then macCiphertextQuery a c else pure (auth.macCiphertext a t c)

/-- The ciphertext verification of `withHidden auth h e` as a query: at `e - 1` the ciphertext
verification oracle, and otherwise `auth.verifyCiphertext`. -/
def verifyCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) (tag : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  if t + 1 = e then verifyCiphertextQuery a c tag else pure (auth.verifyCiphertext a t c tag)

variable (h : HiddenAuth AuthState Header Ciphertext Mac)

/-- Answered by the hidden authenticator `h`, `updateQ` is the update of `withHidden auth h e`. -/
@[simp] theorem simulateQ_updateQ (a : AuthState) (t : ℕ) (k : EpochKey) :
    simulateQ h.queryImpl (updateQ auth e a t k) = pure ((withHidden auth h e).update a t k) := by
  unfold updateQ
  split_ifs <;> simp_all [withHidden]

/-- Answered by the hidden authenticator `h`, `macHeaderQ` is the header tag of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_macHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) :
    simulateQ h.queryImpl (macHeaderQ auth e a t hdr) =
      pure ((withHidden auth h e).macHeader a t hdr) := by
  unfold macHeaderQ
  split_ifs with h₁ <;> simp [withHidden, h₁]

/-- Answered by the hidden authenticator `h`, `verifyHeaderQ` is the header verification of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_verifyHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) (tag : Mac) :
    simulateQ h.queryImpl (verifyHeaderQ auth e a t hdr tag) =
      pure ((withHidden auth h e).verifyHeader a t hdr tag) := by
  unfold verifyHeaderQ
  split_ifs with h₁ <;> simp [withHidden, h₁]

/-- Answered by the hidden authenticator `h`, `macCiphertextQ` is the ciphertext tag of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_macCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) :
    simulateQ h.queryImpl (macCiphertextQ auth e a t c) =
      pure ((withHidden auth h e).macCiphertext a t c) := by
  unfold macCiphertextQ
  split_ifs with h₁ <;> simp [withHidden, h₁]

/-- Answered by the hidden authenticator `h`, `verifyCiphertextQ` is the ciphertext verification of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_verifyCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) (tag : Mac) :
    simulateQ h.queryImpl (verifyCiphertextQ auth e a t c tag) =
      pure ((withHidden auth h e).verifyCiphertext a t c tag) := by
  unfold verifyCiphertextQ
  split_ifs with h₁ <;> simp [withHidden, h₁]

end Queries

end RatchetedAuthenticator
