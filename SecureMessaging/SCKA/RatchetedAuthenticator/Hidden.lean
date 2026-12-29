/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding

/-!
# Running a protocol on a hidden authenticator state

Fix a ratcheted authenticator `auth` and an epoch `e > 0`. In the key-hiding experiment at
`e - 1`, each oracle computes the hidden state of `e` from a state supplied by the adversary.
For `e = 1` it uses the initial state. Otherwise it updates the supplied state with the secret
epoch key of `e - 1` (`hiddenState`).

The hidden authenticator `h` implements these oracles as functions. The protocol can use
`withHidden auth h e` to delegate to `h` the update at `e`, the header operations at `e` and
the ciphertext operations at `e - 1`. Each operation also has a version that issues a query.

**Main result** (`authMap_withHidden`). Let `auth'` be `auth` with the update at `e - 1` replaced
by `hiddenState` and the update at `e` keyed by the experiment's secret update key. The map
`hiddenMap` replaces only the state of `e` by the hidden state. It is an authenticator map
from `withHidden auth h e` to `auth'`, preserving tags and verification results and commuting
with updates.
-/

@[expose] public section

open OracleSpec OracleComp

namespace RatchetedAuthenticator

variable {InitKey EpochKey AuthState Header Ciphertext Mac : Type}
  (auth : RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac)

/-! ### The authenticator with one update replaced -/

/-- The authenticator `auth` with its update at epoch `e` replaced by `upd`. -/
@[simps -fullyApplied init macHeader verifyHeader macCiphertext verifyCiphertext]
def authAt (e : ℕ) (upd : AuthState → AuthState) :
    RatchetedAuthenticator InitKey EpochKey AuthState Header Ciphertext Mac :=
  { auth with update := fun a t ik => if t = e then upd a else auth.update a t ik }

/-- At epoch `e`, `authAt auth e upd` updates with `upd`. -/
@[simp] theorem authAt_update_self (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) (ik : EpochKey) : (authAt auth e upd).update a e ik = upd a := by
  simp only [authAt, ↓reduceIte]

/-- At an epoch `t ≠ e`, `authAt auth e upd` updates as `auth`. -/
@[simp] theorem authAt_update_of_ne (e : ℕ) (upd : AuthState → AuthState)
    (a : AuthState) {t : ℕ} (ht : t ≠ e) (ik : EpochKey) :
    (authAt auth e upd).update a t ik = auth.update a t ik := by
  simp only [authAt, ht, ↓reduceIte]

/-- Replacing the update at `e` twice keeps the second replacement. -/
@[simp] theorem authAt_authAt (e : ℕ) (upd upd' : AuthState → AuthState) :
    authAt (authAt auth e upd) e upd' = authAt auth e upd' := by
  unfold authAt
  congr 1
  funext a t ik
  by_cases h : t = e <;> simp only [h, ↓reduceIte]

/-! ### Authenticator maps -/

/-- A family of state maps `π t`, one per epoch `t`, is an authenticator map from `A₁` to `A₂`
if it preserves tags and verification results and commutes with updates. Header operations
at `t` use the state before the update (mapped by `π t`), and ciphertext operations use the
state after it (mapped by `π (t + 1)`). -/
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

/-- At epoch `e = 1` the hidden state is the initial state for key `ik`. Otherwise it is the
state obtained by updating the supplied state `a` at `e - 1` with epoch key `κ`. -/
def hiddenState (e : ℕ) (ik : InitKey) (κ : EpochKey) (a : AuthState) : AuthState :=
  if e = 1 then auth.init ik 1 else auth.update a (e - 1) κ

/-- Variant of `auth` that delegates operations on the state of epoch `e` to a hidden
authenticator `h`. It skips the preceding update so that `h` receives its input state. -/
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
    by_cases ht : t = e <;> simp only [ht, ↓reduceIte, h.verifyHeader_correct,
        auth.verifyHeader_correct]
  verifyCiphertext_correct a t c := by
    by_cases ht : t + 1 = e <;>
      simp only [ht, ↓reduceIte, h.verifyCiphertext_correct, auth.verifyCiphertext_correct]

/-- The map that applies `hide` to the authenticator state of epoch `e` alone. -/
def hiddenMap (e : ℕ) (hide : AuthState → AuthState) : ℕ → AuthState → AuthState :=
  fun t => if t = e then hide else id

/-- `hiddenMap e hide t` is the identity for `t ≠ e`. -/
theorem hiddenMap_of_ne {e t : ℕ} (hide : AuthState → AuthState) (ht : t ≠ e) :
    hiddenMap e hide t = id := by
  simp only [hiddenMap, ht, ↓reduceIte]

/-- For epoch `e > 0`, let `h` be the hidden authenticator of the experiment at `e - 1` with
initial key `ik` and epoch keys `κ, u`. Then `hiddenMap` relates `withHidden auth h e` to `auth`
with update `hiddenState auth e ik κ` at `e - 1` and update key `u` at `e`. -/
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
      simp only [authAt, hiddenState, hiddenMap, ht, ↓reduceIte, withHidden, hiddenAuth, h2, h1,
          id_eq]
  · by_cases ht : t = e <;>
      simp only [authAt, hiddenState, hiddenMap, ht, ↓reduceIte, withHidden, hiddenAuth, h2, h1,
          id_eq]
  · by_cases ht : t = e
    · subst ht
      simp only [hiddenMap, Nat.add_eq_left, one_ne_zero, ↓reduceIte, authAt, withHidden,
          hiddenAuth, h2, h1, id_eq, hiddenState, hne]
    · by_cases ht' : t + 1 = e
      · subst ht'
        simp only [hiddenMap, ↓reduceIte, hiddenState, Nat.add_eq_right,
            authAt, withHidden, hiddenAuth, add_tsub_cancel_right, Nat.add_right_cancel_iff,
            Nat.left_eq_add, one_ne_zero, Nat.add_eq_left, id_eq]
      · have ht'' : t ≠ e - 1 := by omega
        simp only [hiddenMap, ht', ↓reduceIte, authAt, withHidden, hiddenAuth, h2, h1, ht, id_eq,
            hiddenState, ht'']
  · by_cases ht : t + 1 = e
    · subst ht
      simp only [authAt, add_tsub_cancel_right, hiddenState, Nat.add_eq_right, Nat.add_eq_left,
          one_ne_zero, ↓reduceIte, hiddenMap, withHidden, hiddenAuth,
          Nat.add_right_cancel_iff]
    · simp only [authAt, hiddenState, hiddenMap, ht, ↓reduceIte, id_eq, withHidden, hiddenAuth, h2,
        h1]
  · by_cases ht : t + 1 = e
    · subst ht
      simp only [authAt, add_tsub_cancel_right, hiddenState, Nat.add_eq_right, Nat.add_eq_left,
          one_ne_zero, ↓reduceIte, hiddenMap, withHidden, hiddenAuth,
          Nat.add_right_cancel_iff]
    · simp only [authAt, hiddenState, hiddenMap, ht, ↓reduceIte, id_eq, withHidden, hiddenAuth, h2,
        h1]

/-- Fixing the update key at epoch `e` leaves `withHidden` unchanged because the hidden
authenticator's update takes no key. -/
theorem authAt_withHidden_update (h : HiddenAuth AuthState Header Ciphertext Mac) (e : ℕ)
    (k : EpochKey) :
    authAt (withHidden auth h e) e (fun a => (withHidden auth h e).update a e k) =
      withHidden auth h e := by
  have hf : (fun a t ik => if t = e then (withHidden auth h e).update a e k
      else (withHidden auth h e).update a t ik) = (withHidden auth h e).update := by
    funext a t ik
    by_cases ht : t = e
    · subst ht
      simp only [↓reduceIte, withHidden]
    · simp only [ht, ↓reduceIte]
  unfold authAt
  rw [hf]

/-! ### The hidden operations as queries -/

section Queries

variable (e : ℕ)

/-- Authenticator update at epoch `t`. It queries the oracle if `t = e`, keeps the state if
`t + 1 = e`, and uses `auth.update` otherwise. -/
def updateQ (a : AuthState) (t : ℕ) (k : EpochKey) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) AuthState :=
  if t = e then updateQuery a else pure (if t + 1 = e then a else auth.update a t k)

/-- Header tag at epoch `t`, computed by the oracle if `t = e` and by `auth` otherwise. -/
def macHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  if t = e then macHeaderQuery a hdr else pure (auth.macHeader a t hdr)

/-- Header verification at epoch `t`, by the oracle if `t = e` and by `auth` otherwise. -/
def verifyHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) (tag : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  if t = e then verifyHeaderQuery a hdr tag else pure (auth.verifyHeader a t hdr tag)

/-- Ciphertext tag at epoch `t`, computed by the oracle if `t + 1 = e` and by `auth` otherwise. -/
def macCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Mac :=
  if t + 1 = e then macCiphertextQuery a c else pure (auth.macCiphertext a t c)

/-- Ciphertext verification at epoch `t`, by the oracle if `t + 1 = e` and by `auth` otherwise. -/
def verifyCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) (tag : Mac) :
    OracleComp (unifSpec + authHideOracleSpec AuthState Header Ciphertext Mac) Bool :=
  if t + 1 = e then verifyCiphertextQuery a c tag else pure (auth.verifyCiphertext a t c tag)

variable (h : HiddenAuth AuthState Header Ciphertext Mac)

/-- Answered by the hidden authenticator `h`, `updateQ` is the update of `withHidden auth h e`. -/
@[simp] theorem simulateQ_updateQ (a : AuthState) (t : ℕ) (k : EpochKey) :
    simulateQ h.queryImpl (updateQ auth e a t k) = pure ((withHidden auth h e).update a t k) := by
  unfold updateQ
  split_ifs <;> simp_all only [simulateQ_queryImpl_updateQuery, withHidden, ↓reduceIte,
      simulateQ_pure]

/-- Answered by the hidden authenticator `h`, `macHeaderQ` is the header tag of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_macHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) :
    simulateQ h.queryImpl (macHeaderQ auth e a t hdr) =
      pure ((withHidden auth h e).macHeader a t hdr) := by
  unfold macHeaderQ
  split_ifs with h₁ <;> simp only [simulateQ_queryImpl_macHeaderQuery, withHidden, h₁, ↓reduceIte,
      simulateQ_pure]

/-- Answered by the hidden authenticator `h`, `verifyHeaderQ` is the header verification of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_verifyHeaderQ (a : AuthState) (t : ℕ) (hdr : Header) (tag : Mac) :
    simulateQ h.queryImpl (verifyHeaderQ auth e a t hdr tag) =
      pure ((withHidden auth h e).verifyHeader a t hdr tag) := by
  unfold verifyHeaderQ
  split_ifs with h₁ <;> simp only [simulateQ_queryImpl_verifyHeaderQuery, withHidden, h₁,
      ↓reduceIte, simulateQ_pure]

/-- Answered by the hidden authenticator `h`, `macCiphertextQ` is the ciphertext tag of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_macCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) :
    simulateQ h.queryImpl (macCiphertextQ auth e a t c) =
      pure ((withHidden auth h e).macCiphertext a t c) := by
  unfold macCiphertextQ
  split_ifs with h₁ <;> simp only [simulateQ_queryImpl_macCiphertextQuery, withHidden, h₁,
      ↓reduceIte, simulateQ_pure]

/-- Answered by the hidden authenticator `h`, `verifyCiphertextQ` is the ciphertext verification of
`withHidden auth h e`. -/
@[simp] theorem simulateQ_verifyCiphertextQ (a : AuthState) (t : ℕ) (c : Ciphertext) (tag : Mac) :
    simulateQ h.queryImpl (verifyCiphertextQ auth e a t c tag) =
      pure ((withHidden auth h e).verifyCiphertext a t c tag) := by
  unfold verifyCiphertextQ
  split_ifs with h₁ <;> simp only [simulateQ_queryImpl_verifyCiphertextQuery, withHidden, h₁,
      ↓reduceIte, simulateQ_pure]

end Queries

end RatchetedAuthenticator
