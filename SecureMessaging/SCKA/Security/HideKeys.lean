/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.Correctness

/-!
# Hiding the key of one epoch in a key table

For an epoch `e` and a key `τ`, `hideKeys e τ` replaces the key that a key table records at `e`
by `τ`, and `hideKey e τ` does the same for an output key `(t, k)`. Hiding preserves the epochs
with a recorded key and commutes with recording a key (`hideKeys_update`).
-/

@[expose] public section

namespace SCKAScheme

variable {I : Type}

/-- The hiding map on key tables: it replaces a key recorded at `e` by `τ`. -/
def hideKeys (e : ℕ) (τ : I) (keys : ℕ → Option I) : ℕ → Option I :=
  fun t => if t = e then (keys t).map (fun _ => τ) else keys t

/-- An output key is replaced by `τ` exactly at epoch `e`. -/
def hideKey (e : ℕ) (τ : I) (p : ℕ × I) : ℕ × I :=
  (p.1, if p.1 = e then τ else p.2)

variable (e : ℕ) (τ : I)

/-- `hideKeys` preserves `isSome`. -/
@[simp] theorem hideKeys_isSome (keys : ℕ → Option I) (t : ℕ) :
    (hideKeys e τ keys t).isSome = (keys t).isSome := by
  unfold hideKeys; split_ifs <;> simp only [Option.isSome_map]

/-- `hideKeys` preserves `isNone`. -/
@[simp] theorem hideKeys_isNone (keys : ℕ → Option I) (t : ℕ) :
    (hideKeys e τ keys t).isNone = (keys t).isNone := by
  unfold hideKeys; split_ifs <;> simp only [Option.isNone_map]

/-- `hideKeys e τ` keeps the entry of every epoch `t ≠ e`. -/
theorem hideKeys_of_ne (keys : ℕ → Option I) {t : ℕ} (h : t ≠ e) :
    hideKeys e τ keys t = keys t := by
  simp only [hideKeys, h, ↓reduceIte]

/-- `hideKeys e τ` replaces a key recorded at `e` by `τ`. -/
@[simp] theorem hideKeys_self (keys : ℕ → Option I) :
    hideKeys e τ keys e = (keys e).map (fun _ => τ) := by
  simp only [hideKeys, ↓reduceIte]

/-- Hiding commutes with recording a key `k` at the epoch `t`: the hidden table records `τ` if
`t = e`, and `k` otherwise. -/
theorem hideKeys_update (keys : ℕ → Option I) (t : ℕ) (k : I) :
    hideKeys e τ (Function.update keys t (some k)) =
      Function.update (hideKeys e τ keys) t (some (if t = e then τ else k)) := by
  funext u
  by_cases hu : u = t
  · subst hu
    simp only [hideKeys, Function.update_self, Option.map_some]
    split_ifs <;> rfl
  · simp only [hideKeys, Function.update_of_ne hu]

/-- `hideKeys` preserves `knownPrefix`. -/
@[simp] theorem knownPrefix_hideKeys (keys : ℕ → Option I) (n : ℕ) :
    knownPrefix (hideKeys e τ keys) n = knownPrefix keys n := by
  simp only [knownPrefix, hideKeys_isSome]

/-- `hideKeys` fixes the empty key table. -/
theorem hideKeys_none : hideKeys e τ (fun _ => none) = fun _ => none := by
  funext t; simp only [hideKeys, Option.map_none, ite_self]

/-- After a key is recorded, `knownPrefix` depends only on which epochs have keys. -/
theorem knownPrefix_update_hideKeys (keys : ℕ → Option I) (t : ℕ) (k k' : I) (n : ℕ) :
    knownPrefix (Function.update (hideKeys e τ keys) t (some k')) n =
      knownPrefix (Function.update keys t (some k)) n := by
  simp only [knownPrefix]
  congr 1
  funext u
  by_cases hu : u = t
  · subst hu
    simp only [Function.update_self, Option.isSome_some, Bool.or_true]
  · simp only [Function.update_of_ne hu, hideKeys_isSome]

/-- Hiding preserves key comparison if the recorded and tested keys at `e` agree whenever
both are present. -/
theorem hideKeys_beq_hideKey [DecidableEq I] (keys : ℕ → Option I) (t : ℕ) (key k₀ : I)
    (hkeys : ∀ k, keys e = some k → k = k₀) (hkey : t = e → key = k₀) :
    (hideKeys e τ keys t == some (if t = e then τ else key)) = (keys t == some key) := by
  by_cases ht : t = e
  · subst ht
    cases h : keys t with
    | none => simp only [hideKeys, ↓reduceIte, h, Option.map_none, Option.none_beq_some]
    | some k =>
      obtain rfl := hkeys k h
      simp only [hideKeys, ↓reduceIte, h, Option.map_some, BEq.rfl, hkey rfl]
  · simp only [hideKeys, ht, ↓reduceIte]

end SCKAScheme
