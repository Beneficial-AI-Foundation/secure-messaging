/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Epoch tables

The class `EpochTable` defines reads and writes at integer epochs for functions, lists
and finite sets. With `open scoped EpochTable`, `T[t]` reads slot `t` and `T[t] := v` writes
it in a `do` block. For lists, `lookup_set_list` proves that all other slots are unchanged.
For ciphertext acknowledgements, `sendingHorizon` computes the epoch reported on a send.
-/

@[expose] public section

-- ANCHOR: table
/-- A table `T` with one slot `T[t] : V` per epoch `t ∈ ℤ`. `T[t]` reads slot `t` and, in a
`do` block, `T[t] := v` writes it. -/
class EpochTable (T : Type) (V : outParam Type) where
  /-- `T[t]`. -/
  get : T → ℤ → V
  /-- `T[t] ← v`. -/
  set : T → ℤ → V → T
-- ANCHOR_END: table

namespace EpochTable

/-! ## Notation -/

/-- `T[t]` reads slot `t` of the table `T`. -/
scoped instance {T V : Type} [EpochTable T V] : GetElem T ℤ V (fun _ _ => True) :=
  ⟨fun T t _ => get T t⟩

/-- `T[t] := v` writes slot `t` of the mutable table `T` in a `do` block. -/
scoped macro (name := tableWrite) (priority := high)
    T:ident "[" t:term "]" " := " v:term : doElem =>
  `(doElem| $T:ident := EpochTable.set $T $t $v)

/-- `T[t].f := v` writes field `f` of slot `t` in a `do` block. Here `T` is a mutable structure
with one table per field. -/
scoped macro (name := tableFieldWrite) (priority := high)
    T:ident "[" t:term "]" "." f:ident " := " v:term : doElem =>
  `(doElem| $T:ident := { $T with $f:ident := EpochTable.set ($T).$f $t $v })

variable {α : Type}

/-! ## Function tables -/

/-- A table of optional values given by a function. An empty slot is `none`. -/
instance : EpochTable (ℤ → Option α) (Option α) where
  get T t := T t
  set := Function.update

/-- Reading a function table applies the function. -/
@[simp] theorem getElem_fun (T : ℤ → Option α) (t : ℤ) : T[t] = T t := rfl

/-- Writing a function table updates the function. -/
@[simp] theorem set_fun (T : ℤ → Option α) (t : ℤ) (v : Option α) :
    set T t v = Function.update T t v := rfl

/-! ## List tables -/

/-- A table of optional values given by the list of its nonempty slots. -/
instance : EpochTable (List (ℤ × α)) (Option α) where
  get T t := T.lookup t
  set T t v := match v with
    | some a => (t, a) :: T.filter fun p => p.1 != t
    | none => T.filter fun p => p.1 != t

/-- Reading a list table looks up the slot. -/
@[simp] theorem getElem_list (T : List (ℤ × α)) (t : ℤ) : T[t] = T.lookup t := rfl

/-- Writing a value to a list table replaces the entry of the slot. -/
@[simp] theorem set_list_some (T : List (ℤ × α)) (t : ℤ) (a : α) :
    set T t (some a) = (t, a) :: T.filter fun p => p.1 != t := rfl

/-- Writing `⊥` to a list table removes the entry of the slot. -/
@[simp] theorem set_list_none (T : List (ℤ × α)) (t : ℤ) :
    set T t none = T.filter fun p => p.1 != t := rfl

/-- Removing the entry of slot `t` empties that slot and leaves the other slots unchanged. -/
theorem lookup_filter_ne (T : List (ℤ × α)) (t e : ℤ) :
    (T.filter fun p => p.1 != t).lookup e = if e = t then none else T.lookup e := by
  induction T with
  | nil => simp
  | cons p T ih =>
    simp only [List.filter_cons]
    grind

/-- Writing value `v` to slot `t` of a list table sets that slot to `v` and leaves all others
unchanged. -/
theorem lookup_set_list (T : List (ℤ × α)) (t e : ℤ) (v : Option α) :
    (set T t v).lookup e = if e = t then v else T.lookup e := by
  cases v with
  | none => exact lookup_filter_ne T t e
  | some a =>
    rw [set_list_some, List.lookup_cons, lookup_filter_ne]
    grind

/-! ## Bit tables -/

/-- A table of bits given by the set of epochs whose bit is 1. -/
instance : EpochTable (Finset ℤ) Bool where
  get T t := decide (t ∈ T)
  set T t b := if b then insert t T else T.erase t

/-- Reading a table of bits tests membership. -/
@[simp] theorem getElem_finset (T : Finset ℤ) (t : ℤ) : T[t] = decide (t ∈ T) := rfl

/-- Writing 1 to a table of bits inserts the epoch. -/
@[simp] theorem set_finset_true (T : Finset ℤ) (t : ℤ) : set T t true = insert t T := rfl

/-- Writing 0 to a table of bits erases the epoch. -/
@[simp] theorem set_finset_false (T : Finset ℤ) (t : ℤ) : set T t false = T.erase t := rfl

/-! ## Ciphertext acknowledgements -/

/-- The greatest nonnegative epoch `t` with both `t` and `t - 1` in `ctRec`, or zero
if no such epoch exists. -/
def sendingHorizon (ctRec : Finset ℤ) : ℕ :=
  (ctRec.filter fun t => t - 1 ∈ ctRec).sup Int.toNat

/-- Adding ciphertext acknowledgements cannot decrease the sending horizon. -/
theorem sendingHorizon_mono {ctRec ctRec' : Finset ℤ} (h : ctRec ⊆ ctRec') :
    sendingHorizon ctRec ≤ sendingHorizon ctRec' := by
  apply Finset.sup_mono
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨h ht.1, h ht.2⟩

/-- Two consecutive acknowledgements bound the sending horizon from below. -/
theorem le_sendingHorizon {ctRec : Finset ℤ} {t : ℕ} (ht : (t : ℤ) ∈ ctRec)
    (hprev : (t : ℤ) - 1 ∈ ctRec) : t ≤ sendingHorizon ctRec := by
  have h : (t : ℤ) ∈ ctRec.filter (fun e => e - 1 ∈ ctRec) := Finset.mem_filter.mpr ⟨ht, hprev⟩
  simpa only [sendingHorizon, Int.toNat_natCast] using Finset.le_sup (f := Int.toNat) h

/-- A positive sending horizon and its predecessor are both acknowledged. -/
theorem sendingHorizon_attained {ctRec : Finset ℤ} (hpos : 0 < sendingHorizon ctRec) :
    (sendingHorizon ctRec : ℤ) ∈ ctRec ∧ (sendingHorizon ctRec : ℤ) - 1 ∈ ctRec := by
  unfold sendingHorizon at *
  set F := ctRec.filter fun t => t - 1 ∈ ctRec
  rcases F.eq_empty_or_nonempty with hemp | hne
  · simp [hemp] at hpos
  · obtain ⟨t, htF, hsup⟩ := Finset.exists_mem_eq_sup F hne Int.toNat
    rw [hsup] at hpos ⊢
    rw [Finset.mem_filter] at htF
    rw [Int.toNat_of_nonneg (show 0 ≤ t by omega)]
    exact htF

end EpochTable
