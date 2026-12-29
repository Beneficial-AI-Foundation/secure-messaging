/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.AEAD.GCM

/-!
# GCM: GHASH encoding domain and injectivity

The block sequence `A ‖ 0ᵛ ‖ C ‖ 0ᵘ ‖ [len(A)]₆₄ ‖ [len(C)]₆₄` that GCM feeds to its keyed
hash GHASH (`gcmEncode`), the bound `maxBlocks` on its length, and its injectivity on
`SupportedAAD × BitVec L`. The positional form `gcmEncode_tail_distinct` is what the GHASH
almost-XOR-universality bound (`GhashAXU.lean`) consumes.
-/

@[expose] public section

namespace GCM

/-! ## The GHASH encoding map -/

/-- The block sequence GCM feeds to GHASH, `A ‖ 0ᵛ ‖ C ‖ 0ᵘ ‖ [len(A)]₆₄ ‖ [len(C)]₆₄`
(NIST SP 800-38D §7.1 steps 4–5), as a map on the AEAD domain. Definitionally equal to
`gcmEncrypt`'s GHASH argument. -/
-- ANCHOR: gcmEncode
def gcmEncode {L : ℕ} (ad : SupportedAAD) (c : BitVec L) : List (BitVec 128) :=
  padBlocks ad.val.2 ++ padBlocks c ++ [BitVec.ofNat 64 ad.val.1 ++ BitVec.ofNat 64 L]
-- ANCHOR_END: gcmEncode

/-! ## Block budget -/

/-- The number of 128-bit blocks in an `L`-bit message, `⌈L/128⌉`. -/
def numBlocks (L : ℕ) : ℕ := (L + 127) / 128

/-- The largest AAD bit-length `ValidAADLength` admits (NIST SP 800-38D §5.2.1.1). -/
def lenAMax : ℕ := 2 ^ 64 - 8

/-- `maxBlocks L = ⌈lenAMax/128⌉ + ⌈L/128⌉ + 1`, an upper bound on the number of blocks of
`gcmEncode ad c` for every supported AAD `ad` and `c : BitVec L`. The GHASH AXU bound is
`maxBlocks L / 2¹²⁸`. -/
def maxBlocks (L : ℕ) : ℕ := (lenAMax + 127) / 128 + (L + 127) / 128 + 1

theorem lenAMax_blocks : (lenAMax + 127) / 128 = 2 ^ 57 := by
  simp only [lenAMax, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv]

@[simp] theorem length_padBlocks {n : ℕ} (x : BitVec n) :
    (padBlocks x).length = (n + 127) / 128 := by
  simp only [padBlocks, List.length_map, List.length_range]

theorem le_lenAMax (ad : SupportedAAD) : ad.val.1 ≤ lenAMax := by
  have hle : ad.val.1 ≤ 2 ^ 64 - 1 := ad.property.1
  have hdvd : 8 ∣ ad.val.1 := ad.property.2
  have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  change ad.val.1 ≤ 2 ^ 64 - 8
  omega

theorem gcmEncode_length_le {L : ℕ} (ad : SupportedAAD) (c : BitVec L) :
    (gcmEncode ad c).length ≤ maxBlocks L := by
  have h : (ad.val.1 + 127) / 128 ≤ (lenAMax + 127) / 128 :=
    Nat.div_le_div_right (by have := le_lenAMax ad; omega)
  simp only [gcmEncode, maxBlocks, List.length_append, length_padBlocks,
    List.length_cons, List.length_nil]
  omega

/-! ## Injectivity helpers -/

theorem ofNat64_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h' : a % 2 ^ 64 = b % 2 ^ 64 := by
    simpa only [Nat.reducePow, BitVec.toNat_ofNat] using BitVec.toNat_inj.mpr h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- Bit `i` of `x` is bit `i % 128` of block `i / 128`, for all `i`: out-of-range reads are
`false` on both sides. -/
theorem getMsbD_paddedBlock {n : ℕ} (x : BitVec n) (i : ℕ) :
    (paddedBlock x (i / 128)).getMsbD (i % 128) = x.getMsbD i := by
  have hm : i % 128 < 128 := Nat.mod_lt _ (by omega)
  simp only [paddedBlock, BitVec.getMsbD_cast, BitVec.getMsbD_ofBoolListBE,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some]
  rw [Nat.div_add_mod]

theorem padBlocks_injective {n : ℕ} : Function.Injective (padBlocks (n := n)) := by
  intro x y h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have hlen : i / 128 < (n + 127) / 128 := by omega
  have hblock : paddedBlock x (i / 128) = paddedBlock y (i / 128) := by
    have h' := congrArg (fun l => l[i / 128]?) h
    simpa only [padBlocks, List.getElem?_map, List.getElem?_range hlen, Option.map_some,
        Option.some.injEq] using h'
  rw [← getMsbD_paddedBlock x i, ← getMsbD_paddedBlock y i, hblock]

theorem lenBlock_ne_of_ne {L : ℕ} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hab : a ≠ b) :
    BitVec.ofNat 64 a ++ BitVec.ofNat 64 L ≠ BitVec.ofNat 64 b ++ BitVec.ofNat 64 L :=
  fun h => hab (ofNat64_inj ha hb ((BitVec.append_left_inj _).mp h))

/-! ## Tail-aligned distinctness: the unequal-lenA case -/

theorem gcmEncode_reverse_getD_zero {L : ℕ} (ad : SupportedAAD) (c : BitVec L) :
    (gcmEncode ad c).reverse.getD 0 0 = BitVec.ofNat 64 ad.val.1 ++ BitVec.ofNat 64 L := by
  simp only [gcmEncode, Nat.reduceAdd, List.append_assoc, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, BitVec.ofNat_eq_ofNat,
      List.getD_eq_getElem?_getD, List.length_cons, List.length_append, List.length_reverse,
      length_padBlocks, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, getElem?_pos,
      List.getElem_cons_zero, Option.getD_some]

theorem gcmEncode_getLast_ne_of_lenA_ne {L : ℕ} {ad ad' : SupportedAAD}
    (h : ad.val.1 ≠ ad'.val.1) (c c' : BitVec L) :
    (gcmEncode ad c).reverse.getD 0 0 ≠ (gcmEncode ad' c').reverse.getD 0 0 := by
  rw [gcmEncode_reverse_getD_zero, gcmEncode_reverse_getD_zero]
  exact lenBlock_ne_of_ne (by have := ad.property.1; omega) (by have := ad'.property.1; omega) h

/-! ## Equal-lenA case and the assembled theorems -/

theorem gcmEncode_length_eq_of_lenA_eq {L : ℕ} {ad ad' : SupportedAAD}
    (h : ad.val.1 = ad'.val.1) (c c' : BitVec L) :
    (gcmEncode ad c).length = (gcmEncode ad' c').length := by
  simp only [gcmEncode, Nat.reduceAdd, h, List.append_assoc, List.length_append, length_padBlocks,
      List.length_cons, List.length_nil, zero_add]

theorem gcmEncode_ne_of_lenA_eq {L : ℕ} {ad ad' : SupportedAAD} {c c' : BitVec L}
    (hlen : ad.val.1 = ad'.val.1) (hne : (ad, c) ≠ (ad', c')) :
    gcmEncode ad c ≠ gcmEncode ad' c' := by
  obtain ⟨⟨a, x⟩, hx⟩ := ad
  obtain ⟨⟨a', x'⟩, hx'⟩ := ad'
  dsimp only at hlen
  subst hlen
  intro h
  simp only [gcmEncode] at h
  obtain ⟨h₁, -⟩ := List.append_inj h (by simp only [List.length_append, length_padBlocks])
  obtain ⟨hA, hC⟩ := List.append_inj h₁ (by simp only [length_padBlocks])
  obtain rfl := padBlocks_injective hA
  obtain rfl := padBlocks_injective hC
  exact hne rfl

theorem exists_getD_ne_of_ne {α : Type _} (d : α) {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) (hne : l₁ ≠ l₂) :
    ∃ i, l₁.getD i d ≠ l₂.getD i d := by
  by_contra hc
  push Not at hc
  refine hne (List.ext_getElem hlen fun i h₁ h₂ => ?_)
  have h := hc i
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some, Option.getD_some] at h

/-- Let `p ≠ q` in `SupportedAAD × BitVec L`. Then `gcmEncode p` and `gcmEncode q` differ at
some position `i`, counted from `0` at the last block, reading missing blocks as `0`. Counting
from the end makes this a statement about polynomial coefficients: in
`ghash h [X₁, …, Xₘ] = X₁·hᵐ ⊕ ⋯ ⊕ Xₘ·h` the block at position `i` multiplies `hⁱ⁺¹` whatever
the length `m`. -/
theorem gcmEncode_tail_distinct {L : ℕ} {p q : SupportedAAD × BitVec L}
    (h : p ≠ q) :
    ∃ i, ((gcmEncode p.1 p.2).reverse).getD i 0 ≠ ((gcmEncode q.1 q.2).reverse).getD i 0 := by
  by_cases hlen : p.1.val.1 = q.1.val.1
  · have hne : gcmEncode p.1 p.2 ≠ gcmEncode q.1 q.2 := gcmEncode_ne_of_lenA_eq hlen h
    have hlens : ((gcmEncode p.1 p.2).reverse).length = ((gcmEncode q.1 q.2).reverse).length := by
      simpa only [List.length_reverse] using gcmEncode_length_eq_of_lenA_eq hlen p.2 q.2
    exact exists_getD_ne_of_ne 0 hlens fun hr => hne (List.reverse_injective hr)
  · exact ⟨0, gcmEncode_getLast_ne_of_lenA_ne hlen p.2 q.2⟩

/-- The GHASH encoding `(A, C) ↦ gcmEncode A C` is injective on `SupportedAAD × BitVec L`. -/
theorem gcmEncode_injective {L : ℕ} :
    Function.Injective (fun p : SupportedAAD × BitVec L => gcmEncode p.1 p.2) := by
  intro p q h
  by_contra hne
  obtain ⟨i, hi⟩ := gcmEncode_tail_distinct hne
  exact hi (by simp only at h; rw [h])

end GCM
