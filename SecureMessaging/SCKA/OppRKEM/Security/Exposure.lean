/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Basic

/-!
# Secret keys excluded by an Opp-RKEM challenge

A corruption exposes epoch `t > 0` precisely when the state retains the secret key for `t`,
or retains a fresh secret key for `t + 1`. Thus a permitted corruption cannot return either
secret key needed to decrypt or freshly encapsulate at the challenged epoch.
-/

@[expose] public section

namespace oppRkemCKA

variable {Par EK DK CT Sym RKey REnc : Type}

/-- A positive retained secret-key epoch is vulnerable, whether the key is fresh or updated. -/
theorem mem_vuln_of_secret (st : State Par EK DK CT Sym) {e : ℤ} {dk : DK}
    (he : 0 < e) (hdk : (e, dk) ∈ st.req.dk) : e.toNat ∈ vuln st := by
  apply Finset.mem_image.mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨?_, he⟩, rfl⟩
  apply Finset.mem_union_left
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, dk), hdk, rfl⟩)

/-- A retained fresh secret key also exposes the immediately preceding positive epoch. -/
theorem mem_vuln_of_fresh_secret (st : State Par EK DK CT Sym) {e : ℤ} {dk : DK}
    (he : 0 < e - 1) (hdk : (e, dk) ∈ st.req.dk) (hfresh : e ∉ st.req.updated) :
    (e - 1).toNat ∈ vuln st := by
  apply Finset.mem_image.mpr
  refine ⟨e - 1, Finset.mem_filter.mpr ⟨?_, he⟩, rfl⟩
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨?_, hfresh⟩, rfl⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, dk), hdk, rfl⟩)

/-- Corruption vulnerability is exactly retention of the receiving secret key or the following
fresh secret key, restricted to positive epochs. -/
theorem mem_vuln_iff (st : State Par EK DK CT Sym) (t : ℕ) :
    t ∈ vuln st ↔ 0 < t ∧
      ((∃ dk, ((t : ℤ), dk) ∈ st.req.dk) ∨
        ((∃ dk, ((t : ℤ) + 1, dk) ∈ st.req.dk) ∧ (t : ℤ) + 1 ∉ st.req.updated)) := by
  constructor
  · intro ht
    obtain ⟨e, he, het⟩ := Finset.mem_image.mp ht
    obtain ⟨he, hpos⟩ := Finset.mem_filter.mp he
    have heq : e = (t : ℤ) := by omega
    subst e
    refine ⟨by omega, ?_⟩
    rcases Finset.mem_union.mp he with hstored | hfresh
    · obtain ⟨⟨e, dk⟩, hdk, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hstored)
      simp only at he
      subst e
      exact Or.inl ⟨dk, hdk⟩
    · obtain ⟨e, he, het⟩ := Finset.mem_image.mp hfresh
      obtain ⟨hstored, hfresh⟩ := Finset.mem_filter.mp he
      have heq : e = (t : ℤ) + 1 := by omega
      subst e
      obtain ⟨⟨e, dk⟩, hdk, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hstored)
      simp only at he
      subst e
      exact Or.inr ⟨⟨dk, hdk⟩, hfresh⟩
  · rintro ⟨ht, ⟨dk, hdk⟩ | ⟨⟨dk, hdk⟩, hfresh⟩⟩
    · simpa using mem_vuln_of_secret st (e := (t : ℤ)) (by omega) hdk
    · simpa using mem_vuln_of_fresh_secret st (e := (t : ℤ) + 1) (by omega) hdk hfresh

/-- A state whose corruption does not expose `t > 0` contains no receiving secret key for `t`. -/
theorem secret_absent_of_not_vulnerable (st : State Par EK DK CT Sym) {t : ℕ}
    (ht : 0 < t) (hv : t ∉ vuln st) (dk : DK) : ((t : ℤ), dk) ∉ st.req.dk := by
  intro hdk
  exact hv ((mem_vuln_iff st t).mpr ⟨ht, Or.inl ⟨dk, hdk⟩⟩)

/-- If a state does not expose `t > 0`, any retained secret key for `t + 1` is already updated. -/
theorem secret_updated_of_not_vulnerable (st : State Par EK DK CT Sym) {t : ℕ} {dk : DK}
    (ht : 0 < t) (hv : t ∉ vuln st) (hdk : ((t : ℤ) + 1, dk) ∈ st.req.dk) :
    (t : ℤ) + 1 ∈ st.req.updated := by
  by_contra hfresh
  exact hv ((mem_vuln_iff st t).mpr ⟨ht, Or.inr ⟨⟨dk, hdk⟩, hfresh⟩⟩)

/-- The two positive epochs excluded by an encapsulation are its own and the next epoch. -/
theorem mem_roundExposure_iff (e : ℤ) (t : ℕ) :
    t ∈ roundExposure e ↔ 0 < t ∧ ((t : ℤ) = e ∨ (t : ℤ) = e + 1) := by
  constructor
  · intro ht
    obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp ht
    obtain ⟨hi, hpos⟩ := Finset.mem_filter.mp hi
    have heq : i = (t : ℤ) := by omega
    subst i
    exact ⟨by omega, by simpa using hi⟩
  · rintro ⟨ht, he⟩
    exact Finset.mem_image.mpr ⟨(t : ℤ),
      Finset.mem_filter.mpr ⟨by simpa using he, by omega⟩, by simp⟩

end oppRkemCKA
