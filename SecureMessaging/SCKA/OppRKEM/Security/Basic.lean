/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Construction
public import SecureMessaging.SCKA.Security

/-!
# Opp-RKEM-CKA security queries and exposure

The adversary `SecurityAdversary` may send and receive messages, challenge session keys,
corrupt either party and request the coins of a send.

A corruption exposes a positive epoch `t` exactly when the party retains the decapsulation
key for `t` or the fresh decapsulation key for `t + 1` (`mem_vuln_iff`). A send that reveals
coins exposes the positive epochs in `{e, e + 1}`, where `e` is the new responder epoch.
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- The full SCKA oracle interface for Opp-RKEM. -/
abbrev securitySpec {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (Sym : Type) :=
  SCKAScheme.sckaSecuritySpec (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
    (Message Sym) (SendRand leak.KeygenRand leak.EncRand)

/-- An adversary with access to sends, deliveries, challenges, corruptions, and leaking sends. -/
abbrev SecurityAdversary {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (Sym : Type) := OracleComp (securitySpec leak Sym) Bool

/-- The result of a leaking send with its coins discarded. -/
def eraseSendRand
    (out : Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand RKey REnc)) :
    Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym) :=
  out.map fun (key, msg, epoch, st, _) => (key, msg, epoch, st)

/-- Discarding the coins of a leaking send recovers the ordinary send computation. -/
theorem sendRleak_forget (role : RKEMScheme.Role) (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : State Par EK DK CT Sym) :
    (do
      let out ← sendRleak role rkem leak ecEk ecCt st
      pure (eraseSendRand out)) = send role rkem ecEk ecCt st := by
  rw [send_eq_map_sendRleak role rkem leak, map_eq_bind_pure_comp]
  rfl

/-! ## Exposure by corruption and send randomness -/

/-- The positive epochs exposed by revealing coins for responder epoch `e`. -/
def roundExposure (e : ℤ) : Finset ℕ := positiveEpochs {e, e + 1}

/-- A positive retained secret-key epoch is vulnerable, whether the key is fresh or updated. -/
private theorem mem_vuln_of_secret (st : State Par EK DK CT Sym) {e : ℤ} {dk : DK}
    (he : 0 < e) (hdk : (e, dk) ∈ st.req.dk) : e.toNat ∈ vuln st := by
  apply Finset.mem_image.mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨?_, he⟩, rfl⟩
  apply Finset.mem_union_left
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, dk), hdk, rfl⟩)

/-- A retained fresh secret key also exposes the immediately preceding positive epoch. -/
private theorem mem_vuln_of_fresh_secret (st : State Par EK DK CT Sym) {e : ℤ} {dk : DK}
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

/-- The exposure set contains exactly the positive members of `{e, e + 1}`. -/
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
