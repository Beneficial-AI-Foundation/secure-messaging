/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Correctness
public import SecureMessaging.SCKA.MLKEMBraid.Security.Exposure
public import SecureMessaging.SCKA.Security.Hybrids
public import ToVCVio.CryptoFoundations.PRF

/-!
# Setting of the Braid security proof

This module fixes the objects that every game of the Braid security proof uses.

- The *security interface* `Braid.securitySpec`: ordinary and leaking sends, deliveries of
  recorded messages, challenges of epoch keys and corruptions of either party. A *security
  adversary* (`Braid.SecurityAdversary`) is a computation over this interface that outputs a bit.
- The *key-derivation PRF* `P.kdfPRF`: the function `P.kdfOK` as a PRF whose key is a uniform KEM
  shared secret and whose input is the epoch.
- A *configuration* `P : Config`: Braid parameters, the randomness leakage `P.irl` of their
  incremental KEM, and a flag `P.keyed` that selects the exposure policy.
- The assumption `P.DecodersSound`: the four stream decoders of `P` are sound for their erasure
  codes.
- The *exposure policy* `vuln P AuthState`: the *keyed policy* `Braid.vuln` if `P.keyed`, for an
  authenticator updated with epoch keys (`vuln_of_keyed`), and the *unkeyed policy*
  `Braid.vulnUnkeyed` otherwise, for an authenticator whose update ignores the epoch key
  (`vuln_of_not_keyed`).
- The *secret span* `P.secretSpan e`: the epochs that the policy exposes together with a KEM
  secret or fresh coins of an epoch `e`, namely `e`, and under the keyed policy also `e + 1`.
- The *security oracles* `securityImpl schemeOf chall`: the SCKA security oracles under `vuln`,
  for the scheme `schemeOf s` chosen from the current game state `s` and the challenge oracle
  `chall`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Braid

/-- The SCKA security interface for Braid with authenticator states in `AuthState`. -/
abbrev securitySpec (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  SCKAScheme.sckaSecuritySpec (State P AuthState) (State P AuthState)
    P.EpochKey (Message P.Sym) (SendRand irl.KeygenRand irl.Encaps1Rand)

/-- A Boolean-output adversary for `securitySpec`. -/
abbrev SecurityAdversary (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  OracleComp (securitySpec P AuthState irl) Bool

/-- The key-derivation function `P.kdfOK` as a PRF: the key is a uniform KEM shared secret, and
the input is the epoch. -/
def Parameters.kdfPRF (P : Parameters ProbComp) [SampleableType P.K] :
    PRFScheme P.K ℕ P.EpochKey := ⟨$ᵗ P.K, P.kdfOK⟩

end Braid

namespace Braid.Security

/-- Parameters of Braid together with the leakage of its incremental KEM. -/
structure Config extends Braid.Parameters ProbComp where
  /-- The joint samplers of the KEM operations and their disclosed randomness. -/
  irl : kem.IncrementalRandLeak inc
  /-- Whether the exposure policy is the keyed one, for an authenticator updated with epoch keys. -/
  keyed : Bool

/-- The epochs exposed together with a KEM secret or fresh coins of the epoch `e`: `e`, and under
the keyed policy also `e + 1`, whose authenticator state is determined by the key of `e`. -/
def Config.secretSpan (P : Config) (e : ℕ) : Finset ℕ := if P.keyed then {e, e + 1} else {e}

/-- Soundness of the header, public-key-vector and two ciphertext stream decoders. -/
structure Config.DecodersSound (P : Config) : Prop where
  /-- Soundness for authenticated headers. -/
  hdr : P.decHdr.Sound P.ecpHdr
  /-- Soundness for encapsulation-key vectors. -/
  ek : P.decEk.Sound P.ecpEk
  /-- Soundness for first ciphertext components. -/
  ct1 : P.decCt1.Sound P.ecpCt1
  /-- Soundness for authenticated second ciphertext components. -/
  ct2 : P.decCt2.Sound P.ecpCt2

/-- The native party state of the protocol. -/
abbrev PartyState (P : Config) (AuthState : Type) := Braid.State P.toParameters AuthState

/-- The state of the two parties and of the SCKA game. -/
abbrev GameState (P : Config) (AuthState : Type) := Braid.GameState P.toParameters AuthState

/-- The security query interface, including corruptions and leaking sends. -/
abbrev securitySpec (P : Config) (AuthState : Type) :=
  Braid.securitySpec P.toParameters AuthState P.irl

/-- A Boolean-output adversary in the security game. -/
abbrev SecurityAdversary (P : Config) (AuthState : Type) :=
  Braid.SecurityAdversary P.toParameters AuthState P.irl

/-- The exposure policy for either party: `Braid.vuln` if `P.keyed`, and `Braid.vulnUnkeyed`
otherwise. -/
def vuln (P : Config) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (PartyState P AuthState)
      (SendRand P.irl.KeygenRand P.irl.Encaps1Rand) where
  corrupt st :=
    if st.holdsSecret then P.secretSpan st.epoch
    else if P.keyed then (if st.authUpdated then {st.epoch + 1} else {st.epoch})
    else ∅
  rleak st _ := if st.samplesRand then P.secretSpan st.epoch else ∅

/-- Braid with the authentication and key sampling specified by the caller. -/
abbrev scheme (P : Config) {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (sampleInitKey : ProbComp InitKey) :=
  Braid.scheme P.toParameters auth P.irl sampleInitKey

variable {P : Config} {InitKey AuthState : Type}

/-- Security oracles parameterized by the scheme at the current state and the challenge oracle. -/
abbrev securityImpl [DecidableEq P.EpochKey]
    (schemeOf : GameState P AuthState → SCKAScheme ProbComp InitKey
      (PartyState P AuthState) (PartyState P AuthState) P.EpochKey (Message P.Sym)
      (SendRand P.irl.KeygenRand P.irl.Encaps1Rand))
    (chall : QueryImpl (ℕ →ₒ Option P.EpochKey) (StateT (GameState P AuthState) ProbComp)) :
    QueryImpl (securitySpec P AuthState) (StateT (GameState P AuthState) ProbComp) :=
  SCKAScheme.securityImplAt schemeOf chall (vuln P AuthState) (vuln P AuthState)

/-- The encapsulation-key sender of epoch `t`: A at odd epochs, B at even epochs. -/
def generatorOf (t : ℕ) : Bool := decide (t % 2 = 1)

/-- Every policy exposes `e` together with a KEM secret or fresh coins of `e`. -/
theorem mem_secretSpan_self (e : ℕ) : e ∈ P.secretSpan e := by
  unfold Config.secretSpan
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Nat.left_eq_add, one_ne_zero,
      or_false]

/-- The keyed policy also exposes `e + 1`. -/
theorem succ_mem_secretSpan (hk : P.keyed = true) (e : ℕ) : e + 1 ∈ P.secretSpan e := by
  simp only [Config.secretSpan, hk, ↓reduceIte, Finset.mem_insert, Nat.add_eq_left, one_ne_zero,
      Finset.mem_singleton, or_true]

/-- The keyed policy is `Braid.vuln`. -/
theorem vuln_of_keyed (hk : P.keyed = true) :
    vuln P AuthState = Braid.vuln P.toParameters P.irl AuthState := by
  simp only [vuln, Config.secretSpan, hk, ↓reduceIte, Braid.vuln]

/-- The unkeyed policy is `Braid.vulnUnkeyed`. -/
theorem vuln_of_not_keyed (hk : P.keyed = false) :
    vuln P AuthState = Braid.vulnUnkeyed P.toParameters P.irl AuthState := by
  simp only [vuln, Config.secretSpan, hk, Bool.false_eq_true, ↓reduceIte, vulnUnkeyed]

/-- Corrupting a state that retains a KEM secret exposes `P.secretSpan` of its epoch. -/
theorem vuln_corrupt_of_holdsSecret {st : PartyState P AuthState} (h : st.holdsSecret = true) :
    (vuln P AuthState).corrupt st = P.secretSpan st.epoch := by
  simp only [vuln, h, ↓reduceIte]

/-- Under the keyed policy, corruption exposes the current and next epochs if the party retains a
KEM secret, and only the authenticator epoch otherwise. -/
theorem mem_vuln_corrupt (hk : P.keyed = true) {st : PartyState P AuthState} {t : ℕ} :
    t ∈ (vuln P AuthState).corrupt st ↔
      t = st.authEpoch ∨ (st.holdsSecret = true ∧ (t = st.epoch ∨ t = st.epoch + 1)) := by
  cases h : st.holdsSecret <;> cases ha : st.authUpdated <;>
    simp only [vuln, Config.secretSpan, hk, ↓reduceIte, h, Bool.false_eq_true, ha,
        Finset.mem_singleton, State.authEpoch, false_and, or_false, Finset.mem_insert, true_and,
        or_self_left, iff_or_self]
  omega

end Braid.Security
