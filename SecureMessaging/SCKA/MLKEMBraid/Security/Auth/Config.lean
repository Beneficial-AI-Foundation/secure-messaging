/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Correctness
public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure
public import SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Games
public import SecureMessaging.SCKA.Security.Hybrids

/-!
# Parameters of the authenticated Braid proof games

All games use the same incremental KEM and randomness leakage as the protocol. In particular,
the distribution of the first-stage sample, including its disclosed randomness, may depend on
the public-key header.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Braid.Auth.Proof

/-- Parameters of Braid together with the leakage of its incremental KEM. -/
structure Config extends Braid.Parameters ProbComp where
  /-- The joint samplers of the KEM operations and their disclosed randomness. -/
  irl : kem.IncrementalRandLeak inc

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
abbrev securitySpec (P : Config) (AuthState : Type) := Auth.Spec P.toParameters AuthState P.irl

/-- A Boolean-output adversary in the security game. -/
abbrev SecurityAdversary (P : Config) (AuthState : Type) :=
  Auth.Adversary P.toParameters AuthState P.irl

/-- The exposure policy for either party. -/
abbrev vuln (P : Config) (AuthState : Type) := Braid.vuln P.toParameters P.irl AuthState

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

/-- Corruption exposes the authenticator epoch, and both neighboring epochs if the party
retains a KEM secret of its stored epoch. -/
theorem mem_vuln_corrupt {st : PartyState P AuthState} {t : ℕ} :
    t ∈ (vuln P AuthState).corrupt st ↔
      t = st.authEpoch ∨ (st.holdsSecret = true ∧ (t = st.epoch ∨ t = st.epoch + 1)) := by
  cases h : st.holdsSecret <;> cases ha : st.authUpdated <;>
    simp [vuln, Braid.vuln, State.authEpoch, h, ha]
  omega

/-- A state retaining a KEM secret exposes its epoch and the next epoch on corruption. -/
theorem mem_vuln_corrupt_of_holdsSecret {st : PartyState P AuthState} (h : st.holdsSecret = true) :
    st.epoch ∈ (vuln P AuthState).corrupt st ∧ st.epoch + 1 ∈ (vuln P AuthState).corrupt st :=
  ⟨mem_vuln_corrupt.mpr (Or.inr ⟨h, Or.inl rfl⟩),
   mem_vuln_corrupt.mpr (Or.inr ⟨h, Or.inr rfl⟩)⟩

end Braid.Auth.Proof
