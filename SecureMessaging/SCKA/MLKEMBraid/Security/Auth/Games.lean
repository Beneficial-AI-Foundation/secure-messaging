/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Construction
public import SecureMessaging.SCKA.Security

/-!
# Games of authenticated ML-KEM Braid

The oracle interface of the SCKA security game of ML-KEM Braid with a ratcheted authenticator of
state type `AuthState` (`Spec`), and its adversaries (`Adversary`). The bound on the send queries
of an adversary is `SCKAScheme.SecuritySendQueryBound`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Braid.Auth

open Braid

/-- The oracle interface of the SCKA security game of ML-KEM Braid with authenticator states in
`AuthState`. -/
abbrev Spec (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  SCKAScheme.sckaSecuritySpec (State P AuthState) (State P AuthState)
    P.EpochKey (Message P.Sym) (SendRand irl.KeygenRand irl.Encaps1Rand)

/-- An adversary with Boolean output for the interface `Spec P AuthState irl`. -/
abbrev Adversary (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  OracleComp (Spec P AuthState irl) Bool

end Braid.Auth
