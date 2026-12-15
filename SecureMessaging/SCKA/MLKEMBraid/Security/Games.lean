/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Construction
public import SecureMessaging.SCKA.Security

/-!
# Security queries for ML-KEM Braid

The SCKA security interface `securitySpec` lets an adversary request ordinary or leaking sends,
deliver recorded messages, challenge epoch keys and corrupt either party. The send bound
`SCKAScheme.SecuritySendQueryBound` counts both kinds of send across both parties.
-/

@[expose] public section

open OracleSpec OracleComp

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

end Braid
