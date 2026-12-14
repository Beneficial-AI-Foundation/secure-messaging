/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.MLKEMBraid.Construction
public import SecureMessaging.SCKA.Security

/-!
# Security queries for authenticated ML-KEM Braid

An `Adversary` queries the SCKA oracles in `Spec`. The bound `SCKAScheme.SecuritySendQueryBound`
counts ordinary and leaking sends across both parties.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Braid.Auth

open Braid

/-- The SCKA security interface for Braid with authenticator states in `AuthState`. -/
abbrev Spec (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  SCKAScheme.sckaSecuritySpec (State P AuthState) (State P AuthState)
    P.EpochKey (Message P.Sym) (SendRand irl.KeygenRand irl.Encaps1Rand)

/-- A Boolean-output adversary for `Spec`. -/
abbrev Adversary (P : Parameters ProbComp) (AuthState : Type)
    (irl : P.kem.IncrementalRandLeak P.inc) :=
  OracleComp (Spec P AuthState irl) Bool

end Braid.Auth
