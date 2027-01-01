/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Role

/-!
# Reconstructing fresh RKEM key pairs

`KeygenReconstruction` supplies a function for each party that recovers its fresh key pair
from the public parameter and the coins returned by key generation
(`KeygenReconstruction.forRole_eq`).
-/

@[expose] public section

namespace RKEMScheme.RandLeak

open OracleComp

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}

/-- Functions recovering both parties' fresh pairs from `par` and the generation coins,
with evidence that they recover every possible output. -/
-- ANCHOR: KeygenReconstruction
structure KeygenReconstruction (leak : rkem.RandLeak) where
  /-- A's fresh pair determined by its generation coins. -/
  keygenA : Par → leak.KeygenRand → EK × DK
  /-- B's fresh pair determined by its generation coins. -/
  keygenB : Par → leak.KeygenRand → EK × DK
  /-- Reconstruction agrees with every supported output of A's leaking key generation. -/
  keygenA_eq : ∀ par out, out ∈ support (leak.rkeygenAFreshRleak par) →
    keygenA par out.2 = out.1
  /-- Reconstruction agrees with every supported output of B's leaking key generation. -/
  keygenB_eq : ∀ par out, out ∈ support (leak.rkeygenBFreshRleak par) →
    keygenB par out.2 = out.1
-- ANCHOR_END: KeygenReconstruction

/-- Reconstruct the indicated role's fresh pair from generation coins. -/
def KeygenReconstruction.forRole
    {leak : rkem.RandLeak} (h : leak.KeygenReconstruction) :
    Role → Par → leak.KeygenRand → EK × DK
  | .A => h.keygenA
  | .B => h.keygenB

/-- Reconstruction agrees with every possible result of the role-indexed fresh-key sampler. -/
theorem KeygenReconstruction.forRole_eq {leak : rkem.RandLeak}
    (h : leak.KeygenReconstruction) (role : Role) (par : Par)
    (out : (EK × DK) × leak.KeygenRand)
    (hout : out ∈ support (role.keygenRleak leak par)) :
    h.forRole role par out.2 = out.1 := by
  cases role with
  | A => exact h.keygenA_eq par out hout
  | B => exact h.keygenB_eq par out hout

end RKEMScheme.RandLeak
