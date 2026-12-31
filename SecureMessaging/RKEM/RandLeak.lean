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
from the public parameter and the coins returned by key generation. For either party,
reconstructing the pair preserves the joint distribution of the pair and its coins.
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

/-- Recovering the fresh pair from its coins preserves the full output of key generation. -/
theorem KeygenReconstruction.reconstruct {leak : rkem.RandLeak}
    (h : leak.KeygenReconstruction) (role : Role) (par : Par) :
    (do
      let out ← role.keygenRleak leak par
      pure (h.forRole role par out.2, out.2)) = role.keygenRleak leak par := by
  conv_rhs => rw [← bind_pure (role.keygenRleak leak par)]
  apply bind_congr_of_forall_mem_support
  intro out hout
  simp [h.forRole_eq role par out hout]

/-- At fixed `par`, a party's generation coins determine at most one possible fresh pair. -/
theorem KeygenReconstruction.eq_of_same_coins {leak : rkem.RandLeak}
    (h : leak.KeygenReconstruction) (role : Role) (par : Par)
    (keys keys' : EK × DK) (coins : leak.KeygenRand)
    (hkeys : (keys, coins) ∈ support (role.keygenRleak leak par))
    (hkeys' : (keys', coins) ∈ support (role.keygenRleak leak par)) : keys = keys' :=
  (h.forRole_eq role par _ hkeys).symm.trans (h.forRole_eq role par _ hkeys')

end RKEMScheme.RandLeak
