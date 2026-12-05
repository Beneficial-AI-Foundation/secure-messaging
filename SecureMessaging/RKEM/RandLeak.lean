/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Defs

/-!
# Reconstructing RKEM fresh keys from generation coins

The marginal equations in `RKEMScheme.RandLeak` do not imply that returned coins determine
the generated pair. `KeygenReconstruction` states this additional property explicitly.
It lets a reduction reconstruct the fresh keys omitted from the updated-key and ciphertext
simulatability views, which include their generation coins.
-/

@[expose] public section

namespace RKEMScheme.RandLeak

open OracleComp

variable {Par EK DK CT K : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}

/-- Pure reconstruction of both parties' fresh key pairs from public parameters and generation
coins. The equations apply to every possible result of the leaking key-generation algorithms. -/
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

/-- Reconstructing A's pair from the coins preserves the complete output distribution,
including the coins themselves. -/
theorem keygenA_reconstruct {leak : rkem.RandLeak} (h : leak.KeygenReconstruction) (par : Par) :
    (do
      let out ← leak.rkeygenAFreshRleak par
      pure (h.keygenA par out.2, out.2)) = leak.rkeygenAFreshRleak par := by
  conv_rhs => rw [← bind_pure (leak.rkeygenAFreshRleak par)]
  apply bind_congr_of_forall_mem_support
  intro out hout
  simp [h.keygenA_eq par out hout]

/-- The version of `keygenA_reconstruct` for B. -/
theorem keygenB_reconstruct {leak : rkem.RandLeak} (h : leak.KeygenReconstruction) (par : Par) :
    (do
      let out ← leak.rkeygenBFreshRleak par
      pure (h.keygenB par out.2, out.2)) = leak.rkeygenBFreshRleak par := by
  conv_rhs => rw [← bind_pure (leak.rkeygenBFreshRleak par)]
  apply bind_congr_of_forall_mem_support
  intro out hout
  simp [h.keygenB_eq par out hout]

/-- Under reconstruction, A cannot return different pairs with the same generation coins. -/
theorem keygenA_eq_of_same_coins {leak : rkem.RandLeak} (h : leak.KeygenReconstruction)
    (par : Par) (keys keys' : EK × DK) (coins : leak.KeygenRand)
    (hkeys : (keys, coins) ∈ support (leak.rkeygenAFreshRleak par))
    (hkeys' : (keys', coins) ∈ support (leak.rkeygenAFreshRleak par)) : keys = keys' :=
  (h.keygenA_eq par _ hkeys).symm.trans (h.keygenA_eq par _ hkeys')

end RKEMScheme.RandLeak
