/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.RandLeak
public import SecureMessaging.RKEM.FromKEM.Construction
public import SecureMessaging.RKEM.FromDDHNonFS.Construction

/-!
# Fresh-key reconstruction for the implemented RKEMs

The DH instance reconstructs a pair from its sampled scalar. The KEM instance inherits
reconstruction from the underlying KEM key-generation coins.
-/

@[expose] public section

open OracleComp

namespace kemRKEM

/-- The KEM construction inherits fresh-key reconstruction from the underlying KEM. -/
def keygenReconstruction {K PK SK C : Type} (kem : KEMScheme ProbComp K PK SK C)
    (total : KEMScheme.TotalDecaps kem) (leak : kem.RandLeak)
    (keygen : leak.KeygenRand → PK × SK)
    (h : ∀ out, out ∈ support leak.keygenRleak → keygen out.2 = out.1) :
    (randLeak kem total leak).KeygenReconstruction where
  keygenA := fun _ => keygen
  keygenB := fun _ => keygen
  keygenA_eq := fun _ => h
  keygenB_eq := fun _ => h

end kemRKEM

namespace ddhRKEM

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]

/-- In DH, the generation coins are precisely the secret scalar. -/
def keygenReconstruction (gen : G) : (randLeak (F := F) gen).KeygenReconstruction where
  keygenA := fun (_ : Unit) (x : F) => (x • gen, x)
  keygenB := fun (_ : Unit) (x : F) => (x • gen, x)
  keygenA_eq := by
    intro par out hout
    change out ∈ support (do
      let x ← $ᵗ F
      pure ((x • gen, x), x)) at hout
    rw [mem_support_bind_iff] at hout
    simp only [mem_support_pure_iff] at hout
    obtain ⟨x, _, rfl⟩ := hout
    rfl
  keygenB_eq := by
    intro par out hout
    change out ∈ support (do
      let x ← $ᵗ F
      pure ((x • gen, x), x)) at hout
    rw [mem_support_bind_iff] at hout
    simp only [mem_support_pure_iff] at hout
    obtain ⟨x, _, rfl⟩ := hout
    rfl

end ddhRKEM
