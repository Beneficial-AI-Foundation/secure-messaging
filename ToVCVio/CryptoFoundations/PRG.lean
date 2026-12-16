/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
module

public import VCVio.CryptoFoundations.PRG

/-!
# Key derivation with an adversarially chosen label

This module defines the security game for a key-derivation function `kdf : K → ℕ → R` whose
label is chosen by the adversary. It is the PRG game of VCVio for the family of generators
`u ↦ kdf u ℓ`, indexed by the label `ℓ`.

- An *adversary* `C : KDFContextAdversary R` chooses a label `ℓ` and then, given a value in `R`,
  outputs a bit.
- The *experiment* `kdfContextExp kdf C derived` gives `C` the derived value `kdf u ℓ` for a
  uniform `u : K` if `derived`, and a uniform value in `R` otherwise. For a fixed label `ℓ`, it
  is the PRG experiment for the map `u ↦ kdf u ℓ` (`kdfExp`).
- The *advantage* `kdfAdvantage kdf C` is the absolute difference between the probabilities that
  `C` outputs `true` in the two experiments.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRGScheme

/-- The PRG experiment for the map `u ↦ kdf u ℓ`: the distinguisher `D` receives a derived value
if `derived`, and a uniform value otherwise. -/
-- ANCHOR: kdfExp
def kdfExp {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R]
    (ℓ : ℕ) (D : R → ProbComp Bool) (derived : Bool) : ProbComp Bool :=
  if derived then PRGScheme.prgRealExperiment ⟨(kdf · ℓ)⟩ D
  else PRGScheme.prgIdealExperiment D
-- ANCHOR_END: kdfExp

/-- A distinguisher that chooses a label and retains state before receiving a value in `R`. -/
-- ANCHOR: KDFContextAdversary
structure KDFContextAdversary (R : Type) where
  /-- The information kept between choosing the label and guessing. -/
  State : Type
  /-- Choose the label and the kept information. -/
  context : ProbComp (ℕ × State)
  /-- Guess from the kept information and the value received. -/
  guess : State → R → ProbComp Bool
-- ANCHOR_END: KDFContextAdversary

/-- Choose the label and retained state, then run the PRG experiment at that label. -/
-- ANCHOR: kdfContextExp
def kdfContextExp {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R]
    (C : KDFContextAdversary R) (derived : Bool) : ProbComp Bool := do
  let (ℓ, st) ← C.context
  kdfExp kdf ℓ (C.guess st) derived
-- ANCHOR_END: kdfContextExp

/-- The distance between the output distributions of `C` for derived and for uniform values. -/
-- ANCHOR: kdfAdvantage
noncomputable def kdfAdvantage {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R] (C : KDFContextAdversary R) : ℝ :=
  (𝒟[kdfContextExp kdf C true].boolDist 𝒟[kdfContextExp kdf C false]).toReal
-- ANCHOR_END: kdfAdvantage

end PRGScheme
