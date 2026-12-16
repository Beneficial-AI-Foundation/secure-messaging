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

- An *adversary* `adv : KDFContextAdversary R` chooses a label `ℓ` and then, given a value in `R`,
  outputs a bit.
- The *experiment* `kdfContextExp kdf adv real` first runs `adv.context` to obtain a label `ℓ`.
  Then:
  - if `real`, the *real experiment* gives `adv` the derived value `kdf u ℓ` for a uniform
    `u : K`;
  - otherwise, the *ideal experiment* gives `adv` a uniform value in `R`.

  For a fixed label `ℓ`, these are the PRG experiments for the map `u ↦ kdf u ℓ` (`kdfExp`).
- The *advantage* `kdfAdvantage kdf adv` of `adv` against `kdf` is the absolute difference between
  the probabilities that `adv` outputs `true` in the two experiments.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRGScheme

/-- The PRG experiment for the map `u ↦ kdf u ℓ` against the distinguisher `D`: the real
experiment if `real`, and the ideal experiment otherwise. -/
-- ANCHOR: kdfExp
def kdfExp {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R]
    (ℓ : ℕ) (D : R → ProbComp Bool) (real : Bool) : ProbComp Bool :=
  if real then PRGScheme.prgRealExperiment ⟨(kdf · ℓ)⟩ D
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
    (adv : KDFContextAdversary R) (real : Bool) : ProbComp Bool := do
  let (ℓ, st) ← adv.context
  kdfExp kdf ℓ (adv.guess st) real
-- ANCHOR_END: kdfContextExp

/-- The advantage of `adv` against `kdf`: the distance between the output distributions of the
real and the ideal experiment. -/
-- ANCHOR: kdfAdvantage
noncomputable def kdfAdvantage {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R] (adv : KDFContextAdversary R) : ℝ :=
  (𝒟[kdfContextExp kdf adv true].boolDist 𝒟[kdfContextExp kdf adv false]).toReal
-- ANCHOR_END: kdfAdvantage

end PRGScheme
