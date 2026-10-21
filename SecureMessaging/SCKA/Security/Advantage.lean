/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.Security

/-!
# SCKA guessing and fixed-bit distinguishing advantages

The SCKA guessing advantage is half the absolute difference of the adversary's acceptance
probabilities in the real-key and random-key games. The equality includes randomized setup
and initialization of both parties.
-/

namespace SCKAScheme

open OracleComp

variable {IK StA StB K Rho Rand : Type} [SampleableType K] [DecidableEq K]

/-- For every SCKA scheme and security adversary, twice its guessing advantage is the absolute
difference of its acceptance probabilities in the two fixed-bit games. -/
theorem two_mul_guessAdvantage_eq_fixedBit_dist
    (scka : SCKAScheme ProbComp IK StA StB K Rho Rand)
    (adv : SCKAAdversary StA StB K Rho Rand)
    (vA : VulnerableEpochs StA Rand) (vB : VulnerableEpochs StB Rand) :
    2 * sckaGuessAdvantage scka adv vA vB =
      (securityExpFixedBit scka adv true vA vB).boolDistAdvantage
        (securityExpFixedBit scka adv false vA vB) := by
  let pref : ProbComp (StA × StB) := do
    let ik ← scka.initKeyGen
    let a ← scka.initA ik
    let b ← scka.initB ik
    pure (a, b)
  let run (b : Bool) (p : StA × StB) : ProbComp Bool := do
    let out ← (simulateQ (sckaSecurityImpl b vA vB scka) adv).run (initGameState p.1 p.2)
    pure out.1
  have heq : securityExp scka adv vA vB = (do
      let p ← pref
      let b ← $ᵗ Bool
      let guess ← if b then run true p else run false p
      pure (b == guess)) := by
    simp only [securityExp, pref, run, bind_assoc, pure_bind]
    apply bind_congr
    intro ik
    apply bind_congr
    intro a
    apply bind_congr
    intro b
    apply bind_congr
    intro bit
    cases bit <;> simp
  have h := ProbComp.boolBiasAdvantage_bind_uniformBool_eq_boolDistAdvantage
    pref (run true) (run false)
  rw [← heq, ProbComp.boolBiasAdvantage_eq_two_mul_abs_sub_half] at h
  simpa only [sckaGuessAdvantage, securityExpFixedBit, pref, run, bind_assoc, pure_bind] using h

/-- Equality of the fixed-bit acceptance probabilities gives zero SCKA guessing advantage. -/
theorem guessAdvantage_eq_zero_of_fixedBit_eq
    (scka : SCKAScheme ProbComp IK StA StB K Rho Rand)
    (adv : SCKAAdversary StA StB K Rho Rand)
    (vA : VulnerableEpochs StA Rand) (vB : VulnerableEpochs StB Rand)
    (h : Pr[= true | securityExpFixedBit scka adv true vA vB] =
      Pr[= true | securityExpFixedBit scka adv false vA vB]) :
    sckaGuessAdvantage scka adv vA vB = 0 := by
  have heq := two_mul_guessAdvantage_eq_fixedBit_dist scka adv vA vB
  simp only [ProbComp.boolDistAdvantage, h, sub_self, abs_zero] at heq
  linarith

end SCKAScheme
