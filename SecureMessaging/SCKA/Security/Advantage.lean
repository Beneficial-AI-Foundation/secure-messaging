/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.Security
import ToVCVio.EvalDist.BoolDistAdvantage

/-!
# SCKA guessing and fixed-bit distinguishing advantages

The SCKA guessing advantage is half the absolute difference of the adversary's acceptance
probabilities in the real-key and random-key games. The equality includes randomized setup
and initialization of both parties.
-/

namespace SCKAScheme

open OracleComp

variable {IK StA StB K Rho Rand : Type} [SampleableType K] [DecidableEq K]

/-- The SCKA experiment is equal in distribution to a uniform-bit branch over its two
fixed-bit experiments. -/
private theorem securityExp_evalDistEq_branch
    (scka : SCKAScheme ProbComp IK StA StB K Rho Rand)
    (adv : SCKAAdversary StA StB K Rho Rand)
    (vA : VulnerableEpochs StA Rand) (vB : VulnerableEpochs StB Rand) :
    securityExp scka adv vA vB =ᵈ (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let z ← if b then securityExpFixedBit scka adv true vA vB
               else securityExpFixedBit scka adv false vA vB
      pure (b == z)) := by
  refine (EvalDistEq.bind_right _ fun ik => EvalDistEq.bind_right _ fun stA =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun ik =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  cases b <;> simp only [securityExpFixedBit, bind_assoc, pure_bind] <;> exact EvalDistEq.refl _

/-- For every SCKA scheme and security adversary, twice its guessing advantage is the absolute
difference of its acceptance probabilities in the two fixed-bit games. -/
theorem two_mul_guessAdvantage_eq_fixedBit_dist
    (scka : SCKAScheme ProbComp IK StA StB K Rho Rand)
    (adv : SCKAAdversary StA StB K Rho Rand)
    (vA : VulnerableEpochs StA Rand) (vB : VulnerableEpochs StB Rand) :
    2 * sckaGuessAdvantage scka adv vA vB =
      (securityExpFixedBit scka adv true vA vB).boolDistAdvantage
        (securityExpFixedBit scka adv false vA vB) := by
  rw [sckaGuessAdvantage, (securityExp_evalDistEq_branch scka adv vA vB).prEvent_eq,
    ProbComp.two_mul_abs_uniformBool_branch_sub_half]

/-- Equality of the fixed-bit acceptance probabilities gives zero SCKA guessing advantage. -/
theorem guessAdvantage_eq_zero_of_fixedBit_eq
    (scka : SCKAScheme ProbComp IK StA StB K Rho Rand)
    (adv : SCKAAdversary StA StB K Rho Rand)
    (vA : VulnerableEpochs StA Rand) (vB : VulnerableEpochs StB Rand)
    (h : Pr{let x ← securityExpFixedBit scka adv true vA vB}[x = true] =
      Pr{let x ← securityExpFixedBit scka adv false vA vB}[x = true]) :
    sckaGuessAdvantage scka adv vA vB = 0 := by
  have heq := two_mul_guessAdvantage_eq_fixedBit_dist scka adv vA vB
  simp only [ProbComp.boolDistAdvantage, h, sub_self, abs_zero] at heq
  linarith

end SCKAScheme
