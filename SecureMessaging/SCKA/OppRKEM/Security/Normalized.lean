/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.ChallengeModes
import SecureMessaging.RKEM.Security.Agreement
import SecureMessaging.SCKA.Security.Advantage

/-!
# Correctness cost in the secrecy reduction

Normalize the complete tape once, replacing each recorded receiver key by its sender key.
Each fixed-bit game changes in acceptance probability by at most the chain correctness error.
The standard guessing advantage divides the resulting two-endpoint loss by two, so its
correctness contribution is `q * δcorr + (q - 1) * δdist`. The normalized secrecy gap remains
to be bounded by the primitive security reductions.
-/

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal NNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The initialized security game on a tape with all recorded receiver keys normalized. -/
def normalizedSecurityExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) : ProbComp Bool :=
  chainTapeRleak leak .A q >>= fun tape =>
    recordedTapeRun leak hDet ecEk ecCt mode adv tape.agree

/-- Normalizing one fixed-bit game costs at most the complete-chain correctness error. -/
theorem normalizedSecurityExp_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (b : Bool)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    (normalizedSecurityExp leak hDet ecEk ecCt (fun _ => b) adv q).boolDistAdvantage
      (securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure) ≤
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  have he := congrArg (fun d => d true)
    (recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt b adv q hq)
  change Pr[= true | chainTapeRleak leak .A q >>=
    recordedTapeRun leak hDet ecEk ecCt (fun _ => b) adv] =
      Pr[= true | securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure]
    at he
  have hb := agreement_observation_bound leak .A q
    (recordedTapeRun leak hDet ecEk ecCt (fun _ => b) adv) δcorr δdist hcorr
  simpa only [normalizedSecurityExp, ProbComp.boolDistAdvantage, he] using hb

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The standard guessing advantage is at most half the normalized fixed-bit secrecy gap
plus the complete-chain correctness error. This theorem does not bound the normalized gap. -/
theorem security_advantage_le_normalized
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      ProbComp.boolDistAdvantage
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => true) adv q)
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => false) adv q) / 2 +
      (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  let actual (b : Bool) :=
    securityExpFixedBit (scheme rkem hDet ecEk ecCt leak) adv b exposure exposure
  let normalized (b : Bool) :=
    rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt (fun _ => b) adv q
  have hreal := rleakSampler.normalizedSecurityExp_dist_le
    leak hDet ecEk ecCt hEk hCt false adv q hq δcorr δdist hcorr
  have hrand := rleakSampler.normalizedSecurityExp_dist_le
    leak hDet ecEk ecCt hEk hCt true adv q hq δcorr δdist hcorr
  have hfirst := ProbComp.boolDistAdvantage_triangle
    (actual true) (normalized true) (actual false)
  have hsecond := ProbComp.boolDistAdvantage_triangle
    (normalized true) (normalized false) (actual false)
  have he := two_mul_guessAdvantage_eq_fixedBit_dist
    (scheme rkem hDet ecEk ecCt leak) adv exposure exposure
  have hs : (actual true).boolDistAdvantage (normalized true) =
      (normalized true).boolDistAdvantage (actual true) := by
    exact abs_sub_comm _ _
  rw [hs] at hfirst
  change (normalized false).boolDistAdvantage (actual false) ≤ _ at hreal
  change (normalized true).boolDistAdvantage (actual true) ≤ _ at hrand
  change 2 * _ = (actual true).boolDistAdvantage (actual false) at he
  change _ ≤ (normalized true).boolDistAdvantage (normalized false) / 2 + _ + _
  linarith

end oppRkemCKA
