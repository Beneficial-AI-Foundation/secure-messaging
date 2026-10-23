/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.TargetStopping

/-!
# Masked challenge gaps with randomized initialization

The selected-target cancellation identity is preserved when the initialized tape is sampled.
The filler values may depend on the sampled tape. Thus the result applies to honest chains
and to the simulated chains used by primitive reductions, without conditioning on a fixed
public parameter or bootstrap key.
-/

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

private theorem signed_gap_bind_eq {α : Type} (sample : ProbComp α)
    (left right left' right' : α → ProbComp Bool)
    (h : ∀ a ∈ support sample,
      (Pr[= true | left a]).toReal - (Pr[= true | right a]).toReal =
        (Pr[= true | left' a]).toReal - (Pr[= true | right' a]).toReal) :
    (Pr[= true | sample >>= left]).toReal - (Pr[= true | sample >>= right]).toReal =
      (Pr[= true | sample >>= left']).toReal - (Pr[= true | sample >>= right']).toReal := by
  have hc (a : α) (ha : a ∈ support sample) :
      Pr[= true | left a] + Pr[= true | right' a] =
        Pr[= true | right a] + Pr[= true | left' a] := by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    linarith [h a ha]
  have he : Pr[= true | sample >>= left] + Pr[= true | sample >>= right'] =
      Pr[= true | sample >>= right] + Pr[= true | sample >>= left'] := by
    simp only [probOutput_bind_eq_tsum]
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ support sample
    · rw [← mul_add, ← mul_add, hc a ha]
    · simp only [probOutput_eq_zero_of_not_mem_support ha, zero_mul, add_zero]
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)] at hr
  linarith

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Sampling initialization preserves the difference in acceptance probability when every exposing
response is suppressed and the tape is masked. Fillers may depend on the sampled tape. -/
theorem recordedTapeRun_bind_gap_eq_masked {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (left right : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (hm : ∀ e, e ≠ t → left e = right e)
    (sample : ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand))
    (fill : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand →
      MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym) :
    (Pr[= true | sample >>= recordedTapeRun leak hDet ecEk ecCt left adv]).toReal -
      (Pr[= true | sample >>= recordedTapeRun leak hDet ecEk ecCt right adv]).toReal =
    (Pr[= true | sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt left t adv
      (maskTape t (fill tape) tape)]).toReal -
      (Pr[= true | sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt right t adv
        (maskTape t (fill tape) tape)]).toReal := by
  apply signed_gap_bind_eq
  intro tape _
  exact recordedTapeRun_gap_eq_masked leak hDet ecEk ecCt left right ht hm (fill tape) adv tape

/-- The corresponding absolute distinguishing gap is exactly the gap of the stopped masked
observations, including randomized parameters, bootstrap keys, and the full primitive chain. -/
theorem recordedTapeRun_bind_dist_eq_masked {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (left right : ℕ → Bool) {t : ℕ} (ht : 0 < t)
    (hm : ∀ e, e ≠ t → left e = right e)
    (sample : ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand))
    (fill : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand →
      MaskFillers DK leak.KeygenRand leak.EncRand) (adv : SecurityAdversary leak Sym) :
    (sample >>= recordedTapeRun leak hDet ecEk ecCt left adv).boolDistAdvantage
      (sample >>= recordedTapeRun leak hDet ecEk ecCt right adv) =
    (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt left t adv
      (maskTape t (fill tape) tape)).boolDistAdvantage
      (sample >>= fun tape => recordedStoppedTapeRun leak hDet ecEk ecCt right t adv
        (maskTape t (fill tape) tape)) := by
  exact congrArg abs
    (recordedTapeRun_bind_gap_eq_masked leak hDet ecEk ecCt left right ht hm sample fill adv)

end oppRkemCKA.rleakSampler
