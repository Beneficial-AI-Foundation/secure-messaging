/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SelectedTape
public import SecureMessaging.SCKA.OppRKEM.Security.EpochHybrids

/-!
# Adaptive secrecy reduced to selected masked tapes

Each adjacent normalized challenge hybrid has exactly the distinguishing gap of a stopped
masked-tape observer whose target shared key is either retained or independently replaced.
Summing these gaps bounds the standard SCKA guessing advantage, with one additional chain
correctness error. Bounds for the selected tape experiments require the primitive reductions.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal NNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The normalized adaptive target-challenge gap equals a selected masked-tape gap. Exposure
before challenge cancels, exposure after challenge is refused, and initialization is sampled. -/
theorem normalizedSecurityExp_dist_eq_selected {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (ht : 0 < t) (hq : t ≤ q) :
    ProbComp.boolDistAdvantage
      (normalizedSecurityExp leak hDet ecEk ecCt (Function.update mode t true) adv q)
      (normalizedSecurityExp leak hDet ecEk ecCt (Function.update mode t false) adv q) =
    ProbComp.boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode t fill adv q true)
      (selectedMaskedExp leak hDet ecEk ecCt mode t fill adv q false) := by
  have hm : ∀ e, e ≠ t → Function.update mode t true e = Function.update mode t false e := by
    intro e he
    simp only [Function.update_of_ne he]
  have h := recordedTapeRun_bind_dist_eq_masked leak hDet ecEk ecCt _ _ ht hm
    (ChainTapeRleak.agree <$> chainTapeRleak leak .A q) (fun _ => fill) adv
  have hr := (selectedMaskedExp_random leak hDet ecEk ecCt mode t fill adv q ht hq).prEvent_eq
    (· = true)
  have hf := (selectedMaskedExp_real leak hDet ecEk ecCt mode t fill adv q).prEvent_eq
    (· = true)
  simpa only [normalizedSecurityExp, bind_map_left, ProbComp.boolDistAdvantage, hr, hf] using h

/-- The adjacent epoch hybrid is a selected masked-tape observation at epoch `i + 1`. -/
theorem normalizedSecurityExp_epoch_dist_eq_selected
    {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q i : ℕ) (hi : i < q) :
    ProbComp.boolDistAdvantage
      (normalizedSecurityExp leak hDet ecEk ecCt (epochMode (i + 1)) adv q)
      (normalizedSecurityExp leak hDet ecEk ecCt (epochMode i) adv q) =
    ProbComp.boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt (epochMode i) (i + 1) fill adv q true)
      (selectedMaskedExp leak hDet ecEk ecCt (epochMode i) (i + 1) fill adv q false) := by
  have h := normalizedSecurityExp_dist_eq_selected leak hDet ecEk ecCt (epochMode i)
    (i + 1) fill adv q (by omega) (by omega)
  simpa only [← epochMode_succ, epochMode_next_real] using h

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- For an adaptive adversary making at most `q` ordinary or leaking send queries, the guessing
advantage is at most half the sum of selected masked-tape gaps plus the chain correctness error.
This reduction leaves the primitive bound for each selected tape experiment as a separate step. -/
theorem security_advantage_le_selected_tapes
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (∑ i ∈ Finset.range q, ProbComp.boolDistAdvantage
        (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
          (i + 1) fill adv q true)
        (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
          (i + 1) fill adv q false)) / 2 +
      (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  have h := security_advantage_le_epoch_hybrids rkem hDet ecEk ecCt hEk hCt leak adv q hq
    δcorr δdist hcorr
  have he : (∑ i ∈ Finset.range q, ProbComp.boolDistAdvantage
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt
          (rleakSampler.epochMode (i + 1)) adv q)
        (rleakSampler.normalizedSecurityExp leak hDet ecEk ecCt (rleakSampler.epochMode i) adv q)) =
      ∑ i ∈ Finset.range q, ProbComp.boolDistAdvantage
        (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
          (i + 1) fill adv q true)
        (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
          (i + 1) fill adv q false) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact rleakSampler.normalizedSecurityExp_epoch_dist_eq_selected leak hDet ecEk ecCt fill
      adv q i (Finset.mem_range.mp hi)
  rwa [he] at h

end oppRkemCKA
