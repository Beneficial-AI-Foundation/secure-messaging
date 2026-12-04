/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.SelectedHybrids
public import SecureMessaging.SCKA.OppRKEM.Security.BootstrapReduction

/-!
# Adaptive secrecy of the bootstrap epoch

The first adjacent hybrid is bounded by RKEM forward security, including every adaptive
observation and the full future chain. No prefix or ciphertext simulation is required for this
epoch. Consequently an adversary making at most one ordinary or leaking send has guessing
advantage at most the forward-security bound plus one round's correctness error. With no sends,
the guessing advantage is zero without a correctness assumption on the RKEM.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme ENNReal NNReal

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Replacement leaves all round records strictly after the selected epoch unchanged. -/
theorem replaceRoundsKeys_eq_of_lt (t e : ℕ) (key : K) (h : t < e)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    replaceRoundsKeys t key e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    simp only [replaceRoundsKeys, replaceRoundKeys, show e ≠ t by omega, ite_false]
    rw [ih (e + 1) (by omega)]

/-- Selecting the bootstrap shared key is the first-round challenge replacement used by the
primitive forward-security reduction, after agreement normalization. -/
theorem selectedTape_bootstrap (b : Bool) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    selectedTape b 1 key tape.agree = (challengeFirstRound b key tape).agree := by
  rcases tape with ⟨par, initial, rounds, lookahead⟩
  cases b with
  | false => cases rounds <;> rfl
  | true =>
    cases rounds with
    | nil => rfl
    | cons r rest =>
      simp only [selectedTape, ite_true, challengeFirstRound, List.modifyHead_cons,
        ChainTapeRleak.agree, List.map_cons, replaceTapeKeys, replaceRoundsKeys]
      rw [replaceRoundsKeys_eq_of_lt 1 2 key (by omega)]
      rfl

variable {Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The selected bootstrap experiment is the masked forward-security tape experiment with
the adaptive stopped SCKA execution as observer. -/
theorem selectedMaskedExp_bootstrap {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (b : Bool) :
    selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) b =
      bootstrapMaskedExp leak fill q
        (recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode 1 false) 1 adv) b := by
  simp only [selectedMaskedExp, bootstrapMaskedExp, selectedTape_bootstrap]

/-- The adaptive bootstrap challenge gap is at most twice the forward-security guessing bound. -/
theorem selectedMaskedExp_bootstrap_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (ε : ℝ)
    (h : let red := forwardSuffixReduction leak .A q (fun par view =>
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode 1 false) 1 adv
          (bootstrapViewTape fill par view))
      rkem.FSINDCPASecure red red ε) :
    (selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) true).boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) false) ≤ 2 * ε := by
  rw [selectedMaskedExp_bootstrap, selectedMaskedExp_bootstrap]
  exact bootstrapMaskedExp_dist_le leak fill q _ ε h

end oppRkemCKA.rleakSampler

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- An arbitrary adaptive adversary issuing no ordinary or leaking sends has zero guessing
advantage. RKEM correctness and security assumptions are unnecessary. -/
theorem security_advantage_no_sends_eq_zero
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (adv : SecurityAdversary leak Sym) (hq : SecuritySendQueryBound adv 0) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure = 0 := by
  apply guessAdvantage_eq_zero_of_fixedBit_eq
  have hr := rleakSampler.recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt true adv 0 hq
  have hf := rleakSampler.recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt false adv 0 hq
  rw [← hr.prEvent_eq (· = true), ← hf.prEvent_eq (· = true)]
  have he : (chainTapeRleak leak .A 0 >>=
      rleakSampler.recordedTapeRun leak hDet ecEk ecCt (fun _ => true) adv) =
      (chainTapeRleak leak .A 0 >>=
        rleakSampler.recordedTapeRun leak hDet ecEk ecCt (fun _ => false) adv) := by
    apply bind_congr_of_forall_mem_support
    intro tape ht
    have hl := chainTapeRleak_length leak .A 0 tape ht
    have hn : tape.rounds = [] := List.length_eq_zero_iff.mp hl
    apply rleakSampler.recordedTapeRun_eq_on_tape leak hDet ecEk ecCt _ _ adv tape
    · simp [hn]
    · intro e he hlen
      omega
  rw [he]

/-- If an adaptive adversary makes at most one ordinary or leaking send, its guessing
advantage is at most `εFS + δcorr`. The forward-security assumption is imposed on the explicit
bootstrap reduction; no simulation assumption or distribution-error term is needed. -/
theorem security_advantage_one_send_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (hq : SecuritySendQueryBound adv 1)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εFS : ℝ)
    (hFS : let red := forwardSuffixReduction leak .A 0 (fun par view =>
        rleakSampler.recordedStoppedTapeRun leak hDet ecEk ecCt
          (Function.update (rleakSampler.epochMode 0) 1 false) 1 adv
          (rleakSampler.bootstrapViewTape fill par view))
      rkem.FSINDCPASecure red red εFS) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤ εFS + δcorr := by
  have h := security_advantage_le_selected_tapes rkem hDet ecEk ecCt hEk hCt leak fill
    adv 1 hq δcorr δdist hcorr
  have hs := rleakSampler.selectedMaskedExp_bootstrap_dist_le leak hDet ecEk ecCt
    (rleakSampler.epochMode 0) fill adv 0 εFS hFS
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.cast_zero, zero_mul, add_zero] at h
  linarith

end oppRkemCKA
