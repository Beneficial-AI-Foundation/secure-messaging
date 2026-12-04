/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Chain
public import ToVCVio.EvalDist.BoolDistAdvantage
public import VCVio.EvalDist.MeasureTVDist.Event
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Replacing recorded receiver keys by sender keys

Agreement normalization changes only the receiver's recorded shared key in each round. It is
the identity on tapes without a disagreement. Every Boolean observation of an honest tape
therefore changes by at most the chain correctness error, including observations that run an
adaptive security game. The construction makes no claim that simulated tapes agree.
-/

@[expose] public section

open OracleComp ENNReal NNReal

namespace RKEMScheme

variable {Par EK DK CT K RKey REnc : Type}

/-- Replace a round's recorded receiver key by the sender's key. -/
def ChainRoundRleak.agree (round : ChainRoundRleak EK DK CT K RKey REnc) :
    ChainRoundRleak EK DK CT K RKey REnc :=
  { round with receiverKey := round.senderKey }

/-- Normalize the shared-key records, retaining all parameters, primitive keys, and coins. -/
def ChainTapeRleak.agree (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with rounds := tape.rounds.map ChainRoundRleak.agree }

/-- Normalization leaves an agreeing round unchanged. -/
theorem ChainRoundRleak.agree_eq (round : ChainRoundRleak EK DK CT K RKey REnc)
    (h : round.senderKey = round.receiverKey) : round.agree = round := by
  rcases round with ⟨⟨fresh, ciphertext, senderKey, receiverKey, updated⟩, keygen, encaps⟩
  simp_all [ChainRoundRleak.agree]

/-- A tape without a disagreeing round is fixed by agreement normalization. -/
theorem ChainTapeRleak.agree_eq_of_good [DecidableEq K]
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (h : tape.forget.bad = false) :
    tape.agree = tape := by
  have hr : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey := by
    simpa [ChainTapeRleak.forget, ChainTape.bad, ChainRound.bad, List.any_eq_false] using h
  have hm : tape.rounds.map ChainRoundRleak.agree = tape.rounds := by
    conv_rhs => rw [← List.map_id tape.rounds]
    apply List.map_congr_left
    intro r hrmem
    exact r.agree_eq (hr r hrmem)
  simp only [ChainTapeRleak.agree, hm]

/-- Agreement normalization is idempotent. -/
@[simp] theorem ChainTapeRleak.agree_idem
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : tape.agree.agree = tape.agree := by
  simp only [ChainTapeRleak.agree, List.map_map]
  rfl

/-- Normalization changes no observed output unless the original tape has a disagreement. -/
theorem agreement_observation_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [DecidableEq K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool) :
    (chainTapeRleak leak role q >>= fun tape => observe tape.agree).boolDistAdvantage
      (chainTapeRleak leak role q >>= observe) ≤
      (Pr{let x ← (fun tape => tape.forget.bad) <$> chainTapeRleak leak role q}[x = true]).toReal
      := by
  have ht := OracleComp.measureTVDist_bind_left_le_prEvent_of_evalDistEq
    (chainTapeRleak leak role q) (fun tape => observe tape.agree) observe
    (fun tape => tape.forget.bad = true)
    (fun tape h => by rw [tape.agree_eq_of_good (Bool.eq_false_iff.mpr h)])
  rw [prEvent_map]
  exact (abs_prEvent_toReal_sub_le_measureTVDist _ _ (· = true) .of_discrete).trans ht

/-- The change in any honest-chain observation is bounded by the quantitative chain
correctness error. Errors are stated in `ℝ≥0∞`, allowing the bound to exceed one. -/
theorem agreement_observation_error_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [DecidableEq K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    ENNReal.ofReal (ProbComp.boolDistAdvantage
      (chainTapeRleak leak role q >>= fun tape => observe tape.agree)
      (chainTapeRleak leak role q >>= observe)) ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have h := ENNReal.ofReal_le_ofReal (agreement_observation_dist_le leak role q observe)
  rw [ENNReal.ofReal_toReal (prEvent_ne_top _)] at h
  exact h.trans (chainTapeRleak_error_le leak role q δcorr δdist hcorr)

/-- Perfect RKEM correctness makes normalization invisible to every chain observer. -/
theorem agreement_observation_eq_of_perfect {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [DecidableEq K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0) :
    Pr{let x ← chainTapeRleak leak role q >>= fun tape => observe tape.agree}[x = true] =
      Pr{let x ← chainTapeRleak leak role q >>= observe}[x = true] := by
  have h := agreement_observation_error_le leak role q observe 0 0 hcorr
  simp only [mul_zero, add_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
    ProbComp.boolDistAdvantage, abs_nonpos_iff, sub_eq_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff' (prEvent_ne_top _) (prEvent_ne_top _)).mp h

/-- With finite nonnegative correctness errors, the observation bound has its usual real-valued
form. Natural subtraction makes the distribution-error contribution zero at zero rounds. -/
theorem agreement_observation_bound {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [DecidableEq K] (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    (chainTapeRleak leak role q >>= fun tape => observe tape.agree).boolDistAdvantage
      (chainTapeRleak leak role q >>= observe) ≤
      (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  have h := ENNReal.toReal_mono (by finiteness)
    (agreement_observation_error_le leak role q observe δcorr δdist hcorr)
  unfold ProbComp.boolDistAdvantage at h ⊢
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  simpa only [ENNReal.toReal_natCast, ENNReal.coe_toReal] using h

end RKEMScheme
