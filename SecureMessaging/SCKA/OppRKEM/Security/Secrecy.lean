/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.InteriorSecurity

/-!
# Adaptive secrecy of Opp-RKEM-CKA

For at most `q` ordinary or leaking send queries, the standard guessing advantage is at most
`q * εFS + 2 * (q - 1) * εbase + (q - 1) * (q - 2) * εupd + 2 * (q - 1) * εctxt`, plus the
single correctness cost `q * δcorr + (q - 1) * δdist`. Subtraction in query counts is natural.
Forward security is assumed for each explicit epoch reduction; simulation uses one chosen
simulator and key-generation reconstruction. The game permits arbitrary adaptive challenges,
corruptions, leaking sends, delivery schedules, and refused queries.
-/

open OracleComp RKEMScheme SCKAScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]
variable {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}

/-- The forward-security adversary for hybrid index `i`, whose target is epoch `i + 1`.
The bootstrap reduction samples only the future. Interior reductions also simulate the past
and the preceding ciphertext. The total send bound is `q`. -/
def securityReduction (sim : rkem.RatchetSimulator leak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q i : ℕ) : FSINDCPAAdversary Par EK DK CT K :=
  if i = 0 then
    forwardSuffixReduction leak .A (q - 1) (fun par view =>
      rleakSampler.recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update (rleakSampler.epochMode 0) 1 false) 1 adv
        (rleakSampler.bootstrapViewTape fill par view))
  else
    rleakSampler.interiorSecurityReduction sim hDet ecEk ecCt (rleakSampler.epochMode i)
      (i - 1) (q - (i + 1)) fill adv

private theorem sum_interior_errors (m : ℕ) (εbase εupd εctxt εFS : ℝ) :
    (∑ n ∈ Finset.range m, (2 * εFS + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt)) =
      (m : ℝ) * (2 * εFS + 4 * εbase + 4 * εctxt) +
        2 * (m : ℝ) * ((m : ℝ) - 1) * εupd := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- For any adaptive adversary making at most `q` ordinary or leaking sends, strengthened
correctness, joint simulation, and forward security for every `securityReduction` give the
stated standard guessing bound. Setup and the bootstrap pair are randomized; all query-count
subtractions are on naturals. -/
theorem security_advantage_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  let D (q i : ℕ) := ProbComp.boolDistAdvantage
    (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
      (i + 1) fill adv q true)
    (rleakSampler.selectedMaskedExp leak hDet ecEk ecCt (rleakSampler.epochMode i)
      (i + 1) fill adv q false)
  have hsum : (∑ i ∈ Finset.range q, D q i) ≤
      2 * (q : ℝ) * εFS + 4 * ((q - 1 : ℕ) : ℝ) * εbase +
        2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        4 * ((q - 1 : ℕ) : ℝ) * εctxt := by
    cases q with
    | zero => simp
    | succ m =>
      have hb : D (m + 1) 0 ≤ 2 * εFS :=
        rleakSampler.selectedMaskedExp_bootstrap_dist_le leak hDet ecEk ecCt
          (rleakSampler.epochMode 0) fill adv m εFS (by
            simpa [securityReduction] using hFS 0 (by omega))
      have hi (n : ℕ) (hn : n < m) : D (m + 1) (n + 1) ≤
          2 * εFS + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt := by
        have htail : m + 1 - (n + 1 + 1) = m - (n + 1) := by omega
        have hs := rleakSampler.selectedMaskedExp_interior_dist_le sim rec hDet ecEk ecCt
          (rleakSampler.epochMode (n + 1)) n (m - (n + 1)) fill adv
          εbase εupd εctxt εFS hSim (by
            simpa [securityReduction, htail] using hFS (n + 1) (by omega))
        have hlen : n + (m - (n + 1) + 2) = m + 1 := by omega
        simpa only [hlen] using hs
      rw [Finset.sum_range_succ']
      have hs := add_le_add (Finset.sum_le_sum (fun n hn => hi n (Finset.mem_range.mp hn))) hb
      refine hs.trans_eq ?_
      rw [sum_interior_errors]
      cases m <;> simp
      ring
  have h := security_advantage_le_selected_tapes rkem hDet ecEk ecCt hEk hCt leak fill
    adv q hq δcorr δdist hcorr
  change _ ≤ (∑ i ∈ Finset.range q, D q i) / 2 +
    (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist at h
  linarith

/-- Under perfect RKEM correctness, the adaptive guessing bound contains only the
forward-security and simulation terms. -/
theorem security_advantage_le_of_perfect_correctness
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt := by
  simpa using security_advantage_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq 0 0 hcorr εbase εupd εctxt εFS hSim hFS

/-- Under zero-error joint simulation, the adaptive guessing bound is `q * εFS` plus the
single chain-correctness cost. Forward security remains an independent assumption. -/
theorem security_advantage_le_of_zero_simulation
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  simpa using security_advantage_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr 0 0 0 εFS hSim hFS

/-- Perfect correctness and zero-error joint simulation give adaptive guessing advantage at
most `q * εFS`, assuming forward security for the explicit epoch reductions. -/
theorem security_advantage_le_of_perfect_zero_simulation
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤ (q : ℝ) * εFS := by
  simpa using security_advantage_le_of_zero_simulation rkem hDet ecEk ecCt hEk hCt leak
    sim rec fill adv q hq 0 0 hcorr hSim εFS hFS

end oppRkemCKA
