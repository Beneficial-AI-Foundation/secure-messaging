/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.InteriorSecurity

/-!
# Adaptive secrecy of Opp-RKEM-CKA

Assume deterministic RKEM decapsulation, correct erasure codes, strengthened correctness
`(δcorr, δdist)`, reconstruction from generation coins, and joint simulation bounds
`(εbase, εupd, εctxt)`. For an adaptive adversary `adv` making at most `q` ordinary or leaking
sends by either party on every response path, let `𝓑 i := securityReduction … adv q i` target epoch
`i + 1`. The theorem `security` bounds its SCKA guessing advantage by

```text
∑ i < q, AdvFS_RKEM(𝓑 i)
  + 2(q - 1)εbase + (q - 1)(q - 2)εupd + 2(q - 1)εctxt
  + q δcorr + (q - 1)δdist.
```

Hybrid `i` answers eligible challenges at epochs `1, …, i` with independent uniform keys.
Switching epoch `i + 1` uses one RKEM forward-security challenge. For `1 ≤ i < q`, each of
the two challenge branches also simulates the base key pair, `i - 1` earlier updates, and the
preceding ciphertext. The update coefficient is therefore `2 ∑ (1 ≤ i < q), (i - 1)`.

Both advantages use `|Pr[win] - 1/2|`; `AdvFS_RKEM` takes the maximum over the two roles.
All query-count subtractions are natural. The theorem includes randomized initialization,
adaptive challenges, corruptions, leaking sends, delivery schedules, and refused queries.
`security_advantage_le_sum` accepts separate FS bounds for each epoch, and
`security_advantage_le` specializes them to a common `εFS`.
-/

@[expose] public section

open OracleComp RKEMScheme SCKAScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]
variable {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}

/-- The forward-security adversary for hybrid index `i`, whose target is epoch `i + 1`.
The bootstrap reduction samples only the future. Interior reductions also simulate the past
and the preceding ciphertext. The total send bound is `q`. -/
-- ANCHOR: securityReduction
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
-- ANCHOR_END: securityReduction

private theorem sum_interior_errors (m : ℕ) (εbase εupd εctxt : ℝ) (εFS : ℕ → ℝ) :
    (∑ n ∈ Finset.range m, (2 * εFS (n + 1) + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt)) =
      2 * (∑ n ∈ Finset.range m, εFS (n + 1)) + (m : ℝ) * (4 * εbase + 4 * εctxt) +
        2 * (m : ℝ) * ((m : ℝ) - 1) * εupd := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- Assume correct erasure codes, strengthened RKEM correctness, key-generation reconstruction,
and joint simulation. For an adversary making at most `q` ordinary or leaking sends by either
party on every response path, a forward-security bound `εFS i` for each reduction at epoch
`i + 1` contributes `∑ i < q, εFS i` to its SCKA guessing bound. Query-count subtraction is
natural, and initialization is randomized. -/
theorem security_advantage_le_sum
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt : ℝ) (εFS : ℕ → ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) (εFS i)) :
    sckaGuessAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (∑ i ∈ Finset.range q, εFS i) + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  let epochGap (q i : ℕ) :=
    let game := rleakSampler.selectedMaskedExp leak hDet ecEk ecCt
      (rleakSampler.epochMode i) (i + 1) fill adv q
    ProbComp.boolDistAdvantage (game true) (game false)
  have sumGaps_le : (∑ i ∈ Finset.range q, epochGap q i) ≤
      2 * (∑ i ∈ Finset.range q, εFS i) + 4 * ((q - 1 : ℕ) : ℝ) * εbase +
        2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        4 * ((q - 1 : ℕ) : ℝ) * εctxt := by
    cases q with
    | zero => simp
    | succ m =>
      have firstEpoch : epochGap (m + 1) 0 ≤ 2 * εFS 0 :=
        rleakSampler.selectedMaskedExp_bootstrap_dist_le leak hDet ecEk ecCt
          (rleakSampler.epochMode 0) fill adv m (εFS 0) (by
            simpa [securityReduction] using hFS 0 (by omega))
      have laterEpoch (n : ℕ) (hn : n < m) : epochGap (m + 1) (n + 1) ≤
          2 * εFS (n + 1) + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt := by
        have hs := rleakSampler.selectedMaskedExp_interior_dist_le sim rec hDet ecEk ecCt
          (rleakSampler.epochMode (n + 1)) n (m - (n + 1)) fill adv
          εbase εupd εctxt (εFS (n + 1)) hSim (by
            simpa [securityReduction] using hFS (n + 1) (by omega))
        have hlen : n + (m - (n + 1) + 2) = m + 1 := by omega
        simpa only [hlen] using hs
      rw [Finset.sum_range_succ']
      have laterEpochs := Finset.sum_le_sum fun n hn => laterEpoch n (Finset.mem_range.mp hn)
      refine (add_le_add laterEpochs firstEpoch).trans_eq ?_
      rw [sum_interior_errors, Finset.sum_range_succ']
      cases m <;> simp
      ring
  calc
    _ ≤ (∑ i ∈ Finset.range q, epochGap q i) / 2 +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist :=
      security_advantage_le_selected_tapes rkem hDet ecEk ecCt hEk hCt leak fill
        adv q hq δcorr δdist hcorr
    _ ≤ _ := by linarith only [sumGaps_le]

/-- Assume correct erasure codes, strengthened RKEM correctness, key-generation reconstruction,
and joint simulation. Let `adv` make at most `q` ordinary or leaking sends by either party on
every response path, and let `𝓑 i := securityReduction … adv q i`. Its SCKA guessing advantage
is at most the sum of the actual FS guessing advantages of `𝓑 i` for `i < q`, plus the stated
simulation and correctness errors. Both guessing advantages use `|Pr[win] - 1/2|`. -/
-- ANCHOR: security
theorem security
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := securityReduction sim hDet ecEk ecCt fill adv q
    sckaGuessAdvantage scka adv exposure exposure ≤
      (∑ i ∈ Finset.range q, rkem.fsIndCpaAdvantage (𝓑 i) (𝓑 i)) + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist
-- ANCHOR_END: security
    := by
  intro _ 𝓑
  exact security_advantage_le_sum rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr εbase εupd εctxt
    (fun i => rkem.fsIndCpaAdvantage (𝓑 i) (𝓑 i)) hSim (fun _ _ => le_rfl)

/-- Assume correct erasure codes, strengthened RKEM correctness, key-generation reconstruction,
and joint simulation. For every adaptive adversary making at most `q` ordinary or leaking sends
by either party on every response path, forward-security bound `εFS` for each epoch reduction
gives the stated SCKA guessing bound. All query-count subtractions are natural. -/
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
  simpa using security_advantage_le_sum rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr εbase εupd εctxt (fun _ => εFS) hSim hFS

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
