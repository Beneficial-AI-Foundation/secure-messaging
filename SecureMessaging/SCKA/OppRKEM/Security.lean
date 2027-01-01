/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Reduction.Interior
public import SecureMessaging.SCKA.OppRKEM.Security.QuantitativeCorrectness

/-!
# Security of Opp-RKEM-CKA

Let `Π` be Opp-RKEM-CKA with correct erasure codes and a `(δcorr, δdist)`-correct RKEM `Γ`.
Assume deterministic decapsulation and reconstruction of fresh key pairs from the public
parameter and the leaked coins. Fix a simulator family `sim` for this leakage with errors
`(εbase, εupd, εctxt)` for base keys, updated keys and joint ciphertext simulation
(`RKEMScheme.SimulationBounds`). This assumption implies ratchet simulatability
[TripleRatchet, Def. 5.5] (`SimulationBounds.ratchetSimulatable`) and adds one value to the
ciphertext view: the sender's updated decapsulation key.

## Main results

Let `adv` be an SCKA security adversary. Each branch of its query tree contains at most
`q` ordinary and leaking sends to both parties combined. For `i < q`, let `aᵢ` be the
maximum over both parties of the FS-IND-CPA advantage against `Γ` of the reduction
`securityReduction sim … fill adv q i` targeting epoch `i + 1`. The argument `fill` gives the
placeholder values that the reduction writes where it has no decapsulation key or coins
(`Security.MaskFillers`).
With subtraction on counts in `ℕ`, `indistinguishability` and `security` give

```text
E(q) = q · δcorr + (q - 1) · δdist
L(q) = 2(q - 1) · (εbase + εctxt) + (q - 1)(q - 2) · εupd

Adv^ind(Π, adv) ≤ (∑ i < q, aᵢ) + L(q) + E(q)
Adv^sec(Π, adv) ≤ (∑ i < q, aᵢ) + L(q) + 2E(q).
```

## Games

The proof passes through the following games. All but the first are in the namespace
`Security`. The last column names the modules that relate a game to the one above it.

```text
game                      changed from the game above                      modules
indExpFixedBit            indistinguishability with fixed bit `b`          SCKA.Defs
sampledSecurityExecution  RKEM rounds are sampled when a send needs them   Sampler.*, Execution
replaySecurityExp         rounds are read from a tape sampled in advance   Execution
recordedTapeRun           receives read the results recorded on the tape;  RecordedExecution,
                          each epoch has its own challenge bit             Challenge
normalizedSecurityExp     receiver keys are replaced by sender keys        Hybrids
recordedStoppedTapeRun    masks decapsulation keys and coins for `t`       Stopping, Masked.*
                          and stops at the first exposure of `t`
fixedTargetImpl           an eligible challenge at `t` returns the         ChallengeSampling,
                          supplied key                                     Tape.*
selectedMaskedExp         the shared key of round `t` is real or uniform   Replacement.*, Selected
```

## Proof sketch

1. **Agreement.** With the same fixed bit `b` at every epoch, the first four games give
   the same distribution of the adversary's guess (`recordedTapeRun_eq_actual`).
   Replacing each receiver key by the corresponding sender key changes the acceptance
   probability by at most `E(q)` (`normalizedSecurityExp_dist_le`).
2. **Hybrids.** Hybrid `i` is `normalizedSecurityExp` with uniform challenge keys through
   epoch `i`. For adjacent hybrids and `t = i + 1`, the last three games preserve the
   distinguishing advantage (`normalizedSecurityExp_epoch_dist_eq_selected`).
3. **Reduction.** Embed the FS-IND-CPA challenge at epoch `i + 1`. For `i > 0`, simulate
   the preceding ciphertext and the earlier rounds. Summing the simulation errors gives `L(q)`.
4. **Assertions.** The security game also counts assertion failures. Their probability
   is at most `E(q)` for either challenge bit (`security_correctness_failure_le`).
-/

@[expose] public section

open OracleComp RKEMScheme SCKAScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]
variable {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}

/-- The forward-security adversary for hybrid index `i`, whose target is epoch `i + 1`.
The reduction samples the suffix of the `q` rounds and simulates the prefix when `i > 0`.
It writes the placeholder values `fill` where it has no decapsulation key or coins. -/
-- ANCHOR: securityReduction
def securityReduction (sim : rkem.RatchetSimulator leak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q i : ℕ) : FSINDCPAAdversary Par EK DK CT K :=
  if i = 0 then
    forwardSuffixReduction leak .A (q - 1) (fun par view =>
      Security.recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update (Security.epochMode 0) 1 false) 1 adv
        (Security.bootstrapViewTape fill par view))
  else
    Security.interiorSecurityReduction sim hDet ecEk ecCt (Security.epochMode i)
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

/-- If `εFS i` bounds the FS-IND-CPA advantage at epoch `i + 1`, then the contribution of
forward security to the indistinguishability bound is at most `∑ i < q, εFS i`. -/
theorem indistinguishability_le_sum
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt : ℝ) (εFS : ℕ → ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) (εFS i)) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (∑ i ∈ Finset.range q, εFS i) + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  let epochGap (q i : ℕ) :=
    let game := Security.selectedMaskedExp leak hDet ecEk ecCt
      (Security.epochMode i) (i + 1) fill adv q
    ProbComp.boolDistAdvantage (game true) (game false)
  have sumGaps_le : (∑ i ∈ Finset.range q, epochGap q i) ≤
      2 * (∑ i ∈ Finset.range q, εFS i) + 4 * ((q - 1 : ℕ) : ℝ) * εbase +
        2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        4 * ((q - 1 : ℕ) : ℝ) * εctxt := by
    cases q with
    | zero => simp
    | succ m =>
      have firstEpoch : epochGap (m + 1) 0 ≤ 2 * εFS 0 :=
        Security.selectedMaskedExp_bootstrap_dist_le leak hDet ecEk ecCt
          (Security.epochMode 0) fill adv m (εFS 0) (by
            simpa [securityReduction] using hFS 0 (by omega))
      have laterEpoch (n : ℕ) (hn : n < m) : epochGap (m + 1) (n + 1) ≤
          2 * εFS (n + 1) + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt := by
        have hs := Security.selectedMaskedExp_interior_dist_le sim rec hDet ecEk ecCt
          (Security.epochMode (n + 1)) n (m - (n + 1)) fill adv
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
      indistinguishability_le_selected_tapes rkem hDet ecEk ecCt hEk hCt leak fill
        adv q hq δcorr δdist hcorr
    _ ≤ _ := by linarith only [sumGaps_le]

/-- Let `Π` be Opp-RKEM-CKA with correct erasure codes and a `(δcorr, δdist)`-correct RKEM.
Assume deterministic decapsulation, fresh-key reconstruction and joint ratchet simulatability
with errors `εbase`, `εupd` and `εctxt`. If `SecuritySendQueryBound adv q` holds, the
indistinguishability advantage of `adv` against `Π` is at most the sum of the `q` FS-IND-CPA
advantages plus the simulation and chain disagreement bounds. -/
-- ANCHOR: indistinguishability
theorem indistinguishability
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := securityReduction sim hDet ecEk ecCt fill adv q
    sckaIndAdvantage scka adv exposure exposure ≤
      (∑ i ∈ Finset.range q, rkem.fsIndCpaAdvantage (𝓑 i) (𝓑 i)) + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist
-- ANCHOR_END: indistinguishability
    := by
  intro _ 𝓑
  exact indistinguishability_le_sum rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr εbase εupd εctxt
    (fun i => rkem.fsIndCpaAdvantage (𝓑 i) (𝓑 i)) hSim (fun _ _ => le_rfl)

/-- Under the hypotheses of `indistinguishability`, the SCKA security bound includes
a second term `q · δcorr + max(q - 1, 0) · δdist` for assertion failures. -/
-- ANCHOR: security
theorem security
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := securityReduction sim hDet ecEk ecCt fill adv q
    sckaSecAdvantage scka adv exposure exposure ≤
      (∑ i ∈ Finset.range q, rkem.fsIndCpaAdvantage (𝓑 i) (𝓑 i)) + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        2 * ((q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist)
-- ANCHOR_END: security
    := by
  intro scka 𝓑
  let δ : ℝ≥0∞ := (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
  have hδ : δ ≠ ∞ := by unfold δ; finiteness
  have hsec := sckaSecAdvantage_le_add_of_fixedBit scka adv exposure exposure hδ fun b => by
    simpa only [scka, scheme, pure_bind] using
      security_correctness_failure_le rkem hDet ecEk ecCt hEk hCt leak
        δcorr δdist hcorr b adv q hq
  have hind := indistinguishability rkem hDet ecEk ecCt hEk hCt leak sim rec fill adv q hq
    δcorr δdist hcorr εbase εupd εctxt hSim
  refine hsec.trans ((add_le_add hind le_rfl).trans_eq ?_)
  rw [show δ.toReal = (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist by
    unfold δ
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]]
  ring

/-! ## Uniform bounds and zero errors -/

section

variable (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
  (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
  (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
  (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)

include hEk hCt rec hq

/-- A uniform FS-IND-CPA bound `εFS` contributes at most `q · εFS`. -/
theorem indistinguishability_le
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt +
        (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  simpa using indistinguishability_le_sum rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr εbase εupd εctxt (fun _ => εFS) hSim hFS

/-- Perfect RKEM correctness leaves only the FS-IND-CPA and simulation terms. -/
theorem indistinguishability_le_of_perfect_correctness
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + 2 * ((q - 1 : ℕ) : ℝ) * εbase +
        ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) * εupd +
        2 * ((q - 1 : ℕ) : ℝ) * εctxt := by
  simpa using indistinguishability_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq 0 0 hcorr εbase εupd εctxt εFS hSim hFS

/-- With exact simulation, the bound is `q · εFS` plus the chain disagreement bound. -/
theorem indistinguishability_le_of_zero_simulation
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  simpa using indistinguishability_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δcorr δdist hcorr 0 0 0 εFS hSim hFS

/-- With perfect correctness and exact simulation, a uniform FS-IND-CPA bound `εFS`
gives indistinguishability advantage at most `q · εFS`. -/
theorem indistinguishability_le_of_perfect_zero_simulation
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : ∀ i < q, rkem.FSINDCPASecure
      (securityReduction sim hDet ecEk ecCt fill adv q i)
      (securityReduction sim hDet ecEk ecCt fill adv q i) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤ (q : ℝ) * εFS := by
  simpa using indistinguishability_le_of_zero_simulation rkem hDet ecEk ecCt hEk hCt leak
    sim rec fill adv q hq 0 0 hcorr hSim εFS hFS

end

end oppRkemCKA
