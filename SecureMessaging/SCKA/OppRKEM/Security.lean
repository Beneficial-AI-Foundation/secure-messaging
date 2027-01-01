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

Let `Π` be Opp-RKEM-CKA with correct erasure codes and a `(δagree, δdist)`-correct RKEM `Γ`.
Assume deterministic decapsulation and reconstruction of fresh key pairs from the public
parameter and the leaked coins. Fix a simulator family `sim` for this leakage with errors
`(εbase, εupd, εctxt)` for base keys, updated keys and joint ciphertext simulation
(`RKEMScheme.SimulationBounds`). This assumption implies ratchet simulatability
[TripleRatchet, Def. 5.5] (`SimulationBounds.ratchetSimulatable`) and adds one value to the
ciphertext view: the sender's updated decapsulation key.

## Main results

Let `adv` be an SCKA security adversary. Each branch of its query tree contains at most
`q` ordinary and leaking sends to both parties combined. A encapsulates at the odd epochs
and B at the even ones, so the epochs `1, …, q` contain `nA = ⌈q/2⌉` epochs of A and
`nB = ⌊q/2⌋` epochs of B. For each party `P`, the reduction `𝓑 P := partyReduction sim … fill
adv q P` draws one of the epochs of `P` uniformly and embeds an FS-IND-CPA challenge against
`P` at that epoch (`securityReduction`). The argument `fill` gives the placeholder values
that the reduction writes where it has no decapsulation key or coins
(`Security.MaskFillers`).

Let `m = q - 1` for `q ≥ 1` and `m = 0` for `q = 0`. Then `indistinguishability` gives

```text
Adv^ind(Π, adv) ≤   nA · Adv^FS-A(Γ, 𝓑 A) + nB · Adv^FS-B(Γ, 𝓑 B)    -- forward security
                  + 2m · (εbase + εctxt) + m(m - 1) · εupd            -- ratchet simulation
                  + q · δagree + m · δdist                            -- RKEM correctness
```

and `security` gives the same bound for `Adv^sec(Π, adv)` with the last line doubled. If both
reductions have FS-IND-CPA advantage at most `εFS`, the first line is at most `q · εFS`
(`indistinguishability_le`).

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

1. **Correctness.** With the same fixed bit `b` at every epoch, the first four games give
   the same distribution of the adversary's guess (`recordedTapeRun_eq_actual`).
   Replacing each receiver key by the corresponding sender key changes the acceptance
   probability by at most `q · δagree + m · δdist` (`normalizedSecurityExp_dist_le`).
   The security game also counts assertion failures, whose probability has the same bound
   for either challenge bit (`security_correctness_failure_le`).
2. **Hybrids.** Hybrid `i` is `normalizedSecurityExp` with uniform challenge keys through
   epoch `i`. For `t = i + 1`, the last three games preserve the difference in acceptance
   probability between hybrids `i + 1` and `i`
   (`normalizedSecurityExp_epoch_gap_eq_selected`).
3. **Reduction.** For either challenge key, the game at epoch `i + 1` is the FS-IND-CPA
   experiment of `securityReduction … q i` against the party that encapsulates at that epoch,
   up to the error of simulating the preceding ciphertext and the earlier rounds
   (`selectedMaskedExp_bootstrap_fs`, `selectedMaskedExp_interior_fs_le`). These errors sum
   to the ratchet simulation line.
4. **Averaging.** `𝓑 P` runs `securityReduction … q i` for a uniformly drawn epoch `i + 1`
   of `P`, so the epochs of `P` contribute `nP · Adv^FS-P(Γ, 𝓑 P)` to the bound
   (`abs_sum_fsFixedBit_gap`).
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

/-- The FS-IND-CPA adversary against the party `role`. It draws one of the epochs `1, …, q`
at which `role` encapsulates, uniformly, and runs `securityReduction` for it. These are the
epochs `2j - 1` with `j ≤ ⌈q/2⌉` for A and the epochs `2j` with `j ≤ ⌊q/2⌋` for B. -/
-- ANCHOR: partyReduction
def partyReduction (sim : rkem.RatchetSimulator leak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) : Role → FSINDCPAAdversary Par EK DK CT K
  | .A => mixedAdversary ((q + 1) / 2) fun j =>
      securityReduction sim hDet ecEk ecCt fill adv q (2 * (j - 1))
  | .B => mixedAdversary (q / 2) fun j =>
      securityReduction sim hDet ecEk ecCt fill adv q (2 * (j - 1) + 1)
-- ANCHOR_END: partyReduction

/-- A sum over `i < q` splits into its even and its odd indices. -/
private theorem sum_range_even_odd (g : ℕ → ℝ) (q : ℕ) :
    ∑ i ∈ Finset.range q, g i =
      ∑ j ∈ Finset.range ((q + 1) / 2), g (2 * j) + ∑ j ∈ Finset.range (q / 2), g (2 * j + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show 2 * k / 2 = k by omega, Finset.sum_range_succ]
      ring
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1) / 2 = k by omega, Finset.sum_range_succ (fun j => g (2 * j + 1))]
      ring

/-- Summing the simulation bounds for challenge epochs `n + 2` with `0 ≤ n < m` gives
the ratchet simulation term in the security bound. -/
-- ANCHOR: sum_interior_simulation_errors
theorem sum_interior_simulation_errors (m : ℕ) (εbase εupd εctxt : ℝ) :
    ∑ n ∈ Finset.range m, (2 * εbase + 2 * (n : ℝ) * εupd + 2 * εctxt) =
      2 * (m : ℝ) * (εbase + εctxt) + (m : ℝ) * ((m : ℝ) - 1) * εupd
-- ANCHOR_END: sum_interior_simulation_errors
    := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum the simulation bounds for both challenge bits over all `q` epochs.
The first epoch requires no simulation. -/
private theorem sum_simulation_errors (q : ℕ) (εbase εupd εctxt : ℝ) :
    ∑ i ∈ Finset.range q,
      2 * (if i = 0 then 0 else 2 * εbase + 2 * ((i - 1 : ℕ) : ℝ) * εupd + 2 * εctxt) =
      4 * ((q - 1 : ℕ) : ℝ) * εbase +
        2 * ((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) - 1) * εupd +
        4 * ((q - 1 : ℕ) : ℝ) * εctxt := by
  cases q with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mul_zero, add_zero]
    rw [← Finset.mul_sum, sum_interior_simulation_errors]
    ring

/-- For either challenge bit and each `i < q`, the selected experiment at epoch `i + 1` and the
FS-IND-CPA experiment of `securityReduction … q i` against the sender of that epoch differ in
acceptance probability by at most the error of simulating the rounds before it. -/
private theorem selectedMaskedExp_fs_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (εbase εupd εctxt : ℝ)
    (hSim : rkem.SimulationBounds sim εbase εupd εctxt) (q i : ℕ) (hi : i < q) (b : Bool) :
    (Security.selectedMaskedExp leak hDet ecEk ecCt (Security.epochMode i) (i + 1) fill adv q
      b).boolDistAdvantage
      (fsFixedBit rkem (Role.A.advance i) (securityReduction sim hDet ecEk ecCt fill adv q i) b) ≤
      if i = 0 then 0 else 2 * εbase + 2 * ((i - 1 : ℕ) : ℝ) * εupd + 2 * εctxt := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  cases i with
  | zero =>
    have h := (Security.selectedMaskedExp_bootstrap_fs leak hDet ecEk ecCt
      (Security.epochMode 0) fill adv m b).prEvent_eq (· = true)
    have hred : securityReduction sim hDet ecEk ecCt fill adv (m + 1) 0 =
        forwardSuffixReduction leak .A m (fun par view =>
          Security.recordedStoppedTapeRun leak hDet ecEk ecCt
            (Function.update (Security.epochMode 0) 1 false) 1 adv
            (Security.bootstrapViewTape fill par view)) := by
      simp [securityReduction]
    rw [ite_eq_left rfl, hred]
    simp only [ProbComp.boolDistAdvantage, Role.advance, zero_add, h, sub_self, abs_zero, le_refl]
  | succ n =>
    have hs := Security.selectedMaskedExp_interior_fs_le sim rec hDet ecEk ecCt
      (Security.epochMode (n + 1)) n (m - (n + 1)) fill adv b εbase εupd εctxt hSim
    have hlen : n + (m - (n + 1) + 2) = m + 1 := by omega
    have hred : securityReduction sim hDet ecEk ecCt fill adv (m + 1) (n + 1) =
        Security.interiorSecurityReduction sim hDet ecEk ecCt (Security.epochMode (n + 1))
          n (m - (n + 1)) fill adv := by
      simp [securityReduction]
    have hrole : Role.A.advance (n + 1) = (Role.A.advance n).peer := by
      rw [Role.peer_advance]
      rfl
    rw [ite_eq_right (Nat.succ_ne_zero n), hred, hrole]
    simpa only [hlen, Nat.add_sub_cancel] using hs

/-- Let `Π` be Opp-RKEM-CKA with correct erasure codes and a `(δagree, δdist)`-correct RKEM.
Assume deterministic decapsulation, fresh-key reconstruction and joint ratchet simulatability
with errors `εbase`, `εupd` and `εctxt`. If `SecuritySendQueryBound adv q` holds, the
indistinguishability advantage of `adv` against `Π` is at most the FS-IND-CPA advantages of
`𝓑 .A` against A and of `𝓑 .B` against B, each weighted by the number of epochs at which that
party encapsulates, plus the simulation and chain disagreement bounds. -/
-- ANCHOR: indistinguishability
theorem indistinguishability
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := partyReduction sim hDet ecEk ecCt fill adv q
    let nA : ℝ := ((q + 1) / 2 : ℕ)
    let nB : ℝ := (q / 2 : ℕ)
    let m : ℝ := (q - 1 : ℕ)
    sckaIndAdvantage scka adv exposure exposure ≤
      nA * rkem.fsIndCpaAdvantageA (𝓑 .A) + nB * rkem.fsIndCpaAdvantageB (𝓑 .B) +
        (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) +
        ((q : ℝ) * δagree + m * δdist)
-- ANCHOR_END: indistinguishability
    := by
  intro scka 𝓑
  dsimp only
  let acc : ProbComp Bool → ℝ := fun g => (Pr{let x ← g}[x = true]).toReal
  let N := fun mode => Security.normalizedSecurityExp leak hDet ecEk ecCt mode adv q
  let sel := fun i b => Security.selectedMaskedExp leak hDet ecEk ecCt (Security.epochMode i)
    (i + 1) fill adv q b
  let red := fun i => securityReduction sim hDet ecEk ecCt fill adv q i
  let fs := fun i b => fsFixedBit rkem (Role.A.advance i) (red i) b
  let c : ℕ → ℝ := fun i =>
    if i = 0 then 0 else 2 * εbase + 2 * ((i - 1 : ℕ) : ℝ) * εupd + 2 * εctxt
  -- Agreement: pass to the games with receiver keys replaced by sender keys.
  have hN : sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      |acc (N fun _ => true) - acc (N fun _ => false)| / 2 +
        (q : ℝ) * δagree + ((q - 1 : ℕ) : ℝ) * δdist :=
    indistinguishability_le_normalized rkem hDet ecEk ecCt hEk hCt leak adv q hq δagree δdist hcorr
  -- Hybrids: the gap is the signed sum of the gaps between adjacent hybrids.
  have htel : acc (N fun _ => true) - acc (N fun _ => false) =
      ∑ i ∈ Finset.range q,
        (acc (N (Security.epochMode (i + 1))) - acc (N (Security.epochMode i))) := by
    rw [Finset.sum_range_sub (fun i => acc (N (Security.epochMode i)))]
    have h0 : acc (N (Security.epochMode 0)) = acc (N fun _ => false) :=
      congrArg acc (Security.normalizedSecurityExp_epochMode_zero leak hDet ecEk ecCt adv q)
    have he : acc (N (Security.epochMode q)) = acc (N fun _ => true) :=
      congrArg ENNReal.toReal ((Security.normalizedSecurityExp_epochMode_end leak hDet ecEk ecCt
        adv q).prEvent_eq (· = true))
    rw [h0, he]
  -- Each gap is the gap of the FS-IND-CPA reduction for that epoch, up to simulation errors.
  have hgap : ∀ i ∈ Finset.range q,
      |(acc (N (Security.epochMode (i + 1))) - acc (N (Security.epochMode i))) -
        (acc (fs i true) - acc (fs i false))| ≤ 2 * c i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsel : acc (N (Security.epochMode (i + 1))) - acc (N (Security.epochMode i)) =
        acc (sel i true) - acc (sel i false) :=
      Security.normalizedSecurityExp_epoch_gap_eq_selected leak hDet ecEk ecCt fill adv q i hi'
    have ht : |acc (sel i true) - acc (fs i true)| ≤ c i :=
      selectedMaskedExp_fs_le rkem hDet ecEk ecCt leak sim rec fill adv εbase εupd εctxt hSim
        q i hi' true
    have hf : |acc (sel i false) - acc (fs i false)| ≤ c i :=
      selectedMaskedExp_fs_le rkem hDet ecEk ecCt leak sim rec fill adv εbase εupd εctxt hSim
        q i hi' false
    have hsub := abs_sub (acc (sel i true) - acc (fs i true)) (acc (sel i false) - acc (fs i false))
    rw [hsel, show acc (sel i true) - acc (sel i false) - (acc (fs i true) - acc (fs i false)) =
      acc (sel i true) - acc (fs i true) - (acc (sel i false) - acc (fs i false)) by ring]
    linarith
  have hsum : |(acc (N fun _ => true) - acc (N fun _ => false)) -
      ∑ i ∈ Finset.range q, (acc (fs i true) - acc (fs i false))| ≤
      ∑ i ∈ Finset.range q, 2 * c i := by
    rw [htel, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hgap)
  -- The reductions of one party average to that party's reduction.
  have hA : |∑ j ∈ Finset.range ((q + 1) / 2), (acc (fs (2 * j) true) - acc (fs (2 * j) false))| =
      2 * (((q + 1) / 2 : ℕ) : ℝ) * rkem.fsIndCpaAdvantageA (𝓑 .A) := by
    have h := abs_sum_fsFixedBit_gap rkem .A ((q + 1) / 2) (fun j => red (2 * (j - 1)))
    simp only [Nat.add_sub_cancel] at h
    simp only [fs, acc, Role.advance_two_mul]
    exact h
  have hB : |∑ j ∈ Finset.range (q / 2),
      (acc (fs (2 * j + 1) true) - acc (fs (2 * j + 1) false))| =
      2 * ((q / 2 : ℕ) : ℝ) * rkem.fsIndCpaAdvantageB (𝓑 .B) := by
    have h := abs_sum_fsFixedBit_gap rkem .B (q / 2) (fun j => red (2 * (j - 1) + 1))
    simp only [Nat.add_sub_cancel] at h
    simp only [fs, acc, Role.advance_two_mul_add_one, Role.peer]
    exact h
  have hfs : |∑ i ∈ Finset.range q, (acc (fs i true) - acc (fs i false))| ≤
      2 * (((q + 1) / 2 : ℕ) : ℝ) * rkem.fsIndCpaAdvantageA (𝓑 .A) +
        2 * ((q / 2 : ℕ) : ℝ) * rkem.fsIndCpaAdvantageB (𝓑 .B) := by
    rw [sum_range_even_odd, ← hA, ← hB]
    exact abs_add_le _ _
  -- Sum the simulation errors.
  have hc : ∑ i ∈ Finset.range q, 2 * c i =
      4 * ((q - 1 : ℕ) : ℝ) * εbase +
        2 * ((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) - 1) * εupd +
        4 * ((q - 1 : ℕ) : ℝ) * εctxt :=
    sum_simulation_errors q εbase εupd εctxt
  have habs := abs_sub_abs_le_abs_sub (acc (N fun _ => true) - acc (N fun _ => false))
    (∑ i ∈ Finset.range q, (acc (fs i true) - acc (fs i false)))
  linarith

/-- Under the hypotheses of `indistinguishability`, the SCKA security bound includes
a second term `q · δagree + max(q - 1, 0) · δdist` for assertion failures. -/
-- ANCHOR: security
theorem security
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := partyReduction sim hDet ecEk ecCt fill adv q
    let nA : ℝ := ((q + 1) / 2 : ℕ)
    let nB : ℝ := (q / 2 : ℕ)
    let m : ℝ := (q - 1 : ℕ)
    sckaSecAdvantage scka adv exposure exposure ≤
      nA * rkem.fsIndCpaAdvantageA (𝓑 .A) + nB * rkem.fsIndCpaAdvantageB (𝓑 .B) +
        (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) +
        2 * ((q : ℝ) * δagree + m * δdist)
-- ANCHOR_END: security
    := by
  intro scka 𝓑
  dsimp only
  let δ : ℝ≥0∞ := (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
  have hδ : δ ≠ ∞ := by unfold δ; finiteness
  have hsec := sckaSecAdvantage_le_add_of_fixedBit scka adv exposure exposure hδ fun b => by
    simpa only [scka, scheme, pure_bind] using
      security_correctness_failure_le rkem hDet ecEk ecCt hEk hCt leak
        δagree δdist hcorr b adv q hq
  have hind := indistinguishability rkem hDet ecEk ecCt hEk hCt leak sim rec fill adv q hq
    δagree δdist hcorr εbase εupd εctxt hSim
  dsimp only at hind
  rw [show δ.toReal = (q : ℝ) * δagree + ((q - 1 : ℕ) : ℝ) * δdist by
    unfold δ
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]] at hsec
  linarith

/-! ## A common bound and zero errors -/

section

variable (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
  (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
  (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
  (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
  (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)

include hEk hCt rec hq

/-- If both reductions have FS-IND-CPA advantage at most `εFS`, forward security contributes
at most `q · εFS` to the bound of `indistinguishability`. -/
theorem indistinguishability_le
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : rkem.FSINDCPASecure (partyReduction sim hDet ecEk ecCt fill adv q .A)
      (partyReduction sim hDet ecEk ecCt fill adv q .B) εFS) :
    let m : ℝ := (q - 1 : ℕ)
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) +
        ((q : ℝ) * δagree + m * δdist) := by
  dsimp only
  have h := indistinguishability rkem hDet ecEk ecCt hEk hCt leak sim rec fill adv q hq
    δagree δdist hcorr εbase εupd εctxt hSim
  dsimp only at h
  have hA := (max_le_iff.mp hFS).1
  have hB := (max_le_iff.mp hFS).2
  have hnA : (0 : ℝ) ≤ (((q + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnB : (0 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsplit : (q : ℝ) * εFS =
      (((q + 1) / 2 : ℕ) : ℝ) * εFS + ((q / 2 : ℕ) : ℝ) * εFS := by
    rw [← add_mul, ← Nat.cast_add, show (q + 1) / 2 + q / 2 = q by omega]
  linarith [mul_le_mul_of_nonneg_left hA hnA, mul_le_mul_of_nonneg_left hB hnB]

/-- Perfect RKEM correctness leaves only the FS-IND-CPA and simulation terms. -/
theorem indistinguishability_le_of_perfect_correctness
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (εbase εupd εctxt εFS : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : rkem.FSINDCPASecure (partyReduction sim hDet ecEk ecCt fill adv q .A)
      (partyReduction sim hDet ecEk ecCt fill adv q .B) εFS) :
    let m : ℝ := (q - 1 : ℕ)
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) := by
  simpa using indistinguishability_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq 0 0 hcorr εbase εupd εctxt εFS hSim hFS

/-- With exact simulation, the bound is `q · εFS` plus the chain disagreement bound. -/
theorem indistinguishability_le_of_zero_simulation
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : rkem.FSINDCPASecure (partyReduction sim hDet ecEk ecCt fill adv q .A)
      (partyReduction sim hDet ecEk ecCt fill adv q .B) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤
      (q : ℝ) * εFS + ((q : ℝ) * δagree + ((q - 1 : ℕ) : ℝ) * δdist) := by
  simpa using indistinguishability_le rkem hDet ecEk ecCt hEk hCt leak sim rec fill
    adv q hq δagree δdist hcorr 0 0 0 εFS hSim hFS

/-- With perfect correctness and exact simulation, a common FS-IND-CPA bound `εFS` for the
two reductions gives indistinguishability advantage at most `q · εFS`. -/
theorem indistinguishability_le_of_perfect_zero_simulation
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (hSim : rkem.SimulationBounds sim 0 0 0) (εFS : ℝ)
    (hFS : rkem.FSINDCPASecure (partyReduction sim hDet ecEk ecCt fill adv q .A)
      (partyReduction sim hDet ecEk ecCt fill adv q .B) εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤ (q : ℝ) * εFS := by
  simpa using indistinguishability_le_of_zero_simulation rkem hDet ecEk ecCt hEk hCt leak
    sim rec fill adv q hq 0 0 hcorr hSim εFS hFS

end

end oppRkemCKA
