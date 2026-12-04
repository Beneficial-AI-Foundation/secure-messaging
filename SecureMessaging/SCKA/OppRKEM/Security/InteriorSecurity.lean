/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.InteriorCiphertext

/-!
# Secrecy of an interior adaptive challenge

A target at epoch `n + 2`, followed by `q` complete rounds, has acceptance gap at most
`2 * εFS + 4 * εbase + 4 * n * εupd + 4 * εctxt`. The assumptions are key-generation
reconstruction, the joint simulation bounds, and forward security for the explicit reduction
`interiorSecurityReduction`. The observer includes the full adaptive stopped security game.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym : Type} {rkem : RKEMScheme ProbComp Par EK DK CT K}
variable {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- The forward-security reduction for an adaptive challenge at epoch `n + 2`, after prefix
and joint ciphertext simulation. `q` is the number of rounds following the target. -/
def interiorSecurityReduction (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) : FSINDCPAAdversary Par EK DK CT K :=
  forwardSuffixReduction leak (ChainRole.A.advance n).other q
    (interiorForwardObserver sim (ChainRole.A.advance n) n fill
      (recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update mode (n + 2) false) (n + 2) adv))

/-- The gap for one interior adaptive challenge is bounded by prefix simulation in both
branches, joint ciphertext simulation in both branches, and one forward-security reduction. -/
theorem selectedMaskedExp_interior_dist_le (rec : leak.KeygenReconstruction)
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (εbase εupd εctxt εFS : ℝ)
    (hSim : rkem.SimulationBounds sim εbase εupd εctxt)
    (hFS : rkem.FSINDCPASecure
      (interiorSecurityReduction sim hDet ecEk ecCt mode n q fill adv)
      (interiorSecurityReduction sim hDet ecEk ecCt mode n q fill adv) εFS) :
    ProbComp.boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) true)
      (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) false) ≤
        2 * εFS + 4 * εbase + 4 * (n : ℝ) * εupd + 4 * εctxt := by
  let observe := recordedStoppedTapeRun leak hDet ecEk ecCt
    (Function.update mode (n + 2) false) (n + 2) adv
  let role := ChainRole.A.advance n
  let T b := selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) b
  let P b := interiorPrefixExp sim role n q fill observe b
  let S b := interiorSimulatedExp sim role n q fill observe b
  have hp (b : Bool) : (P b).boolDistAdvantage (T b) ≤
      2 * εbase + 2 * (n : ℝ) * εupd :=
    selectedMaskedExp_interior_prefix_dist_le sim rec hDet ecEk ecCt mode n q fill adv b
      εbase εupd εctxt hSim
  have hs (b : Bool) : (S b).boolDistAdvantage (P b) ≤ 2 * εctxt := by
    have he :=
      (interiorJointObserver_simulated sim rec role n q fill observe b).prEvent_eq (· = true)
    simpa only [S, P, ProbComp.boolDistAdvantage, he] using
      interiorJointObserver_dist_le sim rec role n q fill observe b εbase εupd εctxt hSim
  have hst (b : Bool) : (S b).boolDistAdvantage (T b) ≤
      2 * εctxt + (2 * εbase + 2 * (n : ℝ) * εupd) :=
    (ProbComp.boolDistAdvantage_triangle (S b) (P b) (T b)).trans (add_le_add (hs b) (hp b))
  have hsf : (S true).boolDistAdvantage (S false) ≤ 2 * εFS :=
    interiorSimulatedExp_dist_le sim role n q fill observe εFS hFS
  have hleft : (T true).boolDistAdvantage (S true) =
      (S true).boolDistAdvantage (T true) := abs_sub_comm _ _
  have htri := ProbComp.boolDistAdvantage_triangle (T true) (S true) (T false)
  have htail := ProbComp.boolDistAdvantage_triangle (S true) (S false) (T false)
  rw [hleft] at htri
  change (T true).boolDistAdvantage (T false) ≤ _
  linarith [hst true, hst false]

end oppRkemCKA.rleakSampler
