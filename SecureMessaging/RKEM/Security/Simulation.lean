/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.CiphertextSimulatability
public import SecureMessaging.RKEM.Correctness.Chain
public import ToVCVio.EvalDist.BoolDistAdvantage

/-!
# Contextual bounds for ratchet simulation

`SimulationBounds` fixes one simulator for base-key, updated-key, and strengthened joint
ciphertext simulation. Each bound uses the guessing convention `|Pr[win] - 1/2|`.
The contextual lemmas bound the difference between fixed-bit acceptance probabilities by twice
the corresponding guessing bound. Their continuations may sample additional rounds using the
retained public parameter and key material.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K View : Type}

/-- Sample one branch of a simulation experiment and run an arbitrary randomized continuation. -/
def simulationFixedBit (setup : ProbComp Par) (dist : Par → Bool → ProbComp View)
    (continuation : Par → View → ProbComp Bool) (b : Bool) : ProbComp Bool := do
  let par ← setup
  let view ← dist par b
  continuation par view

/-- The guessing game associated with `simulationFixedBit`. -/
def simulationGuess (setup : ProbComp Par) (dist : Par → Bool → ProbComp View)
    (continuation : Par → View → ProbComp Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let guess ← simulationFixedBit setup dist continuation b
  pure (b == guess)

/-- A fixed-bit acceptance gap is exactly twice the guessing advantage. -/
theorem simulationFixedBit_dist_eq (setup : ProbComp Par)
    (dist : Par → Bool → ProbComp View) (continuation : Par → View → ProbComp Bool) :
    (simulationFixedBit setup dist continuation true).boolDistAdvantage
      (simulationFixedBit setup dist continuation false) =
      2 * |(Pr{let x ← simulationGuess setup dist continuation}[x = true]).toReal - 1 / 2| := by
  have heq : (do
      let b ← $ᵗ Bool
      let z ← if b then simulationFixedBit setup dist continuation true
        else simulationFixedBit setup dist continuation false
      pure (b == z)) = simulationGuess setup dist continuation := by
    unfold simulationGuess
    apply bind_congr
    intro b
    cases b <;> rfl
  rw [← heq, ProbComp.two_mul_abs_uniformBool_branch_sub_half]

/-- The base-key simulation distributions for either role. -/
def baseSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : ChainRole → Par → Bool → ProbComp (EK × DK)
  | .A => rkem.keyBaseSimDistA sim
  | .B => rkem.keyBaseSimDistB sim

/-- The updated-key simulation distributions for either role. -/
def updSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : ChainRole → Par → Bool →
      ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand)
  | .A => rkem.keyUpdSimDistA sim
  | .B => rkem.keyUpdSimDistB sim

/-- The ciphertext simulation distributions for either role, retaining the updated secret key. -/
def jointSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : ChainRole → Par → Bool →
      ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand)
  | .A => rkem.ctxtSimJointDistA sim
  | .B => rkem.ctxtSimJointDistB sim

/-- Three guessing-advantage bounds for the same chosen ratchet simulator. The ciphertext
condition retains the sender's updated secret key for subsequent rounds. Each bound quantifies
over all distinguishers in `ProbComp`; no polynomial-time restriction is imposed. -/
-- ANCHOR: SimulationBounds
structure SimulationBounds (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (εbase εupd εctxt : ℝ) : Prop where
  /-- Base-key simulation bound. -/
  base : ∀ advA advB, rkem.keyBaseSimAdvantage sim advA advB ≤ εbase
  /-- Updated-key simulation bound. -/
  update : ∀ advA advB, rkem.keyUpdSimAdvantage sim advA advB ≤ εupd
  /-- Joint ciphertext simulation bound. -/
  ciphertext : rkem.JointCtxtSimulatable sim εctxt
-- ANCHOR_END: SimulationBounds

variable {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
  {sim : rkem.RatchetSimulator leak} {εbase εupd εctxt : ℝ}

/-- Base-key simulation changes any continuation's acceptance probability by at most
twice its guessing bound. -/
theorem SimulationBounds.base_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : ChainRole) (continuation : KeyBaseSimAdversary Par EK DK) :
    (simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role) continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role) continuation false) ≤
      2 * εbase := by
  rw [simulationFixedBit_dist_eq]
  have hb := h.base continuation continuation
  cases role with
  | A =>
    have hb := (le_max_left _ _).trans hb
    simpa only [baseSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyBaseSimExpA, keyBaseSimAdvantageA] using mul_le_mul_of_nonneg_left hb (by norm_num :
        (0 : ℝ) ≤ 2)
  | B =>
    have hb := (le_max_right _ _).trans hb
    simpa only [baseSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyBaseSimExpB, keyBaseSimAdvantageB] using mul_le_mul_of_nonneg_left hb (by norm_num :
        (0 : ℝ) ≤ 2)

/-- Updated-key simulation remains indistinguishable to any randomized continuation of its
full view, including the fresh-generation and encapsulation coins. -/
theorem SimulationBounds.update_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : ChainRole)
    (continuation : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    (simulationFixedBit rkem.rsetup (rkem.updSimDist sim role) continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.updSimDist sim role) continuation false) ≤
      2 * εupd := by
  rw [simulationFixedBit_dist_eq]
  have hb := h.update continuation continuation
  cases role with
  | A =>
    have hb := (le_max_left _ _).trans hb
    simpa only [updSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyUpdSimExpA, keyUpdSimAdvantageA] using mul_le_mul_of_nonneg_left hb (by norm_num :
        (0 : ℝ) ≤ 2)
  | B =>
    have hb := (le_max_right _ _).trans hb
    simpa only [updSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyUpdSimExpB, keyUpdSimAdvantageB] using mul_le_mul_of_nonneg_left hb (by norm_num :
        (0 : ℝ) ≤ 2)

/-- Joint ciphertext simulation permits continuations using the retained updated secret key,
with an acceptance gap at most twice the guessing bound. -/
theorem SimulationBounds.ciphertext_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : ChainRole)
    (continuation : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    (simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role)
      continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role) continuation false) ≤
      2 * εctxt := by
  rw [simulationFixedBit_dist_eq]
  have hb := h.ciphertext continuation continuation
  cases role with
  | A =>
    have hb := (le_max_left _ _).trans hb
    simpa only [jointSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      ctxtSimJointExpA] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
  | B =>
    have hb := (le_max_right _ _).trans hb
    simpa only [jointSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      ctxtSimJointExpB] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)

/-- Equal bounds for the three strengthened conditions imply the original ratchet
simulatability definition, using the same simulator and discarding the extra secret key. -/
-- ANCHOR: ratchetSimulatable
theorem SimulationBounds.ratchetSimulatable {ε : ℝ}
    (h : rkem.SimulationBounds sim ε ε ε) : rkem.RatchetSimulatable (leak := leak) ε
-- ANCHOR_END: ratchetSimulatable
    := by
  refine ⟨sim, fun baseA baseB updA updB ctxtA ctxtB => ?_⟩
  exact ⟨h.base baseA baseB, h.update updA updB,
    h.ciphertext.ctxtSimAdvantage_le ctxtA ctxtB⟩

end RKEMScheme
