/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.CiphertextSimulatability
public import SecureMessaging.RKEM.Role
public import ToVCVio.EvalDist.BoolDistAdvantage

/-!
# Ratchet simulation bounds

The predicate `SimulationBounds` bounds the guessing advantage for one simulator in three
experiments. They simulate the base key pair, an updated key pair and a ciphertext jointly
with the updated decapsulation key, respectively.

For each experiment, the difference between the acceptance probabilities of the real
and simulated branches is at most twice the corresponding bound. A common bound `ε`
implies `RatchetSimulatable ε` (`SimulationBounds.ratchetSimulatable`).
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

/-! ## Experiments by party -/

/-- Base-key simulation for the selected party. -/
def baseSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : Role → Par → Bool → ProbComp (EK × DK)
  | .A => rkem.keyBaseSimDistA sim
  | .B => rkem.keyBaseSimDistB sim

/-- Updated-key simulation for the selected party. -/
def updSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : Role → Par → Bool →
      ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand)
  | .A => rkem.keyUpdSimDistA sim
  | .B => rkem.keyUpdSimDistB sim

/-- Joint ciphertext simulation for the selected party. -/
def jointSimDist (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) : Role → Par → Bool →
      ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand)
  | .A => rkem.ctxtSimJointDistA sim
  | .B => rkem.ctxtSimJointDistB sim

/-! ## Bounds for a single simulator -/

/-- Bounds on the guessing advantage `|Pr[win] - 1/2|` against `sim` for all distinguishers.
The joint ciphertext view includes the sender's updated decapsulation key. -/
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

/-- Simulating the base pair changes the acceptance probability by at most `2 · εbase`. -/
theorem SimulationBounds.base_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : Role) (continuation : KeyBaseSimAdversary Par EK DK) :
    (simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role) continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role) continuation false) ≤
      2 * εbase := by
  rw [simulationFixedBit_dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb := max_le_iff.mp (h.base continuation continuation)
  cases role
  · simpa only [baseSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyBaseSimExpA, keyBaseSimAdvantageA] using hb.1
  · simpa only [baseSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyBaseSimExpB, keyBaseSimAdvantageB] using hb.2

/-- Simulating the updated pair changes the acceptance probability by at most `2 · εupd`. -/
theorem SimulationBounds.update_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : Role)
    (continuation : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    (simulationFixedBit rkem.rsetup (rkem.updSimDist sim role) continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.updSimDist sim role) continuation false) ≤
      2 * εupd := by
  rw [simulationFixedBit_dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb := max_le_iff.mp (h.update continuation continuation)
  cases role
  · simpa only [updSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyUpdSimExpA, keyUpdSimAdvantageA] using hb.1
  · simpa only [updSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      keyUpdSimExpB, keyUpdSimAdvantageB] using hb.2

/-- Simulating the ciphertext jointly with the updated decapsulation key changes the
acceptance probability by at most `2 · εctxt`. -/
theorem SimulationBounds.ciphertext_context (h : rkem.SimulationBounds sim εbase εupd εctxt)
    (role : Role)
    (continuation : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    (simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role)
      continuation true).boolDistAdvantage
      (simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role) continuation false) ≤
      2 * εctxt := by
  rw [simulationFixedBit_dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb := max_le_iff.mp (h.ciphertext continuation continuation)
  cases role
  · simpa only [jointSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      ctxtSimJointExpA] using hb.1
  · simpa only [jointSimDist, simulationGuess, simulationFixedBit, bind_assoc,
      ctxtSimJointExpB] using hb.2

/-- A common bound `ε` for all three experiments implies ratchet simulatability with error `ε`. -/
-- ANCHOR: ratchetSimulatable
theorem SimulationBounds.ratchetSimulatable {ε : ℝ}
    (h : rkem.SimulationBounds sim ε ε ε) : rkem.RatchetSimulatable (leak := leak) ε
-- ANCHOR_END: ratchetSimulatable
    := by
  refine ⟨sim, fun baseA baseB updA updB ctxtA ctxtB => ?_⟩
  exact ⟨h.base baseA baseB, h.update updA updB,
    h.ciphertext.ctxtSimAdvantage_le ctxtA ctxtB⟩

end RKEMScheme
