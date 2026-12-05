/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.RatchetSimulatabilityHelper

/-!
# Ciphertext simulation retaining the updated secret key

`ctxtSimJointDistA/B` augment the ciphertext-simulation view of Figure 12 of [TripleRatchet]
with the sender's updated secret key. This key becomes the receiver's secret key in the next
round. Keeping it in the joint distribution allows a continuation to decapsulate that round.
Projection recovers the existing ciphertext-simulation experiments exactly.

This is an additional simulation condition. Equality of the Figure 12 views alone does not
assert equality after a continuation that also uses the omitted secret key.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp ToVCVio

variable {Par EK DK CT K : Type}

/-- The ciphertext-simulation view together with the sender's updated secret key. -/
abbrev CtxtSimJointView (EK DK CT K Aux KeygenRand : Type) : Type :=
  CtxtSimView EK DK CT K Aux KeygenRand × DK

/-- A distinguisher receiving the public parameter and the augmented ciphertext-simulation
view, including the updated secret key used in the next round. -/
abbrev CtxtSimJointAdversary (Par EK DK CT K Aux KeygenRand : Type) : Type :=
  Par → CtxtSimJointView EK DK CT K Aux KeygenRand → ProbComp Bool

/-- A's ciphertext-simulation distributions, retaining its updated secret key.
`false` selects an honest round; `true` samples an updated pair and simulates its ciphertext. -/
def ctxtSimJointDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekB, dkB), rand) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux) ← sim.rsimKeyB1 par ekB dkB
  if b = false then
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ctB, key, dkAHat) ← rkem.rencA par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return ((aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key')), dkAHat)
  else
    let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
    let (ctB, ekA, key, key') ← sim.rsimCtxtA par ekAHat ekBHat dkBHat
    return ((aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key')), dkAHat)

/-- The version of `ctxtSimJointDistA` with A and B interchanged. -/
def ctxtSimJointDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekA, dkA), rand) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux) ← sim.rsimKeyA1 par ekA dkA
  if b = false then
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ctA, key, dkBHat) ← rkem.rencB par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return ((aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key')), dkBHat)
  else
    let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
    let (ctA, ekB, key, key') ← sim.rsimCtxtB par ekBHat ekAHat dkAHat
    return ((aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key')), dkBHat)

/-- Forgetting the retained secret key recovers A's original ciphertext-simulation view. -/
@[simp] theorem ctxtSimJointDistA_fst
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    Prod.fst <$> rkem.ctxtSimJointDistA sim par b = rkem.ctxtSimDistA sim par b := by
  cases b <;> simp [ctxtSimJointDistA, ctxtSimDistA, map_eq_bind_pure_comp]

/-- Forgetting the retained secret key recovers B's original ciphertext-simulation view. -/
@[simp] theorem ctxtSimJointDistB_fst
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    Prod.fst <$> rkem.ctxtSimJointDistB sim par b = rkem.ctxtSimDistB sim par b := by
  cases b <;> simp [ctxtSimJointDistB, ctxtSimDistB, map_eq_bind_pure_comp]

/-- Guessing experiment for A's augmented ciphertext-simulation distributions. -/
def ctxtSimJointExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistA sim par b
  let guess ← adv par x
  return b == guess

/-- The version of `ctxtSimJointExpA` with A and B interchanged. -/
def ctxtSimJointExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistB sim par b
  let guess ← adv par x
  return b == guess

/-- Maximum of the two parties' guessing advantages, each measured as `|Pr[win] - 1/2|`. -/
noncomputable def ctxtSimJointAdvantage
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (advA advB : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (|(Pr{let x ← rkem.ctxtSimJointExpA sim advA}[x = true]).toReal - 1 / 2|)
    (|(Pr{let x ← rkem.ctxtSimJointExpB sim advB}[x = true]).toReal - 1 / 2|)

/-- The chosen simulators have joint ciphertext-simulation advantage at most `ε` against every
pair of distinguishers. The distributions include the updated secret key used by a continuation. -/
-- ANCHOR: JointCtxtSimulatable
def JointCtxtSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (ε : ℝ) : Prop :=
  ∀ advA advB, rkem.ctxtSimJointAdvantage sim advA advB ≤ ε
-- ANCHOR_END: JointCtxtSimulatable

/-- A distinguisher that discards the added secret key has its original advantage. -/
theorem ctxtSimJointAdvantage_project
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (advA advB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    rkem.ctxtSimJointAdvantage sim (fun par x => advA par x.1) (fun par x => advB par x.1) =
      rkem.ctxtSimAdvantage sim advA advB := by
  have hA : rkem.ctxtSimJointExpA sim (fun par x => advA par x.1) =
      rkem.ctxtSimExpA sim advA := by
    unfold ctxtSimJointExpA ctxtSimExpA
    simp only [← ctxtSimJointDistA_fst rkem sim, bind_map_left]
  have hB : rkem.ctxtSimJointExpB sim (fun par x => advB par x.1) =
      rkem.ctxtSimExpB sim advB := by
    unfold ctxtSimJointExpB ctxtSimExpB
    simp only [← ctxtSimJointDistB_fst rkem sim, bind_map_left]
  simp only [ctxtSimJointAdvantage, ctxtSimAdvantage, ctxtSimAdvantageA, ctxtSimAdvantageB,
    hA, hB]

/-- Joint ciphertext simulatability implies the original advantage bound by projection. -/
theorem JointCtxtSimulatable.ctxtSimAdvantage_le
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    {sim : rkem.RatchetSimulator leak} {ε : ℝ} (h : rkem.JointCtxtSimulatable sim ε)
    (advA advB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    rkem.ctxtSimAdvantage sim advA advB ≤ ε := by
  rw [← ctxtSimJointAdvantage_project]
  exact h _ _

/-- Equality of the two joint distributions for each public parameter implies perfect joint
ciphertext simulatability. -/
theorem jointCtxtSimulatable_zero_of_evalDistEq
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (hA : ∀ par, rkem.ctxtSimJointDistA sim par true =ᵈ rkem.ctxtSimJointDistA sim par false)
    (hB : ∀ par, rkem.ctxtSimJointDistB sim par true =ᵈ rkem.ctxtSimJointDistB sim par false) :
    rkem.JointCtxtSimulatable sim 0 := by
  intro advA advB
  unfold ctxtSimJointAdvantage ctxtSimJointExpA ctxtSimJointExpB
  rw [prEvent_true_bitGuess_eq_half _ _ _ hA, prEvent_true_bitGuess_eq_half _ _ _ hB]
  simp

end RKEMScheme
