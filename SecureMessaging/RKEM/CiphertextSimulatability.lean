/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.RatchetSimulatabilityHelper

/-!
# Joint ciphertext simulation

The joint view `CtxtSimJointView` adds the sender's updated decapsulation key to the
ciphertext simulation view of [TripleRatchet, Fig. 12]. The next round uses this key.

The predicate `JointCtxtSimulatable` bounds the guessing advantage for the joint view.
It implies the same bound for the original view by projection
(`JointCtxtSimulatable.ctxtSimAdvantage_le`).
-/

@[expose] public section

namespace RKEMScheme

open OracleComp ToVCVio

variable {Par EK DK CT K : Type}

/-- The ciphertext-simulation view together with the sender's updated decapsulation key. -/
abbrev CtxtSimJointView (EK DK CT K Aux KeygenRand : Type) : Type :=
  CtxtSimView EK DK CT K Aux KeygenRand × DK

/-- A distinguisher receiving the public parameter and the augmented ciphertext-simulation
view, including the updated decapsulation key used in the next round. -/
abbrev CtxtSimJointAdversary (Par EK DK CT K Aux KeygenRand : Type) : Type :=
  Par → CtxtSimJointView EK DK CT K Aux KeygenRand → ProbComp Bool

/-- A's joint view. For `b = false`, A encapsulates and B decapsulates.
For `b = true`, A samples an updated pair directly and simulates the ciphertext. -/
-- ANCHOR: ctxtSimJointDistA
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
-- ANCHOR_END: ctxtSimJointDistA

/-- B's joint view, with the roles in `ctxtSimJointDistA` interchanged. -/
-- ANCHOR: ctxtSimJointDistB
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
-- ANCHOR_END: ctxtSimJointDistB

/-- Forgetting the decapsulation key recovers A's original ciphertext-simulation view. -/
@[simp] theorem ctxtSimJointDistA_fst
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    Prod.fst <$> rkem.ctxtSimJointDistA sim par b = rkem.ctxtSimDistA sim par b := by
  cases b <;> simp [ctxtSimJointDistA, ctxtSimDistA, map_eq_bind_pure_comp]

/-- Forgetting the decapsulation key recovers B's original ciphertext-simulation view. -/
@[simp] theorem ctxtSimJointDistB_fst
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    Prod.fst <$> rkem.ctxtSimJointDistB sim par b = rkem.ctxtSimDistB sim par b := by
  cases b <;> simp [ctxtSimJointDistB, ctxtSimDistB, map_eq_bind_pure_comp]

/-- Guessing experiment for A's joint view. -/
-- ANCHOR: ctxtSimJointExpA
def ctxtSimJointExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistA sim par b
  let guess ← adv par x
  return b == guess
-- ANCHOR_END: ctxtSimJointExpA

/-- Guessing experiment for B's joint view. -/
-- ANCHOR: ctxtSimJointExpB
def ctxtSimJointExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistB sim par b
  let guess ← adv par x
  return b == guess
-- ANCHOR_END: ctxtSimJointExpB

/-- Maximum of the two parties' guessing advantages, each measured as `|Pr[win] - 1/2|`. -/
-- ANCHOR: ctxtSimJointAdvantage
noncomputable def ctxtSimJointAdvantage
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (advA advB : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (|(Pr{let x ← rkem.ctxtSimJointExpA sim advA}[x = true]).toReal - 1 / 2|)
    (|(Pr{let x ← rkem.ctxtSimJointExpB sim advB}[x = true]).toReal - 1 / 2|)
-- ANCHOR_END: ctxtSimJointAdvantage

/-- The guessing advantage against `sim` is at most `ε` for every pair of distinguishers
given the joint ciphertext simulation view. -/
-- ANCHOR: JointCtxtSimulatable
def JointCtxtSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (ε : ℝ) : Prop :=
  ∀ advA advB, rkem.ctxtSimJointAdvantage sim advA advB ≤ ε
-- ANCHOR_END: JointCtxtSimulatable

/-- A distinguisher that discards the added decapsulation key has its original advantage. -/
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

/-! ## Why the joint distribution matters

For a uniform bit `x`, the pairs `(x, x)` and `(x, !x)` have the same first coordinate in
distribution. A continuation with access to the second coordinate distinguishes the two
pairs with certainty by testing equality. -/

namespace CiphertextSimulatability.Retention

/-- A visible bit together with an identical retained secret bit. -/
def real : ProbComp (Bool × Bool) := do
  let x ← $ᵗ Bool
  pure (x, x)

/-- The same visible bit with the opposite retained secret bit. -/
def simulated : ProbComp (Bool × Bool) := do
  let x ← $ᵗ Bool
  pure (x, !x)

/-- Discarding the secret yields identical visible computations. -/
theorem visible_eq : Prod.fst <$> real = Prod.fst <$> simulated := by
  simp [real, simulated]

/-- The continuation checking the visible bit against the retained secret always accepts the
real joint distribution. -/
theorem real_accept : Pr{let y ← (fun x : Bool × Bool => x.1 == x.2) <$> real}[y = true] = 1 := by
  simp [real]

/-- The same continuation always rejects the simulated joint distribution. -/
theorem simulated_reject :
    Pr{let y ← (fun x : Bool × Bool => x.1 == x.2) <$> simulated}[y = false] = 1 := by
  simp [simulated]

end CiphertextSimulatability.Retention

end RKEMScheme
