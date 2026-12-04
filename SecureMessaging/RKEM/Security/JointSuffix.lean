/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Reconstruction

/-!
# Ciphertext simulation followed by complete RKEM rounds

The joint ciphertext-simulation view contains the updated secret key needed by the following
round. `jointSuffixExp` uses that key to sample a complete future chain, retaining all its
secrets and coins. The real branch is an honest round from a simulated peer boundary; the
simulated branch samples the sender's updated pair directly and simulates the ciphertext.
Their acceptance gap is at most twice the joint ciphertext-simulation guessing bound.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K : Type}

/-- Recover the sender's updated pair from the strengthened ciphertext-simulation view. -/
def jointUpdatedPair {Aux RKey : Type} (view : CtxtSimJointView EK DK CT K Aux RKey) :
    EK × DK := (view.1.2.2.2.2.1.2, view.2)

/-- The ciphertext simulator for the indicated sender. -/
def RatchetSimulator.ctxt {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) :
    ChainRole → Par → EK → EK → DK → ProbComp (CT × EK × K × K)
  | .A => sim.rsimCtxtA
  | .B => sim.rsimCtxtB

/-- A continuation of a ciphertext-simulation view with all subsequent rounds exposed. -/
def jointSuffixContinuation {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
      List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
      (EK × DK) × leak.KeygenRand → ProbComp Bool) :
    CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand := fun par view => do
  let rounds ← chainRleak leak role.other par (jointUpdatedPair view) q
  let lookahead ← chainFreshRleak leak (role.other.advance q) par
  adv par view rounds lookahead

/-- The joint simulation experiment followed by `q` complete rounds and one lookahead pair. -/
def jointSuffixExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
      List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
      (EK × DK) × leak.KeygenRand → ProbComp Bool) (b : Bool) : ProbComp Bool :=
  simulationFixedBit rkem.rsetup (rkem.jointSimDist sim role)
    (jointSuffixContinuation sim role q adv) b

/-- The real branch completes an honest round and resumes from the updated pair that it
actually produced, with the same public parameter. -/
theorem jointSuffixExp_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
      List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
      (EK × DK) × leak.KeygenRand → ProbComp Bool) :
    jointSuffixExp sim role q adv false = (do
      let par ← rkem.rsetup
      let peer ← simulatedKey sim role.other par
      let round ← chainRound rkem role par peer.updated
      let rounds ← chainRleak leak role.other par round.updated q
      let lookahead ← chainFreshRleak leak (role.other.advance q) par
      adv par ((peer.aux, peer.coins, peer.updated, round.ciphertext,
        (round.fresh.1, round.updated.1), (round.senderKey, round.receiverKey)),
        round.updated.2) rounds lookahead) := by
  cases role <;>
    simp [jointSuffixExp, simulationFixedBit, jointSimDist, ctxtSimJointDistA,
      ctxtSimJointDistB, jointSuffixContinuation, simulatedKey, RatchetSimulator.key1,
      chainFreshRleak, ChainRole.other, chainRound, chainFresh, jointUpdatedPair]

/-- The simulated branch resumes from a directly sampled updated pair; the same pair supplies
both the ciphertext simulator's public-key input and the next round's secret key. -/
theorem jointSuffixExp_simulated {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
      List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
      (EK × DK) × leak.KeygenRand → ProbComp Bool) :
    jointSuffixExp sim role q adv true = (do
      let par ← rkem.rsetup
      let peer ← simulatedKey sim role.other par
      let own ← chainUpdated rkem role par
      let (ct, ek, key, key') ← sim.ctxt role par own.1 peer.updated.1 peer.updated.2
      let rounds ← chainRleak leak role.other par own q
      let lookahead ← chainFreshRleak leak (role.other.advance q) par
      adv par ((peer.aux, peer.coins, peer.updated, ct, (ek, own.1), (key, key')),
        own.2) rounds lookahead) := by
  cases role <;>
    simp [jointSuffixExp, simulationFixedBit, jointSimDist, ctxtSimJointDistA,
      ctxtSimJointDistB, jointSuffixContinuation, simulatedKey, RatchetSimulator.key1,
      RatchetSimulator.ctxt, chainFreshRleak, ChainRole.other, chainUpdated, jointUpdatedPair]

/-- Continuing with a full future chain incurs only the joint ciphertext-simulation error. -/
theorem jointSuffixExp_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : Par → CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand →
      List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) →
      (EK × DK) × leak.KeygenRand → ProbComp Bool)
    (εbase εupd εctxt : ℝ) (h : rkem.SimulationBounds sim εbase εupd εctxt) :
    (jointSuffixExp sim role q adv true).boolDistAdvantage
      (jointSuffixExp sim role q adv false) ≤ 2 * εctxt :=
  h.ciphertext_context role (jointSuffixContinuation sim role q adv)

end RKEMScheme
