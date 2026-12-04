/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.RKEM.Security.Simulation

/-!
# Reconstructing complete rounds from updated-key simulation views

The Figure 11 view contains generation coins but omits the fresh key pairs. Under
`KeygenReconstruction`, the coins recover those pairs exactly. The reconstructed view contains
the peer's simulator boundary and the entire current round, including secret keys and coins.
This permits continuations that reconstruct earlier simulated rounds and sample later rounds.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K RKey REnc Aux : Type}

/-- A simulated updated pair with the fresh pair, its coins, and the simulator auxiliary state. -/
structure SimulatedKey (EK DK RKey Aux : Type) where
  /-- Fresh pair supplied to the key simulator. -/
  fresh : EK × DK
  /-- Coins determining the fresh pair. -/
  coins : RKey
  /-- Simulated updated pair. -/
  updated : EK × DK
  /-- Auxiliary state used to complete a simulated round. -/
  aux : Aux

/-- Reconstruct the indicated role's fresh pair from generation coins. -/
def RandLeak.KeygenReconstruction.forRole {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (h : leak.KeygenReconstruction) :
    ChainRole → Par → leak.KeygenRand → EK × DK
  | .A => h.keygenA
  | .B => h.keygenB

/-- Reconstruction agrees with every possible result of the role-indexed fresh-key sampler. -/
theorem RandLeak.KeygenReconstruction.forRole_eq
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (h : leak.KeygenReconstruction) (role : ChainRole) (par : Par)
    (out : (EK × DK) × leak.KeygenRand)
    (hout : out ∈ support (chainFreshRleak leak role par)) :
    h.forRole role par out.2 = out.1 := by
  cases role with
  | A => exact h.keygenA_eq par out hout
  | B => exact h.keygenB_eq par out hout

/-- The first key simulator for the indicated role. -/
def RatchetSimulator.key1 {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) :
    ChainRole → Par → EK → DK → ProbComp (EK × DK × sim.Aux)
  | .A => sim.rsimKeyA1
  | .B => sim.rsimKeyB1

/-- The second key simulator for the indicated role. -/
def RatchetSimulator.key2 {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) :
    ChainRole → Par → EK → DK → sim.Aux → ProbComp (CT × K × K × leak.EncRand)
  | .A => sim.rsimKeyA2
  | .B => sim.rsimKeyB2

/-- Sample a fresh pair with its coins and simulate its updated pair. -/
def simulatedKey {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (role : ChainRole) (par : Par) :
    ProbComp (SimulatedKey EK DK leak.KeygenRand sim.Aux) := do
  let (fresh, coins) ← chainFreshRleak leak role par
  let (ek, dk, aux) ← sim.key1 role par fresh.1 fresh.2
  pure ⟨fresh, coins, (ek, dk), aux⟩

/-- Complete a simulated round from an independently generated sender boundary. -/
def simulatedRound {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (role : ChainRole) (par : Par)
    (peer : EK × DK) (own : SimulatedKey EK DK leak.KeygenRand sim.Aux) :
    ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (ct, key, key', coins) ← sim.key2 role par peer.1 peer.2 own.aux
  pure ⟨⟨own.fresh, ct, key, key', own.updated⟩, own.coins, coins⟩

/-- Recover the peer boundary and current complete round from a Figure 11 view. -/
def reconstructUpdate {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    {sim : rkem.RatchetSimulator leak} (h : leak.KeygenReconstruction)
    (role : ChainRole) (par : Par)
    (view : KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    SimulatedKey EK DK leak.KeygenRand sim.Aux ×
      ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand :=
  let (peer, own, ct, key, key', aux, coins0, coins1, coins2) := view
  (⟨h.forRole role.other par coins0, coins0, peer, aux⟩,
    ⟨⟨h.forRole role par coins1, ct, key, key', own⟩, coins1, coins2⟩)

/-- The real updated-key branch reconstructs exactly an honest complete round from the
simulated peer boundary. -/
theorem reconstructUpdate_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (h : leak.KeygenReconstruction) (role : ChainRole) (par : Par) :
    reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par false = (do
      let peer ← simulatedKey sim role.other par
      let round ← chainRoundRleak leak role par peer.updated
      pure (peer, round)) := by
  cases role <;>
    simp only [updSimDist, keyUpdSimDistA, keyUpdSimDistB, simulatedKey, chainRoundRleak,
      chainFreshRleak, RatchetSimulator.key1, ChainRole.other, ↓reduceIte,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] <;>
    apply bind_congr_of_forall_mem_support <;>
    intro peer hpeer <;>
    apply bind_congr <;>
    intro peerSim <;>
    apply bind_congr_of_forall_mem_support <;>
    intro own hown
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, ChainRole.other,
      h.keygenB_eq par peer hpeer, h.keygenA_eq par own hown]
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, ChainRole.other,
      h.keygenA_eq par peer hpeer, h.keygenB_eq par own hown]

/-- The simulated updated-key branch reconstructs exactly the round completed by the second
key simulator, with both fresh pairs and all exposed coins retained. -/
theorem reconstructUpdate_simulated {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (h : leak.KeygenReconstruction) (role : ChainRole) (par : Par) :
    reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par true = (do
      let peer ← simulatedKey sim role.other par
      let own ← simulatedKey sim role par
      let round ← simulatedRound sim role par peer.updated own
      pure (peer, round)) := by
  cases role <;>
    simp only [updSimDist, keyUpdSimDistA, keyUpdSimDistB, simulatedKey, simulatedRound,
      chainFreshRleak, RatchetSimulator.key1, RatchetSimulator.key2, ChainRole.other,
      Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] <;>
    apply bind_congr_of_forall_mem_support <;>
    intro peer hpeer <;>
    apply bind_congr <;>
    intro peerSim <;>
    apply bind_congr_of_forall_mem_support <;>
    intro own hown
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, ChainRole.other,
      h.keygenB_eq par peer hpeer, h.keygenA_eq par own hown]
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, ChainRole.other,
      h.keygenA_eq par peer hpeer, h.keygenB_eq par own hown]

end RKEMScheme
