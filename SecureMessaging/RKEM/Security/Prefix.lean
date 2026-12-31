/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.RandLeak
public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.RKEM.Security.Simulation

/-!
# Simulating the first rounds of an RKEM chain

Let `sim` have base-key and updated-key guessing bounds `εbase` and `εupd` under
`SimulationBounds`. Assume the parties' generation coins and the public parameter determine
their fresh key pairs (`RandLeak.KeygenReconstruction`).

* `honestChainExp` gives a distinguisher the initial receiver pair, all rounds with their
  coins, and the next sender's fresh pair with its coins.
* `prefixTailExp` simulates the initial pair and the first `n` rounds, then samples the
  remaining `q` rounds honestly.

Theorem `honestChain_prefix_simulation_le` bounds the difference in acceptance
probabilities by `2 · εbase + 2 · n · εupd`.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K : Type}

/-! ## Recovering rounds from the updated-key simulation view -/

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

variable {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}

/-- The first key simulator for the indicated role. -/
def RatchetSimulator.key1
    (sim : rkem.RatchetSimulator leak) :
    Role → Par → EK → DK → ProbComp (EK × DK × sim.Aux)
  | .A => sim.rsimKeyA1
  | .B => sim.rsimKeyB1

/-- The second key simulator for the indicated role. -/
def RatchetSimulator.key2
    (sim : rkem.RatchetSimulator leak) :
    Role → Par → EK → DK → sim.Aux → ProbComp (CT × K × K × leak.EncRand)
  | .A => sim.rsimKeyA2
  | .B => sim.rsimKeyB2

/-- Sample a fresh pair with its coins and simulate its updated pair. -/
def simulatedKey
    (sim : rkem.RatchetSimulator leak) (role : Role) (par : Par) :
    ProbComp (SimulatedKey EK DK leak.KeygenRand sim.Aux) := do
  let (fresh, coins) ← role.keygenRleak leak par
  let (ek, dk, aux) ← sim.key1 role par fresh.1 fresh.2
  pure ⟨fresh, coins, (ek, dk), aux⟩

/-- Given the receiver's pair, complete the round using the sender's simulator state. -/
def simulatedRound
    (sim : rkem.RatchetSimulator leak) (role : Role) (par : Par)
    (peer : EK × DK) (own : SimulatedKey EK DK leak.KeygenRand sim.Aux) :
    ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (ct, key, key', coins) ← sim.key2 role par peer.1 peer.2 own.aux
  pure ⟨⟨own.fresh, ct, key, key', own.updated⟩, own.coins, coins⟩

/-- Recover the peer's simulated key and the complete round from the updated-key view. -/
def reconstructUpdate
    {sim : rkem.RatchetSimulator leak} (h : leak.KeygenReconstruction)
    (role : Role) (par : Par)
    (view : KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    SimulatedKey EK DK leak.KeygenRand sim.Aux ×
      ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand :=
  let (peer, own, ct, key, key', aux, coins0, coins1, coins2) := view
  (⟨h.forRole role.peer par coins0, coins0, peer, aux⟩,
    ⟨⟨h.forRole role par coins1, ct, key, key', own⟩, coins1, coins2⟩)

/-- The real branch gives an honest round using the peer's simulated updated pair. -/
private theorem reconstructUpdate_real
    (sim : rkem.RatchetSimulator leak)
    (h : leak.KeygenReconstruction) (role : Role) (par : Par) :
    reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par false = (do
      let peer ← simulatedKey sim role.peer par
      let round ← chainRoundRleak leak role par peer.updated
      pure (peer, round)) := by
  cases role <;>
    simp only [updSimDist, keyUpdSimDistA, keyUpdSimDistB, simulatedKey, chainRoundRleak,
      roundWithFreshRleak, Role.keygenRleak, Role.encapsRleak, Role.decapsM,
      RatchetSimulator.key1, Role.peer, ↓reduceIte,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] <;>
    apply bind_congr_of_forall_mem_support <;>
    intro peer hpeer <;>
    apply bind_congr <;>
    intro peerSim <;>
    apply bind_congr_of_forall_mem_support <;>
    intro own hown
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, Role.peer,
      h.keygenB_eq par peer hpeer, h.keygenA_eq par own hown]
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, Role.peer,
      h.keygenA_eq par peer hpeer, h.keygenB_eq par own hown]

/-- The simulated branch gives the round produced by the second key simulator. -/
private theorem reconstructUpdate_simulated
    (sim : rkem.RatchetSimulator leak)
    (h : leak.KeygenReconstruction) (role : Role) (par : Par) :
    reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par true = (do
      let peer ← simulatedKey sim role.peer par
      let own ← simulatedKey sim role par
      let round ← simulatedRound sim role par peer.updated own
      pure (peer, round)) := by
  cases role <;>
    simp only [updSimDist, keyUpdSimDistA, keyUpdSimDistB, simulatedKey, simulatedRound,
      Role.keygenRleak, RatchetSimulator.key1, RatchetSimulator.key2, Role.peer,
      Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] <;>
    apply bind_congr_of_forall_mem_support <;>
    intro peer hpeer <;>
    apply bind_congr <;>
    intro peerSim <;>
    apply bind_congr_of_forall_mem_support <;>
    intro own hown
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, Role.peer,
      h.keygenB_eq par peer hpeer, h.keygenA_eq par own hown]
  · simp only [reconstructUpdate, RandLeak.KeygenReconstruction.forRole, Role.peer,
      h.keygenA_eq par peer hpeer, h.keygenB_eq par own hown]

/-! ## Simulating one more round -/

/-- Sample `n` rounds backwards from the last sender's simulated key. Return the initial
receiver pair and the simulated rounds in chronological order. -/
def simulatedPrefix
    (sim : rkem.RatchetSimulator leak) (role : Role) (par : Par) :
    ℕ → SimulatedKey EK DK leak.KeygenRand sim.Aux →
      ProbComp ((EK × DK) × List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
  | 0, own => pure (own.updated, [])
  | n + 1, own => do
      let peer ← simulatedKey sim role.peer par
      let history ← simulatedPrefix sim role.peer par n peer
      let round ← simulatedRound sim role par peer.updated own
      pure (history.1, history.2 ++ [round])

/-- A distinguisher receiving the bootstrap pair, all complete rounds, and the lookahead. -/
abbrev ChainDistinguisher (Par EK DK CT K RKey REnc : Type) :=
  Par → EK × DK → List (ChainRoundRleak EK DK CT K RKey REnc) →
    (EK × DK) × RKey → ProbComp Bool

/-- Give `adv` a chain of `n` simulated and `q` honest rounds. The first honest sender
`role` encapsulates to the peer's simulated updated pair. -/
def prefixTailExp
    (sim : rkem.RatchetSimulator leak) (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let par ← rkem.rsetup
  let boundary ← simulatedKey sim role.peer par
  let history ← simulatedPrefix sim role.peer par n boundary
  let tail ← chainRleak leak role par boundary.updated q
  let lookahead ← (role.advance q).keygenRleak leak par
  adv par history.1 (history.2 ++ tail) lookahead

/-- Continue a reconstructed updated-key view by generating the correlated simulated past
and the honest future. -/
def prefixStepContinuation
    (sim : rkem.RatchetSimulator leak) (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) (par : Par)
    (view : SimulatedKey EK DK leak.KeygenRand sim.Aux ×
      ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let history ← simulatedPrefix sim role.peer par n view.1
  let tail ← chainRleak leak role.peer par view.2.updated q
  let lookahead ← (role.peer.advance q).keygenRleak leak par
  adv par history.1 (history.2 ++ view.2 :: tail) lookahead

/-- The single updated-key challenge used to extend a simulated prefix by one round. -/
def prefixStepExp
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) (b : Bool) :
    ProbComp Bool := do
  let par ← rkem.rsetup
  let view ← reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par b
  prefixStepContinuation sim role n q adv par view

/-- A real updated-key challenge gives the hybrid with `n` simulated rounds. -/
private theorem prefixStepExp_real
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    prefixStepExp sim h role n q adv false =ᵈ prefixTailExp sim role n (q + 1) adv := by
  simp only [prefixStepExp, prefixTailExp]
  refine EvalDistEq.bind_right _ fun par => ?_
  rw [reconstructUpdate_real]
  simp only [bind_assoc, pure_bind, prefixStepContinuation, chainRleak, Role.advance]
  refine EvalDistEq.bind_right _ fun boundary => ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- A simulated updated-key challenge gives the hybrid with `n + 1` simulated rounds. -/
private theorem prefixStepExp_simulated
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    prefixStepExp sim h role n q adv true =ᵈ prefixTailExp sim role.peer (n + 1) q adv := by
  simp only [prefixStepExp, prefixTailExp, Role.peer_peer]
  refine EvalDistEq.bind_right _ fun par => ?_
  rw [reconstructUpdate_simulated]
  simp only [bind_assoc, pure_bind, prefixStepContinuation, simulatedPrefix,
    List.append_assoc, List.singleton_append]
  refine (OracleComp.EvalDistEq.bind_bind_swap
    (simulatedKey sim role.peer par) (simulatedKey sim role par) _).trans ?_
  refine EvalDistEq.bind_right _ fun own => EvalDistEq.bind_right _ fun peer => ?_
  simp only [simulatedRound, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap
    (sim.key2 role par peer.updated.1 peer.updated.2 own.aux)
    (simulatedPrefix sim role.peer par n peer) _

/-- Extending the simulated prefix by one round costs at most twice the updated-key
guessing bound, with the full previous and subsequent rounds visible. -/
private theorem prefixTail_step_le
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim role.peer (n + 1) q adv).boolDistAdvantage
      (prefixTailExp sim role n (q + 1) adv) ≤ 2 * εupd := by
  have hbound := hsim.update_context role (fun par view =>
    prefixStepContinuation sim role n q adv par (reconstructUpdate h role par view))
  have hreal := (prefixStepExp_real sim h role n q adv).prEvent_eq (· = true)
  have hsimulated := (prefixStepExp_simulated sim h role n q adv).prEvent_eq (· = true)
  have hbound' : (prefixStepExp sim h role n q adv true).boolDistAdvantage
      (prefixStepExp sim h role n q adv false) ≤ 2 * εupd := by
    simpa only [prefixStepExp, bind_map_left, simulationFixedBit] using hbound
  simpa only [ProbComp.boolDistAdvantage, hreal, hsimulated] using hbound'

/-! ## Simulating the prefix -/

/-- Replacing `m` further prefix rounds leaves an arbitrary honest suffix of `q` rounds and
costs at most `2 * m * εupd` in acceptance probability. -/
private theorem prefixTail_prefix_le
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n m q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance m) (n + m) q adv).boolDistAdvantage
      (prefixTailExp sim role n (m + q) adv) ≤ 2 * (m : ℝ) * εupd := by
  induction m generalizing role n with
  | zero => simp [Role.advance, ProbComp.boolDistAdvantage]
  | succ m ih =>
    have ht := ih role.peer (n + 1)
    have hs := prefixTail_step_le sim h role n (m + q) adv εbase εupd εctxt hsim
    have hb := (ProbComp.boolDistAdvantage_triangle
      (prefixTailExp sim (role.peer.advance m) (n + 1 + m) q adv)
      (prefixTailExp sim role.peer (n + 1) (m + q) adv)
      (prefixTailExp sim role n (m + q + 1) adv)).trans (add_le_add ht hs)
    have hn : n + 1 + m = n + (m + 1) := by omega
    have hq : m + q + 1 = m + 1 + q := by omega
    have he : 2 * (m : ℝ) * εupd + 2 * εupd = 2 * ((m + 1 : ℕ) : ℝ) * εupd := by
      push_cast
      ring
    simpa only [Role.advance, hn, hq, he] using hb

/-- The updated pair from `simulatedKey` has the simulated base-key distribution. -/
private theorem simulatedKey_updated
    (sim : rkem.RatchetSimulator leak) (role : Role) (par : Par) :
    SimulatedKey.updated <$> simulatedKey sim role par = rkem.baseSimDist sim role par true := by
  cases role with
  | A =>
    simp only [simulatedKey, Role.keygenRleak, RatchetSimulator.key1, baseSimDist,
      keyBaseSimDistA, Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← leak.rkeygenAFresh_fst par]
    simp
  | B =>
    simp only [simulatedKey, Role.keygenRleak, RatchetSimulator.key1, baseSimDist,
      keyBaseSimDistB, Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← leak.rkeygenBFresh_fst par]
    simp

/-- Run a distinguisher on an honest complete chain tape. -/
def honestChainExp
    (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let tape ← chainTapeRleak leak role q
  adv tape.par tape.initial tape.rounds tape.lookahead

/-- Generate a complete honest continuation of a base-key simulation challenge. -/
def baseChainReduction
    (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    KeyBaseSimAdversary Par EK DK := fun par peer => do
  let rounds ← chainRleak leak role par peer q
  let lookahead ← (role.advance q).keygenRleak leak par
  adv par peer rounds lookahead

/-- Simulating the initial pair changes the acceptance probability by at most `2 · εbase`. -/
private theorem prefixTail_base_le
    (sim : rkem.RatchetSimulator leak) (role : Role) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim role 0 q adv).boolDistAdvantage (honestChainExp leak role q adv) ≤
      2 * εbase := by
  have hbound := hsim.base_context role.peer (baseChainReduction leak role q adv)
  have hreal : simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role.peer)
      (baseChainReduction leak role q adv) false = honestChainExp leak role q adv := by
    cases role <;>
      simp [simulationFixedBit, baseSimDist, keyBaseSimDistA, keyBaseSimDistB,
        Role.peer, honestChainExp, chainTapeRleak, chainInitial, Role.keygenUpdated,
        baseChainReduction]
  have hsimulated : simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role.peer)
      (baseChainReduction leak role q adv) true = prefixTailExp sim role 0 q adv := by
    simp only [simulationFixedBit, prefixTailExp, simulatedPrefix, pure_bind,
      List.nil_append, baseChainReduction]
    apply bind_congr
    intro par
    rw [← simulatedKey_updated sim role.peer par, bind_map_left]
  simpa only [hreal, hsimulated] using hbound

/-- Assume fresh-key reconstruction and simulation bounds `(εbase, εupd, εctxt)`.
Simulating the initial pair and the first `n` rounds of an `(n + q)`-round chain changes
the acceptance probability of any distinguisher by at most `2 · εbase + 2 · n · εupd`. -/
theorem honestChain_prefix_simulation_le
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance n) n q adv).boolDistAdvantage
      (honestChainExp leak role (n + q) adv) ≤ 2 * εbase + 2 * (n : ℝ) * εupd := by
  have hp := prefixTail_prefix_le sim h role 0 n q adv εbase εupd εctxt hsim
  simp only [Nat.zero_add] at hp
  have hb := prefixTail_base_le sim role (n + q) adv εbase εupd εctxt hsim
  have ht := ProbComp.boolDistAdvantage_triangle
    (prefixTailExp sim (role.advance n) n q adv)
    (prefixTailExp sim role 0 (n + q) adv) (honestChainExp leak role (n + q) adv)
  simpa only [add_comm] using ht.trans (add_le_add hp hb)

/-- Simulating all `q` rounds changes acceptance by at most `2 · εbase + 2 · q · εupd`. -/
theorem honestChain_simulation_le
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : Role) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance q) q 0 adv).boolDistAdvantage
      (honestChainExp leak role q adv) ≤ 2 * εbase + 2 * (q : ℝ) * εupd := by
  exact honestChain_prefix_simulation_le sim h role q 0 adv εbase εupd εctxt hsim

end RKEMScheme
