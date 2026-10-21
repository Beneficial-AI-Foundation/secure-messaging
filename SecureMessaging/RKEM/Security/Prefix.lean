/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.RKEM.Security.Reconstruction

/-!
# Updated-key simulation in a chain prefix

A simulated prefix can be sampled backwards from its final simulator boundary. This exposes
the exact boundary required by Figure 11 while preserving its correlation with all earlier
rounds. `prefixTail_step_le` replaces one more honest round by its key simulators, with arbitrary
complete history and future-chain observations, at cost twice the updated-key guessing bound.
-/

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K : Type}

/-- Sample the preceding simulated rounds backwards from a fixed final boundary. The result
contains the initial updated pair and the rounds in chronological order. -/
def simulatedPrefix {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (role : ChainRole) (par : Par) :
    ℕ → SimulatedKey EK DK leak.KeygenRand sim.Aux →
      ProbComp ((EK × DK) × List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
  | 0, own => pure (own.updated, [])
  | n + 1, own => do
      let peer ← simulatedKey sim role.other par
      let history ← simulatedPrefix sim role.other par n peer
      let round ← simulatedRound sim role par peer.updated own
      pure (history.1, history.2 ++ [round])

/-- A distinguisher receiving the bootstrap pair, all complete rounds, and the lookahead. -/
abbrev ChainDistinguisher (Par EK DK CT K RKey REnc : Type) :=
  Par → EK × DK → List (ChainRoundRleak EK DK CT K RKey REnc) →
    (EK × DK) × RKey → ProbComp Bool

/-- A chain with `n` simulated rounds followed by `q` honest rounds. `role` is the next
honest sender, and the prefix ends at the other role's independently simulated boundary. -/
def prefixTailExp {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let par ← rkem.rsetup
  let boundary ← simulatedKey sim role.other par
  let history ← simulatedPrefix sim role.other par n boundary
  let tail ← chainRleak leak role par boundary.updated q
  let lookahead ← chainFreshRleak leak (role.advance q) par
  adv par history.1 (history.2 ++ tail) lookahead

/-- Continue a reconstructed updated-key view by generating the correlated simulated past
and the honest future. -/
def prefixStepContinuation {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) (par : Par)
    (view : SimulatedKey EK DK leak.KeygenRand sim.Aux ×
      ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let history ← simulatedPrefix sim role.other par n view.1
  let tail ← chainRleak leak role.other par view.2.updated q
  let lookahead ← chainFreshRleak leak (role.other.advance q) par
  adv par history.1 (history.2 ++ view.2 :: tail) lookahead

/-- The single updated-key challenge used to extend a simulated prefix by one round. -/
def prefixStepExp {rkem : RKEMScheme ProbComp Par EK DK CT K} {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) (b : Bool) :
    ProbComp Bool := do
  let par ← rkem.rsetup
  let view ← reconstructUpdate (sim := sim) h role par <$> rkem.updSimDist sim role par b
  prefixStepContinuation sim role n q adv par view

/-- Before replacing the round, the reduction has exactly the current prefix hybrid's
distribution. Sampling the honest round commutes with sampling its simulated past. -/
theorem prefixStepExp_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    𝒟[prefixStepExp sim h role n q adv false] = 𝒟[prefixTailExp sim role n (q + 1) adv] := by
  simp only [prefixStepExp, prefixTailExp]
  apply evalDist_bind_congr
  intro par _
  rw [reconstructUpdate_real]
  simp only [bind_assoc, pure_bind, prefixStepContinuation, chainRleak, ChainRole.advance]
  apply evalDist_bind_congr
  intro boundary _
  exact evalDist_bind_bind_swap _ _ _

/-- After replacing the round, moving its independently sampled sender boundary before the
past gives the next prefix hybrid. -/
theorem prefixStepExp_simulated {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    𝒟[prefixStepExp sim h role n q adv true] =
      𝒟[prefixTailExp sim role.other (n + 1) q adv] := by
  simp only [prefixStepExp, prefixTailExp, ChainRole.other_other]
  apply evalDist_bind_congr
  intro par _
  rw [reconstructUpdate_simulated]
  simp only [bind_assoc, pure_bind, prefixStepContinuation, simulatedPrefix,
    List.append_assoc, List.singleton_append]
  refine (evalDist_bind_bind_swap (m := ProbComp)
    (simulatedKey sim role.other par) (simulatedKey sim role par) _).trans ?_
  apply evalDist_bind_congr
  intro own _
  apply evalDist_bind_congr
  intro peer _
  simp only [simulatedRound, bind_assoc, pure_bind]
  exact evalDist_bind_bind_swap (m := ProbComp)
    (sim.key2 role par peer.updated.1 peer.updated.2 own.aux)
    (simulatedPrefix sim role.other par n peer) _

/-- Extending the simulated prefix by one round costs at most twice the updated-key
guessing bound, with the full previous and subsequent rounds visible. -/
theorem prefixTail_step_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim role.other (n + 1) q adv).boolDistAdvantage
      (prefixTailExp sim role n (q + 1) adv) ≤ 2 * εupd := by
  have hbound := hsim.update_context role (fun par view =>
    prefixStepContinuation sim role n q adv par (reconstructUpdate h role par view))
  have hreal := congrArg (fun d => d true) (prefixStepExp_real sim h role n q adv)
  have hsimulated := congrArg (fun d => d true) (prefixStepExp_simulated sim h role n q adv)
  change Pr[= true | prefixStepExp sim h role n q adv false] =
    Pr[= true | prefixTailExp sim role n (q + 1) adv] at hreal
  change Pr[= true | prefixStepExp sim h role n q adv true] =
    Pr[= true | prefixTailExp sim role.other (n + 1) q adv] at hsimulated
  have hbound' : (prefixStepExp sim h role n q adv true).boolDistAdvantage
      (prefixStepExp sim h role n q adv false) ≤ 2 * εupd := by
    simpa only [prefixStepExp, bind_map_left, simulationFixedBit] using hbound
  simpa only [ProbComp.boolDistAdvantage, hreal, hsimulated] using hbound'

end RKEMScheme
