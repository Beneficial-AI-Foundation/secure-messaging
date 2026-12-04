/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Security.Prefix

/-!
# Quantitative simulation of a complete RKEM chain

Replacing the bootstrap pair costs twice the base-key guessing bound. Replacing each of `q`
rounds costs twice the updated-key guessing bound. The resulting complete-chain acceptance gap
is at most `2 * εbase + 2 * q * εupd`, with all fresh pairs, updated pairs, shared keys, and
exposed coins retained, including one fresh lookahead pair.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp

variable {Par EK DK CT K : Type}

/-- Repeatedly extending a simulated prefix adds at most one updated-key simulation error
per replaced round. -/
theorem prefixTail_all_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance q) (n + q) 0 adv).boolDistAdvantage
      (prefixTailExp sim role n q adv) ≤ 2 * (q : ℝ) * εupd := by
  induction q generalizing role n with
  | zero => simp [ChainRole.advance, ProbComp.boolDistAdvantage]
  | succ q ih =>
    have htail := ih role.other (n + 1)
    have hstep := prefixTail_step_le sim h role n q adv εbase εupd εctxt hsim
    have htriangle := ProbComp.boolDistAdvantage_triangle
      (prefixTailExp sim (role.other.advance q) (n + 1 + q) 0 adv)
      (prefixTailExp sim role.other (n + 1) q adv)
      (prefixTailExp sim role n (q + 1) adv)
    have hbound := htriangle.trans (add_le_add htail hstep)
    have hn : n + 1 + q = n + (q + 1) := by omega
    have he : 2 * (q : ℝ) * εupd + 2 * εupd = 2 * ((q + 1 : ℕ) : ℝ) * εupd := by
      push_cast
      ring
    simpa only [ChainRole.advance, hn, he] using hbound

/-- Replacing `m` further prefix rounds leaves an arbitrary honest suffix of `q` rounds and
costs at most `2 * m * εupd` in acceptance probability. -/
theorem prefixTail_prefix_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n m q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance m) (n + m) q adv).boolDistAdvantage
      (prefixTailExp sim role n (m + q) adv) ≤ 2 * (m : ℝ) * εupd := by
  induction m generalizing role n with
  | zero => simp [ChainRole.advance, ProbComp.boolDistAdvantage]
  | succ m ih =>
    have ht := ih role.other (n + 1)
    have hs := prefixTail_step_le sim h role n (m + q) adv εbase εupd εctxt hsim
    have hb := (ProbComp.boolDistAdvantage_triangle
      (prefixTailExp sim (role.other.advance m) (n + 1 + m) q adv)
      (prefixTailExp sim role.other (n + 1) (m + q) adv)
      (prefixTailExp sim role n (m + q + 1) adv)).trans (add_le_add ht hs)
    have hn : n + 1 + m = n + (m + 1) := by omega
    have hq : m + q + 1 = m + 1 + q := by omega
    have he : 2 * (m : ℝ) * εupd + 2 * εupd = 2 * ((m + 1 : ℕ) : ℝ) * εupd := by
      push_cast
      ring
    simpa only [ChainRole.advance, hn, hq, he] using hb

/-- Projecting a simulated boundary to its updated pair gives the simulated base-key branch. -/
theorem simulatedKey_updated {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (par : Par) :
    SimulatedKey.updated <$> simulatedKey sim role par = rkem.baseSimDist sim role par true := by
  cases role with
  | A =>
    simp only [simulatedKey, chainFreshRleak, RatchetSimulator.key1, baseSimDist,
      keyBaseSimDistA, Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← leak.rkeygenAFresh_fst par]
    simp
  | B =>
    simp only [simulatedKey, chainFreshRleak, RatchetSimulator.key1, baseSimDist,
      keyBaseSimDistB, Bool.true_eq_false, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rw [← leak.rkeygenBFresh_fst par]
    simp

/-- Run a distinguisher on an honest complete chain tape. -/
def honestChainExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) : ProbComp Bool := do
  let tape ← chainTapeRleak leak role q
  adv tape.par tape.initial tape.rounds tape.lookahead

/-- Generate a complete honest continuation of a base-key simulation challenge. -/
def baseChainReduction {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (role : ChainRole) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand) :
    KeyBaseSimAdversary Par EK DK := fun par peer => do
  let rounds ← chainRleak leak role par peer q
  let lookahead ← chainFreshRleak leak (role.advance q) par
  adv par peer rounds lookahead

/-- Replacing the directly sampled bootstrap pair by its simulator costs one base-key
simulation error, regardless of the length of the subsequent chain. -/
theorem prefixTail_base_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (role : ChainRole) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim role 0 q adv).boolDistAdvantage (honestChainExp leak role q adv) ≤
      2 * εbase := by
  have hbound := hsim.base_context role.other (baseChainReduction leak role q adv)
  have hreal : simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role.other)
      (baseChainReduction leak role q adv) false = honestChainExp leak role q adv := by
    cases role <;>
      simp [simulationFixedBit, baseSimDist, keyBaseSimDistA, keyBaseSimDistB,
        ChainRole.other, honestChainExp, chainTapeRleak, chainInitial, chainUpdated,
        baseChainReduction]
  have hsimulated : simulationFixedBit rkem.rsetup (rkem.baseSimDist sim role.other)
      (baseChainReduction leak role q adv) true = prefixTailExp sim role 0 q adv := by
    simp only [simulationFixedBit, prefixTailExp, simulatedPrefix, pure_bind,
      List.nil_append, baseChainReduction]
    apply bind_congr
    intro par
    rw [← simulatedKey_updated sim role.other par, bind_map_left]
  simpa only [hreal, hsimulated] using hbound

/-- The complete simulated chain differs from the honest chain by at most the sum of the
bootstrap simulation error and one updated-key simulation error per complete round. -/
theorem honestChain_simulation_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (q : ℕ)
    (adv : ChainDistinguisher Par EK DK CT K leak.KeygenRand leak.EncRand)
    (εbase εupd εctxt : ℝ) (hsim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (prefixTailExp sim (role.advance q) q 0 adv).boolDistAdvantage
      (honestChainExp leak role q adv) ≤ 2 * εbase + 2 * (q : ℝ) * εupd := by
  have hprefix := prefixTail_all_le sim h role 0 q adv εbase εupd εctxt hsim
  simp only [Nat.zero_add] at hprefix
  have hbase := prefixTail_base_le sim role q adv εbase εupd εctxt hsim
  have htriangle := ProbComp.boolDistAdvantage_triangle
    (prefixTailExp sim (role.advance q) q 0 adv)
    (prefixTailExp sim role 0 q adv) (honestChainExp leak role q adv)
  simpa only [add_comm] using htriangle.trans (add_le_add hprefix hbase)

/-- Simulating the bootstrap and the first `n` rounds preserves an honest suffix of `q` rounds,
with acceptance gap at most `2 * εbase + 2 * n * εupd`. -/
theorem honestChain_prefix_simulation_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak) (h : leak.KeygenReconstruction)
    (role : ChainRole) (n q : ℕ)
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

end RKEMScheme
