/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Correctness.Chain
public import SecureMessaging.RKEM.RandLeak

/-!
# Alternating RKEM chains with randomness leakage

The security tape records fresh-key and encapsulation coins in each complete round, together
with the fresh pair and coins for one lookahead round. Forgetting these coins recovers the
correctness tape as a computation equality. In particular, retaining coins does not change the
quantitative disagreement bound, including at zero rounds.
-/

@[expose] public section

namespace RKEMScheme

open OracleComp ENNReal

variable {Par EK DK CT K RKey REnc : Type}

/-- A complete round, including the coins exposed by a leaking send. -/
structure ChainRoundRleak (EK DK CT K RKey REnc : Type) extends ChainRound EK DK CT K where
  /-- Coins of the sender's fresh key generation. -/
  keygenRand : RKey
  /-- Coins of the sender's encapsulation. -/
  encapsRand : REnc

/-- Fresh-key generation with its coins, for the indicated sender. -/
def chainFreshRleak {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) :
    ChainRole → Par → ProbComp ((EK × DK) × leak.KeygenRand)
  | .A => leak.rkeygenAFreshRleak
  | .B => leak.rkeygenBFreshRleak

/-- Forgetting fresh-generation coins gives the ordinary fresh-key algorithm. -/
@[simp] theorem chainFreshRleak_fst
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) :
    Prod.fst <$> chainFreshRleak leak role par = chainFresh rkem role par := by
  cases role <;> simpa only [chainFreshRleak, chainFresh, map_eq_bind_pure_comp,
    Function.comp_def] using (by first | exact leak.rkeygenAFresh_fst par
                                                   | exact leak.rkeygenBFresh_fst par)

/-- One complete round with the fresh-generation and encapsulation coins retained. -/
def chainRoundRleak {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) :
    ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (fresh, keygenRand) ← chainFreshRleak leak role par
  let ((ct, key, dk), encapsRand) ← match role with
    | .A => leak.rencARleak par peer.1 fresh.2
    | .B => leak.rencBRleak par peer.1 fresh.2
  let (key', ek) ← match role with
    | .A => rkem.rdecB par peer.2 ct fresh.1
    | .B => rkem.rdecA par peer.2 ct fresh.1
  return ⟨⟨fresh, ct, key, key', (ek, dk)⟩, keygenRand, encapsRand⟩

/-- Forgetting both kinds of coins gives the ordinary complete-round computation. -/
@[simp] theorem chainRoundRleak_forget
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) :
    ChainRoundRleak.toChainRound <$> chainRoundRleak leak role par peer =
      chainRound rkem role par peer := by
  cases role with
  | A =>
    simp only [chainRoundRleak, chainRound, chainFreshRleak, chainFresh]
    rw [← leak.rkeygenAFresh_fst par]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    apply bind_congr
    intro fresh
    rw [← leak.rencA_fst par peer.1 fresh.1.2]
    simp
  | B =>
    simp only [chainRoundRleak, chainRound, chainFreshRleak, chainFresh]
    rw [← leak.rkeygenBFresh_fst par]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    apply bind_congr
    intro fresh
    rw [← leak.rencB_fst par peer.1 fresh.1.2]
    simp

/-- A fixed number of complete alternating rounds, retaining all exposed coins. -/
def chainRleak {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) :
    ℕ → ProbComp (List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
  | 0 => pure []
  | q + 1 => do
      let round ← chainRoundRleak leak role par peer
      let rest ← chainRleak leak role.other par round.updated q
      return round :: rest

/-- Erasing coins from every round recovers the correctness chain. -/
@[simp] theorem chainRleak_forget
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (q : ℕ) :
    List.map ChainRoundRleak.toChainRound <$> chainRleak leak role par peer q =
      chain rkem role par peer q := by
  induction q generalizing role peer with
  | zero => simp [chainRleak, chain]
  | succ q ih =>
    simp only [chainRleak, chain, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def, List.map_cons]
    rw [← chainRoundRleak_forget leak role par peer, bind_map_left]
    apply bind_congr
    intro round
    rw [← ih role.other round.updated]
    simp [map_eq_bind_pure_comp]

/-- A chain tape retaining all coins, including the speculative lookahead pair's coins. -/
structure ChainTapeRleak (Par EK DK CT K RKey REnc : Type) where
  /-- Public parameter shared by every round. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Complete rounds with their coins. -/
  rounds : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Fresh pair and coins for the next sender. -/
  lookahead : (EK × DK) × RKey

/-- The correctness tape obtained by discarding the coins. -/
def ChainTapeRleak.forget (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    ChainTape Par EK DK CT K :=
  ⟨tape.par, tape.initial, tape.rounds.map ChainRoundRleak.toChainRound, tape.lookahead.1⟩

/-- Sample the parameter, bootstrap pair, complete rounds, and one fresh lookahead pair. -/
def chainTapeRleak {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (q : ℕ) :
    ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (par, peer) ← chainInitial rkem role
  let rounds ← chainRleak leak role par peer q
  let lookahead ← chainFreshRleak leak (role.advance q) par
  return ⟨par, peer, rounds, lookahead⟩

/-- Forgetting coins commutes with sampling the complete tape. -/
@[simp] theorem chainTapeRleak_forget
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (q : ℕ) :
    ChainTapeRleak.forget <$> chainTapeRleak leak role q = chainTape rkem role q := by
  simp only [chainTapeRleak, chainTape, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, ChainTapeRleak.forget]
  apply bind_congr
  intro seed
  rw [← chainRleak_forget leak role seed.1 seed.2 q, bind_map_left]
  apply bind_congr
  intro rounds
  rw [← chainFreshRleak_fst leak (role.advance q) seed.1, bind_map_left]

/-- Retaining leakage coins preserves the exact quantitative correctness bound. -/
theorem chainTapeRleak_error_le
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) [DecidableEq K]
    (role : ChainRole) (q : ℕ) (δcorr δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let x ← (fun tape => tape.forget.bad) <$> chainTapeRleak leak role q}[x = true] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have heq : (fun tape => tape.forget.bad) <$> chainTapeRleak leak role q =
      ChainTape.bad <$> chainTape rkem role q := by
    rw [← chainTapeRleak_forget leak role q, Functor.map_map]
  rw [heq]
  exact chainTape_error_le rkem role q δcorr δdist h

/-- Every supported tape contains exactly the requested number of complete rounds. -/
theorem chainTapeRleak_length
    {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (h : tape ∈ support (chainTapeRleak leak role q)) : tape.rounds.length = q := by
  simp only [chainTapeRleak, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨seed, _, rounds, hr, lookahead, _, rfl⟩ := h
  have hmap : rounds.map ChainRoundRleak.toChainRound ∈
      support (chain rkem role seed.1 seed.2 q) := by
    rw [← chainRleak_forget leak role seed.1 seed.2 q]
    simp only [support_map, Set.mem_image]
    exact ⟨rounds, hr, rfl⟩
  simpa using chain_length rkem role seed.1 seed.2 q _ hmap

end RKEMScheme
