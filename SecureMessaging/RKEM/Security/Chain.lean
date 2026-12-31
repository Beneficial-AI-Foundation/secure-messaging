/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Correctness.Chain
public import ToVCVio.EvalDist.BoolDistAdvantage

/-!
# Alternating RKEM chains with randomness leakage

This module defines a tape (`ChainTapeRleak`) for `q` alternating RKEM rounds. It records
the public parameter, the initial receiver pair, the rounds with their coins, and the next
sender's fresh pair with its coins.

Erasing the coins of the `q` rounds recovers the correctness chain (`chainRleak_forget`).
For a `(δcorr, δdist)`-correct RKEM, the probability of a disagreement on the tape is at
most `q · δcorr + max(q - 1, 0) · δdist` (`chainTapeRleak_error_le`).
Replacing each receiver key by its sender's key changes any distinguisher's acceptance
probability by at most this bound (`agreement_observation_bound`).
-/

@[expose] public section

namespace RKEMScheme

open OracleComp ENNReal NNReal

variable {Par EK DK CT K RKey REnc : Type}

/-! ## Rounds -/

/-- A complete round, including the coins exposed by a leaking send. -/
structure ChainRoundRleak (EK DK CT K RKey REnc : Type) extends ChainRound EK DK CT K where
  /-- Coins of the sender's fresh key generation. -/
  keygenRand : RKey
  /-- Coins of the sender's encapsulation. -/
  encapsRand : REnc

/-- Sender after `q` rounds, starting with `role`. -/
def Role.advance (role : Role) : ℕ → Role
  | 0 => role
  | q + 1 => role.peer.advance q

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}

/-- Discarding the generation coins recovers fresh key generation. -/
@[simp] theorem Role.keygenRleak_fst (role : Role) (leak : rkem.RandLeak) (par : Par) :
    Prod.fst <$> role.keygenRleak leak par = role.keygen rkem par := by
  rw [map_eq_bind_pure_comp]
  cases role
  · exact leak.rkeygenAFresh_fst par
  · exact leak.rkeygenBFresh_fst par

/-- Discarding the encapsulation coins recovers encapsulation. -/
@[simp] theorem Role.encapsRleak_fst (role : Role) (leak : rkem.RandLeak)
    (par : Par) (ek : EK) (dk : DK) :
    Prod.fst <$> role.encapsRleak leak par ek dk = role.encaps rkem par ek dk := by
  rw [map_eq_bind_pure_comp]
  cases role
  · exact leak.rencA_fst par ek dk
  · exact leak.rencB_fst par ek dk

/-- Complete a round with the sender's fresh pair and its generation coins. -/
def roundWithFreshRleak (leak : rkem.RandLeak) (role : Role) (par : Par)
    (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand) :
    ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) := do
  let ((ct, key, dk), encCoins) ← role.encapsRleak leak par peer.1 fresh.1.2
  let (key', ek) ← role.peer.decapsM rkem par peer.2 ct fresh.1.1
  pure ⟨⟨fresh.1, ct, key, key', (ek, dk)⟩, fresh.2, encCoins⟩

/-- Discarding both sets of coins recovers the round for the given fresh pair. -/
@[simp] theorem roundWithFreshRleak_forget (leak : rkem.RandLeak) (role : Role)
    (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand) :
    ChainRoundRleak.toChainRound <$> roundWithFreshRleak leak role par peer fresh =
      roundWithFresh rkem role par peer fresh.1 := by
  unfold roundWithFreshRleak roundWithFresh
  rw [← role.encapsRleak_fst leak par peer.1 fresh.1.2]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-- Sample the sender's fresh pair and complete a round, retaining both sets of coins. -/
def chainRoundRleak (leak : rkem.RandLeak) (role : Role) (par : Par) (peer : EK × DK) :
    ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) :=
  role.keygenRleak leak par >>= roundWithFreshRleak leak role par peer

/-- Discarding both sets of coins recovers the ordinary RKEM round. -/
@[simp] theorem chainRoundRleak_forget (leak : rkem.RandLeak) (role : Role)
    (par : Par) (peer : EK × DK) :
    ChainRoundRleak.toChainRound <$> chainRoundRleak leak role par peer =
      chainRound rkem role par peer := by
  unfold chainRoundRleak chainRound
  rw [← role.keygenRleak_fst leak par]
  simp only [map_bind, roundWithFreshRleak_forget, bind_map_left]

/-- A fixed number of complete alternating rounds, retaining all exposed coins. -/
def chainRleak (leak : rkem.RandLeak)
    (role : Role) (par : Par) (peer : EK × DK) :
    ℕ → ProbComp (List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand))
  | 0 => pure []
  | q + 1 => do
      let round ← chainRoundRleak leak role par peer
      let rest ← chainRleak leak role.peer par round.updated q
      return round :: rest

/-- Erasing coins from every round recovers the correctness chain. -/
@[simp] theorem chainRleak_forget
    (leak : rkem.RandLeak)
    (role : Role) (par : Par) (peer : EK × DK) (q : ℕ) :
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
    rw [← ih role.peer round.updated]
    simp [map_eq_bind_pure_comp]

/-! ## Tapes -/

/-- The initial pair, all completed rounds, and the next sender's fresh pair with its coins. -/
structure ChainTapeRleak (Par EK DK CT K RKey REnc : Type) where
  /-- Public parameter shared by every round. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Complete rounds with their coins. -/
  rounds : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Fresh pair and coins for the next sender. -/
  lookahead : (EK × DK) × RKey

/-- Whether the sender and receiver derive different keys in some recorded round. -/
def ChainTapeRleak.bad [DecidableEq K] (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : Bool :=
  (tape.rounds.map ChainRoundRleak.toChainRound).any ChainRound.bad

/-- Sample the parameter, bootstrap pair, complete rounds, and one fresh lookahead pair. -/
def chainTapeRleak (leak : rkem.RandLeak)
    (role : Role) (q : ℕ) :
    ProbComp (ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (par, peer) ← chainInitial rkem role
  let rounds ← chainRleak leak role par peer q
  let lookahead ← (role.advance q).keygenRleak leak par
  return ⟨par, peer, rounds, lookahead⟩

/-- For a `(δcorr, δdist)`-correct RKEM, a `q`-round tape has a disagreement with probability
at most `q · δcorr + max(q - 1, 0) · δdist`. -/
theorem chainTapeRleak_error_le
    (leak : rkem.RandLeak) [DecidableEq K]
    (role : Role) (q : ℕ) (δcorr δdist : ℝ≥0∞)
    (h : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    Pr{let x ← (fun tape => tape.bad) <$> chainTapeRleak leak role q}[x = true] ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have hd : ChainTapeRleak.bad <$> chainTapeRleak leak role q =ᵈ chainExp rkem role q := by
    simp only [chainTapeRleak, chainExp, map_bind, map_pure, ChainTapeRleak.bad]
    refine EvalDistEq.bind_right _ fun seed => ?_
    rw [← chainRleak_forget leak role seed.1 seed.2 q, bind_map_left]
    exact EvalDistEq.bind_right _ fun rounds => EvalDistEq.bind_const _ _
  rw [hd.prEvent_eq]
  exact chainExp_error_le rkem role q δcorr δdist h

/-- Every supported tape contains exactly the requested number of complete rounds. -/
theorem chainTapeRleak_length
    (leak : rkem.RandLeak)
    (role : Role) (q : ℕ)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (h : tape ∈ support (chainTapeRleak leak role q)) : tape.rounds.length = q := by
  simp only [chainTapeRleak, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨seed, _, rounds, hr, lookahead, _, rfl⟩ := h
  suffices ∀ (role : Role) (peer : EK × DK) (q : ℕ) rounds,
      rounds ∈ support (chainRleak leak role seed.1 peer q) → rounds.length = q from
    this role seed.2 q rounds hr
  intro sender peer n
  induction n generalizing sender peer with
  | zero => simp [chainRleak]
  | succ n ih =>
    intro rs hrs
    simp only [chainRleak, mem_support_bind_iff, mem_support_pure_iff] at hrs
    obtain ⟨r, _, rest, hrest, rfl⟩ := hrs
    simp [ih sender.peer r.updated rest hrest]

/-! ## Replacing receiver keys by sender keys -/

/-- Replace a round's recorded receiver key by the sender's key. -/
def ChainRoundRleak.agree (round : ChainRoundRleak EK DK CT K RKey REnc) :
    ChainRoundRleak EK DK CT K RKey REnc :=
  { round with receiverKey := round.senderKey }

/-- Replace the receiver's shared key by the sender's in every round of the tape. -/
def ChainTapeRleak.agree (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with rounds := tape.rounds.map ChainRoundRleak.agree }

/-- Normalization leaves an agreeing round unchanged. -/
theorem ChainRoundRleak.agree_eq (round : ChainRoundRleak EK DK CT K RKey REnc)
    (h : round.senderKey = round.receiverKey) : round.agree = round := by
  rcases round with ⟨⟨fresh, ciphertext, senderKey, receiverKey, updated⟩, keygen, encaps⟩
  simp_all [ChainRoundRleak.agree]

/-- Replacing the receiver keys leaves the tape unchanged if every round agrees. -/
theorem ChainTapeRleak.agree_eq_of_good [DecidableEq K]
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (h : tape.bad = false) :
    tape.agree = tape := by
  have hr : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey := by
    simpa [ChainTapeRleak.bad, ChainRound.bad, List.any_eq_false] using h
  have hm : tape.rounds.map ChainRoundRleak.agree = tape.rounds := by
    conv_rhs => rw [← List.map_id tape.rounds]
    apply List.map_congr_left
    intro r hrmem
    exact r.agree_eq (hr r hrmem)
  simp only [ChainTapeRleak.agree, hm]

/-- Agreement normalization is idempotent. -/
@[simp] theorem ChainTapeRleak.agree_idem
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : tape.agree.agree = tape.agree := by
  simp only [ChainTapeRleak.agree, List.map_map]
  rfl

/-- The change in acceptance probability is at most the probability of a disagreement. -/
private theorem agreement_observation_dist_le
    [DecidableEq K] (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool) :
    (chainTapeRleak leak role q >>= fun tape => observe tape.agree).boolDistAdvantage
      (chainTapeRleak leak role q >>= observe) ≤
      (Pr{let x ← (fun tape => tape.bad) <$> chainTapeRleak leak role q}[x = true]).toReal
      := by
  have ht := OracleComp.measureTVDist_bind_left_le_prEvent_of_evalDistEq
    (chainTapeRleak leak role q) (fun tape => observe tape.agree) observe
    (fun tape => tape.bad = true)
    (fun tape h => by rw [tape.agree_eq_of_good (Bool.eq_false_iff.mpr h)])
  rw [prEvent_map]
  exact (abs_prEvent_toReal_sub_le_measureTVDist _ _ (· = true) .of_discrete).trans ht

/-- The change in acceptance probability is bounded by the chain correctness error. -/
theorem agreement_observation_error_le
    [DecidableEq K] (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (δcorr δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    ENNReal.ofReal (ProbComp.boolDistAdvantage
      (chainTapeRleak leak role q >>= fun tape => observe tape.agree)
      (chainTapeRleak leak role q >>= observe)) ≤
      (q : ℝ≥0∞) * δcorr + ((q - 1 : ℕ) : ℝ≥0∞) * δdist := by
  have h := ENNReal.ofReal_le_ofReal (agreement_observation_dist_le leak role q observe)
  rw [ENNReal.ofReal_toReal (prEvent_ne_top _)] at h
  exact h.trans (chainTapeRleak_error_le leak role q δcorr δdist hcorr)

/-- Perfect RKEM correctness makes normalization invisible to every chain observer. -/
theorem agreement_observation_eq_of_perfect
    [DecidableEq K] (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0) :
    Pr{let x ← chainTapeRleak leak role q >>= fun tape => observe tape.agree}[x = true] =
      Pr{let x ← chainTapeRleak leak role q >>= observe}[x = true] := by
  have h := agreement_observation_error_le leak role q observe 0 0 hcorr
  simp only [mul_zero, add_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
    ProbComp.boolDistAdvantage, abs_nonpos_iff, sub_eq_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff' (prEvent_ne_top _) (prEvent_ne_top _)).mp h

/-- For a `(δcorr, δdist)`-correct RKEM, replacing receiver keys by sender keys on a
`q`-round tape changes the acceptance probability of any distinguisher `observe` by at most
`q · δcorr + max(q - 1, 0) · δdist`. -/
theorem agreement_observation_bound
    [DecidableEq K] (leak : rkem.RandLeak) (role : Role) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist) :
    (chainTapeRleak leak role q >>= fun tape => observe tape.agree).boolDistAdvantage
      (chainTapeRleak leak role q >>= observe) ≤
      (q : ℝ) * δcorr + ((q - 1 : ℕ) : ℝ) * δdist := by
  have h := ENNReal.toReal_mono (by finiteness)
    (agreement_observation_error_le leak role q observe δcorr δdist hcorr)
  unfold ProbComp.boolDistAdvantage at h ⊢
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  simpa only [ENNReal.toReal_natCast, ENNReal.coe_toReal] using h

end RKEMScheme
