/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedGame
public import SecureMessaging.RKEM.Security.Agreement
public import SecureMessaging.RKEM.Security.ForwardSuffix

/-!
# Forward-security reduction for the bootstrap epoch

After agreement normalization, the first round's masked tape can be reconstructed from its
forward-security challenge and the fully exposed future chain. The bootstrap receiving secret
and the first sender's fresh secret and coins are replaced by explicit fillers. No prefix or
ciphertext simulation is needed for this epoch.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Every round strictly after the target retains all its fields under the target mask. -/
theorem maskRoundsFrom_eq_of_lt (t e : ℕ) (fill : MaskFillers DK RKey REnc) (h : t < e)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    maskRoundsFrom t fill e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    have hn : ¬masksFresh t e := by unfold masksFresh; omega
    have hu : t ≠ e + 1 := by omega
    simp only [maskRoundsFrom, maskRound, maskFresh, maskUpdated, hn, hu, ite_false]
    rw [ih (e + 1) (by omega)]

/-- Reconstruct the normalized first-round tape from the forward-security challenge view. -/
def bootstrapViewTape (fill : MaskFillers DK RKey REnc) (par : Par)
    (view : ForwardSuffixView EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  ⟨par, (view.peerEK, fill.secret),
    ⟨⟨(view.freshEK, fill.secret), view.ciphertext, view.challenge, view.challenge, view.updated⟩,
      fill.keygen, fill.encaps⟩ :: view.rounds.map ChainRoundRleak.agree, view.lookahead⟩

/-- Replace the first sender key by a selected challenge value; normalization subsequently
makes the recorded receiver key agree with it. Empty tapes are unchanged. -/
def challengeFirstRound (b : Bool) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with rounds := tape.rounds.modifyHead fun r =>
      { r with senderKey := if b then key else r.senderKey } }

/-- The reconstructed first-round view is exactly its normalized target-masked tape. -/
theorem bootstrapViewTape_eq_mask (fill : MaskFillers DK RKey REnc) (par : Par)
    (peer : EK × DK) (round : ChainRoundRleak EK DK CT K RKey REnc)
    (rest : List (ChainRoundRleak EK DK CT K RKey REnc)) (lookahead : (EK × DK) × RKey)
    (b : Bool) (key : K) :
    maskTape 1 fill (challengeFirstRound b key ⟨par, peer, round :: rest, lookahead⟩).agree =
      bootstrapViewTape fill par ⟨round.fresh.1, round.updated, peer.1, round.ciphertext,
        if b then key else round.senderKey, rest, lookahead⟩ := by
  simp only [challengeFirstRound, List.modifyHead_cons, ChainTapeRleak.agree, List.map_cons,
    maskTape, List.length_cons, List.length_map, maskRoundsFrom]
  rw [maskRoundsFrom_eq_of_lt 1 2 fill (by omega)]
  simp [bootstrapViewTape, ChainRoundRleak.agree, maskRound, maskFresh, maskUpdated,
    masksFresh]

/-- Observe a sampled tape after masking its first epoch and replacing that epoch's shared
key by either its sender key or an independent uniform challenge. -/
def bootstrapMaskedExp {rkem : RKEMScheme ProbComp Par EK DK CT K} [SampleableType K]
    (leak : rkem.RandLeak) (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) : ProbComp Bool := do
  let randomKey ← $ᵗ K
  let tape ← chainTapeRleak leak .A (q + 1)
  observe (maskTape 1 fill (challengeFirstRound b randomKey tape).agree)

/-- The bootstrap masked experiment has the distribution of the forward-security suffix
reduction, including every future round and the fresh lookahead pair. -/
theorem bootstrapMaskedExp_eq_forwardSuffix {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [SampleableType K] (leak : rkem.RandLeak)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (b : Bool) :
    bootstrapMaskedExp leak fill q observe b =
      forwardSuffixExp leak .A q (fun par view => observe (bootstrapViewTape fill par view)) b :=
    by
  simp only [bootstrapMaskedExp, chainTapeRleak, chainRleak, bind_assoc, pure_bind,
    bootstrapViewTape_eq_mask, forwardSuffixExp]
  apply bind_congr
  intro randomKey
  apply bind_congr
  intro seed
  rw [← chainRoundRleak_forget leak .A seed.1 seed.2, bind_map_left]
  rfl

/-- The bootstrap epoch costs only one forward-security challenge. The statement applies
also when there are no subsequent rounds (`q = 0`). -/
theorem bootstrapMaskedExp_dist_le {rkem : RKEMScheme ProbComp Par EK DK CT K}
    [SampleableType K] (leak : rkem.RandLeak)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (q : ℕ)
    (observe : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand → ProbComp Bool)
    (ε : ℝ)
    (h : rkem.FSINDCPASecure
      (forwardSuffixReduction leak .A q (fun par view => observe (bootstrapViewTape fill par view)))
      (forwardSuffixReduction leak .A q (fun par view => observe (bootstrapViewTape fill par view)))
      ε) :
    (bootstrapMaskedExp leak fill q observe true).boolDistAdvantage
      (bootstrapMaskedExp leak fill q observe false) ≤ 2 * ε := by
  rw [bootstrapMaskedExp_eq_forwardSuffix, bootstrapMaskedExp_eq_forwardSuffix]
  exact forwardSuffixExp_dist_le leak .A q _ ε h

end oppRkemCKA.rleakSampler
