/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Masked.Game
public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.RKEM.Security.Suffix
public import SecureMessaging.SCKA.OppRKEM.Security.Selected

/-!
# Reduction for the first epoch

`bootstrapViewTape` reconstructs the masked tape from the first RKEM forward-security
challenge and the subsequent rounds. For either challenge key, the selected experiment at
epoch `1` has the distribution of A's FS-IND-CPA experiment with this reduction
(`selectedMaskedExp_bootstrap_fs`). This step requires no ratchet simulation.
-/

@[expose] public section

open OracleComp RKEMScheme OracleSpec SCKAScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace Security

/-- Every round strictly after the target retains all its fields under the target mask. -/
theorem maskRoundsFrom_eq_of_lt (t e : ℕ)
    (fill : MaskFillers DK RKey REnc) (h : t < e)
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
  ⟨par, (view.peerEK, fill.dk),
    ⟨⟨(view.freshEK, fill.dk), view.ciphertext, view.challenge, view.challenge, view.updated⟩,
      fill.keygen, fill.encaps⟩ :: view.rounds.map ChainRoundRleak.agree, view.lookahead⟩

/-- If `b = true` and the tape is nonempty, replace the first sender key by `key`. -/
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

/-! ## The first hybrid and the cases of zero or one send -/

/-- Replacement leaves all round records strictly after the selected epoch unchanged. -/
theorem replaceRoundsKeys_eq_of_lt (t e : ℕ) (key : K) (h : t < e)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    replaceRoundsKeys t key e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    simp only [replaceRoundsKeys, replaceRoundKeys, show e ≠ t by omega, ite_false]
    rw [ih (e + 1) (by omega)]

/-- Selecting the bootstrap shared key is the first-round challenge replacement used by the
primitive forward-security reduction, after agreement normalization. -/
theorem selectedTape_bootstrap (b : Bool) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    selectedTape b 1 key tape.agree = (challengeFirstRound b key tape).agree := by
  rcases tape with ⟨par, initial, rounds, lookahead⟩
  cases b with
  | false => cases rounds <;> rfl
  | true =>
    cases rounds with
    | nil => rfl
    | cons r rest =>
      simp only [selectedTape, ite_true, challengeFirstRound, List.modifyHead_cons,
        ChainTapeRleak.agree, List.map_cons, replaceTapeKeys, replaceRoundsKeys]
      rw [replaceRoundsKeys_eq_of_lt 1 2 key (by omega)]
      rfl

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

variable {rkem : RKEMScheme ProbComp Par EK DK CT K}
  (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
  (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)

/-- The selected bootstrap experiment is the masked forward-security tape experiment with
the adaptive stopped SCKA execution as observer. -/
theorem selectedMaskedExp_bootstrap
    (mode : ℕ → Bool) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (b : Bool) :
    selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) b =
      bootstrapMaskedExp leak fill q
        (recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode 1 false) 1 adv) b := by
  simp only [selectedMaskedExp, bootstrapMaskedExp, selectedTape_bootstrap]

/-- For either challenge bit, the selected experiment at epoch `1` has the distribution of the
FS-IND-CPA experiment of A with the first reduction. -/
theorem selectedMaskedExp_bootstrap_fs
    (mode : ℕ → Bool) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (b : Bool) :
    selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) b =ᵈ
      fsFixedBit rkem .A (forwardSuffixReduction leak .A q (fun par view =>
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode 1 false) 1 adv
          (bootstrapViewTape fill par view))) b := by
  rw [selectedMaskedExp_bootstrap, bootstrapMaskedExp_eq_forwardSuffix]
  exact forwardSuffixExp_evalDistEq leak .A q _ b

end Security

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

end oppRkemCKA
