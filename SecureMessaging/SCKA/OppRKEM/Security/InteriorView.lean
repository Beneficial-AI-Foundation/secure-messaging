/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.BootstrapSecurity

/-!
# Masked views at interior challenge epochs

For a target after the bootstrap epoch, the masked tape consists of a complete earlier history,
the preceding round's public fields and shared key, the target's forward-security view, and
the complete future chain. The preceding updated public key is the target receiver's public
key. Both rounds' fresh secrets and coins, and the preceding updated secret, are omitted.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Masking leaves a history unchanged when all its receiving epochs precede the target. -/
theorem maskRoundsFrom_eq_before (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) (h : e + rounds.length < t) :
    maskRoundsFrom t fill e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    have hf : ¬masksFresh t e := by unfold masksFresh; simp only [List.length_cons] at h; omega
    have hu : t ≠ e + 1 := by simp only [List.length_cons] at h; omega
    simp only [maskRoundsFrom, maskRound, maskFresh, maskUpdated, hf, hu, ite_false]
    rw [ih (e + 1) (by simp only [List.length_cons] at h; omega)]

/-- Shared-key replacement leaves all rounds strictly before the selected epoch unchanged. -/
theorem replaceRoundsKeys_eq_before (t e : ℕ) (key : K)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) (h : e + rounds.length ≤ t) :
    replaceRoundsKeys t key e rounds = rounds := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih =>
    have he : e ≠ t := by simp only [List.length_cons] at h; omega
    simp only [replaceRoundsKeys, replaceRoundKeys, he, ite_false]
    rw [ih (e + 1) (by simp only [List.length_cons] at h; omega)]

/-- Reconstruct an interior target's masked tape from its earlier history, the preceding
round's public fields and shared key, and its forward-security view. -/
def interiorViewTape (fill : MaskFillers DK RKey REnc) (par : Par) (initial : EK × DK)
    (history : List (ChainRoundRleak EK DK CT K RKey REnc)) (ct : CT) (ek : EK) (key : K)
    (view : ForwardSuffixView EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  ⟨par, initial, history.map ChainRoundRleak.agree ++
    ⟨⟨(ek, fill.secret), ct, key, key, (view.peerEK, fill.secret)⟩,
      fill.keygen, fill.encaps⟩ :: (bootstrapViewTape fill par view).rounds, view.lookahead⟩

/-- The reconstructed interior view equals agreement normalization, target-key selection,
and masking of the complete tape. The target follows the history and one preceding round. -/
theorem interiorViewTape_eq_mask (fill : MaskFillers DK RKey REnc) (par : Par)
    (initial : EK × DK) (history : List (ChainRoundRleak EK DK CT K RKey REnc))
    (prev target : ChainRoundRleak EK DK CT K RKey REnc)
    (rest : List (ChainRoundRleak EK DK CT K RKey REnc)) (lookahead : (EK × DK) × RKey)
    (b : Bool) (key : K) :
    maskTape (history.length + 2) fill
      (selectedTape b (history.length + 2) key
        (⟨par, initial, history ++ prev :: target :: rest, lookahead⟩ :
          ChainTapeRleak Par EK DK CT K RKey REnc).agree) =
      interiorViewTape fill par initial history prev.ciphertext prev.fresh.1 prev.senderKey
        ⟨target.fresh.1, target.updated, prev.updated.1, target.ciphertext,
          if b then key else target.senderKey, rest, lookahead⟩ := by
  have hr : replaceRoundsKeys (history.length + 2) key 1
      ((history ++ prev :: target :: rest).map ChainRoundRleak.agree) =
      history.map ChainRoundRleak.agree ++ prev.agree ::
        replaceRoundKeys (history.length + 2) key (history.length + 2) target.agree ::
        rest.map ChainRoundRleak.agree := by
    simp only [List.map_append, List.map_cons, replaceRoundsKeys_append]
    rw [replaceRoundsKeys_eq_before _ _ _ _ (by simp only [List.length_map]; omega)]
    simp only [List.length_map, replaceRoundsKeys,
      show 1 + history.length + 1 = history.length + 2 by omega]
    rw [replaceRoundsKeys_eq_of_lt _ _ _ (by omega)]
    simp [replaceRoundKeys, show 1 + history.length ≠ history.length + 2 by omega]
  cases b <;>
    simp only [selectedTape, Bool.false_eq_true, ite_false, ite_true,
      ChainTapeRleak.agree, replaceTapeKeys] <;>
    try rw [hr]
  all_goals
    simp only [List.map_append, List.map_cons, maskTape, List.length_append, List.length_cons,
      List.length_map, maskRoundsFrom_append]
    rw [maskRoundsFrom_eq_before _ _ _ _ (by
      simpa only [List.length_map] using (show 1 + history.length < history.length + 2 by omega))]
    simp only [maskRoundsFrom]
    rw [maskRoundsFrom_eq_of_lt _ _ _ (by omega)]
    simp (disch := omega) [interiorViewTape, bootstrapViewTape, ChainRoundRleak.agree,
      maskRound, maskFresh, maskUpdated, masksFresh]
    simp [replaceRoundKeys, Nat.add_comm]

end oppRkemCKA.rleakSampler
