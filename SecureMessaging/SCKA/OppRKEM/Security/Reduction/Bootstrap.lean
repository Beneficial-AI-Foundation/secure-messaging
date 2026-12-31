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
challenge and the subsequent rounds. If the reduction has FS-IND-CPA advantage at most
`ε`, the first two hybrids differ in acceptance probability by at most `2 · ε`
(`selectedMaskedExp_bootstrap_dist_le`). This step requires no ratchet simulation.
-/

@[expose] public section

open OracleComp RKEMScheme OracleSpec SCKAScheme ENNReal NNReal

namespace oppRkemCKA

variable {Par EK DK CT K Sym RKey REnc : Type}

namespace rleakSampler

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
  ⟨par, (view.peerEK, fill.secret),
    ⟨⟨(view.freshEK, fill.secret), view.ciphertext, view.challenge, view.challenge, view.updated⟩,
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

/-- The adaptive bootstrap challenge gap is at most twice the forward-security guessing bound. -/
theorem selectedMaskedExp_bootstrap_dist_le
    (mode : ℕ → Bool) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (ε : ℝ)
    (h : let red := forwardSuffixReduction leak .A q (fun par view =>
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode 1 false) 1 adv
          (bootstrapViewTape fill par view))
      rkem.FSINDCPASecure red red ε) :
    (selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) true).boolDistAdvantage
      (selectedMaskedExp leak hDet ecEk ecCt mode 1 fill adv (q + 1) false) ≤ 2 * ε := by
  rw [selectedMaskedExp_bootstrap, selectedMaskedExp_bootstrap]
  exact bootstrapMaskedExp_dist_le leak fill q _ ε h

end rleakSampler

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- An adversary making no send queries has zero indistinguishability advantage. -/
theorem indistinguishability_no_sends_eq_zero
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (adv : SecurityAdversary leak Sym) (hq : SecuritySendQueryBound adv 0) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure = 0 := by
  rw [sckaIndAdvantage_eq_sckaDistAdvantage_div_two, sckaDistAdvantage]
  have hr := rleakSampler.recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt true adv 0 hq
  have hf := rleakSampler.recordedTapeRun_eq_actual leak hDet ecEk ecCt hEk hCt false adv 0 hq
  rw [← hr.prEvent_eq (· = true), ← hf.prEvent_eq (· = true)]
  have he : (chainTapeRleak leak .A 0 >>=
      rleakSampler.recordedTapeRun leak hDet ecEk ecCt (fun _ => true) adv) =
      (chainTapeRleak leak .A 0 >>=
        rleakSampler.recordedTapeRun leak hDet ecEk ecCt (fun _ => false) adv) := by
    apply bind_congr_of_forall_mem_support
    intro tape ht
    have hl := chainTapeRleak_length leak .A 0 tape ht
    have hn : tape.rounds = [] := List.length_eq_zero_iff.mp hl
    apply rleakSampler.recordedTapeRun_eq_on_tape leak hDet ecEk ecCt _ _ adv tape
    · simp [hn]
    · intro e he hlen
      omega
  rw [he, sub_self, abs_zero, zero_div]

/-- For at most one send, the first reduction alone gives indistinguishability advantage
at most `εFS + δcorr`, without a simulation assumption. -/
theorem indistinguishability_one_send_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (fill : rleakSampler.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (hq : SecuritySendQueryBound adv 1)
    (δcorr δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δcorr δdist)
    (εFS : ℝ)
    (hFS : let red := forwardSuffixReduction leak .A 0 (fun par view =>
        rleakSampler.recordedStoppedTapeRun leak hDet ecEk ecCt
          (Function.update (rleakSampler.epochMode 0) 1 false) 1 adv
          (rleakSampler.bootstrapViewTape fill par view))
      rkem.FSINDCPASecure red red εFS) :
    sckaIndAdvantage (scheme rkem hDet ecEk ecCt leak) adv exposure exposure ≤ εFS + δcorr := by
  have h := indistinguishability_le_selected_tapes rkem hDet ecEk ecCt hEk hCt leak fill
    adv 1 hq δcorr δdist hcorr
  have hs := rleakSampler.selectedMaskedExp_bootstrap_dist_le leak hDet ecEk ecCt
    (rleakSampler.epochMode 0) fill adv 0 εFS hFS
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.cast_zero, zero_mul, add_zero] at h
  linarith

end oppRkemCKA
