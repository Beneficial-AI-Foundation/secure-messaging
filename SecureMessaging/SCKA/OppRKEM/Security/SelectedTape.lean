/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.StoppedChallenge
public import SecureMessaging.SCKA.OppRKEM.Security.InitializedStopping

/-!
# Selected challenge as a tape observation

A random challenge at a positive tape epoch has the distribution of a real challenge after
replacing that epoch's two shared-key records by one independent uniform key. This identity
also holds when execution stops at the first exposure of the target. Secret-material masking
commutes with shared-key replacement, so the resulting observation can be applied directly to
the masked tape views used by the primitive reductions.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Replacement preserves agreement of every round whenever the original rounds agree. -/
theorem replaceRoundsKeys_agree (t : ℕ) (key : K) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc))
    (ha : ∀ r ∈ rounds, r.senderKey = r.receiverKey) :
    ∀ r ∈ replaceRoundsKeys t key e rounds, r.senderKey = r.receiverKey := by
  induction rounds generalizing e with
  | nil => simp [replaceRoundsKeys]
  | cons r rest ih =>
    intro out hout
    simp only [replaceRoundsKeys, List.mem_cons] at hout
    rcases hout with rfl | hout
    · simp only [replaceRoundKeys, ha r (by simp)]
    · exact ih (e + 1) (fun r hr => ha r (by simp [hr])) out hout

/-- Replacing an existing positive tape entry installs the supplied session key at that epoch. -/
theorem tapeKey_replace_same (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (ht : 0 < t) (hlen : t ≤ tape.rounds.length) :
    tapeKey (replaceTapeKeys t key tape) t = some key := by
  simp only [tapeKey, Nat.ne_of_gt ht, ite_false, replaceTapeKeys,
    replaceRoundsKeys_getElem?, Option.map_map]
  have hi : t - 1 < tape.rounds.length := by omega
  rw [List.getElem?_eq_getElem hi]
  simp [replaceRoundKeys, show 1 + (t - 1) = t by omega]

/-- The secret mask preserves the session-key records of a round. -/
theorem maskRound_agree (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (r : ChainRoundRleak EK DK CT K RKey REnc) (h : r.senderKey = r.receiverKey) :
    (maskRound t fill e r).senderKey = (maskRound t fill e r).receiverKey := h

/-- Secret masking preserves agreement of an arbitrary tape. -/
theorem maskTape_agree (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey) :
    ∀ r ∈ (maskTape t fill tape).rounds, r.senderKey = r.receiverKey := by
  change ∀ r ∈ maskRoundsFrom t fill 1 tape.rounds, r.senderKey = r.receiverKey
  have h (rounds : List (ChainRoundRleak EK DK CT K RKey REnc))
      (ha : ∀ r ∈ rounds, r.senderKey = r.receiverKey) (e : ℕ) :
      ∀ r ∈ maskRoundsFrom t fill e rounds, r.senderKey = r.receiverKey := by
    induction rounds generalizing e with
    | nil => simp [maskRoundsFrom]
    | cons r rest ih =>
      intro out hout
      simp only [maskRoundsFrom, List.mem_cons] at hout
      rcases hout with rfl | hout
      · exact ha r (by simp)
      · exact ih (fun r hr => ha r (by simp [hr])) (e + 1) out hout
  exact h tape.rounds ha 1

/-- Masking secret material commutes with replacing the selected shared-key records. -/
theorem maskTape_replaceKeys (t : ℕ) (key : K) (fill : MaskFillers DK RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    maskTape t fill (replaceTapeKeys t key tape) =
      replaceTapeKeys t key (maskTape t fill tape) := by
  have h (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) (e : ℕ) :
      maskRoundsFrom t fill e (replaceRoundsKeys t key e rounds) =
        replaceRoundsKeys t key e (maskRoundsFrom t fill e rounds) := by
    induction rounds generalizing e with
    | nil => rfl
    | cons r rest ih =>
      simp only [maskRoundsFrom, replaceRoundsKeys, ih]
      rfl
  simp only [maskTape, replaceTapeKeys, replaceRoundsKeys_length, h]

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- A random target challenge, stopped at exposure, equals a real target challenge on a tape
whose selected session key was independently sampled before execution. -/
theorem recordedStoppedTapeRun_random_replace {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (ha : ∀ r ∈ tape.rounds, r.senderKey = r.receiverKey)
    (ht : 0 < t) (hlen : t ≤ tape.rounds.length) :
    recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t true) t adv tape =ᵈ
      (do
        let key ← $ᵗ K
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t false) t adv
          (replaceTapeKeys t key tape)) := by
  refine (fixedTarget_stopped_presample leak hDet ecEk ecCt mode t adv
    (fun z => decide (t ∈ z.1.exposed)) (recordedTapeState tape)).symm.trans ?_
  refine EvalDistEq.bind_right _ fun key => ?_
  have hr := fixedTarget_stopped_eq_real leak hDet ecEk ecCt mode t key adv
    (replaceTapeKeys t key tape) (replaceRoundsKeys_agree t key 1 tape.rounds ha)
    (tapeKey_replace_same t key tape ht hlen) (fun z => decide (t ∈ z.1.exposed))
    (recordedTapeState (replaceTapeKeys t key tape))
    (recordedTapeState_keys (replaceTapeKeys t key tape))
  rw [recordedTapeState_replaceKeys, fixedTarget_stopped_replaceKeys leak hDet ecEk ecCt
    mode t key key adv tape ha _ (recordedTapeState_keys tape)] at hr
  rw [hr]
  simp only [recordedStoppedTapeRun, recordedTapeState_replaceKeys, EvalDistEq.refl]

/-- A tape obtained by retaining its selected shared key or replacing it by a supplied value. -/
def selectedTape (b : Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) : ChainTapeRleak Par EK DK CT K RKey REnc :=
  if b then replaceTapeKeys t key tape else tape

/-- Real-target stopped observation of a sampled normalized tape, optionally replacing the
selected shared key by one independent uniform sample. The mask hides primitive secrets only. -/
def selectedMaskedExp {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (b : Bool) : ProbComp Bool := do
  let key ← $ᵗ K
  let tape ← chainTapeRleak leak .A q
  recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t false) t adv
    (maskTape t fill (selectedTape b t key tape.agree))

/-- The real selected observation is the real-target stopped masked game. -/
theorem selectedMaskedExp_real {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) :
    selectedMaskedExp leak hDet ecEk ecCt mode t fill adv q false =ᵈ
      (do
        let tape ← chainTapeRleak leak .A q
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t false) t adv
          (maskTape t fill tape.agree)) := by
  simp only [selectedMaskedExp, selectedTape, Bool.false_eq_true, ite_false]
  exact EvalDistEq.bind_const _ _

/-- Pre-sampling a random target key gives the random-target stopped masked game, including
randomized parameters, bootstrap initialization, and the fresh lookahead pair. -/
theorem selectedMaskedExp_random {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (ht : 0 < t) (hq : t ≤ q) :
    selectedMaskedExp leak hDet ecEk ecCt mode t fill adv q true =ᵈ
      (do
        let tape ← chainTapeRleak leak .A q
        recordedStoppedTapeRun leak hDet ecEk ecCt (Function.update mode t true) t adv
          (maskTape t fill tape.agree)) := by
  simp only [selectedMaskedExp, selectedTape, ite_true]
  refine (EvalDistEq.bind_bind_swap ($ᵗ K : ProbComp K) (chainTapeRleak leak .A q) _).trans ?_
  refine EvalDistEq.bind_congr_of_support _ fun tape htape => ?_
  simp only [maskTape_replaceKeys]
  exact (recordedStoppedTapeRun_random_replace leak hDet ecEk ecCt mode t adv
    (maskTape t fill tape.agree) (maskTape_agree t fill tape.agree (agree_round_keys tape)) ht
    (by simpa [maskTape, ChainTapeRleak.agree, chainTapeRleak_length leak .A q tape htape]
      using hq)).symm

end oppRkemCKA.rleakSampler
