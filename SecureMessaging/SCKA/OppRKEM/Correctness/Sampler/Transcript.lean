/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript

/-!
# Transcripts represented by the bounded RKEM sampler

The completed rounds form a consecutive prefix. Fresh pairs beyond that prefix occupy the
current and following slots, allowing the following sender to publish its key first.
-/

@[expose] public section

open OracleComp RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- The full protocol transcript represented by a partial canonical chain. -/
def SamplerState.transcript (s : SamplerState Par EK DK CT K) : Transcript EK DK CT K :=
  fun e =>
    { keypair :=
        if e = 1 then some s.initial
        else if e = (s.history.length : ℤ) + 2 then s.current
        else if e = (s.history.length : ℤ) + 3 then s.next
        else if 1 < e then (s.history[(e - 2).toNat]?).map ChainRound.fresh else none
      enc := if 0 < e then s.history[e.toNat - 1]? else none }

/-- The empty initial sampler represents exactly the bootstrap transcript. -/
theorem initialSamplerState_transcript (par : Par) (peer : EK × DK) (q : ℕ) :
    (initialSamplerState (CT := CT) (K := K) par peer q).transcript =
      Transcript.initial peer := by
  funext e
  simp [SamplerState.transcript, initialSamplerState, Transcript.initial]

/-- Caching the next sender's pair inserts it at the next receiving epoch. -/
theorem SamplerState.transcript_current (s : SamplerState Par EK DK CT K)
    (fresh : EK × DK) :
    ({ s with current := some fresh } : SamplerState Par EK DK CT K).transcript =
      s.transcript.setKeypair ((s.history.length : ℤ) + 2) fresh := by
  funext e
  by_cases he : e = (s.history.length : ℤ) + 2
  · subst e
    simp [SamplerState.transcript, Transcript.setKeypair,
      show (s.history.length : ℤ) + 2 ≠ 1 by omega]
  · simp [SamplerState.transcript, Transcript.setKeypair, he]

/-- Caching the following sender's pair inserts it one receiving epoch further ahead. -/
theorem SamplerState.transcript_next (s : SamplerState Par EK DK CT K)
    (fresh : EK × DK) :
    ({ s with next := some fresh } : SamplerState Par EK DK CT K).transcript =
      s.transcript.setKeypair ((s.history.length : ℤ) + 3) fresh := by
  funext e
  by_cases he : e = (s.history.length : ℤ) + 3
  · subst e
    simp [SamplerState.transcript, Transcript.setKeypair,
      show (s.history.length : ℤ) + 3 ≠ 1 by omega]
  · simp [SamplerState.transcript, Transcript.setKeypair, he]

/-- Completing the next round records its encapsulation and retains every sampled pair. -/
theorem SamplerState.transcript_advance (s : SamplerState Par EK DK CT K)
    (round : ChainRound EK DK CT K) (hfresh : s.current = some round.fresh) :
    (s.advance round).transcript =
      s.transcript.setEnc ((s.history.length : ℤ) + 1) round := by
  funext e
  apply congrArg₂ EpochTranscript.mk
  · change (if e = 1 then some s.initial
      else if e = ((s.history ++ [round]).length : ℤ) + 2 then s.next
      else if e = ((s.history ++ [round]).length : ℤ) + 3 then none
      else if 1 < e then ((s.history ++ [round])[(e - 2).toNat]?).map ChainRound.fresh
      else none) = (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).keypair
    have hr : (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).keypair =
        (s.transcript e).keypair := by
      by_cases he : e = (s.history.length : ℤ) + 1 <;>
        simp [Transcript.setEnc, he]
    rw [hr]
    simp only [SamplerState.transcript, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one,
      show (s.history.length : ℤ) + 1 + 2 = s.history.length + 3 by omega,
      show (s.history.length : ℤ) + 1 + 3 = s.history.length + 4 by omega]
    by_cases h1 : e = 1
    · simp [h1]
    by_cases h2 : e = (s.history.length : ℤ) + 2
    · subst e
      simp [h1, hfresh, show 1 < (s.history.length : ℤ) + 2 by omega]
    by_cases h3 : e = (s.history.length : ℤ) + 3
    · simp [h3]
    by_cases h4 : e = (s.history.length : ℤ) + 4
    · subst e
      simp [h1, h2, h3, show 1 < (s.history.length : ℤ) + 4 by omega,
        List.getElem?_eq_none (show s.history.length ≤
          ((s.history.length : ℤ) + 4 - 2).toNat by omega)]
    simp only [h1, h2, h3, h4, ite_false]
    split_ifs with he
    · by_cases hlt : (e - 2).toNat < s.history.length
      · rw [List.getElem?_append, ite_eq_left hlt]
      · have hlarge : s.history.length + 1 ≤ (e - 2).toNat := by omega
        rw [List.getElem?_eq_none (by simpa using hlarge),
          List.getElem?_eq_none (by omega)]
    · rfl
  · change (if 0 < e then (s.history ++ [round])[e.toNat - 1]? else none) =
      (s.transcript.setEnc ((s.history.length : ℤ) + 1) round e).enc
    by_cases he : e = (s.history.length : ℤ) + 1
    · subst e
      simp [Transcript.setEnc, show 0 < (s.history.length : ℤ) + 1 by omega]
    · simp only [Transcript.setEnc, Function.update_of_ne he, SamplerState.transcript]
      split_ifs with hpos
      · by_cases hlt : e.toNat - 1 < s.history.length
        · rw [List.getElem?_append, ite_eq_left hlt]
        · have hlarge : s.history.length + 1 ≤ e.toNat - 1 := by omega
          rw [List.getElem?_eq_none (by simpa using hlarge),
            List.getElem?_eq_none (by omega)]
      · rfl

/-- Every recorded sampler round lies at a positive epoch within the completed prefix. -/
theorem SamplerState.transcript_enc_some_iff (s : SamplerState Par EK DK CT K) (e : ℤ) :
    (s.transcript e).enc.isSome = true ↔ 0 < e ∧ e ≤ s.history.length := by
  simp only [SamplerState.transcript]
  split_ifs with he
  · by_cases hle : e ≤ s.history.length
    · have hi : e.toNat - 1 < s.history.length := by omega
      simp [List.getElem?_eq_getElem hi, he, hle]
    · have hi : s.history.length ≤ e.toNat - 1 := by omega
      simp [List.getElem?_eq_none hi, he, hle]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- Agreement of the represented transcript is equivalent to absence of a bad history round. -/
theorem SamplerState.transcript_agrees_iff [DecidableEq K]
    (s : SamplerState Par EK DK CT K) : s.transcript.Agrees ↔ s.bad = false := by
  constructor
  · intro h
    rw [SamplerState.bad, List.any_eq_false]
    intro round hr
    obtain ⟨i, hi, hround⟩ := List.mem_iff_getElem.mp hr
    have he : (s.transcript ((i : ℤ) + 1)).enc = some round := by
      simpa [SamplerState.transcript, show 0 < (i : ℤ) + 1 by omega,
        show ((i : ℤ) + 1).toNat - 1 = i by omega, List.getElem?_eq_getElem hi] using
        congrArg some hround
    simp [ChainRound.bad, h _ round he]
  · intro h e round he
    have hmem : round ∈ s.history := by
      simp only [SamplerState.transcript] at he
      split_ifs at he with hepos
      · exact List.mem_of_getElem? he
    rw [SamplerState.bad, List.any_eq_false] at h
    simpa [ChainRound.bad] using h round hmem

end oppRkemCKA
