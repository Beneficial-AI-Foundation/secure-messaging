/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.TapeMask

/-!
# Masked indexed primitive requests

An indexed request reads only the current chain position and the selected tape entry. Masking
therefore changes its secret and coin fields at their canonical epochs, preserves refusal,
and commutes with the successor sampler state.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- The completed interpreter dispatches a fresh request to its current or lookahead entry. -/
theorem requestFresh_completed (e : ℕ)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestFresh e)).run c =
      if e = c.1.history.length + 1 then
        (fun w => (some w.1, w.2)) <$> (completedSamplerImpl .current).run c
      else if e = c.1.history.length + 2 then (completedSamplerImpl .next).run c
      else pure (none, c) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  by_cases hc : e = c.1.history.length + 1 <;>
    by_cases hn : e = c.1.history.length + 2 <;>
    simp only [StateT.run, completedSamplerFullImpl, completedSamplerImpl, hc, hn,
      Nat.add_right_cancel_iff, add_apply_inr, bind_pure_comp, simulateQ_ite,
      simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, Prod.mk.eta, simulateQ_pure, pure_bind, ↓reduceIte,
      Nat.add_left_cancel_iff, map_pure, Nat.reduceEqDiff,
      Nat.add_eq_left, one_ne_zero, OfNat.ofNat_ne_one] <;> rfl

/-- The completed interpreter accepts an encapsulation request only at its next round. -/
theorem requestEncaps_completed (e : ℕ)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestEncaps e)).run c =
      if e = c.1.history.length + 1 then (completedSamplerImpl .encaps).run c
      else pure (none, c) := by
  simp only [requestEncaps, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  by_cases he : e = c.1.history.length + 1 <;>
    simp only [StateT.run, completedSamplerFullImpl, completedSamplerImpl, he,
      Nat.add_right_cancel_iff, add_apply_inr, simulateQ_ite, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, Prod.mk.eta, id_map,
      simulateQ_pure, pure_bind, ↓reduceIte]
  rfl

/-- Mask an encapsulation response, preserving its ciphertext and session key. -/
def maskEncaps (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (enc : (CT × K × DK) × REnc) : (CT × K × DK) × REnc :=
  ((enc.1.1, enc.1.2.1, if t = e + 1 then fill.secret else enc.1.2.2),
    if masksFresh t e then fill.encaps else enc.2)

/-- Fresh requests commute with the target mask in both their reply and successor state. -/
theorem requestFresh_mask (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining) :
    (simulateQ completedSamplerFullImpl (requestFresh e)).run (maskCompleted t fill c) =
      (fun w => (w.1.map (maskFresh t fill e), maskCompleted t fill w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestFresh e)).run c := by
  have hn : (maskCompleted t fill c).1.history.length = c.1.history.length :=
    maskRoundsFrom_length t fill 1 c.1.history
  simp only [requestFresh_completed, hn]
  by_cases hcur : e = c.1.history.length + 1
  · simp only [hcur, ite_true]
    rw [completedSampler_mask t fill .current c hlen]
    simp only [Functor.map_map, maskAnswer, Option.map_some]
  · simp only [hcur, ite_false]
    by_cases hnext : e = c.1.history.length + 2
    · simp only [hnext, ite_true]
      exact completedSampler_mask t fill .next c hlen
    · simp only [hnext, ite_false, map_pure, Option.map_none]

/-- Encapsulation requests commute with the target mask in reply and successor state. -/
theorem requestEncaps_mask (t e : ℕ) (fill : MaskFillers DK RKey REnc)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining) :
    (simulateQ completedSamplerFullImpl (requestEncaps e)).run (maskCompleted t fill c) =
      (fun w => (w.1.map (maskEncaps t fill e), maskCompleted t fill w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestEncaps e)).run c := by
  have hn : (maskCompleted t fill c).1.history.length = c.1.history.length :=
    maskRoundsFrom_length t fill 1 c.1.history
  simp only [requestEncaps_completed, hn]
  by_cases he : e = c.1.history.length + 1
  · simp only [he, ite_true]
    have hm := completedSampler_mask t fill .encaps c hlen
    simp only [maskAnswer] at hm ⊢
    exact hm
  · simp only [he, ite_false, map_pure, Option.map_none]

/-- A fresh request preserves the completed suffix length and cannot return a pair for epoch
zero, even on a tape not produced by the honest RKEM distribution. -/
theorem requestFresh_completed_support (e : ℕ)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining)
    (w : Option ((EK × DK) × RKey) × CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : w ∈ support ((simulateQ completedSamplerFullImpl (requestFresh e)).run c)) :
    w.2.2.1.length = w.2.1.remaining ∧ (w.1.isSome = true → 0 < e) := by
  rw [requestFresh_completed] at hw
  split_ifs at hw with hcur hnext
  · simp only [completedSamplerImpl, StateT.run, map_pure, mem_support_pure_iff] at hw
    subst w
    exact ⟨hlen, fun _ => by omega⟩
  · simp only [completedSamplerImpl, StateT.run] at hw
    split_ifs at hw with hz <;> simp only [mem_support_pure_iff] at hw <;> subst w
    · exact ⟨hlen, by simp⟩
    · exact ⟨hlen, fun _ => by omega⟩
  · simp only [mem_support_pure_iff] at hw
    subst w
    exact ⟨hlen, by simp⟩

/-- An encapsulation request preserves the relation between suffix length and remaining
rounds, and successful requests always have positive epoch. -/
theorem requestEncaps_completed_support (e : ℕ)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining)
    (w : Option ((CT × K × DK) × REnc) × CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : w ∈ support ((simulateQ completedSamplerFullImpl (requestEncaps e)).run c)) :
    w.2.2.1.length = w.2.1.remaining ∧ (w.1.isSome = true → 0 < e) := by
  rw [requestEncaps_completed] at hw
  split_ifs at hw with he
  · simp only [completedSamplerImpl, StateT.run] at hw
    split_ifs at hw with hz
    · simp only [mem_support_pure_iff] at hw
      subst w
      exact ⟨hlen, by simp⟩
    · cases hcur : c.1.current <;> cases hs : c.2.1 <;>
        simp only [hcur, hs, mem_support_pure_iff] at hw <;> subst w
      all_goals try exact ⟨hlen, by simp⟩
      simp only [SamplerState.advance]
      exact ⟨by simp only [hs, List.length_cons] at hlen; omega, fun _ => by omega⟩
  · simp only [mem_support_pure_iff] at hw
    subst w
    exact ⟨hlen, by simp⟩

/-- Every completed primitive read preserves the relation between suffix length and remaining
rounds. The statement holds for arbitrary tapes, including target-masked tapes. -/
theorem completedSampler_preserves_length :
    QueryImpl.PreservesInv
      (completedSamplerImpl : QueryImpl (samplerSpec EK DK CT K RKey REnc)
        (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp))
      (fun c => c.2.1.length = c.1.remaining) := by
  intro query c hc w hw
  cases query with
  | position => simpa only [completedSamplerImpl, StateT.run, mem_support_pure_iff] using hw ▸ hc
  | current =>
    simp only [completedSamplerImpl, StateT.run, mem_support_pure_iff] at hw
    subst w
    exact hc
  | next =>
    simp only [completedSamplerImpl, StateT.run] at hw
    split_ifs at hw <;> simp only [mem_support_pure_iff] at hw <;> subst w <;> exact hc
  | encaps =>
    have hr : w ∈ support ((simulateQ completedSamplerFullImpl
        (requestEncaps (c.1.history.length + 1))).run c) := by
      rw [requestEncaps_completed, ite_eq_left rfl]
      exact hw
    exact (requestEncaps_completed_support _ c hc w hr).1

/-- Ambient randomness and primitive reads both preserve the completed suffix-length invariant. -/
theorem completedSamplerFull_preserves_length :
    QueryImpl.PreservesInv
      (completedSamplerFullImpl : QueryImpl (samplerFullSpec EK DK CT K RKey REnc)
        (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp))
      (fun c => c.2.1.length = c.1.remaining) := by
  intro query c hc w hw
  cases query with
  | inl n =>
    change w ∈ support ((fun a => (a, c)) <$> (unifSpec.query n : ProbComp _)) at hw
    rw [support_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact hc
  | inr query => exact completedSampler_preserves_length query c hc w hw

end oppRkemCKA.rleakSampler
