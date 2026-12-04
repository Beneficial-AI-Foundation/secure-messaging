/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.RealChallenge

/-!
# Replacing the selected tape's shared key

Replace both shared-key records at a selected epoch by a supplied key, retaining all primitive
keys, ciphertexts, and coins. The completed sampler commutes with this replacement: generation
responses are identical, while the selected encapsulation returns the replacement shared key.
This operation is independent of the secret-material mask used in the exposure reduction.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Replace both session-key records at epoch `t`, retaining the rest of the round. -/
def replaceRoundKeys (t : ℕ) (key : K) (e : ℕ)
    (r : ChainRoundRleak EK DK CT K RKey REnc) : ChainRoundRleak EK DK CT K RKey REnc :=
  { r with senderKey := if e = t then key else r.senderKey
           receiverKey := if e = t then key else r.receiverKey }

/-- Replace shared keys in consecutive round records starting at epoch `e`. -/
def replaceRoundsKeys (t : ℕ) (key : K) (e : ℕ) :
    List (ChainRoundRleak EK DK CT K RKey REnc) → List (ChainRoundRleak EK DK CT K RKey REnc)
  | [] => []
  | r :: rest => replaceRoundKeys t key e r :: replaceRoundsKeys t key (e + 1) rest

/-- Shared-key replacement leaves the number of rounds unchanged. -/
@[simp] theorem replaceRoundsKeys_length (t : ℕ) (key : K) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (replaceRoundsKeys t key e rounds).length = rounds.length := by
  induction rounds generalizing e with
  | nil => rfl
  | cons r rest ih => simp [replaceRoundsKeys, ih]

/-- Replacement respects concatenation when the suffix starts after the prefix epochs. -/
theorem replaceRoundsKeys_append (t : ℕ) (key : K) (e : ℕ)
    (xs ys : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    replaceRoundsKeys t key e (xs ++ ys) =
      replaceRoundsKeys t key e xs ++ replaceRoundsKeys t key (e + xs.length) ys := by
  induction xs generalizing e with
  | nil => simp [replaceRoundsKeys]
  | cons r rest ih =>
    simp only [List.cons_append, replaceRoundsKeys, ih, List.length_cons]
    rw [show e + 1 + rest.length = e + (rest.length + 1) by omega]

/-- Replace the selected shared key in the history of the online sampler. -/
def replaceSamplerKeys (t : ℕ) (key : K) (s : SamplerState Par EK DK CT K RKey REnc) :
    SamplerState Par EK DK CT K RKey REnc :=
  { s with history := replaceRoundsKeys t key 1 s.history }

/-- Replace shared keys in the history and suffix at their absolute epochs. -/
def replaceCompletedKeys (t : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (replaceSamplerKeys t key c.1, (replaceRoundsKeys t key (c.1.history.length + 1) c.2.1, c.2.2))

/-- Replace the selected session-key records throughout an initialized tape. -/
def replaceTapeKeys (t : ℕ) (key : K) (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  { tape with rounds := replaceRoundsKeys t key 1 tape.rounds }

/-- Completing the transformed sampler yields exactly the transformed complete tape. -/
theorem completedTape_replaceKeys (t : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    completedTape (replaceCompletedKeys t key c) = replaceTapeKeys t key (completedTape c) := by
  simp [completedTape, replaceCompletedKeys, replaceSamplerKeys, replaceTapeKeys,
    replaceRoundsKeys_append, Nat.add_comm]

/-- Advancing the sampler commutes with replacing the next completed round's shared keys. -/
theorem replaceSamplerKeys_advance (t : ℕ) (key : K)
    (s : SamplerState Par EK DK CT K RKey REnc) (r : ChainRoundRleak EK DK CT K RKey REnc) :
    replaceSamplerKeys t key (s.advance r) =
      (replaceSamplerKeys t key s).advance (replaceRoundKeys t key (s.history.length + 1) r) := by
  simp [replaceSamplerKeys, SamplerState.advance, replaceRoundsKeys_append,
    replaceRoundsKeys, replaceRoundKeys, Nat.add_comm]

/-- Shared-key replacement has no effect on the next fresh pair or its coins. -/
theorem suffixFresh_replaceKeys (t : ℕ) (key : K) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixFresh (replaceRoundsKeys t key e suffix.1, suffix.2) = suffixFresh suffix := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds <;> rfl

/-- Shared-key replacement also preserves the following fresh pair and its coins. -/
theorem suffixNextFresh_replaceKeys (t : ℕ) (key : K) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixNextFresh (replaceRoundsKeys t key e suffix.1, suffix.2) = suffixNextFresh suffix := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds with
  | nil => rfl
  | cons r rest => exact suffixFresh_replaceKeys t key (e + 1) (rest, fresh)

/-- Transform a successful encapsulation's shared key, leaving ciphertext, secret, and coins. -/
def replaceEncapsKey (t : ℕ) (key : K) (e : ℕ) (enc : (CT × K × DK) × REnc) :
    (CT × K × DK) × REnc :=
  ((enc.1.1, if e = t then key else enc.1.2.1, enc.1.2.2), enc.2)

/-- Shared-key replacement in the response to a primitive query at current prefix length `n`. -/
def replaceAnswerKey (t : ℕ) (key : K) (n : ℕ) :
    (query : SamplerQuery) → (samplerSpec EK DK CT K RKey REnc).Range query →
      (samplerSpec EK DK CT K RKey REnc).Range query
  | .position, pos => pos
  | .current, fresh => fresh
  | .next, fresh => fresh
  | .encaps, enc => enc.map (replaceEncapsKey t key (n + 1))

/-- Completed primitive queries commute with replacement jointly in their answer and state. -/
theorem completedSampler_replaceKeys (t : ℕ) (key : K) (query : SamplerQuery)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (completedSamplerImpl query).run (replaceCompletedKeys t key c) =
      (fun w => (replaceAnswerKey t key c.1.history.length query w.1,
        replaceCompletedKeys t key w.2)) <$> (completedSamplerImpl query).run c := by
  rcases c with ⟨s, rounds, fresh⟩
  cases query with
  | position =>
    simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
      StateT.run]
  | current =>
    simp only [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, StateT.run,
      map_pure, replaceAnswerKey]
    rw [suffixFresh_replaceKeys t key (s.history.length + 1) (rounds, fresh)]
  | next =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
        StateT.run, hz]
    · simp only [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, StateT.run,
        hz, ite_false, map_pure, replaceAnswerKey]
      rw [suffixNextFresh_replaceKeys t key (s.history.length + 1) (rounds, fresh)]
  | encaps =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
        StateT.run, hz]
    · cases hs : s.current <;> cases rounds <;>
        simp [completedSamplerImpl, replaceCompletedKeys, replaceSamplerKeys, replaceAnswerKey,
          replaceEncapsKey, replaceRoundsKeys, replaceRoundKeys, StateT.run, hz, hs,
          SamplerState.advance, replaceRoundsKeys_append, Nat.add_comm]

/-- Indexed generation is unchanged by replacement of session-key records. -/
theorem requestFresh_replaceKeys (t e : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestFresh e)).run (replaceCompletedKeys t key c) =
      (fun w => (w.1, replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestFresh e)).run c := by
  have hn : (replaceCompletedKeys t key c).1.history.length = c.1.history.length := by
    simp [replaceCompletedKeys, replaceSamplerKeys]
  simp only [requestFresh_completed, hn]
  by_cases hc : e = c.1.history.length + 1
  · simp only [hc, ite_true]
    rw [completedSampler_replaceKeys t key .current c]
    simp [Functor.map_map, replaceAnswerKey]
  · simp only [hc, ite_false]
    by_cases he : e = c.1.history.length + 2
    · simp only [he, ite_true]
      exact completedSampler_replaceKeys t key .next c
    · simp [he]

/-- Indexed encapsulation replaces exactly the requested epoch's shared key. -/
theorem requestEncaps_replaceKeys (t e : ℕ) (key : K)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    (simulateQ completedSamplerFullImpl (requestEncaps e)).run (replaceCompletedKeys t key c) =
      (fun w => (w.1.map (replaceEncapsKey t key e), replaceCompletedKeys t key w.2)) <$>
        (simulateQ completedSamplerFullImpl (requestEncaps e)).run c := by
  have hn : (replaceCompletedKeys t key c).1.history.length = c.1.history.length := by
    simp [replaceCompletedKeys, replaceSamplerKeys]
  simp only [requestEncaps_completed, hn]
  by_cases he : e = c.1.history.length + 1
  · simp only [he, ite_true]
    exact completedSampler_replaceKeys t key .encaps c
  · simp [he]

end oppRkemCKA.rleakSampler
