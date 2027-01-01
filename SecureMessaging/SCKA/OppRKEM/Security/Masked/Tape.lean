/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler

/-!
# Masking the RKEM rounds of a completed sampler

For target epoch `t`, `maskRound` replaces the following values in round `e` with the
corresponding entries of `MaskFillers`.

* If `t = e` or `t = e + 1`, it replaces the fresh decapsulation key and both sets of coins.
* If `t = e + 1`, it also replaces the updated decapsulation key.

The function `maskCompleted` applies this rule to recorded and pending rounds. If the number
of pending rounds equals the sampler's remaining count, masking commutes with each query
on both the reply and the resulting state (`completedSampler_mask`).
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.Security

variable {Par EK DK CT K RKey REnc : Type}

/-- Placeholder values written in place of the decapsulation keys and coins that masking
hides. The reduction has no real value for these positions. -/
structure MaskFillers (DK RKey REnc : Type) where
  /-- Placeholder decapsulation key. -/
  dk : DK
  /-- Placeholder key-generation coins. -/
  keygen : RKey
  /-- Placeholder encapsulation coins. -/
  encaps : REnc

/-- The predicate selecting rounds `e` whose fresh key and coins must be masked for `t`. -/
def masksFresh (t e : ℕ) : Prop := t = e ∨ t = e + 1

instance (t e : ℕ) : Decidable (masksFresh t e) := inferInstanceAs (Decidable (_ ∨ _))

/-- Mask a fresh pair and generation coins for encapsulation epoch `e`. -/
def maskFresh (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (fresh : (EK × DK) × RKey) : (EK × DK) × RKey :=
  if masksFresh t e then ((fresh.1.1, fill.dk), fill.keygen) else fresh

/-- Mask an updated pair at its receiving epoch. -/
def maskUpdated (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ) (pair : EK × DK) :
    EK × DK := (pair.1, if t = e then fill.dk else pair.2)

/-- Mask one complete round, preserving its encapsulation keys, ciphertext and shared keys. -/
def maskRound (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (round : ChainRoundRleak EK DK CT K RKey REnc) : ChainRoundRleak EK DK CT K RKey REnc :=
  { round with
    fresh := (maskFresh t fill e (round.fresh, round.keygenRand)).1
    keygenRand := (maskFresh t fill e (round.fresh, round.keygenRand)).2
    updated := maskUpdated t fill (e + 1) round.updated
    encapsRand := if masksFresh t e then fill.encaps else round.encapsRand }

/-- Mask consecutive round records, starting at encapsulation epoch `e`. -/
def maskRoundsFrom (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ) :
    List (ChainRoundRleak EK DK CT K RKey REnc) → List (ChainRoundRleak EK DK CT K RKey REnc)
  | [] => []
  | round :: rest => maskRound t fill e round :: maskRoundsFrom t fill (e + 1) rest

/-- Masking preserves the number of completed records. -/
@[simp] theorem maskRoundsFrom_length (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (rounds : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    (maskRoundsFrom t fill e rounds).length = rounds.length := by
  induction rounds generalizing e with
  | nil => rfl
  | cons round rest ih => simp [maskRoundsFrom, ih]

/-- Masking concatenated histories uses consecutive epoch indices in the suffix. -/
theorem maskRoundsFrom_append (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (xs ys : List (ChainRoundRleak EK DK CT K RKey REnc)) :
    maskRoundsFrom t fill e (xs ++ ys) =
      maskRoundsFrom t fill e xs ++ maskRoundsFrom t fill (e + xs.length) ys := by
  induction xs generalizing e with
  | nil => simp [maskRoundsFrom]
  | cons round rest ih =>
    simp only [List.cons_append, maskRoundsFrom, ih, List.length_cons]
    rw [show e + 1 + rest.length = e + (rest.length + 1) by omega]

/-- Mask the initial pair, recorded rounds and pending keys for target `t`. -/
def maskSampler (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc) : SamplerState Par EK DK CT K RKey REnc :=
  { s with
    initial := maskUpdated t fill 1 s.initial
    history := maskRoundsFrom t fill 1 s.history
    peer := maskUpdated t fill (s.history.length + 1) s.peer
    current := s.current.map (maskFresh t fill (s.history.length + 1))
    next := s.next.map (maskFresh t fill (s.history.length + 2)) }

/-- Mask the recorded and remaining rounds, including the last pending fresh pair. -/
def maskCompleted (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (maskSampler t fill c.1,
    (maskRoundsFrom t fill (c.1.history.length + 1) c.2.1,
      maskFresh t fill (c.1.history.length + c.2.1.length + 1) c.2.2))

/-- Advancing the sampler commutes with masking the next round at its canonical index. -/
private theorem maskSampler_advance (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc)
    (round : ChainRoundRleak EK DK CT K RKey REnc) :
    maskSampler t fill (s.advance round) =
      (maskSampler t fill s).advance (maskRound t fill (s.history.length + 1) round) := by
  simp only [maskSampler, SamplerState.advance, maskRoundsFrom_append, maskRoundsFrom,
    maskRound, Nat.add_comm, List.length_append, List.length_cons, List.length_nil,
    zero_add, Nat.add_left_comm, Option.map_none, SamplerState.mk.injEq, and_true, true_and]
  rw [show 1 + (1 + s.history.length) = 2 + s.history.length by omega]

/-- The next fresh pair in a masked suffix has exactly the mask for its current epoch. -/
private theorem suffixFresh_mask (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixFresh (maskRoundsFrom t fill e suffix.1,
      maskFresh t fill (e + suffix.1.length) suffix.2) =
        maskFresh t fill e (suffixFresh suffix) := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds <;> simp [suffixFresh, maskRoundsFrom, maskRound]

/-- The following fresh pair in a nonempty masked suffix has the next epoch's mask. -/
private theorem suffixNextFresh_mask (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey))
    (hne : suffix.1 ≠ []) :
    suffixNextFresh (maskRoundsFrom t fill e suffix.1,
      maskFresh t fill (e + suffix.1.length) suffix.2) =
        maskFresh t fill (e + 1) (suffixNextFresh suffix) := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds with
  | nil => exact (hne rfl).elim
  | cons round rest =>
    simp only [suffixNextFresh, maskRoundsFrom, List.drop_succ_cons, List.drop_zero,
      List.length_cons]
    have he : e + (rest.length + 1) = e + 1 + rest.length := by omega
    rw [he]
    exact suffixFresh_mask t fill (e + 1) (rest, fresh)

/-- Transform a primitive response using its query and the partial chain's current length. -/
def maskAnswer (t : ℕ) (fill : MaskFillers DK RKey REnc) (n : ℕ) :
    (query : SamplerQuery) → (samplerSpec EK DK CT K RKey REnc).Range query →
      (samplerSpec EK DK CT K RKey REnc).Range query
  | .position, pos => pos
  | .current, fresh => maskFresh t fill (n + 1) fresh
  | .next, fresh => fresh.map (maskFresh t fill (n + 2))
  | .encaps, enc => enc.map fun out =>
      ((out.1.1, out.1.2.1, if t = n + 2 then fill.dk else out.1.2.2),
        if masksFresh t (n + 1) then fill.encaps else out.2)

/-- If the suffix contains all remaining rounds, applying the mask before or after a query
gives the same reply and sampler state. -/
theorem completedSampler_mask (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (query : SamplerQuery) (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (hlen : c.2.1.length = c.1.remaining) :
    (completedSamplerImpl query).run (maskCompleted t fill c) =
      (fun w => (maskAnswer t fill c.1.history.length query w.1, maskCompleted t fill w.2)) <$>
        (completedSamplerImpl query).run c := by
  rcases c with ⟨s, rounds, fresh⟩
  have he : s.history.length + rounds.length + 1 = s.history.length + 1 + rounds.length :=
    by omega
  cases query with
  | position => simp [completedSamplerImpl, maskCompleted, maskSampler, maskAnswer, StateT.run]
  | current =>
    simp only [completedSamplerImpl, maskCompleted, maskSampler, StateT.run,
      map_pure, maskAnswer, he]
    rw [suffixFresh_mask t fill (s.history.length + 1) (rounds, fresh)]
    rfl
  | next =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, maskCompleted, maskSampler, maskAnswer, StateT.run, hz]
    · have hne : rounds ≠ [] := by intro hr; simp [hr] at hlen; exact hz hlen.symm
      simp only [completedSamplerImpl, maskCompleted, maskSampler, StateT.run,
        hz, ite_false, map_pure, maskAnswer, he, Option.map_some]
      rw [suffixNextFresh_mask t fill _ (rounds, fresh) hne]
  | encaps =>
    by_cases hz : s.remaining = 0
    · simp [completedSamplerImpl, maskCompleted, maskSampler, maskAnswer, StateT.run, hz]
    · cases hs : s.current with
      | none =>
        simp [completedSamplerImpl, maskCompleted, maskSampler, maskAnswer, StateT.run, hz, hs]
      | some own =>
        cases rounds with
        | nil => simp [completedSamplerImpl, maskCompleted, maskSampler, maskAnswer,
            maskRoundsFrom, StateT.run, hz]
        | cons round rest =>
          have hc : (maskSampler t fill s).current =
              some (maskFresh t fill (s.history.length + 1) own) := by simp [maskSampler, hs]
          have hr : (maskSampler t fill s).remaining ≠ 0 := hz
          simp only [completedSamplerImpl, maskCompleted, StateT.run, hr, hz, ite_false,
            hs, hc, maskRoundsFrom, map_pure, maskAnswer, maskSampler_advance]
          have hlen : (s.advance round).history.length = s.history.length + 1 := by
            simp [SamplerState.advance]
          simp only [hlen, List.length_cons, Nat.add_left_comm, Nat.add_assoc]
          rfl

/-! ## Requests by epoch -/

/-- After `n` rounds, fresh requests can read the pairs for rounds `n + 1` and `n + 2`. -/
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

/-- Only the next round accepts an encapsulation request. -/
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

/-- Mask an encapsulation response, preserving its ciphertext and shared key. -/
def maskEncaps (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (enc : (CT × K × DK) × REnc) : (CT × K × DK) × REnc :=
  ((enc.1.1, enc.1.2.1, if t = e + 1 then fill.dk else enc.1.2.2),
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

/-- Fresh requests preserve the suffix length and succeed only at positive epochs. -/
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

/-- Each sampler query preserves equality of the suffix length and remaining round count. -/
private theorem completedSampler_preserves_length :
    QueryImpl.PreservesInv
      (completedSamplerImpl : QueryImpl (samplerSpec EK DK CT K RKey REnc)
        (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp))
      (fun c => c.2.1.length = c.1.remaining) := by
  intro query c hc w hw
  cases query with
  | position | current =>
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

/-- Sampling additional randomness preserves the same length invariant. -/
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

end oppRkemCKA.Security
