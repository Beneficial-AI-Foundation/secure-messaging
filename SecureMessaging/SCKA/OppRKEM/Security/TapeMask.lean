/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Sampler
public import SecureMessaging.SCKA.OppRKEM.Security.SecretMaskSend

/-!
# Masking the primitive tape at one challenge epoch

For target `t`, a round at epoch `e` hides its fresh secret and both coin values when
`t = e` or `t = e + 1`. Its updated secret is hidden only when `t = e + 1`.
The public fields and both session-key values are retained. All filler values are explicit
inputs; the lemmas apply to every choice of fillers.
-/

@[expose] public section

open OracleComp OracleSpec RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Fillers for the secret and primitive coin values omitted from the target view. -/
structure MaskFillers (DK RKey REnc : Type) where
  /-- Replacement secret value. -/
  secret : DK
  /-- Replacement generation coins. -/
  keygen : RKey
  /-- Replacement encapsulation coins. -/
  encaps : REnc

/-- Whether a round's fresh secret and coins expose the selected target. -/
def masksFresh (t e : ℕ) : Prop := t = e ∨ t = e + 1

instance (t e : ℕ) : Decidable (masksFresh t e) := inferInstanceAs (Decidable (_ ∨ _))

/-- Mask a fresh pair and generation coins for encapsulation epoch `e`. -/
def maskFresh (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (fresh : (EK × DK) × RKey) : (EK × DK) × RKey :=
  if masksFresh t e then ((fresh.1.1, fill.secret), fill.keygen) else fresh

/-- Mask an updated pair at its receiving epoch. -/
def maskUpdated (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ) (pair : EK × DK) :
    EK × DK := (pair.1, if t = e then fill.secret else pair.2)

/-- Mask one complete round, preserving public fields and session keys. -/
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

/-- Mask every secret and coin value in a partial sampler at its canonical epoch. -/
def maskSampler (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc) : SamplerState Par EK DK CT K RKey REnc :=
  { s with
    initial := maskUpdated t fill 1 s.initial
    history := maskRoundsFrom t fill 1 s.history
    peer := maskUpdated t fill (s.history.length + 1) s.peer
    current := s.current.map (maskFresh t fill (s.history.length + 1))
    next := s.next.map (maskFresh t fill (s.history.length + 2)) }

/-- Mask the partial sampler and its unrequested suffix with consistent epoch indices. -/
def maskCompleted (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (maskSampler t fill c.1,
    (maskRoundsFrom t fill (c.1.history.length + 1) c.2.1,
      maskFresh t fill (c.1.history.length + c.2.1.length + 1) c.2.2))

/-- Advancing the sampler commutes with masking the next round at its canonical index. -/
theorem maskSampler_advance (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (s : SamplerState Par EK DK CT K RKey REnc)
    (round : ChainRoundRleak EK DK CT K RKey REnc) :
    maskSampler t fill (s.advance round) =
      (maskSampler t fill s).advance (maskRound t fill (s.history.length + 1) round) := by
  simp only [maskSampler, SamplerState.advance, maskRoundsFrom_append, maskRoundsFrom,
    maskRound, Nat.add_comm, List.length_append, List.length_cons, List.length_nil,
    zero_add, Nat.add_left_comm, Option.map_none, SamplerState.mk.injEq, and_true, true_and]
  rw [show 1 + (1 + s.history.length) = 2 + s.history.length by omega]

/-- The next fresh pair in a masked suffix has exactly the mask for its current epoch. -/
theorem suffixFresh_mask (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    suffixFresh (maskRoundsFrom t fill e suffix.1,
      maskFresh t fill (e + suffix.1.length) suffix.2) =
        maskFresh t fill e (suffixFresh suffix) := by
  rcases suffix with ⟨rounds, fresh⟩
  cases rounds <;> simp [suffixFresh, maskRoundsFrom, maskRound]

/-- The following fresh pair in a nonempty masked suffix has the next epoch's mask. -/
theorem suffixNextFresh_mask (t : ℕ) (fill : MaskFillers DK RKey REnc) (e : ℕ)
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
      ((out.1.1, out.1.2.1, if t = n + 2 then fill.secret else out.1.2.2),
        if masksFresh t (n + 1) then fill.encaps else out.2)

/-- A completed primitive read commutes with masking, jointly in its response and successor
state, whenever the sampled suffix has the recorded remaining length. -/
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
          simp only [completedSamplerImpl, maskCompleted, maskSampler, StateT.run, hz,
            ite_false, hs, Option.map_some, maskRoundsFrom, map_pure, maskAnswer]
          simp only [maskRound, Nat.add_comm, maskUpdated, SamplerState.advance,
            List.length_cons, maskRoundsFrom_append, maskRoundsFrom, List.length_append,
            List.length_nil, zero_add, Nat.add_left_comm, Option.map_none,
            PFunctor.FreeM.pure_inj, Prod.mk.injEq, Option.some.injEq, true_and, and_true,
            SamplerState.mk.injEq]
          rw [show 1 + (1 + s.history.length) = 2 + s.history.length by omega]
          exact ⟨rfl, rfl, congrArg (fun e => maskFresh t fill e fresh) (by omega)⟩

end oppRkemCKA.rleakSampler
