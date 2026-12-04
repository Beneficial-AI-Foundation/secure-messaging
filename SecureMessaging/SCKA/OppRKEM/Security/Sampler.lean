/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.RKEM.Security.Chain

/-!
# Conditional completion retaining RKEM coins

The sampler retains each fresh pair and its generation coins, each completed round and its
encapsulation coins, and one fresh lookahead pair. Completing it before an arbitrary adaptive
primitive program preserves the joint distribution of the program's answer and completed
state. Thus adaptively requested primitive coins have their pre-sampled chain distribution.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}

/-- Complete one RKEM round using a fresh pair that has already been sampled. -/
def roundWithFresh {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (fresh
    : (EK × DK) × leak.KeygenRand)
    : ProbComp (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) := do
  let ((ct, key, dk), encCoins) ← match role with
    | .A => leak.rencARleak par peer.1 fresh.1.2
    | .B => leak.rencBRleak par peer.1 fresh.1.2
  let (key', ek) ← match role with
    | .A => rkem.rdecB par peer.2 ct fresh.1.1
    | .B => rkem.rdecA par peer.2 ct fresh.1.1
  pure ⟨⟨fresh.1, ct, key, key', (ek, dk)⟩, fresh.2, encCoins⟩

/-- The canonical round samples its fresh pair before using it. -/
theorem chainRound_eq_roundWithFresh {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) :
    chainRoundRleak leak role par peer =
      (chainFreshRleak leak role par >>= roundWithFresh leak role par peer) := rfl

/-- Reuse an existing fresh pair, or sample it if it has not yet been generated. -/
def pendingFresh {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (pending : Option ((EK × DK) × leak.KeygenRand))
    : ProbComp ((EK × DK) × leak.KeygenRand) :=
  match pending with
  | none => chainFreshRleak leak role par
  | some fresh => pure fresh

/-- Sample the remaining rounds and final lookahead pair from two optional pending pairs. -/
def completeTail {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) : ℕ →
      ProbComp (List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) × ((EK × DK) ×
    leak.KeygenRand))
  | 0 => do
      let fresh ← pendingFresh leak role par current
      pure ([], fresh)
  | q + 1 => do
      let fresh ← pendingFresh leak role par current
      let round ← roundWithFresh leak role par peer fresh
      let tail ← completeTail leak role.other par round.updated next none q
      pure (round :: tail.1, tail.2)

/-- Sampling the current pair commutes with conditional completion by definition. -/
theorem completeTail_sample_current {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK)
    (next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer none next q = (do
      let fresh ← chainFreshRleak leak role par
      completeTail leak role par peer (some fresh) next q) := by
  cases q <;> simp [completeTail, pendingFresh]

/-- A fresh pair for the following sender may be sampled before the current round. -/
theorem completeTail_sample_next {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par)
    (peer : EK × DK) (current : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current none (q + 1) =ᵈ
      (do
        let fresh ← chainFreshRleak leak role.other par
        completeTail leak role par peer current (some fresh) (q + 1)) := by
  simp only [completeTail]
  conv_lhs =>
    arg 2
    ext fresh
    arg 2
    ext round
    rw [completeTail_sample_current]
  simp only [bind_assoc]
  rw [← bind_assoc (pendingFresh leak role par current)
    (roundWithFresh leak role par peer)]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [bind_assoc, EvalDistEq.refl]

/-- The next fresh pair in a completed suffix, including its final lookahead pair. -/
def suffixFresh (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey))
    : (EK × DK) × RKey :=
  match suffix.1 with
  | [] => suffix.2
  | round :: _ => (round.fresh, round.keygenRand)

/-- The fresh pair after the next complete round in a completed suffix. -/
def suffixNextFresh (suffix : List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)) :
    (EK × DK) × RKey :=
  suffixFresh (suffix.1.drop 1, suffix.2)

/-- A complete round retains its supplied fresh pair. -/
theorem roundWithFresh_fresh {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (round : ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand)
    (h : round ∈ support (roundWithFresh leak role par peer fresh))
    : (round.fresh, round.keygenRand) = fresh := by
  cases role <;>
    simp only [roundWithFresh, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h <;>
    obtain ⟨enc, _, dec, _, rfl⟩ := h <;> rfl

/-- Completing `q` remaining rounds produces exactly `q` round records. -/
theorem completeTail_length {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) × ((EK × DK) ×
    leak.KeygenRand))
    (h : suffix ∈ support (completeTail leak role par peer current next q)) :
    suffix.1.length = q := by
  induction q generalizing role peer current next suffix with
  | zero =>
      simp only [completeTail, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨fresh, _, rfl⟩ := h
      rfl
  | succ q ih =>
      simp only [completeTail, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨fresh, _, round, _, tail, ht, rfl⟩ := h
      simp [ih role.other round.updated next none tail ht]

/-- Completion preserves the already sampled current pair. -/
theorem completeTail_current {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) × ((EK × DK) ×
    leak.KeygenRand))
    (h : suffix ∈ support (completeTail leak role par peer (some fresh) next q)) :
    suffixFresh suffix = fresh := by
  cases q with
  | zero =>
      simp only [completeTail, pendingFresh, pure_bind, support_pure,
        Set.mem_singleton_iff] at h
      rw [h]
      rfl
  | succ q =>
      simp only [completeTail, pendingFresh, pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at h
      obtain ⟨round, hr, tail, _, rfl⟩ := h
      exact roundWithFresh_fresh leak role par peer fresh round hr

/-- Completion preserves an already sampled following pair. -/
theorem completeTail_next {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (current : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ)
    (suffix : List (ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand) × ((EK × DK) ×
    leak.KeygenRand))
    (h : suffix ∈ support (completeTail leak role par peer current (some fresh) (q + 1))) :
    suffixNextFresh suffix = fresh := by
  simp only [completeTail, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨first, _, round, _, tail, ht, rfl⟩ := h
  exact completeTail_current leak role.other par round.updated fresh none q tail ht

/-- A partial chain with two pending fresh pairs and a bound on its remaining rounds. -/
structure SamplerState (Par EK DK CT K RKey REnc : Type) where
  /-- Public parameter. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Completed round records. -/
  history : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Sender of the next complete round. -/
  role : ChainRole
  /-- Updated receiver pair for the next complete round. -/
  peer : EK × DK
  /-- Number of complete rounds still available. -/
  remaining : ℕ
  /-- Next sender's fresh pair, if already sampled. -/
  current : Option ((EK × DK) × RKey)
  /-- Following sender's fresh pair, if already sampled. -/
  next : Option ((EK × DK) × RKey)

/-- Advance the partial chain after completing its next round. -/
def SamplerState.advance (s : SamplerState Par EK DK CT K RKey REnc)
    (round : ChainRoundRleak EK DK CT K RKey REnc) :
    SamplerState Par EK DK CT K RKey REnc :=
  { s with
    history := s.history ++ [round]
    role := s.role.other
    peer := round.updated
    remaining := s.remaining - 1
    current := s.next
    next := none }

/-- A partial chain paired with a sampled completion of its remaining suffix. -/
abbrev CompletedSamplerState (Par EK DK CT K RKey REnc : Type) :=
  SamplerState Par EK DK CT K RKey REnc × (List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK ×
    DK) × RKey))

/-- Sample the unobserved suffix of a partial chain. -/
def completeSampler {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    : ProbComp (CompletedSamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let suffix ← completeTail leak s.role s.par s.peer s.current s.next s.remaining
  pure (s, suffix)

/-- The complete canonical tape represented by a completed sampler state. -/
def CompletedSamplerState.tape (s : CompletedSamplerState Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  ⟨s.1.par, s.1.initial, s.1.history ++ s.2.1, s.2.2⟩

/-- Responses from the bounded primitive sampler. -/
abbrev samplerSpec (EK DK CT K RKey REnc : Type) : OracleSpec SamplerQuery
  | .position => ℕ
  | .current => (EK × DK) × RKey
  | .next => Option ((EK × DK) × RKey)
  | .encaps => Option ((CT × K × DK) × REnc)

/-- Online sampling with two fresh-pair slots and sequential complete rounds. -/
def samplerImpl {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) :
    QueryImpl (samplerSpec EK DK CT K leak.KeygenRand leak.EncRand)
    (StateT (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) ProbComp)
  | .position => fun s => pure (s.history.length, s)
  | .current => fun s => do
      let fresh ← pendingFresh leak s.role s.par s.current
      pure (fresh, { s with current := some fresh })
  | .next => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let fresh ← pendingFresh leak s.role.other s.par s.next
      pure (some fresh, { s with next := some fresh })
  | .encaps => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let some fresh := s.current | pure (none, s)
      let round ← roundWithFresh leak s.role s.par s.peer fresh
      pure (some ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand),
    s.advance round)

/-- The same primitive responses read from a completed suffix. -/
def completedSamplerImpl : QueryImpl (samplerSpec EK DK CT K RKey REnc)
    (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp)
  | .position => fun s => pure (s.1.history.length, s)
  | .current => fun ⟨s, suffix⟩ =>
      let fresh := suffixFresh suffix
      pure (fresh, ({ s with current := some fresh }, suffix))
  | .next => fun ⟨s, suffix⟩ =>
      if s.remaining = 0 then pure (none, (s, suffix)) else
      let fresh := suffixNextFresh suffix
      pure (some fresh, ({ s with next := some fresh }, suffix))
  | .encaps => fun ⟨s, suffix⟩ =>
      if s.remaining = 0 then pure (none, (s, suffix)) else
      match s.current, suffix.1 with
      | some _, round :: rest =>
          pure (some ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand),
            (s.advance round, (rest, suffix.2)))
      | _, _ => pure (none, (s, suffix))

/-- Completion may expose its current pair before sampling the remaining suffix. -/
theorem completeTail_pending_current {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current next q = (do
      let fresh ← pendingFresh leak role par current
      completeTail leak role par peer (some fresh) next q) := by
  cases current with
  | none => exact completeTail_sample_current leak role par peer next q
  | some fresh => simp [pendingFresh]

/-- Completion may expose its following pair before the current complete round. -/
theorem completeTail_pending_next {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current next (q + 1) =ᵈ
      (do
        let fresh ← pendingFresh leak role.other par next
        completeTail leak role par peer current (some fresh) (q + 1)) := by
  cases next with
  | none => exact completeTail_sample_next leak role par peer current q
  | some fresh => simp [pendingFresh]

/-- One primitive query has the same joint answer and completed state whether completion
occurs before or after the online sample. -/
theorem sampler_completion_step {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (t : SamplerQuery) (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (completedSamplerImpl t).run tape) =ᵈ
      (do
        let z ← (samplerImpl leak t).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) := by
  cases t with
  | position => simp [completeSampler, completedSamplerImpl, samplerImpl, StateT.run]
  | current =>
      simp only [completeSampler, completedSamplerImpl, samplerImpl,
        StateT.run, bind_assoc, pure_bind]
      conv_lhs => arg 1; rw [completeTail_pending_current]
      simp only [bind_assoc]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun fresh _ => ?_
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun suffix hs => ?_
      rw [completeTail_current leak s.role s.par s.peer fresh s.next s.remaining suffix hs]
  | next =>
      cases hr : s.remaining with
      | zero => simp [completeSampler, completedSamplerImpl, samplerImpl, StateT.run, hr]
      | succ q =>
          simp only [completeSampler, completedSamplerImpl, samplerImpl, StateT.run,
            hr, Nat.succ_ne_zero, ↓reduceIte, bind_assoc, pure_bind]
          refine ((completeTail_pending_next leak _ _ _ _ _ _).bind_left _).trans ?_
          simp only [bind_assoc]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun fresh _ => ?_
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun suffix hs => ?_
          rw [completeTail_next leak s.role s.par s.peer fresh s.current q suffix hs]
  | encaps =>
      cases hr : s.remaining with
      | zero => simp [completeSampler, completedSamplerImpl, samplerImpl, StateT.run, hr]
      | succ q =>
          cases hf : s.current with
          | none => simp [completeSampler, completedSamplerImpl, samplerImpl, StateT.run, hr, hf]
          | some fresh =>
              simp [completeSampler, completedSamplerImpl, samplerImpl, StateT.run, hr, hf,
                completeTail, pendingFresh, SamplerState.advance, bind_assoc]

/-- Completing the sampler before an arbitrary adaptive primitive program preserves its
joint output and completed final state. -/
theorem sampler_completion {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    {α : Type} (adv : OracleComp (samplerSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (simulateQ completedSamplerImpl adv).run tape) =ᵈ
      (do
        let z ← (simulateQ (samplerImpl leak) adv).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) :=
  simulateQ_completion (samplerImpl leak) completedSamplerImpl (completeSampler leak)
    (fun _ => True) (QueryImpl.PreservesInv.trivial _)
    (fun t s _ => sampler_completion_step leak t s) adv s trivial

/-- Completing two empty slots samples the ordinary canonical suffix and its lookahead. -/
theorem completeTail_empty {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    (role : ChainRole) (par : Par) (peer : EK × DK) (q : ℕ) :
    completeTail leak role par peer none none q = (do
      let rounds ← chainRleak leak role par peer q
      let fresh ← chainFreshRleak leak (role.advance q) par
      pure (rounds, fresh)) := by
  induction q generalizing role peer with
  | zero => simp [completeTail, pendingFresh, chainRleak, ChainRole.advance]
  | succ q ih =>
      simp only [completeTail, pendingFresh, chainRleak, chainRound_eq_roundWithFresh,
        bind_assoc, pure_bind, ChainRole.advance]
      refine bind_congr fun fresh => ?_
      refine bind_congr fun round => ?_
      rw [ih]
      simp only [bind_assoc, pure_bind]

/-- Empty online sampler with `q` complete rounds available. -/
def initialSamplerState (par : Par) (peer : EK × DK) (q : ℕ)
    : SamplerState Par EK DK CT K RKey REnc :=
  ⟨par, peer, [], .A, peer, q, none, none⟩

/-- Sample the parameter and B's updated pair for the bounded online sampler. -/
def initialSampler {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) (q : ℕ) :
    ProbComp (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (par, peer) ← chainInitial rkem .A
  pure (initialSamplerState par peer q)

/-- Completing the initial online sampler produces exactly the canonical tape distribution. -/
theorem initialSampler_complete_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (q : ℕ) :
    (do
      let s ← initialSampler leak q
      let completed ← completeSampler leak s
      pure completed.tape) = chainTapeRleak leak .A q := by
  simp only [initialSampler, completeSampler, initialSamplerState, CompletedSamplerState.tape,
    chainTapeRleak, bind_assoc, pure_bind, List.nil_append, completeTail_empty]

/-- Reading a completed sampler preserves the full tape represented by it. -/
theorem completedSampler_tape_preserved (t : SamplerQuery)
    (s : CompletedSamplerState Par EK DK CT K RKey REnc)
    (z : (samplerSpec EK DK CT K RKey REnc).Range t × CompletedSamplerState Par EK DK CT K RKey
    REnc)
    (h : z ∈ support ((completedSamplerImpl t).run s)) : z.2.tape = s.tape := by
  cases s with
  | mk s suffix =>
      cases t with
      | position =>
          simp only [completedSamplerImpl, StateT.run, support_pure, Set.mem_singleton_iff] at h
          subst z
          rfl
      | current =>
          simp only [completedSamplerImpl, StateT.run, support_pure, Set.mem_singleton_iff] at h
          subst z
          rfl
      | next =>
          by_cases hr : s.remaining = 0 <;>
            simp only [completedSamplerImpl, StateT.run, hr, ↓reduceIte,
              support_pure, Set.mem_singleton_iff] at h <;>
            subst z <;> rfl
      | encaps =>
          by_cases hr : s.remaining = 0
          · simp only [completedSamplerImpl, StateT.run, hr, ↓reduceIte,
              support_pure, Set.mem_singleton_iff] at h
            subst z
            rfl
          · cases hf : s.current <;> cases hl : suffix.1 <;>
              simp only [completedSamplerImpl, StateT.run, hr, ↓reduceIte, hf, hl,
                support_pure, Set.mem_singleton_iff] at h <;>
              subst z <;>
              simp [CompletedSamplerState.tape, SamplerState.advance, hl, List.append_assoc]

/-- Uniform randomness together with bounded RKEM sampling. -/
abbrev samplerFullSpec (EK DK CT K RKey REnc : Type) := unifSpec + samplerSpec EK DK CT K RKey REnc

/-- The online sampler also supplies the calling program's uniform randomness. -/
def samplerFullImpl {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak) :
    QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
    (StateT (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) ProbComp)
  | .inl n => fun s => do
      let answer ← unifSpec.query n
      pure (answer, s)
  | .inr t => samplerImpl leak t

/-- The completed sampler also supplies the calling program's uniform randomness. -/
def completedSamplerFullImpl : QueryImpl (samplerFullSpec EK DK CT K RKey REnc)
    (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp)
  | .inl n => fun s => do
      let answer ← unifSpec.query n
      pure (answer, s)
  | .inr t => completedSamplerImpl t

/-- Conditional completion commutes with primitive queries and with ambient randomness. -/
theorem samplerFull_completion_step {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak)
    (t : (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand).Domain) (s
    : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (completedSamplerFullImpl t).run tape) =ᵈ
      (do
        let z ← (samplerFullImpl leak t).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) := by
  cases t with
  | inl n =>
      simp only [samplerFullImpl, completedSamplerFullImpl, StateT.run, bind_assoc, pure_bind]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  | inr t => exact sampler_completion_step leak t s

/-- The completion identity for arbitrary randomized adaptive primitive programs. -/
theorem samplerFull_completion {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)
    {α : Type} (adv : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (simulateQ completedSamplerFullImpl adv).run tape) =ᵈ
      (do
        let z ← (simulateQ (samplerFullImpl leak) adv).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) :=
  simulateQ_completion (samplerFullImpl leak) completedSamplerFullImpl (completeSampler leak)
    (fun _ => True) (QueryImpl.PreservesInv.trivial _)
    (fun t s _ => samplerFull_completion_step leak t s) adv s trivial

/-- Every completed-sampler query preserves its full tape. -/
theorem completedSamplerFull_tape_preserved (t : (samplerFullSpec EK DK CT K RKey REnc).Domain)
    (s : CompletedSamplerState Par EK DK CT K RKey REnc)
    (z : (samplerFullSpec EK DK CT K RKey REnc).Range t × CompletedSamplerState Par EK DK CT K
    RKey REnc)
    (h : z ∈ support ((completedSamplerFullImpl t).run s)) : z.2.tape = s.tape := by
  cases t with
  | inl n =>
      simp only [completedSamplerFullImpl, StateT.run, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at h
      obtain ⟨answer, _, rfl⟩ := h
      rfl
  | inr t => exact completedSampler_tape_preserved t s z h

/-- An arbitrary adaptive completed-sampler program preserves the full tape. -/
theorem completedSamplerFull_run_tape_preserved
    {α : Type} (adv : OracleComp (samplerFullSpec EK DK CT K RKey REnc) α)
    (s : CompletedSamplerState Par EK DK CT K RKey REnc)
    (z : α × CompletedSamplerState Par EK DK CT K RKey REnc)
    (h : z ∈ support ((simulateQ completedSamplerFullImpl adv).run s)) :
    z.2.tape = s.tape :=
  simulateQ_run_preservesInv completedSamplerFullImpl (fun u => u.tape = s.tape)
    (fun t u hu v hv => (completedSamplerFull_tape_preserved t u v hv).trans hu)
    adv s rfl z h

/-- Read the fresh pair for encapsulation epoch `e`, when it is the next or following round. -/
def requestFresh (e : ℕ)
    : OracleComp (samplerFullSpec EK DK CT K RKey REnc) (Option ((EK × DK) × RKey)) := do
  let n : ℕ ← (samplerFullSpec EK DK CT K RKey REnc).query (.inr .position)
  if e = n + 1 then
    let fresh ← (samplerFullSpec EK DK CT K RKey REnc).query (.inr .current)
    pure (some fresh)
  else if e = n + 2 then
    (samplerFullSpec EK DK CT K RKey REnc).query (.inr .next)
  else
    pure none

/-- Read the encapsulation for epoch `e`, provided it is the next complete round. -/
def requestEncaps (e : ℕ)
    : OracleComp (samplerFullSpec EK DK CT K RKey REnc) (Option ((CT × K × DK) × REnc)) := do
  let n : ℕ ← (samplerFullSpec EK DK CT K RKey REnc).query (.inr .position)
  if e = n + 1 then (samplerFullSpec EK DK CT K RKey REnc).query (.inr .encaps) else pure none

end oppRkemCKA.rleakSampler
