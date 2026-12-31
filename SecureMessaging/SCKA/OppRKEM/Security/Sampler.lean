/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import SecureMessaging.RKEM.Security.Chain
public import SecureMessaging.SCKA.OppRKEM.Construction
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Sampling RKEM rounds with randomness leakage

This module defines two implementations of the same RKEM queries.

* `samplerImpl` samples fresh pairs and encapsulations on request. After `n` rounds it
  retains the rounds, their coins and any pairs and coins sampled for rounds `n + 1`
  and `n + 2`.
* `completedSamplerImpl` reads the answers from a tape of RKEM rounds and one final
  fresh pair, each with its coins.

For any adaptive sequence of queries, sampling the rest of the tape before or after
the queries gives the same joint distribution of the result and completed state
(`samplerFull_completion`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K RKey REnc : Type}
  {rkem : RKEMScheme ProbComp Par EK DK CT K} (leak : rkem.RandLeak)

/-- Reuse an existing fresh pair, or sample it if it has not yet been generated. -/
def pendingFresh
    (role : Role) (par : Par) (pending : Option ((EK × DK) × leak.KeygenRand))
    : ProbComp ((EK × DK) × leak.KeygenRand) :=
  match pending with
  | none => role.keygenRleak leak par
  | some fresh => pure fresh

/-- Remaining RKEM rounds and the final fresh pair with its coins. -/
abbrev Suffix (EK DK CT K RKey REnc : Type) :=
  List (ChainRoundRleak EK DK CT K RKey REnc) × ((EK × DK) × RKey)

/-- Sample the remaining rounds and one final fresh pair, reusing any pending pairs. -/
def completeTail
    (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) : ℕ →
      ProbComp (Suffix EK DK CT K leak.KeygenRand leak.EncRand)
  | 0 => do
      let fresh ← pendingFresh leak role par current
      pure ([], fresh)
  | q + 1 => do
      let fresh ← pendingFresh leak role par current
      let round ← roundWithFreshRleak leak role par peer fresh
      let tail ← completeTail role.peer par round.updated next none q
      pure (round :: tail.1, tail.2)

/-- The first draw in a completion is the next sender's missing key pair. -/
private theorem completeTail_sample_current
    (role : Role) (par : Par) (peer : EK × DK)
    (next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer none next q = (do
      let fresh ← role.keygenRleak leak par
      completeTail leak role par peer (some fresh) next q) := by
  cases q <;> simp [completeTail, pendingFresh]

/-- A fresh pair for the following sender may be sampled before the current round. -/
private theorem completeTail_sample_next
    (role : Role) (par : Par)
    (peer : EK × DK) (current : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current none (q + 1) =ᵈ
      (do
        let fresh ← role.peer.keygenRleak leak par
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
    (roundWithFreshRleak leak role par peer)]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [bind_assoc, EvalDistEq.refl]

/-- First unused key pair and its coins, or the final pair and its coins if no rounds remain. -/
def suffixFresh (suffix : Suffix EK DK CT K RKey REnc) : (EK × DK) × RKey :=
  match suffix.1 with
  | [] => suffix.2
  | round :: _ => (round.fresh, round.keygenRand)

/-- First unused key pair and its coins after skipping one round. -/
def suffixNextFresh (suffix : Suffix EK DK CT K RKey REnc) : (EK × DK) × RKey :=
  suffixFresh (suffix.1.drop 1, suffix.2)

/-- A complete round retains its supplied fresh pair. -/
private theorem roundWithFresh_fresh
    (role : Role) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (round : ChainRoundRleak EK DK CT K leak.KeygenRand leak.EncRand)
    (h : round ∈ support (roundWithFreshRleak leak role par peer fresh))
    : (round.fresh, round.keygenRand) = fresh := by
  simp only [roundWithFreshRleak, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨enc, _, dec, _, rfl⟩ := h
  rfl

/-- Completion preserves the already sampled current pair. -/
private theorem completeTail_current
    (role : Role) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ)
    (suffix : Suffix EK DK CT K leak.KeygenRand leak.EncRand)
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
private theorem completeTail_next
    (role : Role) (par : Par) (peer : EK × DK) (fresh : (EK × DK) × leak.KeygenRand)
    (current : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ)
    (suffix : Suffix EK DK CT K leak.KeygenRand leak.EncRand)
    (h : suffix ∈ support (completeTail leak role par peer current (some fresh) (q + 1))) :
    suffixNextFresh suffix = fresh := by
  simp only [completeTail, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨first, _, round, _, tail, ht, rfl⟩ := h
  exact completeTail_current leak role.peer par round.updated fresh none q tail ht

/-! ## Online and completed samplers -/

/-- A partial chain with two pending fresh pairs and a bound on its remaining rounds. -/
structure SamplerState (Par EK DK CT K RKey REnc : Type) where
  /-- Public parameter. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Completed round records. -/
  history : List (ChainRoundRleak EK DK CT K RKey REnc)
  /-- Sender of the next complete round. -/
  role : Role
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
    role := s.role.peer
    peer := round.updated
    remaining := s.remaining - 1
    current := s.next
    next := none }

/-- A partial chain paired with a sampled completion of its remaining suffix. -/
abbrev CompletedSamplerState (Par EK DK CT K RKey REnc : Type) :=
  SamplerState Par EK DK CT K RKey REnc × Suffix EK DK CT K RKey REnc

/-- Sample the unobserved suffix of a partial chain. -/
def completeSampler
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand)
    : ProbComp (CompletedSamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let suffix ← completeTail leak s.role s.par s.peer s.current s.next s.remaining
  pure (s, suffix)

/-- The tape joining the recorded rounds to the sampled suffix. -/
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
@[simps -isSimp]
def samplerImpl :
    QueryImpl (samplerSpec EK DK CT K leak.KeygenRand leak.EncRand)
    (StateT (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) ProbComp) :=
  .mk fun
  | .position => fun s => pure (s.history.length, s)
  | .current => fun s => do
      let fresh ← pendingFresh leak s.role s.par s.current
      pure (fresh, { s with current := some fresh })
  | .next => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let fresh ← pendingFresh leak s.role.peer s.par s.next
      pure (some fresh, { s with next := some fresh })
  | .encaps => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let some fresh := s.current | pure (none, s)
      let round ← roundWithFreshRleak leak s.role s.par s.peer fresh
      pure (some ((round.ciphertext, round.senderKey, round.updated.2), round.encapsRand),
        s.advance round)

/-- The same primitive responses read from a completed suffix. -/
@[simps -isSimp]
def completedSamplerImpl : QueryImpl (samplerSpec EK DK CT K RKey REnc)
    (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp) :=
  .mk fun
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

/-- Completion reuses the next sender's pair if present. -/
private theorem completeTail_pending_current
    (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current next q = (do
      let fresh ← pendingFresh leak role par current
      completeTail leak role par peer (some fresh) next q) := by
  cases current with
  | none => exact completeTail_sample_current leak role par peer next q
  | some fresh => simp [pendingFresh]

/-- Reading the following sender's pair first preserves the distribution of the suffix. -/
private theorem completeTail_pending_next
    (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option ((EK × DK) × leak.KeygenRand)) (q : ℕ) :
    completeTail leak role par peer current next (q + 1) =ᵈ
      (do
        let fresh ← pendingFresh leak role.peer par next
        completeTail leak role par peer current (some fresh) (q + 1)) := by
  cases next with
  | none => exact completeTail_sample_next leak role par peer current q
  | some fresh => simp [pendingFresh]

/-- One primitive query has the same joint answer and completed state whether completion
occurs before or after the online sample. -/
private theorem sampler_completion_step
    (t : SamplerQuery) (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (completedSamplerImpl t).run tape) =ᵈ
      (do
        let z ← (samplerImpl leak t).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) := by
  cases t with
  | position => simp [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
    StateT.run]
  | current =>
      simp only [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
        StateT.run, bind_assoc, pure_bind]
      conv_lhs => arg 1; rw [completeTail_pending_current]
      simp only [bind_assoc]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun fresh _ => ?_
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun suffix hs => ?_
      rw [completeTail_current leak s.role s.par s.peer fresh s.next s.remaining suffix hs]
  | next =>
      cases hr : s.remaining with
      | zero => simp [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
        StateT.run, hr]
      | succ q =>
          simp only [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
            StateT.run,
            hr, Nat.succ_ne_zero, ↓reduceIte, bind_assoc, pure_bind]
          refine ((completeTail_pending_next leak _ _ _ _ _ _).bind_left _).trans ?_
          simp only [bind_assoc]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun fresh _ => ?_
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun suffix hs => ?_
          rw [completeTail_next leak s.role s.par s.peer fresh s.current q suffix hs]
  | encaps =>
      cases hr : s.remaining with
      | zero => simp [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
        StateT.run, hr]
      | succ q =>
          cases hf : s.current with
          | none => simp [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
            StateT.run, hr, hf]
          | some fresh =>
              simp [QueryImpl.mk_apply, completeSampler, completedSamplerImpl, samplerImpl,
                StateT.run, hr, hf,
                completeTail, pendingFresh, SamplerState.advance, bind_assoc]

/-- Without pending pairs, completion samples an RKEM chain and one final fresh pair. -/
private theorem completeTail_empty
    (role : Role) (par : Par) (peer : EK × DK) (q : ℕ) :
    completeTail leak role par peer none none q = (do
      let rounds ← chainRleak leak role par peer q
      let fresh ← (role.advance q).keygenRleak leak par
      pure (rounds, fresh)) := by
  induction q generalizing role peer with
  | zero => simp [completeTail, pendingFresh, chainRleak, Role.advance]
  | succ q ih =>
      simp only [completeTail, pendingFresh, chainRleak, chainRoundRleak,
        bind_assoc, pure_bind, Role.advance]
      refine bind_congr fun fresh => ?_
      refine bind_congr fun round => ?_
      rw [ih]
      simp only [bind_assoc, pure_bind]

/-- Empty online sampler with `q` complete rounds available. -/
def initialSamplerState (par : Par) (peer : EK × DK) (q : ℕ)
    : SamplerState Par EK DK CT K RKey REnc :=
  ⟨par, peer, [], .A, peer, q, none, none⟩

/-- Sample the parameter and B's updated pair for the bounded online sampler. -/
def initialSampler (q : ℕ) :
    ProbComp (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) := do
  let (par, peer) ← chainInitial rkem .A
  pure (initialSamplerState par peer q)

/-- The initial sampler completes to an RKEM tape of `q` rounds with A as first sender. -/
theorem initialSampler_complete_tape (q : ℕ) :
    (do
      let s ← initialSampler leak q
      let completed ← completeSampler leak s
      pure completed.tape) = chainTapeRleak leak .A q := by
  simp only [initialSampler, completeSampler, initialSamplerState, CompletedSamplerState.tape,
    chainTapeRleak, bind_assoc, pure_bind, List.nil_append, completeTail_empty]

/-- A query can move a round into the recorded history while preserving the full tape. -/
private theorem completedSampler_tape_preserved (t : SamplerQuery)
    (s : CompletedSamplerState Par EK DK CT K RKey REnc)
    (z : (samplerSpec EK DK CT K RKey REnc).Range t ×
      CompletedSamplerState Par EK DK CT K RKey REnc)
    (h : z ∈ support ((completedSamplerImpl t).run s)) : z.2.tape = s.tape := by
  cases s with
  | mk s suffix =>
      cases t with
      | position =>
          simp only [QueryImpl.mk_apply, completedSamplerImpl, StateT.run, support_pure,
            Set.mem_singleton_iff] at h
          subst z
          rfl
      | current =>
          simp only [QueryImpl.mk_apply, completedSamplerImpl, StateT.run, support_pure,
            Set.mem_singleton_iff] at h
          subst z
          rfl
      | next =>
          by_cases hr : s.remaining = 0 <;>
            simp only [QueryImpl.mk_apply, completedSamplerImpl, StateT.run, hr, ↓reduceIte,
              support_pure, Set.mem_singleton_iff] at h <;>
            subst z <;> rfl
      | encaps =>
          by_cases hr : s.remaining = 0
          · simp only [QueryImpl.mk_apply, completedSamplerImpl, StateT.run, hr, ↓reduceIte,
              support_pure, Set.mem_singleton_iff] at h
            subst z
            rfl
          · cases hf : s.current <;> cases hl : suffix.1 <;>
              simp only [QueryImpl.mk_apply, completedSamplerImpl, StateT.run, hr, ↓reduceIte,
                hf, hl,
                support_pure, Set.mem_singleton_iff] at h <;>
              subst z <;>
              simp [CompletedSamplerState.tape, SamplerState.advance, hl, List.append_assoc]

/-! ## Adaptive queries with uniform randomness -/

/-- Uniform randomness together with bounded RKEM sampling. -/
abbrev samplerFullSpec (EK DK CT K RKey REnc : Type) := unifSpec + samplerSpec EK DK CT K RKey REnc

/-- The online sampler also supplies the calling program's uniform randomness. -/
@[simps -isSimp]
def samplerFullImpl :
    QueryImpl (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand)
    (StateT (SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) ProbComp) :=
  .mk fun
  | .inl n => fun s => do
      let answer ← unifSpec.query n
      pure (answer, s)
  | .inr t => samplerImpl leak t

/-- The completed sampler also supplies the calling program's uniform randomness. -/
@[simps -isSimp]
def completedSamplerFullImpl : QueryImpl (samplerFullSpec EK DK CT K RKey REnc)
    (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp) :=
  .mk fun
  | .inl n => fun s => do
      let answer ← unifSpec.query n
      pure (answer, s)
  | .inr t => completedSamplerImpl t

/-- A sampler or uniform query commutes with sampling the remaining rounds. -/
private theorem samplerFull_completion_step
    (t : (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand).Domain)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (completedSamplerFullImpl t).run tape) =ᵈ
      (do
        let z ← (samplerFullImpl leak t).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) := by
  cases t with
  | inl n =>
      simp only [QueryImpl.mk_apply, samplerFullImpl, completedSamplerFullImpl, StateT.run,
        bind_assoc, pure_bind]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  | inr t => exact sampler_completion_step leak t s

/-- For any adaptive program, completing the tape before or after execution gives the same
joint distribution of the program output and completed sampler state. -/
theorem samplerFull_completion
    {α : Type} (adv : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do let tape ← completeSampler leak s; (simulateQ completedSamplerFullImpl adv).run tape) =ᵈ
      (do
        let z ← (simulateQ (samplerFullImpl leak) adv).run s
        let tape ← completeSampler leak z.2
        pure (z.1, tape)) :=
  EvalDistEq.of_evalDist_eq (simulateQ_intertwine_of_invariant (samplerFullImpl leak)
    completedSamplerFullImpl (completeSampler leak) (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun t s _ => (samplerFull_completion_step leak t s).symm) adv s trivial).symm

/-- Uniform and RKEM queries preserve the completed tape. -/
theorem completedSamplerFull_tape_preserved (t : (samplerFullSpec EK DK CT K RKey REnc).Domain)
    (s : CompletedSamplerState Par EK DK CT K RKey REnc)
    (z : (samplerFullSpec EK DK CT K RKey REnc).Range t ×
      CompletedSamplerState Par EK DK CT K RKey REnc)
    (h : z ∈ support ((completedSamplerFullImpl t).run s)) : z.2.tape = s.tape := by
  cases t with
  | inl n =>
      simp only [QueryImpl.mk_apply, completedSamplerFullImpl, StateT.run, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at h
      obtain ⟨answer, _, rfl⟩ := h
      rfl
  | inr t => exact completedSampler_tape_preserved t s z h

/-- Every adaptive sequence of queries preserves the completed tape. -/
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

/-! ## Initialization and replay -/

/-- Initialize the sampler with a given tape and a budget of `q` rounds. -/
def completedFromTape (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (q : ℕ) :
    CompletedSamplerState Par EK DK CT K RKey REnc :=
  (initialSamplerState tape.par tape.initial q, (tape.rounds, tape.lookahead))

/-- Sampling the initial state and its completion gives the same state distribution as
initializing from a tape of `q` rounds. -/
theorem initialCompletion_eq_chain (q : ℕ) :
    (initialSampler leak q >>= completeSampler leak) =
      (fun tape => completedFromTape tape q) <$> chainTapeRleak leak .A q := by
  simp [initialSampler, completeSampler, initialSamplerState, completeTail_empty,
    chainTapeRleak, completedFromTape, map_eq_bind_pure_comp, bind_assoc]

/-- Sampling the full tape in advance preserves the output distribution of any adaptive program. -/
theorem samplerFull_run'_completion {α : Type}
    (oa : OracleComp (samplerFullSpec EK DK CT K leak.KeygenRand leak.EncRand) α)
    (s : SamplerState Par EK DK CT K leak.KeygenRand leak.EncRand) :
    (do
      let c ← completeSampler leak s
      (simulateQ completedSamplerFullImpl oa).run' c) =ᵈ
      (simulateQ (samplerFullImpl leak) oa).run' s := by
  have h := EvalDistEq.map (samplerFull_completion leak oa s) Prod.fst
  simp only [map_bind, map_pure] at h
  refine h.trans ?_
  simp only [StateT.run', map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z _ => ?_
  simpa [completeSampler] using OracleComp.EvalDistEq.bind_const _ (pure z.1)

/-- The sampler starts with the public parameter and B's updated pair from `initKeyGen`. -/
theorem initialSampler_eq_initKeyGen (q : ℕ) :
    initialSampler leak q = (do
      let ik ← initKeyGen rkem
      pure (initialSamplerState ik.1 ik.2 q)) := by
  simp [initialSampler, initKeyGen, chainInitial, Role.keygenUpdated, Role.peer]

end oppRkemCKA.rleakSampler
