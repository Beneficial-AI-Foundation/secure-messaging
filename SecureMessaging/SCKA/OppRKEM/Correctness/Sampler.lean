/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.RKEM.Correctness.Chain
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Sampling RKEM rounds on demand

## Definitions

* For a chain of `q` RKEM rounds, the sampler state (`SamplerState`) records the `n` completed
  rounds and any fresh key pairs already sampled for rounds `n + 1` and `n + 2`.
* The randomized oracle `samplerImpl` supplies fresh pairs on request and records one round
  per successful encapsulation.
* The randomized algorithm `completeHistory` samples the remaining `q - n` rounds, reusing
  any pending pairs, and returns the full chain.

## Results

* For a fixed public parameter and initial receiver pair, completing the initial state
  samples `q` RKEM rounds with A sending first (`completeHistory_initial`).
* Adaptive sampler queries preserve the distribution of the completed chain
  (`completeHistory_run`).
* Any key disagreement in the recorded rounds persists in every completion
  (`completeHistory_bad`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type}

/-- Reuse an existing fresh pair, or sample it if it has not yet been generated. -/
def pendingFresh (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) (par : Par) (pending : Option (EK × DK)) : ProbComp (EK × DK) :=
  match pending with
  | none => role.keygen rkem par
  | some fresh => pure fresh

/-- State of the RKEM sampler, including the completed rounds and up to two pending pairs. -/
structure SamplerState (Par EK DK CT K : Type) where
  /-- Public parameter. -/
  par : Par
  /-- Initial updated receiver pair. -/
  initial : EK × DK
  /-- Completed round records. -/
  history : List (ChainRound EK DK CT K)
  /-- Sender of the next complete round. -/
  role : Role
  /-- Updated receiver pair for the next complete round. -/
  peer : EK × DK
  /-- Number of complete rounds still available. -/
  remaining : ℕ
  /-- Next sender's fresh pair, if already sampled. -/
  current : Option (EK × DK)
  /-- Following sender's fresh pair, if already sampled. -/
  next : Option (EK × DK)

/-- Advance the partial chain after completing its next round. -/
def SamplerState.advance (s : SamplerState Par EK DK CT K) (round : ChainRound EK DK CT K) :
    SamplerState Par EK DK CT K :=
  { s with
    history := s.history ++ [round]
    role := s.role.peer
    peer := round.updated
    remaining := s.remaining - 1
    current := s.next
    next := none }

/-- Empty online sampler with `q` complete rounds available. -/
def initialSamplerState (par : Par) (peer : EK × DK) (q : ℕ) : SamplerState Par EK DK CT K :=
  ⟨par, peer, [], .A, peer, q, none, none⟩

/-- Boolean test for key disagreement in any completed round of the sampler state `s`. -/
def SamplerState.bad [DecidableEq K] (s : SamplerState Par EK DK CT K) : Bool :=
  s.history.any ChainRound.bad

/-- Sampler queries for the number of completed rounds, either fresh pair or an encapsulation. -/
inductive SamplerQuery where
  | position
  | current
  | next
  | encaps

/-- The response type for each sampler query. -/
abbrev samplerSpec (EK DK CT K : Type) : OracleSpec SamplerQuery
  | .position => ℕ
  | .current => EK × DK
  | .next => Option (EK × DK)
  | .encaps => Option (CT × K × DK)

/-- Stateful randomized oracle that samples fresh pairs on demand and completes rounds in order. -/
@[simps]
def samplerImpl (rkem : RKEMScheme ProbComp Par EK DK CT K) :
    QueryImpl (samplerSpec EK DK CT K) (StateT (SamplerState Par EK DK CT K) ProbComp) :=
  .mk fun
  | .position => fun s => pure (s.history.length, s)
  | .current => fun s => do
      let fresh ← pendingFresh rkem s.role s.par s.current
      pure (fresh, { s with current := some fresh })
  | .next => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let fresh ← pendingFresh rkem s.role.peer s.par s.next
      pure (some fresh, { s with next := some fresh })
  | .encaps => fun s => do
      if s.remaining = 0 then pure (none, s) else
      let some fresh := s.current | pure (none, s)
      let round ← roundWithFresh rkem s.role s.par s.peer fresh
      pure (some (round.ciphertext, round.senderKey, round.updated.2), s.advance round)

/-- Oracle procedure requesting the fresh pair for encapsulation epoch `e` if it is one
of the next two rounds. -/
def requestFresh (e : ℕ) : OracleComp (samplerSpec EK DK CT K) (Option (EK × DK)) := do
  let n : ℕ ← (samplerSpec EK DK CT K).query .position
  if e = n + 1 then
    let fresh ← (samplerSpec EK DK CT K).query .current
    pure (some fresh)
  else if e = n + 2 then
    (samplerSpec EK DK CT K).query .next
  else
    pure none

/-- Oracle procedure requesting an encapsulation for epoch `e` if it is the next round. -/
def requestEncaps (e : ℕ) : OracleComp (samplerSpec EK DK CT K) (Option (CT × K × DK)) := do
  let n : ℕ ← (samplerSpec EK DK CT K).query .position
  if e = n + 1 then (samplerSpec EK DK CT K).query .encaps else pure none

/-! ## Indexed requests

These equations expose the distributions sampled by an indexed request for the next round or
the following one. -/

/-- A current-epoch request uses the sampler's current fresh-pair slot. -/
theorem requestFresh_run_current (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) :
    (simulateQ (samplerImpl rkem) (requestFresh (s.history.length + 1))).run s = (do
      let fresh ← pendingFresh rkem s.role s.par s.current
      pure (some fresh, { s with current := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [QueryImpl.mk_apply, samplerImpl, simulateQ_pure, StateT.run,
    Nat.add_right_cancel_iff, bind_pure_comp, simulateQ_ite, simulateQ_map,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pure_bind, ite_true]
  change StateT.run (StateT.map (σ := SamplerState Par EK DK CT K) (m := ProbComp)
    some (fun u => (fun fresh => (fresh, { u with current := some fresh })) <$>
      pendingFresh rkem u.role u.par u.current)) s = _
  simp [StateT.map, StateT.run, map_eq_bind_pure_comp]

/-- A following-epoch request uses the sampler's second fresh-pair slot. -/
theorem requestFresh_run_next (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) (h : s.remaining ≠ 0) :
    (simulateQ (samplerImpl rkem) (requestFresh (s.history.length + 2))).run s = (do
      let fresh ← pendingFresh rkem s.role.peer s.par s.next
      pure (some fresh, { s with next := some fresh })) := by
  simp only [requestFresh, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerImpl, simulateQ_pure, StateT.run, h]

/-- A current encapsulation request completes exactly the sampler's next round. -/
theorem requestEncaps_run_current (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (s : SamplerState Par EK DK CT K) (fresh : EK × DK)
    (h : s.remaining ≠ 0) (hfresh : s.current = some fresh) :
    (simulateQ (samplerImpl rkem) (requestEncaps (s.history.length + 1))).run s = (do
      let round ← roundWithFresh rkem s.role s.par s.peer fresh
      pure (some (round.ciphertext, round.senderKey, round.updated.2), s.advance round)) := by
  simp only [requestEncaps, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp [samplerImpl, simulateQ_pure, StateT.run, h, hfresh]

/-- Forgetting the receiver's round record recovers the ordinary encapsulation computation. -/
theorem roundWithFresh_encaps_marginal (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (role : Role) (par : Par) (peer fresh : EK × DK) :
    (fun round : ChainRound EK DK CT K =>
      (round.ciphertext, round.senderKey, round.updated.2)) <$>
        roundWithFresh rkem role par peer fresh =ᵈ
      role.encaps rkem par peer.1 fresh.2 := by
  simp only [roundWithFresh, map_bind, map_pure]
  refine (EvalDistEq.bind_right _ fun enc => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  simp

/-- With deterministic decapsulation, a sampled round records the receiver's fixed output. -/
theorem roundWithFresh_eq_deterministic (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (role : Role) (par : Par) (peer fresh : EK × DK) :
    roundWithFresh rkem role par peer fresh = (do
      let enc ← role.encaps rkem par peer.1 fresh.2
      let dec := role.peer.decaps rkem hDet par peer.2 enc.1 fresh.1
      pure ⟨fresh, enc.1, enc.2.1, dec.1, (dec.2, enc.2.2)⟩) := by
  simp [roundWithFresh, Role.decapsM_eq _ rkem hDet]

/-- A sampled round uses a supported encapsulation and records its deterministic receiver. -/
theorem roundWithFresh_support (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (role : Role) (par : Par) (peer fresh : EK × DK)
    (round : ChainRound EK DK CT K)
    (h : round ∈ support (roundWithFresh rkem role par peer fresh)) :
    round.fresh = fresh ∧
      (round.ciphertext, round.senderKey, round.updated.2) ∈
        support (role.encaps rkem par peer.1 fresh.2) ∧
      role.peer.decaps rkem hDet par peer.2 round.ciphertext fresh.1 =
        (round.receiverKey, round.updated.1) := by
  rw [roundWithFresh_eq_deterministic rkem hDet role par peer fresh] at h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  exact ⟨rfl, henc, rfl⟩

/-! ## Completing the chain -/

section Completion

variable (rkem : RKEMScheme ProbComp Par EK DK CT K)

/-- Sample the remaining rounds, using the two pending pairs when available. -/
def completeTail (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) : ℕ → ProbComp (List (ChainRound EK DK CT K))
  | 0 => pure []
  | q + 1 => do
      let fresh ← pendingFresh rkem role par current
      let round ← roundWithFresh rkem role par peer fresh
      let tail ← completeTail role.peer par round.updated next none q
      pure (round :: tail)

/-- Sampling the current pair in advance leaves the suffix distribution unchanged. -/
private theorem completeTail_current (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) (q : ℕ) :
    (do
      let fresh ← pendingFresh rkem role par current
      completeTail rkem role par peer (some fresh) next q) =ᵈ
        completeTail rkem role par peer current next q := by
  cases q with
  | zero => exact EvalDistEq.bind_const _ _
  | succ q => simp [completeTail, pendingFresh]

/-- The following sender's fresh pair is independent of the current round. -/
private theorem completeTail_next (role : Role) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) (q : ℕ) :
    (do
      let fresh ← pendingFresh rkem role.peer par next
      completeTail rkem role par peer current (some fresh) (q + 1)) =ᵈ
        completeTail rkem role par peer current next (q + 1) := by
  simp only [completeTail]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun fresh => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun round => ?_
  simpa only [bind_assoc] using
    (completeTail_current rkem role.peer par round.updated next none q).bind_left
      (fun tail => pure (round :: tail))

/-- Randomized algorithm that appends the remaining rounds to the history in sampler state `s`. -/
def completeHistory (s : SamplerState Par EK DK CT K) :
    ProbComp (List (ChainRound EK DK CT K)) := do
  let tail ← completeTail rkem s.role s.par s.peer s.current s.next s.remaining
  return s.history ++ tail

/-- A single query preserves the distribution of the completed chain. -/
private theorem completeHistory_query (t : (samplerSpec EK DK CT K).Domain)
    (s : SamplerState Par EK DK CT K) :
    ((samplerImpl rkem t).run s >>= fun z => completeHistory rkem z.2) =ᵈ
      completeHistory rkem s := by
  cases t with
  | position => simp [samplerImpl, StateT.run]
  | current =>
    simp only [samplerImpl, QueryImpl.mk_apply, StateT.run, bind_assoc,
      pure_bind, completeHistory]
    simpa only [bind_assoc] using
      (completeTail_current rkem s.role s.par s.peer s.current s.next s.remaining).bind_left
        (fun tail => pure (s.history ++ tail))
  | next =>
    cases h : s.remaining with
    | zero => simp [samplerImpl, StateT.run, h]
    | succ q =>
      simp only [samplerImpl, QueryImpl.mk_apply, StateT.run, h,
        Nat.succ_ne_zero, ↓reduceIte, bind_assoc, pure_bind, completeHistory]
      simpa only [bind_assoc] using
        (completeTail_next rkem s.role s.par s.peer s.current s.next q).bind_left
          (fun tail => pure (s.history ++ tail))
  | encaps =>
    cases h : s.remaining with
    | zero => simp [samplerImpl, StateT.run, h]
    | succ q =>
      cases hf : s.current with
      | none => simp [samplerImpl, StateT.run, h, hf]
      | some fresh =>
        simp only [samplerImpl, QueryImpl.mk_apply, StateT.run, h, hf,
          Nat.succ_ne_zero, ↓reduceIte, bind_assoc, pure_bind, completeHistory, completeTail,
          pendingFresh, SamplerState.advance, Nat.add_sub_cancel, List.append_assoc,
          List.cons_append, List.nil_append, EvalDistEq.refl]

/-- The same distributional invariant holds after any adaptive sequence of queries. -/
theorem completeHistory_run {α : Type} (adv : OracleComp (samplerSpec EK DK CT K) α)
    (s : SamplerState Par EK DK CT K) :
    ((simulateQ (samplerImpl rkem) adv).run s >>= fun z => completeHistory rkem z.2) =ᵈ
      completeHistory rkem s := by
  induction adv using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine EvalDistEq.trans ?_ (completeHistory_query rkem t s)
    exact EvalDistEq.bind_right _ fun z => ih z.1 z.2

/-- Without pending pairs, completion samples an ordinary RKEM chain. -/
private theorem completeTail_empty (role : Role) (par : Par) (peer : EK × DK) (q : ℕ) :
    completeTail rkem role par peer none none q = chain rkem role par peer q := by
  induction q generalizing role peer with
  | zero => rfl
  | succ q ih =>
    simp only [completeTail, pendingFresh, chain, chainRound, bind_assoc, ih]

/-- Completing the initial state gives the chain starting with A as sender. -/
theorem completeHistory_initial (par : Par) (peer : EK × DK) (q : ℕ) :
    completeHistory rkem (initialSamplerState par peer q) = chain rkem .A par peer q := by
  simp [completeHistory, initialSamplerState, completeTail_empty]

/-- Every disagreement in the history persists in every completion. -/
theorem completeHistory_bad [DecidableEq K] (s : SamplerState Par EK DK CT K)
    (h : s.bad = true) :
    Pr{let rounds ← completeHistory rkem s}[rounds.any ChainRound.bad = true] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun rounds hr => ?_
  rw [completeHistory, mem_support_bind_iff] at hr
  obtain ⟨tail, _, heq⟩ := hr
  rw [mem_support_pure_iff] at heq
  change s.history.any ChainRound.bad = true at h
  rw [heq, List.any_append, h, Bool.true_or]

end Completion

end oppRkemCKA
