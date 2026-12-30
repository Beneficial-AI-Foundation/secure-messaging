/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.Sampler
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Completing the chain of RKEM rounds

Complete the sampler's history to the prescribed number of rounds, reusing any fresh pairs
already sampled. Each query preserves the distribution of this completed chain, even if its
answer determines which query comes next. A disagreement in the history persists in every
completion, so the fixed-length chain bound also applies to the adaptive execution.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal RKEMScheme

namespace oppRkemCKA

variable {Par EK DK CT K : Type} (rkem : RKEMScheme ProbComp Par EK DK CT K)

/-- Sample the remaining rounds, using the two pending pairs when available. -/
def completeTail (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) : ℕ → ProbComp (List (ChainRound EK DK CT K))
  | 0 => pure []
  | q + 1 => do
      let fresh ← pendingFresh rkem role par current
      let round ← roundWithFresh rkem role par peer fresh
      let tail ← completeTail role.other par round.updated next none q
      pure (round :: tail)

/-- Sampling the current pair in advance leaves the suffix distribution unchanged. -/
private theorem completeTail_current (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) (q : ℕ) :
    (do
      let fresh ← pendingFresh rkem role par current
      completeTail rkem role par peer (some fresh) next q) =ᵈ
        completeTail rkem role par peer current next q := by
  cases q with
  | zero => exact EvalDistEq.bind_const _ _
  | succ q => simp [completeTail, pendingFresh]

/-- The following sender's fresh pair is independent of the current round. -/
private theorem completeTail_next (role : ChainRole) (par : Par) (peer : EK × DK)
    (current next : Option (EK × DK)) (q : ℕ) :
    (do
      let fresh ← pendingFresh rkem role.other par next
      completeTail rkem role par peer current (some fresh) (q + 1)) =ᵈ
        completeTail rkem role par peer current next (q + 1) := by
  simp only [completeTail]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun fresh => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun round => ?_
  simpa only [bind_assoc] using
    (completeTail_current rkem role.other par round.updated next none q).bind_left
      (fun tail => pure (round :: tail))

/-- The completed chain starts with all the rounds already sampled. -/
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
private theorem completeTail_empty (role : ChainRole) (par : Par) (peer : EK × DK) (q : ℕ) :
    completeTail rkem role par peer none none q = chain rkem role par peer q := by
  induction q generalizing role peer with
  | zero => rfl
  | succ q ih =>
    simp only [completeTail, pendingFresh, chain, chainRound_eq_roundWithFresh, bind_assoc, ih]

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

end oppRkemCKA
