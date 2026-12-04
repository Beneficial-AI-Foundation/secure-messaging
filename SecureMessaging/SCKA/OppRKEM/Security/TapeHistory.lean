/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.ChallengeSampling

/-!
# Preservation of the complete sampled tape

The completed sampler moves round records from its suffix to its history without changing
their concatenation. Its public parameter, bootstrap pair, and lookahead pair are also fixed.
Every security query preserves this complete tape, including queries on simulated tapes and
queries in which the selected challenge key is supplied in advance.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- Recover the complete tape by concatenating the consumed history and unconsumed suffix. -/
def completedTape (c : CompletedSamplerState Par EK DK CT K RKey REnc) :
    ChainTapeRleak Par EK DK CT K RKey REnc :=
  ⟨c.1.par, c.1.initial, c.1.history ++ c.2.1, c.2.2⟩

/-- Turning a full tape into an initialized sampler retains exactly that tape. -/
@[simp] theorem completedTape_fromTape
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (q : ℕ) :
    completedTape (completedFromTape tape q) = tape := by
  simp [completedTape, completedFromTape, initialSamplerState]

/-- A primitive request changes no field of the complete sampled tape. -/
theorem completedSampler_tape_eq (query : SamplerQuery)
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (w : (samplerSpec EK DK CT K RKey REnc).Range query ×
      CompletedSamplerState Par EK DK CT K RKey REnc)
    (hw : w ∈ support ((completedSamplerImpl query).run c)) :
    completedTape w.2 = completedTape c := by
  cases query with
  | position =>
    simp only [completedSamplerImpl, StateT.run, mem_support_pure_iff] at hw
    subst w
    rfl
  | current =>
    simp only [completedSamplerImpl, StateT.run, mem_support_pure_iff] at hw
    subst w
    rfl
  | next =>
    simp only [completedSamplerImpl, StateT.run] at hw
    split_ifs at hw <;> simp only [mem_support_pure_iff] at hw <;> subst w <;> rfl
  | encaps =>
    rcases c with ⟨s, rounds, lookahead⟩
    by_cases hz : s.remaining = 0
    · simp only [completedSamplerImpl, StateT.run, hz, ite_true, mem_support_pure_iff] at hw
      subst w
      rfl
    · cases hs : s.current <;> cases rounds <;>
        simp only [completedSamplerImpl, StateT.run, hz, ite_false, hs,
          mem_support_pure_iff] at hw <;> subst w
      all_goals simp [completedTape, SamplerState.advance, List.append_assoc]

/-- Ambient random queries and primitive requests preserve every fixed complete tape. -/
theorem completedSamplerFull_preserves_tape
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) :
    QueryImpl.PreservesInv
      (completedSamplerFullImpl : QueryImpl (samplerFullSpec EK DK CT K RKey REnc)
        (StateT (CompletedSamplerState Par EK DK CT K RKey REnc) ProbComp))
      (fun c => completedTape c = tape) := by
  intro query c hc w hw
  cases query with
  | inl n =>
    change w ∈ support ((fun a => (a, c)) <$> (unifSpec.query n : ProbComp _)) at hw
    rw [support_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact hc
  | inr query => exact (completedSampler_tape_eq query c w hw).trans hc

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Every completed-game query retains the entire sampled primitive tape. -/
theorem completedGame_preserves_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (completedGameImpl leak hDet ecEk ecCt b)
      (fun z => completedTape z.2 = tape) := by
  intro query z hz w hw
  rw [completedGameImpl_run, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact simulateQ_run_preservesInv completedSamplerFullImpl _
    (completedSamplerFull_preserves_tape tape)
    ((sampledSecurityImpl leak hDet ecEk ecCt b query).run z.1) z.2 hz v hv

/-- Recorded receives and all other security queries preserve the complete tape, without an
honest-tape or correctness assumption. -/
theorem recordedGame_preserves_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (b : Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (recordedGameImpl leak hDet ecEk ecCt b)
      (fun z => completedTape z.2 = tape) := by
  intro query z hz w hw
  rcases query with (((((query | u) | u) | e) | u) | u)
  · rcases query with ((((n | u) | u) | n) | n)
    · exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
    · simp only [recordedGameImpl, StateT.run, mem_support_pure_iff] at hw
      subst w
      exact hz
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw
  · cases u; exact completedGame_preserves_tape leak hDet ecEk ecCt b tape _ z hz w hw

/-- Every challenge mode preserves the complete sampled tape. -/
theorem recordedMode_preserves_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (mode : ℕ → Bool)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (recordedModeImpl leak hDet ecEk ecCt mode)
      (fun z => completedTape z.2 = tape) := by
  intro query z hz w hw
  exact recordedGame_preserves_tape leak hDet ecEk ecCt (challengeBit mode query)
    tape query z hz w hw

/-- Supplying a selected challenge key in advance also preserves the complete tape. -/
theorem fixedTarget_preserves_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand) :
    QueryImpl.PreservesInv (fixedTargetImpl leak hDet ecEk ecCt mode t key)
      (fun z => completedTape z.2 = tape) := by
  intro query z hz w hw
  by_cases hq : query = Sum.inl (Sum.inl (Sum.inr t))
  · subst query
    simp only [fixedTargetImpl, StateT.run] at hw
    subst w
    exact hz
  · rw [fixedTarget_query_eq_of_ne leak hDet ecEk ecCt mode t key query hq] at hw
    exact recordedMode_preserves_tape leak hDet ecEk ecCt _ tape query z hz w hw

/-- An arbitrary adaptive execution on an initialized tape retains that exact tape. -/
theorem recordedMode_run_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (mode : ℕ → Bool)
    (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (recordedModeImpl leak hDet ecEk ecCt mode) adv).run
      (recordedTapeState tape))) : completedTape w.2.2 = tape := by
  exact simulateQ_run_preservesInv _ _
    (recordedMode_preserves_tape leak hDet ecEk ecCt mode tape) adv (recordedTapeState tape)
    (by simp [recordedTapeState]) w hw

/-- The same complete-tape invariant holds when a selected challenge key is supplied in
advance. In particular, adaptive choices based on that key cannot replace candidate rounds. -/
theorem fixedTarget_run_tape {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (t : ℕ) (key : K) (adv : SecurityAdversary leak Sym)
    (tape : ChainTapeRleak Par EK DK CT K leak.KeygenRand leak.EncRand)
    (w : Bool × CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand)
    (hw : w ∈ support ((simulateQ (fixedTargetImpl leak hDet ecEk ecCt mode t key) adv).run
      (recordedTapeState tape))) : completedTape w.2.2 = tape := by
  exact simulateQ_run_preservesInv _ _
    (fixedTarget_preserves_tape leak hDet ecEk ecCt mode t key tape) adv (recordedTapeState tape)
    (by simp [recordedTapeState]) w hw

omit [DecidableEq K] [DecidableEq Sym] [SampleableType K] in
/-- The consumed prefix cannot be longer than the complete tape it belongs to. -/
theorem history_length_le_of_completedTape
    (c : CompletedSamplerState Par EK DK CT K RKey REnc)
    (tape : ChainTapeRleak Par EK DK CT K RKey REnc) (h : completedTape c = tape) :
    c.1.history.length ≤ tape.rounds.length := by
  have hl := congrArg (fun x => x.rounds.length) h
  simp only [completedTape, List.length_append] at hl
  omega

end oppRkemCKA.rleakSampler
