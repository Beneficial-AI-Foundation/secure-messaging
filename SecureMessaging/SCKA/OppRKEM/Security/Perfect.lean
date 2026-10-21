/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Invariant
import SecureMessaging.SCKA.OppRKEM.Correctness.TranscriptPerfect

/-!
# Agreement during the full Opp-RKEM security game

Under strengthened `(0, 0)` RKEM correctness and correct erasure codes, every possible
execution of the full security game satisfies the correctness assertions. This includes
adaptive randomness leakage, corruption, and challenge queries.
-/

namespace oppRkemCKA

open OracleComp

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Perfect RKEM correctness makes the correctness flag true after every possible execution
of the security adversary, starting from any possible initialization. -/
theorem security_correct_on_support_of_perfect
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (b : Bool) (adv : SecurityAdversary leak Sym)
    (ik : InitKey Par EK DK) (hik : ik ∈ support (initKeyGen rkem))
    (z : Bool × SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym))
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (SCKAScheme.initGameState (initialState .A ik) (initialState .B ik)))) :
    z.2.correct = true := by
  obtain ⟨T, hT⟩ := simulateQ_security_gameInv rkem hDet ik ecEk ecCt hEk hCt leak b adv z hz
  exact hT.correct (hT.valid.agrees_of_perfect hcorr hik)

/-- Randomized initialization followed by a full security execution returns a state satisfying
all correctness assertions with probability one under perfect RKEM correctness. -/
theorem security_correct_probability_one
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (b : Bool) (adv : SecurityAdversary leak Sym) :
    Pr[= true | do
      let ik ← initKeyGen rkem
      let z ← (simulateQ
        (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
          adv).run (SCKAScheme.initGameState (initialState .A ik) (initialState .B ik))
      pure z.2.correct] = 1 := by
  apply (probOutput_eq_one_iff_forall _ _).mpr
  constructor
  · exact probFailure_eq_zero
  · intro value hvalue
    rw [mem_support_bind_iff] at hvalue
    obtain ⟨ik, hik, hvalue⟩ := hvalue
    rw [mem_support_bind_iff] at hvalue
    obtain ⟨z, hz, hvalue⟩ := hvalue
    rw [mem_support_pure_iff] at hvalue
    subst value
    exact security_correct_on_support_of_perfect rkem hDet ecEk ecCt hEk hCt leak hcorr
      b adv ik hik z hz

end oppRkemCKA
