/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Game
public import SecureMessaging.SCKA.OppRKEM.Correctness.Transcript.Perfect

/-!
# Perfect correctness of Opp-RKEM-CKA

If both RKEM errors are zero, every valid transcript from a possible initialization has
matching epoch keys. The game invariant then implies correctness for every adversary,
without a bound on the number of sends.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- Assume deterministic decapsulation, correct erasure codes, and zero RKEM agreement and
distribution errors. Then the Opp-RKEM-CKA correctness experiment succeeds with
probability one for every adversary. -/
theorem correctness_of_perfectRKEM
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym)) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] = 1 := by
  rw [correctnessExp_eq_bind_map]
  refine prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
  rw [mem_support_bind_iff] at hresult
  obtain ⟨ik, hik, hrun⟩ := hresult
  rw [support_map] at hrun
  obtain ⟨z, hz, rfl⟩ := hrun
  obtain ⟨T, h⟩ := simulateQ_gameInv rkem hDet ik ecEk ecCt hEk hCt leak adv z hz
  exact h.correct (h.valid.agrees_of_perfect hcorr hik)

end oppRkemCKA
