/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.Basic
public import SecureMessaging.SCKA.OppRKEM.Correctness.Perfect

/-!
# Opp-RKEM control under security queries

The security game extends the correctness game with challenges, corruptions and leaking
sends. With correct erasure codes, each query preserves `GameInv` for either challenge bit
(`securityImpl_preserves_gameInv`). Under perfect RKEM correctness, all correctness
assertions hold with probability one (`security_correct_probability_one`).
-/

@[expose] public section

namespace oppRkemCKA

open OracleComp OracleSpec

variable {Par EK DK CT K Sym : Type}

/-- Changing exposure bookkeeping preserves control consistency with the same transcript. -/
theorem ControlInv.with_security_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {T : Transcript EK DK CT K}
    {s : CorrectnessState Par EK DK CT K Sym}
    (h : ControlInv rkem hDet ik ecEk ecCt T s) (E C : Finset ℕ) :
    ControlInv rkem hDet ik ecEk ecCt T { s with exposed := E, challenged := C } := by
  cases h
  constructor <;> assumption

/-- Changing exposure bookkeeping preserves the existence of a supported transcript. -/
theorem GameInv.with_security_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym}
    {s : CorrectnessState Par EK DK CT K Sym}
    (h : GameInv rkem hDet ik ecEk ecCt s) (E C : Finset ℕ) :
    GameInv rkem hDet ik ecEk ecCt { s with exposed := E, challenged := C } := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, { hs with control := hs.control.with_security_bookkeeping E C }⟩

variable [DecidableEq K] [DecidableEq Sym] [SampleableType K]

/-- Every full-security query preserves the supported transcript invariant when both payload
erasure codes are correct. The conclusion holds for arbitrary exposure functions. -/
theorem securityImpl_preserves_gameInv
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (b : Bool)
    (vA vB : SCKAScheme.VulnerableEpochs (State Par EK DK CT Sym)
      (SendRand leak.KeygenRand leak.EncRand)) :
    QueryImpl.PreservesInv
      (SCKAScheme.sckaSecurityImpl b vA vB (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  have hp := gameInv_preserved rkem hDet ecEk ecCt leak ik hEk hCt
  exact SCKAScheme.securityImplOf_preservesInv_of_book _ _ _ _ _
    (GameInv rkem hDet ik ecEk ecCt)
    (fun _ E C h => h.with_security_bookkeeping E C)
    (sendRleak_forget .A rkem ecEk ecCt leak) (sendRleak_forget .B rkem ecEk ecCt leak)
    (SCKAScheme.challOf_recordsChallenges (fun _ => b))
    hp (fun _ => hp SCKAScheme.sckaCorrectnessSpec.OSendA)
    (fun _ => hp SCKAScheme.sckaCorrectnessSpec.OSendB)

/-- Every possible adaptive security execution retains a supported transcript, including
executions with randomness leakage, corruption, and repeated challenge attempts. -/
theorem simulateQ_security_gameInv
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (b : Bool) (adv : SecurityAdversary leak Sym)
    (z : Bool × CorrectnessState Par EK DK CT K Sym)
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (SCKAScheme.initGameState (initA ik) (initB ik)))) :
    GameInv rkem hDet ik ecEk ecCt z.2 :=
  simulateQ_run_preservesInv _ _
    (securityImpl_preserves_gameInv rkem hDet ik ecEk ecCt hEk hCt leak b exposure exposure)
    adv _ ⟨_, samplerGameInv_initial rkem hDet ik ecEk ecCt 1⟩ z hz

/-! ## Perfect correctness in the security game -/

/-- Perfect RKEM correctness makes the correctness flag true after every possible execution
of the security adversary, starting from any possible initialization. -/
theorem security_correct_on_support_of_perfect
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (b : Bool) (adv : SecurityAdversary leak Sym)
    (ik : InitKey Par EK DK) (hik : ik ∈ support (initKeyGen rkem))
    (z : Bool × CorrectnessState Par EK DK CT K Sym)
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (SCKAScheme.initGameState (initA ik) (initB ik)))) :
    z.2.correct = true := by
  obtain ⟨_, hT⟩ := simulateQ_security_gameInv rkem hDet ik ecEk ecCt hEk hCt leak b adv z hz
  exact hT.control.correct (hT.control.valid.agrees_of_perfect hcorr hik)

/-- Randomized initialization followed by a full security execution returns a state satisfying
all correctness assertions with probability one under perfect RKEM correctness. -/
theorem security_correct_probability_one
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp 0 0)
    (b : Bool) (adv : SecurityAdversary leak Sym) :
    Pr{let x ← (do
      let ik ← initKeyGen rkem
      let z ← (simulateQ
        (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
          adv).run (SCKAScheme.initGameState (initA ik) (initB ik))
      pure z.2.correct)}[x = true] = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro value hvalue
  rw [mem_support_bind_iff] at hvalue
  obtain ⟨ik, hik, hvalue⟩ := hvalue
  rw [mem_support_bind_iff] at hvalue
  obtain ⟨z, hz, hvalue⟩ := hvalue
  rw [mem_support_pure_iff] at hvalue
  subst value
  exact security_correct_on_support_of_perfect rkem hDet ecEk ecCt hEk hCt leak hcorr
    b adv ik hik z hz

end oppRkemCKA
