/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import SecureMessaging.SCKA.OppRKEM.Security.Basic
import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Game

/-!
# Opp-RKEM control under security queries

Challenges and corruptions change only the game's exposure bookkeeping. Leaking sends have
the same protocol-state marginal as ordinary sends. Consequently the full security game
retains the supported transcript invariant, independently of RKEM key agreement.
-/

namespace oppRkemCKA

open OracleComp OracleSpec

variable {Par EK DK CT K Sym : Type}

/-- Changing exposure bookkeeping preserves control consistency with the same transcript. -/
theorem ControlInv.with_security_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym} {T : Transcript EK DK CT K}
    {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)}
    (h : ControlInv rkem hDet ik ecEk ecCt T s) (E C : Finset ℕ) :
    ControlInv rkem hDet ik ecEk ecCt T { s with exposed := E, challenged := C } := by
  cases h
  constructor <;> assumption

/-- Changing exposure bookkeeping preserves the existence of a supported transcript. -/
theorem GameInv.with_security_bookkeeping
    {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
    {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
    {ecCt : ErasureCodePayload CT Sym}
    {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)}
    (h : GameInv rkem hDet ik ecEk ecCt s) (E C : Finset ℕ) :
    GameInv rkem hDet ik ecEk ecCt { s with exposed := E, challenged := C } := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.with_security_bookkeeping E C⟩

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
  intro t s hs z hz
  exact SCKAScheme.securityImplOf_preserves_at_of_book _ _ _ _ _
    (GameInv rkem hDet ik ecEk ecCt)
    (fun _ E C h => h.with_security_bookkeeping E C)
    (sendArleak_forget rkem ecEk ecCt leak) (sendBrleak_forget rkem ecEk ecCt leak) s hs
    (fun t => gameInv_preserved rkem hDet ik ecEk ecCt hEk hCt leak t s hs)
    (fun t => SCKAScheme.oracleChall_preservesInv b _
      (fun s C h => by simpa using h.with_security_bookkeeping s.exposed C) t s hs)
    (gameInv_oracleSendA rkem hDet ik ecEk ecCt leak () s hs)
    (gameInv_oracleSendB rkem hDet ik ecEk ecCt leak () s hs) t z hz

/-- Every possible adaptive security execution retains a supported transcript, including
executions with randomness leakage, corruption, and repeated challenge attempts. -/
theorem simulateQ_security_gameInv
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (b : Bool) (adv : SecurityAdversary leak Sym)
    (z : Bool × SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym))
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (SCKAScheme.initGameState (initialState .A ik) (initialState .B ik)))) :
    GameInv rkem hDet ik ecEk ecCt z.2 :=
  simulateQ_run_preservesInv _ _
    (securityImpl_preserves_gameInv rkem hDet ik ecEk ecCt hEk hCt leak b exposure exposure)
    adv _ (gameInv_initial rkem hDet ik ecEk ecCt) z hz

end oppRkemCKA
