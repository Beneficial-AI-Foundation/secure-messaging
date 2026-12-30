/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameRecv
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameSend
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendStep
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.SendTotal

/-!
# Opp-RKEM oracle preservation

Every correctness-game query preserves the supported transcript invariant. This control result
requires deterministic decapsulation and correct payload erasure codes, but does not assume
RKEM key agreement. Transcript agreement is used only to conclude that the correctness flag
is true.
-/

@[expose] public section

open OracleSpec OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type} [DecidableEq K] [DecidableEq Sym]

/-- The send oracle for A preserves the game invariant. -/
theorem gameInv_oracleSendA
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleSendA (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  intro u s hs z hz
  cases u
  obtain ⟨out, hout, rfl⟩ := (SCKAScheme.mem_support_oracleSendA_run_iff _ s z).1 hz
  rcases out with _ | ⟨key?, msg, epoch, st'⟩
  · exact hs
  obtain ⟨T, h⟩ := hs
  have hout' : some (key?, msg, epoch, st') ∈ support (send .A rkem ecEk ecCt s.stA) := hout
  obtain ⟨T', hv, hb, hp, hm, hpre, hk, hown, hpeer⟩ :=
    partyInv_send_step h.valid h.partyA h.partyB h.parA (s.nA + 1) hout'
  exact ⟨T', h.sendAUpdate hv hb hp hm hpre hk hown (by simpa only [Role.peer] using hpeer)⟩

/-- The send oracle for B preserves the game invariant. -/
theorem gameInv_oracleSendB
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleSendB (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  intro u s hs z hz
  cases u
  obtain ⟨out, hout, rfl⟩ := (SCKAScheme.mem_support_oracleSendB_run_iff _ s z).1 hz
  rcases out with _ | ⟨key?, msg, epoch, st'⟩
  · exact hs
  obtain ⟨T, h⟩ := hs
  have hout' : some (key?, msg, epoch, st') ∈ support (send .B rkem ecEk ecCt s.stB) := hout
  obtain ⟨T', hv, hb, hp, hm, hpre, hk, hown, hpeer⟩ :=
    partyInv_send_step h.valid h.partyB h.partyA h.parB (s.nB + 1) hout'
  exact ⟨T', h.sendBUpdate hv hb hp hm hpre hk hown (by simpa only [Role.peer] using hpeer)⟩

/-- Every oracle preserves the game invariant when both payload erasure codes are correct. -/
theorem gameInv_preserved
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) :=
  SCKAScheme.sckaCorrectnessImpl_preservesInv (scheme rkem hDet ecEk ecCt leak)
    (gameInv_oracleSendA rkem hDet ik ecEk ecCt leak)
    (gameInv_oracleSendB rkem hDet ik ecEk ecCt leak)
    (gameInv_oracleRecvA hEk hCt leak) (gameInv_oracleRecvB hEk hCt leak)

/-- Every supported adaptive execution retains a supported transcript explaining both parties. -/
theorem simulateQ_gameInv
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (z : Bool × SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym))
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run
      (SCKAScheme.initGameState (initA ik) (initB ik)))) :
    GameInv rkem hDet ik ecEk ecCt z.2 :=
  simulateQ_run_preservesInv _ _ (gameInv_preserved rkem hDet ik ecEk ecCt hEk hCt leak)
    adv _ (gameInv_initial rkem hDet ik ecEk ecCt) z hz

/-- Neither party refuses a send at a reachable state. The claim is separate from the
correctness flag, since the correctness game permits refused sends. -/
theorem sends_never_rejected
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ik : InitKey Par EK DK) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (z : Bool × SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym))
    (hz : z ∈ support ((simulateQ
      (SCKAScheme.sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run
      (SCKAScheme.initGameState (initA ik) (initB ik)))) :
    none ∉ support (sendA rkem ecEk ecCt z.2.stA) ∧
      none ∉ support (sendB rkem ecEk ecCt z.2.stB) := by
  have h := simulateQ_gameInv rkem hDet ik ecEk ecCt hEk hCt leak adv z hz
  exact ⟨sendA_ne_none h, sendB_ne_none h⟩

end oppRkemCKA
