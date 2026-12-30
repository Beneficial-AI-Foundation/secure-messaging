/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.GameState
public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.RecvStep

/-!
# Correctness-game receive preservation

A delivered honest message preserves the transcript and all local control invariants.
The game's correctness flag remains true whenever the transcript agrees.
-/

@[expose] public section

open OracleSpec OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}
  [DecidableEq K] [DecidableEq Sym]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
  {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
  {ecCt : ErasureCodePayload CT Sym} {T : Transcript EK DK CT K}
  {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)}

/-- An accepted honest receive by A preserves the fixed-transcript game invariant. -/
theorem ControlInv.recvAUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    {n tsnd trcv : ℕ} {msg : Message Sym} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hmsg : s.msgB n = some (msg, tsnd))
    (hrecv : recv .A rkem hDet ecEk ecCt s.stA msg = some (key?, trcv, st')) :
    ControlInv rkem hDet ik ecEk ecCt T
      (SCKAScheme.recvAUpdate s tsnd key? trcv st') := by
  obtain ⟨-, hall⟩ := partyInv_recv_step h.partyA h.partyB hmsg hEk hCt h.valid h.parA
  obtain ⟨hreport, hprefix, hkeys, hown, hpeer⟩ := hall key? trcv st' hrecv
  have hpar' := (recv_par_eq .A rkem hDet ecEk ecCt s.stA msg _ hrecv).trans h.parA
  subst trcv
  cases key? with
  | none =>
      refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_⟩
      · exact hpar'
      · exact h.parB
      · simpa [SCKAScheme.recvAUpdate, recordKey] using hown
      · simpa [SCKAScheme.recvAUpdate, recordKey, Role.peer] using hpeer
      · intro hagree
        simp only [SCKAScheme.recvAUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and]
        simpa [SCKAScheme.knownPrefix, recordKey] using hprefix
  | some v =>
      rcases v with ⟨e, key⟩
      obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
      refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_⟩
      · exact hpar'
      · exact h.parB
      · simpa [SCKAScheme.recvAUpdate, recordKey] using hown
      · simpa [SCKAScheme.recvAUpdate, recordKey, Role.peer] using hpeer
      · intro hagree
        simp only [SCKAScheme.recvAUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and,
          hfresh, Option.isNone_none]
        rcases hagreeKey hagree with hkey | hkey <;>
          simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
            beq_self_eq_true, Bool.or_true] <;>
          simpa [SCKAScheme.knownPrefix, recordKey] using hprefix

/-- An accepted honest receive by B preserves the fixed-transcript game invariant. -/
theorem ControlInv.recvBUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    {n tsnd trcv : ℕ} {msg : Message Sym} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hmsg : s.msgA n = some (msg, tsnd))
    (hrecv : recv .B rkem hDet ecEk ecCt s.stB msg = some (key?, trcv, st')) :
    ControlInv rkem hDet ik ecEk ecCt T
      (SCKAScheme.recvBUpdate s tsnd key? trcv st') := by
  obtain ⟨-, hall⟩ := partyInv_recv_step h.partyB h.partyA hmsg hEk hCt h.valid h.parB
  obtain ⟨hreport, hprefix, hkeys, hown, hpeer⟩ := hall key? trcv st' hrecv
  have hpar' := (recv_par_eq .B rkem hDet ecEk ecCt s.stB msg _ hrecv).trans h.parB
  subst trcv
  cases key? with
  | none =>
      refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_⟩
      · exact h.parA
      · exact hpar'
      · simpa [SCKAScheme.recvBUpdate, recordKey, Role.peer] using hpeer
      · simpa [SCKAScheme.recvBUpdate, recordKey] using hown
      · intro hagree
        simp only [SCKAScheme.recvBUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and]
        simpa [SCKAScheme.knownPrefix, recordKey] using hprefix
  | some v =>
      rcases v with ⟨e, key⟩
      obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
      refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_⟩
      · exact h.parA
      · exact hpar'
      · simpa [SCKAScheme.recvBUpdate, recordKey, Role.peer] using hpeer
      · simpa [SCKAScheme.recvBUpdate, recordKey] using hown
      · intro hagree
        simp only [SCKAScheme.recvBUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and,
          hfresh, Option.isNone_none]
        rcases hagreeKey hagree with hkey | hkey <;>
          simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
            beq_self_eq_true, Bool.or_true] <;>
          simpa [SCKAScheme.knownPrefix, recordKey] using hprefix

/-- The receive oracle for A preserves the existential game invariant. -/
theorem gameInv_oracleRecvA (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvA (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  intro n s hs z hz
  obtain ⟨T, h⟩ := hs
  rcases (SCKAScheme.mem_support_oracleRecvA_run_iff _ s n z).1 hz with
    ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
      ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
  · exact ⟨T, h⟩
  · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
      partyInv_recv_step h.partyA h.partyB hmsg hEk hCt h.valid h.parA
    have hrecv' : recv .A rkem hDet ecEk ecCt s.stA msg = none := hrecv
    rw [hrecv'] at hsuccess
    cases hsuccess
  · exact ⟨T, h.recvAUpdate hEk hCt hmsg hrecv⟩

/-- The receive oracle for B preserves the existential game invariant. -/
theorem gameInv_oracleRecvB (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvB (scheme rkem hDet ecEk ecCt leak))
      (GameInv rkem hDet ik ecEk ecCt) := by
  intro n s hs z hz
  obtain ⟨T, h⟩ := hs
  rcases (SCKAScheme.mem_support_oracleRecvB_run_iff _ s n z).1 hz with
    ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
      ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
  · exact ⟨T, h⟩
  · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
      partyInv_recv_step h.partyB h.partyA hmsg hEk hCt h.valid h.parB
    have hrecv' : recv .B rkem hDet ecEk ecCt s.stB msg = none := hrecv
    rw [hrecv'] at hsuccess
    cases hsuccess
  · exact ⟨T, h.recvBUpdate hEk hCt hmsg hrecv⟩

end oppRkemCKA
