/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.RecvStep

/-!
# Opp-RKEM correctness-game invariant

## Definitions

* For a transcript `T`, the agreement predicate `T.Agrees` means that the sender and receiver
  derive the same key in every recorded round.
* The game invariant `ControlInv` relates the correctness game state to a valid transcript `T`.
  Both parties retain the initial public parameter `par` and satisfy the party invariant
  `PartyInv` for `T`. If `T.Agrees`, all game checks must have passed.

## Results

Assume deterministic decapsulation.

* The initial game state satisfies `ControlInv` for the initial transcript (`controlInv_initial`).
* If both erasure codes are correct, each receive query preserves `ControlInv` without
  changing the transcript (`controlInv_oracleRecvA`, `controlInv_oracleRecvB`).
* A successful send preserves `ControlInv` for a valid transcript extension if it preserves
  the public parameter and both party invariants and passes the game's epoch and key checks
  whenever all recorded rounds agree (`ControlInv.sendAUpdate`, `ControlInv.sendBUpdate`).
-/

@[expose] public section

open OracleSpec OracleComp

namespace oppRkemCKA

open RKEMScheme (Role)

variable {Par EK DK CT K Sym : Type}

/-- Predicate relating correctness game state `s` to a transcript `T` valid for the
initial key material `ik`. Agreement in `T` implies that all game checks have passed. -/
structure ControlInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (T : Transcript EK DK CT K)
    (s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym)) : Prop where
  /-- Every transcript entry records a supported primitive computation. -/
  valid : T.Valid rkem hDet ik
  /-- A retains the initial public parameter. -/
  parA : s.stA.par = ik.1
  /-- B retains the same initial public parameter. -/
  parB : s.stB.par = ik.1
  /-- A's local state, messages and key table satisfy the protocol invariant. -/
  partyA : PartyInv .A ecEk ecCt T s.stA s.stB s.msgA s.keyA s.tcurA
  /-- B's local state, messages and key table satisfy the protocol invariant. -/
  partyB : PartyInv .B ecEk ecCt T s.stB s.stA s.msgB s.keyB s.tcurB
  /-- No correctness assertion fails when all recorded rounds agree. -/
  correct : T.Agrees → s.correct = true

/-- The bootstrap transcript contains no completed round and satisfies transcript validity. -/
theorem Transcript.valid_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK) :
    (Transcript.initial ik.2).Valid rkem hDet ik where
  bootstrap := by simp [Transcript.initial]
  fresh_mem := by
    intro e keys he h
    simp [Transcript.initial, show e ≠ 1 by omega] at h
  enc_pos := by simp [Transcript.initial]
  enc_fresh := by simp [Transcript.initial]
  enc_inputs := by simp [Transcript.initial]

/-- Initialization establishes the game invariant for every sampled bootstrap value. -/
theorem controlInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    ControlInv rkem hDet ik ecEk ecCt (Transcript.initial ik.2)
      (SCKAScheme.initGameState (initA ik) (initB ik)) where
  valid := Transcript.valid_initial rkem hDet ik
  parA := rfl
  parB := rfl
  partyA := partyInv_initial .A ik ecEk ecCt
  partyB := partyInv_initial .B ik ecEk ecCt
  correct := fun _ => rfl

/-- Randomized initialization precedes the adaptive correctness-game run. -/
theorem correctnessExp_eq_bind_map [DecidableEq K] [DecidableEq Sym]
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) (leak : rkem.RandLeak)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym)) :
    SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv =
      (do
        let ik ← initKeyGen rkem
        (fun z => z.2.correct) <$>
          (simulateQ (SCKAScheme.sckaCorrectnessImpl (scheme rkem hDet ecEk ecCt leak)) adv).run
            (SCKAScheme.initGameState (initA ik) (initB ik))) := by
  simp [SCKAScheme.correctnessExp, scheme, map_eq_bind_pure_comp]

/-! ## Receives -/

section Recv

variable [DecidableEq K] [DecidableEq Sym]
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
  rcases key? with _ | ⟨e, key⟩ <;>
    refine ⟨h.valid, hpar', h.parB,
      by simpa [SCKAScheme.recvAUpdate, recordKey] using hown,
      by simpa [SCKAScheme.recvAUpdate, recordKey, Role.peer] using hpeer, fun hagree => ?_⟩
  · simp only [SCKAScheme.recvAUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and]
    simpa [SCKAScheme.knownPrefix, recordKey] using hprefix
  · obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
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
  rcases key? with _ | ⟨e, key⟩ <;>
    refine ⟨h.valid, h.parA, hpar',
      by simpa [SCKAScheme.recvBUpdate, recordKey, Role.peer] using hpeer,
      by simpa [SCKAScheme.recvBUpdate, recordKey] using hown, fun hagree => ?_⟩
  · simp only [SCKAScheme.recvBUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and]
    simpa [SCKAScheme.knownPrefix, recordKey] using hprefix
  · obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
    simp only [SCKAScheme.recvBUpdate, h.correct hagree, beq_self_eq_true, Bool.true_and,
      hfresh, Option.isNone_none]
    rcases hagreeKey hagree with hkey | hkey <;>
      simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
        beq_self_eq_true, Bool.or_true] <;>
      simpa [SCKAScheme.knownPrefix, recordKey] using hprefix

/-- The receive oracle for A preserves the control invariant of a fixed transcript. -/
theorem controlInv_oracleRecvA (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvA (scheme rkem hDet ecEk ecCt leak))
      (ControlInv rkem hDet ik ecEk ecCt T) := by
  intro n s h z hz
  rcases (SCKAScheme.mem_support_oracleRecvA_run_iff _ s n z).1 hz with
    ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
      ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
  · exact h
  · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
      partyInv_recv_step h.partyA h.partyB hmsg hEk hCt h.valid h.parA
    have hrecv' : recv .A rkem hDet ecEk ecCt s.stA msg = none := hrecv
    rw [hrecv'] at hsuccess
    cases hsuccess
  · exact h.recvAUpdate hEk hCt hmsg hrecv

/-- The receive oracle for B preserves the control invariant of a fixed transcript. -/
theorem controlInv_oracleRecvB (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct)
    (leak : rkem.RandLeak) :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvB (scheme rkem hDet ecEk ecCt leak))
      (ControlInv rkem hDet ik ecEk ecCt T) := by
  intro n s h z hz
  rcases (SCKAScheme.mem_support_oracleRecvB_run_iff _ s n z).1 hz with
    ⟨-, rfl⟩ | ⟨msg, tsnd, hmsg, hrecv, rfl⟩ |
      ⟨msg, tsnd, key?, trcv, st', hmsg, hrecv, rfl⟩
  · exact h
  · obtain ⟨⟨key?, trcv, st', hsuccess⟩, -⟩ :=
      partyInv_recv_step h.partyB h.partyA hmsg hEk hCt h.valid h.parB
    have hrecv' : recv .B rkem hDet ecEk ecCt s.stB msg = none := hrecv
    rw [hrecv'] at hsuccess
    cases hsuccess
  · exact h.recvBUpdate hEk hCt hmsg hrecv

end Recv

/-! ## Sends -/

section Send

variable [DecidableEq K]
  {rkem : RKEMScheme ProbComp Par EK DK CT K} {hDet : rkem.DeterministicDecaps}
  {ik : InitKey Par EK DK} {ecEk : ErasureCodePayload EK Sym}
  {ecCt : ErasureCodePayload CT Sym} {T T' : Transcript EK DK CT K}
  {s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K (Message Sym)}

/-- A successful send by A preserves correctness under transcript agreement. -/
theorem ControlInv.sendAUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    {msg : Message Sym} {tsnd : ℕ} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hvalid : T'.Valid rkem hDet ik)
    (hback : T'.Agrees → T.Agrees) (hpar : st'.par = ik.1)
    (hmono : s.tcurA ≤ tsnd)
    (hprefix : SCKAScheme.knownPrefix (recordKey s.keyA key?) tsnd = true)
    (hkeys : ∀ e key, key? = some (e, key) → s.keyA e = none ∧
      (T'.Agrees → s.keyB e = none ∨ s.keyB e = some key))
    (hown : PartyInv .A ecEk ecCt T' st' s.stB
      (Function.update s.msgA (s.nA + 1) (some (msg, tsnd)))
      (recordKey s.keyA key?) tsnd)
    (hpeer : PartyInv .B ecEk ecCt T' s.stB st' s.msgB s.keyB s.tcurB) :
    ControlInv rkem hDet ik ecEk ecCt T'
      (SCKAScheme.sendAUpdate s key? msg tsnd st') := by
  rcases key? with _ | ⟨e, key⟩ <;>
    refine ⟨hvalid, hpar, h.parB, by simpa [SCKAScheme.sendAUpdate] using hown,
      by simpa [SCKAScheme.sendAUpdate] using hpeer, fun hagree => ?_⟩
  · simpa [SCKAScheme.sendAUpdate, h.correct (hback hagree), hmono] using hprefix
  · obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
    simp only [SCKAScheme.sendAUpdate, h.correct (hback hagree), hmono, decide_true,
      Bool.true_and, hfresh, Option.isNone_none]
    rcases hagreeKey hagree with hkey | hkey <;>
      simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
        beq_self_eq_true, Bool.or_true] <;>
      simpa using hprefix

/-- A successful send by B preserves correctness under transcript agreement. -/
theorem ControlInv.sendBUpdate (h : ControlInv rkem hDet ik ecEk ecCt T s)
    {msg : Message Sym} {tsnd : ℕ} {key? : Option (ℕ × K)}
    {st' : State Par EK DK CT Sym} (hvalid : T'.Valid rkem hDet ik)
    (hback : T'.Agrees → T.Agrees) (hpar : st'.par = ik.1)
    (hmono : s.tcurB ≤ tsnd)
    (hprefix : SCKAScheme.knownPrefix (recordKey s.keyB key?) tsnd = true)
    (hkeys : ∀ e key, key? = some (e, key) → s.keyB e = none ∧
      (T'.Agrees → s.keyA e = none ∨ s.keyA e = some key))
    (hown : PartyInv .B ecEk ecCt T' st' s.stA
      (Function.update s.msgB (s.nB + 1) (some (msg, tsnd)))
      (recordKey s.keyB key?) tsnd)
    (hpeer : PartyInv .A ecEk ecCt T' s.stA st' s.msgA s.keyA s.tcurA) :
    ControlInv rkem hDet ik ecEk ecCt T'
      (SCKAScheme.sendBUpdate s key? msg tsnd st') := by
  rcases key? with _ | ⟨e, key⟩ <;>
    refine ⟨hvalid, h.parA, hpar, by simpa [SCKAScheme.sendBUpdate] using hpeer,
      by simpa [SCKAScheme.sendBUpdate] using hown, fun hagree => ?_⟩
  · simpa [SCKAScheme.sendBUpdate, h.correct (hback hagree), hmono] using hprefix
  · obtain ⟨hfresh, hagreeKey⟩ := hkeys e key rfl
    simp only [SCKAScheme.sendBUpdate, h.correct (hback hagree), hmono, decide_true,
      Bool.true_and, hfresh, Option.isNone_none]
    rcases hagreeKey hagree with hkey | hkey <;>
      simp only [hkey, Option.isNone_none, Bool.true_or, Bool.true_and,
        beq_self_eq_true, Bool.or_true] <;>
      simpa using hprefix

end Send

end oppRkemCKA
