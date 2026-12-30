/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Correctness.MainInvariant.Init

/-!
# Opp-RKEM correctness-game invariant

The invariant keeps protocol control separate from RKEM agreement. A valid transcript explains
both local states regardless of whether its round keys agree. Agreement of every recorded round
implies that all correctness-game assertions have succeeded.
-/

@[expose] public section

open OracleComp

namespace oppRkemCKA

variable {Par EK DK CT K Sym : Type}

/-- Protocol state and correctness assertions explained by one valid transcript. -/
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

/-- Some supported transcript explains the correctness-game state. -/
def GameInv (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (s : SCKAScheme.GameState (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym)) : Prop :=
  ∃ T, ControlInv rkem hDet ik ecEk ecCt T s

/-- The bootstrap transcript contains no completed round and satisfies transcript validity. -/
theorem Transcript.valid_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK) :
    (Transcript.initial ik.2).Valid rkem hDet ik where
  bootstrap := by simp [Transcript.initial]
  keypair_pos := by
    intro e keys h
    by_cases he : e = 1
    · omega
    · simp [Transcript.initial, he] at h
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

/-- Initialization establishes the existential game invariant. -/
theorem gameInv_initial (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) (ik : InitKey Par EK DK)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym) :
    GameInv rkem hDet ik ecEk ecCt
      (SCKAScheme.initGameState (initA ik) (initB ik)) :=
  ⟨Transcript.initial ik.2, controlInv_initial rkem hDet ik ecEk ecCt⟩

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

end oppRkemCKA
