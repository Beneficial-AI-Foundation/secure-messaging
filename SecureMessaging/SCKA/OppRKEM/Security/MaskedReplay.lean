/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppRKEM.Security.MaskedQueries

/-!
# Adaptive replay with the target's excluded material masked

The stopped security game returns `false` before revealing any response that exposes the
target. Every remaining response can be reconstructed on the target-masked tape. The masking
correspondence applies to arbitrary adaptive query programs and arbitrary completed tapes
whose suffix length equals the remaining round allowance.
-/

@[expose] public section

open OracleComp OracleSpec SCKAScheme RKEMScheme

namespace oppRkemCKA.rleakSampler

variable {Par EK DK CT K Sym RKey REnc : Type}

/-- A query correspondence that preserves responses also preserves their exposure stopping. -/
theorem stopped_mask_of_mask {α : Type} (t : ℕ) (fill : MaskFillers DK RKey REnc)
    (p q : ProbComp (α × CompletedGameState Par EK DK CT K Sym RKey REnc))
    (h : p =ᵈ (fun w => (w.1, maskGame t fill w.2)) <$> q) :
    stopGameOutput t <$> p =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$> q) := by
  have hm := EvalDistEq.map h (stopGameOutput t)
  simp only [Functor.map_map, stopGameOutput_mask] at hm ⊢
  exact hm

/-- A's recorded receive commutes with masking in its joint reply and full successor state. -/
theorem recordedGame_recvA_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$>
        (recordedGameImpl leak hDet ecEk ecCt b
          (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvA n))).run z := by
  simp only [recordedGameImpl, StateT.run, maskGame, maskCompleted, map_pure]
  rw [recordedReceiveStep_mask]

/-- The version of `recordedGame_recvA_mask` for B. -/
theorem recordedGame_recvB_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) (t n : ℕ)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    (recordedGameImpl leak hDet ecEk ecCt b
      (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$>
        (recordedGameImpl leak hDet ecEk ecCt b
          (sckaSecuritySpec.OCorrectness (sckaCorrectnessSpec.ORecvB n))).run z := by
  simp only [recordedGameImpl, StateT.run, maskGame, maskCompleted, map_pure]
  rw [recordedReceiveStep_mask]

/-- Challenges and corruptions commute with target masking in the stopped full game. -/
theorem recordedGame_bookkeeping_stopped_mask {rkem : RKEMScheme ProbComp Par EK DK CT K}
    (leak : rkem.RandLeak) [DecidableEq K] [DecidableEq Sym] [SampleableType K]
    (hDet : rkem.DeterministicDecaps) (ecEk : ErasureCodePayload EK Sym)
    (ecCt : ErasureCodePayload CT Sym) (b : Bool) {t : ℕ} (ht : 0 < t)
    (fill : MaskFillers DK leak.KeygenRand leak.EncRand) (query : BookkeepingQuery)
    (z : CompletedGameState Par EK DK CT K Sym leak.KeygenRand leak.EncRand) :
    stopGameOutput t <$>
      (recordedGameImpl leak hDet ecEk ecCt b query.index).run (maskGame t fill z) =ᵈ
      (fun w => (w.1, maskGame t fill w.2)) <$> (stopGameOutput t <$>
        (recordedGameImpl leak hDet ecEk ecCt b query.index).run z) := by
  cases query with
  | challenge e =>
    apply stopped_mask_of_mask
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := EvalDistEq.of_forall_prEvent_eq fun ev => congrArg
      (fun p => Pr{let x ← (fun w => (w.1, (w.2, maskCompleted t fill z.2))) <$> p}[ev x])
      (oracleChall_mask b t e fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm
  | corruptA =>
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := EvalDistEq.of_forall_prEvent_eq fun ev => congrArg
      (fun p => Pr{let x ← (fun w => (w.1, (w.2, maskCompleted t fill z.2))) <$> p}[ev x])
      (oracleCorruptA_stopped_mask ht fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm
  | corruptB =>
    rw [recordedGame_bookkeeping_run, recordedGame_bookkeeping_run]
    have hm := EvalDistEq.of_forall_prEvent_eq fun ev => congrArg
      (fun p => Pr{let x ← (fun w => (w.1, (w.2, maskCompleted t fill z.2))) <$> p}[ev x])
      (oracleCorruptB_stopped_mask ht fill.secret z.1)
    simp only [Functor.map_map] at hm ⊢
    exact hm

end oppRkemCKA.rleakSampler
