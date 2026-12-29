/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Security.Basic
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant.SendA
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant.SendB
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant.RecvA
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant.RecvB
public import SecureMessaging.SCKA.OppUniKEM.Correctness.Reduction.Core
public import SecureMessaging.SCKA.Security

/-!
# Transcript and epoch invariants

This module lifts the transcript consistency invariant `reachableInv` (`Correctness.Invariant`) to
the security game (`securityImpl_preserves_reachableInv`) and defines the send-epoch invariant
`sendEpochInv` to bound every recorded key epoch by the number of messages sent by party A
(`recorded_epoch_le_sends`).
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme

namespace oppUniKemCKA

variable {K PK SK C Sym : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
  (hDet : kem.DeterministicDecaps)
variable (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
variable (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
variable (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
variable (leak : kem.OnOffRandLeak onoff)

variable {kem onoff ecEk ecCt0 ecCt1} in
/-- Updating the `exposed` and `challenged` epoch sets preserves consistency with the execution
transcript `T`. -/
theorem TranscriptConsistent.with_security_bookkeeping
    {T : Transcript kem onoff}
    {s : GameState onoff Sym}
    (h : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (exposed challenged : Finset ℕ) :
    TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T
      { s with exposed := exposed, challenged := challenged } := by
  cases h
  constructor <;> assumption

variable {kem onoff ecEk ecCt0 ecCt1} in
/-- Updating the `exposed` and `challenged` epoch sets preserves `reachableInv`. -/
theorem reachableInv_with_security_bookkeeping
    {s : GameState onoff Sym}
    (h : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (exposed challenged : Finset ℕ) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with exposed := exposed, challenged := challenged } := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.with_security_bookkeeping exposed challenged⟩

/-- The initial game state satisfies `reachableInv`. -/
theorem reachableInv_initialGame :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      (Reduction.Internal.initialGame (Sym := Sym) kem onoff) := by
  simpa only [Reduction.Internal.initialGame, Reduction.Internal.initialA,
      Reduction.Internal.initialB] using
      reachableInv_init kem onoff ecEk ecCt0 ecCt1 ecEk.ec.nchunk_pos ecCt0.ec.nchunk_pos

include hEk hCt0 hCt1 in
/-- Assuming the erasure codes are correct, every correctness query from a state satisfying
`reachableInv` and `CurrentKEMCorrect` preserves `reachableInv`. -/
theorem correctnessImpl_preserves_reachableInv_at [DecidableEq K] [DecidableEq Sym]
    (s : GameState onoff Sym)
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hc : CurrentKEMCorrect kem onoff hDet s)
    (t : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Domain)
    (res : (SCKAScheme.sckaCorrectnessSpec (Message Sym)).Range t ×
      GameState onoff Sym)
    (hres : res ∈ support ((SCKAScheme.sckaCorrectnessImpl
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 res.2 := by
  rcases t with ((((n | u) | u) | n) | n)
  · exact SCKAScheme.oracleUnif_preservesInv _ n s hs res hres
  · exact oracleSendA_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt1 leak
      ecEk.ec.nchunk_pos u s hs res hres
  · exact oracleSendB_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt0.ec.nchunk_pos
      ecCt1 ecCt1.ec.nchunk_pos leak u s hs res hres
  · exact oracleRecvA_preserves_reachableInv kem onoff hDet ecEk ecCt0 hCt0
      ecCt1 hCt1 ecCt1.ec.nchunk_pos leak n s hs hc res hres
  · exact oracleRecvB_preserves_reachableInv kem onoff hDet ecEk hEk ecEk.ec.nchunk_pos
      ecCt0 ecCt1 leak n s hs res hres

include hEk hCt0 hCt1 in
/-- Assuming the erasure codes are correct, every security query from a state satisfying
`reachableInv` and `CurrentKEMCorrect` preserves `reachableInv`. -/
theorem securityImpl_preserves_reachableInv
    [DecidableEq K] [DecidableEq Sym] [SampleableType K] (b : Bool)
    (t : (securitySpec leak Sym).Domain)
    (s : GameState onoff Sym)
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hc : CurrentKEMCorrect kem onoff hDet s)
    (res : (securitySpec leak Sym).Range t ×
      GameState onoff Sym)
    (hres : res ∈ support ((SCKAScheme.sckaSecurityImpl b (exposureA kem onoff leak)
      (exposureB kem onoff leak) (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) t).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 res.2 :=
  SCKAScheme.securityImplOf_preserves_at_of_book _ _ _ _ _
    (reachableInv kem onoff ecEk ecCt0 ecCt1)
    (fun _ E C h => reachableInv_with_security_bookkeeping h E C)
    (sendArleak_forget kem onoff ecEk leak) (sendBrleak_forget kem onoff ecCt0 ecCt1 leak) s hs
    (correctnessImpl_preserves_reachableInv_at kem onoff hDet ecEk hEk ecCt0 hCt0 ecCt1 hCt1
      leak s hs hc)
    (fun t => SCKAScheme.oracleChall_preservesInv b _
      (fun s C h => by
        simpa only using reachableInv_with_security_bookkeeping h s.exposed C) t s hs)
    (oracleSendA_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt1 leak
      ecEk.ec.nchunk_pos () s hs)
    (oracleSendB_preserves_reachableInv kem onoff hDet ecEk ecCt0 ecCt0.ec.nchunk_pos
      ecCt1 ecCt1.ec.nchunk_pos leak () s hs) t res hres

namespace Security

variable {kem onoff} in
/-- Epoch bound invariant for party A: A's current epoch `s.stA.t` is at most `s.nA + 1`, and at
most `s.nA` whenever A holds a decapsulation key (`s.stA.dkA.isSome`), where `s.nA` is the number
of messages sent by A. -/
def sendEpochInv
    (s : GameState onoff Sym) : Prop :=
  s.stA.t ≤ s.nA + 1 ∧ (s.stA.dkA.isSome → s.stA.t ≤ s.nA)

/-- The initial game state satisfies `sendEpochInv`. -/
theorem sendEpochInv_init :
    sendEpochInv (Reduction.Internal.initialGame (Sym := Sym) kem onoff) := by
  simp only [sendEpochInv, Reduction.Internal.initialGame, SCKAScheme.initGameState,
      Reduction.Internal.initialA, zero_add, Std.le_refl, Option.isSome_none, Bool.false_eq_true,
      nonpos_iff_eq_zero, one_ne_zero, imp_self, and_self]

variable {kem onoff ecEk ecCt0 ecCt1} in
/-- In any state `s` satisfying `reachableInv` and `sendEpochInv`, every epoch for which either
party has recorded a key is at most `s.nA`. -/
theorem recorded_epoch_le_sends
    {s : GameState onoff Sym}
    (hr : reachableInv kem onoff ecEk ecCt0 ecCt1 s) (hs : sendEpochInv s)
    (t : ℕ) (hk : (s.keyA t).isSome ∨ (s.keyB t).isSome) : t ≤ s.nA := by
  obtain ⟨T, hT⟩ := hr
  rcases hk with hk | hk
  · rw [hT.keyA] at hk
    split at hk
    · simp only [Option.isSome_none, Bool.false_eq_true] at hk
    · split at hk
      · have := hs.1
        omega
      · simp only [Option.isSome_none, Bool.false_eq_true] at hk
  · rw [hT.keyB] at hk
    have hle : t ≤ s.stB.t := by
      by_contra hn
      have ht : s.stB.t < t := by omega
      simp only [EpochTranscript.key, hT.futureOn t ht, Option.map_none, Option.isSome_none,
          Bool.false_eq_true] at hk
    by_cases hlt : t < s.stA.t
    · have := hs.1
      omega
    · have ht : t = s.stA.t := by have := hT.epochs; omega
      have hon : (T s.stA.t).on.isSome := by
        simpa only [EpochTranscript.key, ht, Option.isSome_map] using hk
      have hkp := (T s.stA.t).on_keypair hon
      rw [hT.keypairA] at hkp
      have hdk : s.stA.dkA.isSome := by
        cases hd : s.stA.dkA <;> cases he : s.stA.ekA <;> simp_all only [lt_self_iff_false,
            not_false_eq_true, Option.map₂, Option.map_none, Option.bind_fun_none,
            Option.isSome_none, Bool.false_eq_true, Option.map_some, Option.bind_none,
            Option.bind_some, Option.isSome_some]
      exact ht ▸ hs.2 hdk

/-- For any deterministic decapsulation function, a successful `recvA` transition either leaves A's
epoch and decapsulation key unchanged, or increments A's epoch by one while clearing a present
decapsulation key. -/
theorem recvA_epoch_shape [DecidableEq Sym]
    (decapsDet : SK → C → Option K)
    (stA : StA onoff Sym) (msg : Message Sym)
    (key : Option (ℕ × K)) (epoch : ℕ) (stA' : StA onoff Sym)
    (h : recvA kem onoff decapsDet ecCt0 ecCt1 stA msg = some (key, epoch, stA')) :
    (stA'.t = stA.t ∧ stA'.dkA = stA.dkA) ∨
      (stA'.t = stA.t + 1 ∧ stA.dkA.isSome ∧ stA'.dkA = none) := by
  rcases msg with ⟨ch, ack, t, b⟩
  dsimp only [recvA, Option.bind_eq_bind, Option.pure_def] at h
  repeat' split at h
  all_goals simp_all only [Option.bind_some, Option.bind_none, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq]
  all_goals (rcases h with ⟨_, _, rfl⟩; (try split) <;> simp_all only [BEq.rfl, Bool.and_true,
      and_self, Nat.left_eq_add, one_ne_zero, false_and, or_false, Bool.not_eq_true,
      Bool.and_eq_true, beq_iff_eq, Nat.add_eq_left, and_false, not_false_eq_true, reduceCtorEq,
      Option.isSome_some, or_true, Fin.isValue, imp_false, Prod.forall])

/-- Party A's ordinary send oracle `oracleSendA` preserves `sendEpochInv`. -/
theorem oracleSendA_preserves_sendEpochInv [DecidableEq K] [DecidableEq Sym] :
    QueryImpl.PreservesInv (SCKAScheme.oracleSendA
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)) sendEpochInv := by
  intro _ s hs res hres
  cases hd : s.stA.dkA <;>
    simp only [SCKAScheme.oracleSendA, scheme, sendA, hd, zero_add,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind, StateT.run_set, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff, Prod.exists] at hres
  · obtain ⟨pk, sk, _, rfl⟩ := hres
    exact ⟨hs.1.trans (Nat.le_succ _), fun _ => hs.1⟩
  · obtain rfl := hres
    exact ⟨hs.1.trans (Nat.le_succ _), fun _ => hs.1⟩

/-- For any SCKA instance whose `recvA` transition is given by `oppUniKemCKA.recvA` (under an
arbitrary deterministic decapsulation function), `oracleRecvA` preserves `sendEpochInv`. -/
theorem oracleRecvA_preserves_sendEpochInv_of_recv [DecidableEq K] [DecidableEq Sym]
    {Rand : Type}
    (scka : SCKAScheme ProbComp Unit (StA onoff Sym) (StB onoff Sym) K (Message Sym) Rand)
    (decapsDet : SK → C → Option K)
    (hRecv : scka.recvA = recvA kem onoff decapsDet ecCt0 ecCt1) :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvA scka) sendEpochInv := by
  intro n s hs res hres
  simp only [SCKAScheme.oracleRecvA, hRecv, StateT.run_bind, StateT.run_get, pure_bind] at hres
  cases hm : s.msgB n with
  | none =>
    have hres' : res = (none, s) := by simpa only [hm, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] using hres
    obtain rfl := hres'
    exact hs
  | some entry =>
    rcases entry with ⟨msg, epoch⟩
    rw [hm] at hres
    dsimp only at hres
    cases hr : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA msg with
    | none =>
      simp only [hr, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        mem_support_pure_iff] at hres
      obtain rfl := hres
      exact hs
    | some out =>
      rcases out with ⟨key, epoch', state⟩
      have hshape := recvA_epoch_shape kem onoff ecCt0 ecCt1 decapsDet s.stA msg key epoch' state hr
      simp only [hr] at hres
      cases key <;>
        simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
          mem_support_pure_iff] at hres
      all_goals
        obtain rfl := hres
        rcases hshape with ⟨ht, hd⟩ | ⟨ht, hd, hnone⟩
        · simpa only [sendEpochInv, ht, hd] using hs
        · constructor
          · dsimp only
            rw [ht]
            exact Nat.add_le_add_right (hs.2 hd) 1
          · simp only [hnone, Option.isSome_none, Bool.false_eq_true, false_implies]

/-- Party B's ordinary send oracle `oracleSendB` preserves `sendEpochInv`. -/
theorem oracleSendB_preserves_sendEpochInv [DecidableEq K] [DecidableEq Sym] :
    QueryImpl.PreservesInv (SCKAScheme.oracleSendB
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)) sendEpochInv := by
  intro _ s hs res hres
  simp only [SCKAScheme.oracleSendB, StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_monadLift, monadLift_self, bind_assoc] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨out, _, hres⟩ := hres
  cases out with
  | none => simpa only using (mem_support_pure_iff _ _).mp hres ▸ hs
  | some out =>
    rcases out with ⟨key, msg, epoch, state⟩
    cases key <;>
      simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        mem_support_pure_iff] at hres
    all_goals obtain rfl := hres; exact hs

/-- Party B's receive oracle `oracleRecvB` preserves `sendEpochInv`. -/
theorem oracleRecvB_preserves_sendEpochInv [DecidableEq K] [DecidableEq Sym] :
    QueryImpl.PreservesInv (SCKAScheme.oracleRecvB
      (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak)) sendEpochInv := by
  intro n s hs res hres
  simp only [SCKAScheme.oracleRecvB, StateT.run_bind, StateT.run_get, pure_bind] at hres
  repeat' split at hres
  all_goals
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      mem_support_pure_iff] at hres
    obtain rfl := hres
    exact hs

end Security

end oppUniKemCKA
