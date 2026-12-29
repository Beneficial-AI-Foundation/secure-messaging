/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant
public import SecureMessaging.SCKA.OppUniKEM.Security.Reduction.Simulator
public import SecureMessaging.SCKA.Security

/-!
# Hiding challenge-epoch secrets in protocol states

Let `e` be the epoch at which the reduction embeds its KEM IND-CPA challenge. The simulator does
not know the secrets of epoch `e`: A's decapsulation key, B's offline encapsulation state, the
shared key, and the coins that produced them. This module relates its states to those of the
honest game `Q_e(kemMat, kStar)` (`Game`), which knows them.

- *Hiding.* `hideState e s` is the honest game state `s` with A's decapsulation key, B's offline
  encapsulation state, and the recorded keys of epoch `e` hidden; all other fields are unchanged.
  `hideA`, `hideB`, and `hideCoins` hide the local states and the coins of a send.
- *Revealing.* Revealing `hideA e stA` recovers `stA` unless A holds its decapsulation key of
  epoch `e`; then revelation fails (`revealA_hideA_eq`, and `revealB_hideB_eq` for B).
- *Commutation.* On hidden states, the simulated sends and receives equal the honest ones followed
  by hiding (`sendA_hide`, `sendArleak_hide`, `sendB_hide`, `sendBrleak_hide`, `recvA_hide`,
  `recvB_hide`). The same holds for challenges (`challenge_hide`): the pinned challenge
  `SCKAScheme.pinnedChallenge e kStar` (`SCKA.Security.Hybrids`), the challenge oracle of the
  honest game, answers an eligible challenge at `t` with a uniform key if `0 < t < e`, `kStar` if
  `t = e`, and the recorded key otherwise, and the simulator reads a hidden recorded key as `kStar`.
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme

namespace oppUniKemCKA.Security.Embedding

variable {K PK SK C Sym : Type}
variable (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
  (hDet : kem.DeterministicDecaps)
variable (ecEk : ErasureCodePayload PK Sym) (hEk : ecEk.ec.Correct)
variable (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0 : ecCt0.ec.Correct)
variable (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1 : ecCt1.ec.Correct)
variable (leak : kem.OnOffRandLeak onoff)

/-- Every possible successful result of `sendA stA` has key component `none`. -/
theorem sendA_key_none (stA : StA onoff Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (t : ℕ) (next : StA onoff Sym)
    (hout : some (key, msg, t, next) ∈ support (sendA kem onoff ecEk stA)) :
    key = none := by
  cases hd : stA.dkA <;> cases hp : stA.ekA <;> cases ha : stA.ack.ekRec <;>
    simp only [sendA, hd, hp, ha, Bool.false_eq_true, ↓reduceIte,
      pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at hout
  all_goals aesop

/-- A key `(t, k)` output by `sendB stB` has `t = stB.t` and `stB.ct1 = none`. -/
theorem sendB_key_fresh (stB : StB onoff Sym)
    (t : ℕ) (k : K) (msg : Message Sym) (tsnd : ℕ) (next : StB onoff Sym)
    (hout : some (some (t, k), msg, tsnd, next) ∈
      support (sendB kem onoff ecCt0 ecCt1 stB)) :
    t = stB.t ∧ stB.ct1 = none := by
  cases hc0 : stB.ct0 <;> cases hp : stB.ekA <;> cases hc1 : stB.ct1 <;>
    cases hst : stB.stCt <;> cases ha : stB.ack.ctRec <;>
    simp only [sendB, hc0, hp, hc1, hst, ha, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, pure_bind, mem_support_bind_iff,
      mem_support_pure_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq,
      Option.some_ne_none] at hout
  all_goals aesop

/-- `sendArleak stA` outputs no key and returns no coins or key-generation coins. -/
theorem sendArleak_shape
    (stA : StA onoff Sym) (key : Option (ℕ × K)) (msg : Message Sym)
    (t : ℕ) (next : StA onoff Sym)
    (coins : SendRand leak.KeygenRand leak.OffRand leak.OnRand)
    (hout : some (key, msg, t, next, coins) ∈ support (sendArleak kem onoff ecEk leak stA)) :
    key = none ∧ (coins = .none ∨ ∃ r, coins = .keygen r) := by
  cases hd : stA.dkA <;> cases hp : stA.ekA <;> cases ha : stA.ack.ekRec <;>
    simp only [sendArleak, hd, hp, ha, Bool.false_eq_true, ↓reduceIte,
      pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at hout
  all_goals aesop

/-- `sendBrleak stB` returns no coins, offline coins, online coins, or both. -/
theorem sendBrleak_coins
    (stB : StB onoff Sym) (key : Option (ℕ × K)) (msg : Message Sym)
    (t : ℕ) (next : StB onoff Sym)
    (coins : SendRand leak.KeygenRand leak.OffRand leak.OnRand)
    (hout : some (key, msg, t, next, coins) ∈
      support (sendBrleak kem onoff ecCt0 ecCt1 leak stB)) :
    coins = .none ∨ (∃ r, coins = .off r) ∨ (∃ r, coins = .on r) ∨
      (∃ r₀ r₁, coins = .offOn r₀ r₁) := by
  cases hc0 : stB.ct0 <;> cases hp : stB.ekA <;> cases hc1 : stB.ct1 <;>
    cases hst : stB.stCt <;> cases ha : stB.ack.ctRec <;>
    simp only [sendBrleak, hc0, hp, hc1, hst, ha, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, pure_bind, mem_support_bind_iff,
      mem_support_pure_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at hout
  all_goals aesop

/-- Leaking version of `sendB_key_fresh`. -/
theorem sendBrleak_key_fresh
    (stB : StB onoff Sym) (t : ℕ) (k : K) (msg : Message Sym)
    (tsnd : ℕ) (next : StB onoff Sym)
    (coins : SendRand leak.KeygenRand leak.OffRand leak.OnRand)
    (hout : some (some (t, k), msg, tsnd, next, coins) ∈
      support (sendBrleak kem onoff ecCt0 ecCt1 leak stB)) :
    t = stB.t ∧ stB.ct1 = none := by
  apply sendB_key_fresh kem onoff ecCt0 ecCt1 stB t k msg tsnd next
  rw [← sendBrleak_forget kem onoff ecCt0 ecCt1 leak stB]
  exact (mem_support_bind_iff _ _ _).mpr ⟨_, hout, by simp only [Option.map_some,
      MonadAttach.support_pure, Set.mem_singleton_iff]⟩

/-- Every possible successful result of `sendA stA` keeps A's epoch and has `dkA` present. -/
theorem sendA_keygen_shape (stA : StA onoff Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (t : ℕ) (next : StA onoff Sym)
    (h : some (key, msg, t, next) ∈ support (sendA kem onoff ecEk stA)) :
    next.t = stA.t ∧ next.dkA.isSome := by
  cases hd : stA.dkA <;> cases hp : stA.ekA <;> cases ha : stA.ack.ekRec
  all_goals
    simp only [sendA, hd, hp, ha, Bool.false_eq_true, ↓reduceIte, pure_bind,
      mem_support_bind_iff, mem_support_pure_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    aesop

/-- Every possible successful result of `sendB stB` keeps B's epoch and has `ct0` present. -/
theorem sendB_offline_shape (stB : StB onoff Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (t : ℕ) (next : StB onoff Sym)
    (h : some (key, msg, t, next) ∈ support (sendB kem onoff ecCt0 ecCt1 stB)) :
    next.t = stB.t ∧ next.ct0.isSome := by
  cases hc0 : stB.ct0 <;> cases hp : stB.ekA <;> cases hc1 : stB.ct1 <;>
    cases hst : stB.stCt <;> cases ha : stB.ack.ctRec
  all_goals
    simp only [sendB, hc0, hp, hc1, hst, ha, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, pure_bind,
      mem_support_bind_iff, mem_support_pure_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    aesop

/-- A's ordinary send never fails: `none ∉ support (sendA stA)`. -/
theorem sendA_none_not_mem_support
    (stA : StA onoff Sym) :
    none ∉ support (sendA kem onoff ecEk stA) := by
  cases hd : stA.dkA <;> cases hp : stA.ekA <;> cases ha : stA.ack.ekRec <;>
    simp only [sendA, hd, ha, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, map_pure, zero_add,
        MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support, reduceCtorEq, and_false,
        exists_false, not_false_eq_true, hp, MonadAttach.support_pure, Set.mem_singleton_iff]

/-- Leaking-send version of `sendA_none_not_mem_support`. -/
theorem sendArleak_none_not_mem_support
    (stA : StA onoff Sym) :
    none ∉ support (sendArleak kem onoff ecEk leak stA) := by
  intro h
  apply sendA_none_not_mem_support kem onoff ecEk stA
  rw [sendA_eq_map_sendArleak kem onoff ecEk leak stA, support_map]
  exact ⟨none, h, rfl⟩

/-- B version of `sendA_none_not_mem_support`. -/
theorem sendB_none_not_mem_support
    (stB : StB onoff Sym) :
    none ∉ support (sendB kem onoff ecCt0 ecCt1 stB) := by
  cases hc0 : stB.ct0 <;> cases hp : stB.ekA <;> cases hc1 : stB.ct1 <;>
    cases hst : stB.stCt <;> cases ha : stB.ack.ctRec <;>
    simp only [sendB, hc0, hp, hc1, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue,
        bind_pure_comp, pure_bind, ha, ↓reduceIte, zero_add, MonadAttach.support_map, Set.mem_image,
        MonadAttach.mem_support, reduceCtorEq, and_false, exists_false, not_false_eq_true,
        Bool.true_eq_false, MonadAttach.support_bind, Set.mem_iUnion, hst, MonadAttach.support_pure,
        Set.mem_singleton_iff]

/-- B version of `sendArleak_none_not_mem_support`. -/
theorem sendBrleak_none_not_mem_support
    (stB : StB onoff Sym) :
    none ∉ support (sendBrleak kem onoff ecCt0 ecCt1 leak stB) := by
  intro h
  apply sendB_none_not_mem_support kem onoff ecCt0 ecCt1 stB
  rw [sendB_eq_map_sendBrleak kem onoff ecCt0 ecCt1 leak stB, support_map]
  exact ⟨none, h, rfl⟩

/-- If `s` is consistent with a protocol transcript (`reachableInv s`) and B has no online
ciphertext, neither party has recorded a key for B's current epoch. -/
theorem keys_none_before_online
    (s : GameState onoff Sym)
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s) (hc : s.stB.ct1 = none) :
    s.keyA s.stB.t = none ∧ s.keyB s.stB.t = none := by
  classical
  obtain ⟨T, hT⟩ := hs
  have hon : (T s.stB.t).on = none := by
    have h := hT.onB
    rw [hc] at h
    simpa only [Option.map_eq_none_iff] using h
  have hk : (T s.stB.t).key = none := by simp only [EpochTranscript.key, hon, Option.map_none]
  rw [hT.keyA, hT.keyB, hk]
  simp only [ite_self, and_self]

/-- Hide a secret value of epoch `t`: returns `none` if `t = e` and `some value` otherwise. -/
def hide {α : Type} (e t : ℕ) (value : α) : Option α :=
  if t = e then none else some value

variable {kem onoff} in
/-- Map party A's honest state `stA` to the simulator's state by hiding A's decapsulation key when
`stA.t = e`. -/
def hideA
    (e : ℕ) (stA : StA onoff Sym) : StateA (Option SK) PK onoff.C₀ Sym where
  dkA := stA.dkA.map (hide e stA.t)
  ekA := stA.ekA
  ct0 := stA.ct0
  t := stA.t
  ich := stA.ich
  lch := stA.lch
  ack := stA.ack

variable {kem onoff} in
/-- Map party B's honest state `stB` to the simulator's state by hiding B's offline state when
`stB.t = e`. -/
def hideB
    (e : ℕ) (stB : StB onoff Sym) : StateB PK onoff.C₀ onoff.C₁ (Option onoff.St) Sym where
  ekA := stB.ekA
  ct0 := stB.ct0
  ct1 := stB.ct1
  stCt := stB.stCt.map (hide e stB.t)
  t := stB.t
  ich := stB.ich
  lch := stB.lch
  ack := stB.ack

variable {kem onoff} in
/-- Map an honest game state `s` to the simulator's state `SimState` by hiding the local secrets of
both parties and the recorded keys at epoch `e`. -/
def hideState
    (e : ℕ) (s : GameState onoff Sym) :
    SimState onoff Sym where
  stA := hideA e s.stA
  stB := hideB e s.stB
  keyA t := (s.keyA t).map (hide e t)
  keyB t := (s.keyB t).map (hide e t)
  msgA := s.msgA
  msgB := s.msgB
  nA := s.nA
  nB := s.nB
  tcurA := s.tcurA
  tcurB := s.tcurB
  exposed := s.exposed
  challenged := s.challenged
  correct := s.correct

/-- Hiding a key table commutes with recording `k` at epoch `t`. -/
theorem hide_update (e t : ℕ) (table : ℕ → Option K) (k : K) :
    (fun u => (Function.update table t (some k) u).map (hide e u)) =
      Function.update (fun u => (table u).map (hide e u)) t (some (hide e t k)) := by
  funext u
  by_cases h : u = t <;> simp only [h, Function.update_self, Option.map_some, ne_eq,
      not_false_eq_true, Function.update_of_ne]

variable {kem onoff} in
/-- Revealing `hideA e stA` recovers `stA` unless A holds a decapsulation key at epoch `e`;
then it fails. -/
theorem revealA_hideA_eq (e : ℕ) (stA : StA onoff Sym) :
    revealA (hideA e stA) = if e ∈ vulnCorrA kem onoff stA then none else some stA := by
  rcases stA with ⟨dk, pk, ct, t, ich, lch, ack⟩
  cases dk <;> by_cases ht : t = e <;>
    simp_all only [eq_comm, revealA, revealField, hideA, Option.map_none, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, vulnCorrA, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Finset.notMem_empty, Option.map_some, hide, Option.bind_none,
        Option.isSome_some, Finset.mem_singleton]

variable {kem onoff} in
/-- B version of `revealA_hideA_eq`. -/
theorem revealB_hideB_eq (e : ℕ) (stB : StB onoff Sym) :
    revealB (hideB e stB) = if e ∈ vulnCorrB kem onoff stB then none else some stB := by
  rcases stB with ⟨pk, ct0, ct1, st, t, ich, lch, ack⟩
  cases st <;> by_cases ht : t = e <;>
    simp_all only [eq_comm, revealB, revealField, hideB, Option.map_none, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, vulnCorrB, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Finset.notMem_empty, Option.map_some, hide, Option.bind_none,
        Option.isSome_some, Finset.mem_singleton]

variable {kem onoff} in
/-- Hiding A's secret key preserves the epochs a corruption would expose: A's current epoch
when a secret key is present, and no epoch otherwise. -/
theorem hideA_vulnerable (e : ℕ) (stA : StA onoff Sym) :
    (if (hideA e stA).dkA.isSome then {(hideA e stA).t} else ∅) = vulnCorrA kem onoff stA := by
  cases h : stA.dkA <;> simp only [hideA, h, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, vulnCorrA, Option.map_some, Option.isSome_some]

variable {kem onoff} in
/-- B version of `hideA_vulnerable`. -/
theorem hideB_vulnerable (e : ℕ) (stB : StB onoff Sym) :
    (if (hideB e stB).stCt.isSome then {(hideB e stB).t} else ∅) = vulnCorrB kem onoff stB := by
  cases h : stB.stCt <;> simp only [hideB, h, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, vulnCorrB, Option.map_some, Option.isSome_some]

section

variable [DecidableEq Sym]

/-- `recvB stB msg` outputs no key. -/
theorem recvB_key_none (stB : StB onoff Sym) (msg : Message Sym)
    (key : Option (ℕ × K)) (t : ℕ) (next : StB onoff Sym)
    (h : recvB kem onoff ecEk stB msg = some (key, t, next)) : key = none := by
  unfold recvB at h
  repeat' split at h
  all_goals simp_all only [Option.isNone_none, and_true, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq, Prod.mk.injEq, insert_empty_eq, not_lt, Option.isNone_iff_eq_none]

/-- A key `(t, k)` output by A's receive with decapsulation result `key` has `t = stA.t` and
`key = some k`. -/
theorem recvA_key_source (key : Option K)
    (stA : StA onoff Sym) (msg : Message Sym)
    (t : ℕ) (k : K) (trcv : ℕ) (next : StA onoff Sym)
    (h : recvA kem onoff (fun _ _ => key) ecCt0 ecCt1 stA msg =
      some (some (t, k), trcv, next)) :
    t = stA.t ∧ key = some k := by
  rcases msg with ⟨ch, ack, epoch, bit⟩
  by_cases ht : stA.t = epoch
  all_goals
    simp only [recvA, ht, ↓reduceIte] at h
    repeat' split at h
    all_goals simp_all only [Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, and_true, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        Option.bind_none, Nat.add_eq_left, one_ne_zero, and_false, ↓reduceIte, and_self, imp_false,
        Fin.isValue, Prod.forall]

/-- Party B's receive over the simulated KEM from `hideB e stB` equals `recvB stB msg` followed by
`hideB e`. -/
theorem recvB_hide (e : ℕ)
    (selectedA selectedB : Bool) (pkStar : PK) (ctStar : C) (key : Option (Option K))
    (stB : StB onoff Sym) (msg : Message Sym) :
    recvB (simKem kem onoff selectedA selectedB pkStar ctStar key)
      (simOnOff kem onoff selectedA selectedB pkStar ctStar key) ecEk (hideB e stB) msg =
      (recvB kem onoff ecEk stB msg).map (fun (_, t, u) => (none, t, hideB e u)) := by
  rcases msg with ⟨ch, ack, t, b⟩
  by_cases hadv : stB.t < t
  all_goals
    simp only [recvB, hideB, hadv, ↓reduceIte]
    repeat' (split <;> simp_all only [Option.map_none, Option.map_some])

/-- Party A's receive over the simulated KEM with decapsulation result `key.map (hide e stA.t)` from
`hideA e stA` equals A's receive with result `key` from `stA`, followed by hiding the output key and
state. -/
theorem recvA_hide (e : ℕ)
    (selectedA selectedB : Bool) (pkStar : PK) (ctStar : C) (key : Option K)
    (stA : StA onoff Sym) (msg : Message Sym) :
    recvA (simKem kem onoff selectedA selectedB pkStar ctStar (key.map (hide e stA.t)))
      (simOnOff kem onoff selectedA selectedB pkStar ctStar (key.map (hide e stA.t)))
      (simDet kem onoff selectedA selectedB pkStar ctStar (key.map (hide e
        stA.t))).decapsDet
      ecCt0 ecCt1 (hideA e stA) msg =
      (recvA kem onoff (fun _ _ => key) ecCt0 ecCt1 stA msg).map
        (fun (out, t, u) =>
          (out.map (fun (epoch, k) => (epoch, hide e epoch k)), t, hideA e u)) := by
  rcases msg with ⟨ch, ack, t, b⟩
  by_cases ht : stA.t = t
  swap
  · simp only [recvA, hideA, ht, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Option.map_none]
  subst ht
  rcases ch with _ | ch
  · cases hack : ack.ekRec <;> simp only [recvA, hideA, ↓reduceIte, Fin.isValue, reduceCtorEq,
      imp_self, implies_true, hack, Bool.false_and, Bool.false_eq_true, Prod.mk.eta,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.map_none,
      Bool.true_and, beq_iff_eq]
  rcases b with _ | bit
  · cases hack : ack.ekRec <;> simp only [recvA, hideA, ↓reduceIte, Fin.isValue, reduceCtorEq,
      Option.some.injEq, imp_false, IsEmpty.forall_iff, implies_true, hack, Bool.false_and,
      Bool.false_eq_true, Prod.mk.eta, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Option.map_none, Bool.true_and, beq_iff_eq]
  fin_cases bit
  · cases hc : stA.ct0
    · cases hack : ack.ekRec <;>
        (simp only [recvA, hideA, hc, hack, ↓reduceIte, Fin.zero_eta, Fin.isValue,
          Option.bind_eq_bind, Option.pure_def]
         cases ecCt0.decode (insert ch stA.lch) <;> simp only [Bool.false_and, Bool.false_eq_true,
             ↓reduceIte, Prod.mk.eta, Option.bind_some, Option.map_some, Option.map_none,
             Bool.true_and, beq_iff_eq])
    · cases hack : ack.ekRec <;> simp only [recvA, hideA, hc, ↓reduceIte, Fin.zero_eta, Fin.isValue,
        hack, Bool.false_and, Bool.false_eq_true, Prod.mk.eta, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some, Option.map_none, Bool.true_and, beq_iff_eq]
  · simp only [recvA, hideA, ↓reduceIte, Fin.mk_one, Fin.isValue, Option.bind_eq_bind,
      Option.pure_def]
    cases ecCt1.decode (insert ch stA.lch) with
    | none =>
      cases hack : ack.ekRec <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.eta, Option.bind_some, Option.map_some, Option.map_none, Bool.true_and,
          beq_iff_eq]
    | some ct1 =>
      cases hd : stA.dkA <;> cases hc : stA.ct0
      · simp only [Option.map_none, Bool.and_eq_true, beq_iff_eq, Option.bind_some,
          Option.bind_none]
      · simp only [Option.map_none, Bool.and_eq_true, beq_iff_eq, Option.bind_some,
          Option.bind_none]
      · simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq, Option.bind_some,
          Option.bind_none, Option.map_none]
      · cases hk : key
        · simp only [Option.map_none, Option.map_some, Bool.and_eq_true, beq_iff_eq,
            Option.bind_some, Option.bind_none]
        · simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq, Option.bind_some,
            Nat.add_eq_left, one_ne_zero, and_false, ↓reduceIte, Option.map_none]

end

variable {kem} in
/-- Running `challenge onoff e kStar t` from `hideState e s` coincides with running
`SCKAScheme.pinnedChallenge e kStar t` from `s` and applying `hideState e` to the successor
state. -/
theorem challenge_hide [SampleableType K]
    (e : ℕ) (kStar : K) (t : ℕ)
    (s : GameState onoff Sym) :
    (challenge onoff e kStar t).run (hideState e s) =
      Prod.map id (hideState e) <$> (SCKAScheme.pinnedChallenge e kStar t).run s := by
  simp only [challenge, SCKAScheme.pinnedChallenge, SCKAScheme.pinnedChallengeWith,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hg : t ∈ s.exposed ∨ t ∈ s.challenged
  · simp only [hideState, hg, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]
  · cases hA : s.keyA t <;> cases hB : s.keyB t
    all_goals
      simp only [hideState, hA, hB, Option.map_none, Option.map_some, hg, ↓reduceIte]
    all_goals
      by_cases hr : 0 < t ∧ t < e <;> by_cases ht : t = e <;>
        simp only [StateT.run_pure, map_pure, Prod.map, id_eq, hideState, ht, lt_self_iff_false,
            and_false, ↓reduceIte, bind_pure_comp, StateT.run_map, StateT.run_set, hr, and_self,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, Functor.map_map, hide,
            Option.getD_some]

/-- Hide each coin returned by a send in epoch `t` via `hide e t`. -/
def hideCoins {KG OFF ON : Type} (e t : ℕ) :
    SendRand KG OFF ON → SendRand (Option KG) (Option OFF) (Option ON)
  | .none => .none
  | .keygen r => .keygen (hide e t r)
  | .off r => .off (hide e t r)
  | .on r => .on (hide e t r)
  | .offOn r₀ r₁ => .offOn (hide e t r₀) (hide e t r₁)

/-- Fix A's key-generation output and coins to those stored in `kemMat` when `stA.t = e`.
The simulated leaking send from `hideA e stA` equals this send from `stA` followed by hiding its
state and coins; neither send outputs a key. -/
theorem sendArleak_hide
    (kemMat : KEMMaterial leak) (e : ℕ) (selectedB : Bool)
    (keyS : Option (Option K)) (keyH : Option K) (stA : StA onoff Sym) :
    sendArleak (simKem kem onoff (decide (stA.t = e)) selectedB kemMat.pk kemMat.ciphertext keyS)
      (simOnOff kem onoff (decide (stA.t = e)) selectedB kemMat.pk kemMat.ciphertext keyS)
      ecEk (simLeak kem onoff leak (decide (stA.t = e)) selectedB
        kemMat.pk kemMat.ciphertext keyS) (hideA e stA) =
    (fun out => out.map (fun (_, msg, epoch, next, coins) =>
      (none, msg, epoch, hideA e next, hideCoins e stA.t coins))) <$>
      sendArleak (Pinned.kem kemMat (decide (stA.t = e)) selectedB selectedB keyH)
        (Pinned.onOff kemMat (decide (stA.t = e)) selectedB selectedB keyH) ecEk
        (Pinned.leakage leak kemMat (decide (stA.t = e)) selectedB selectedB keyH) stA := by
  by_cases he : stA.t = e <;> cases hd : stA.dkA
  all_goals
    simp only [sendArleak, hideA, hd, Option.map_none, Option.map_some]
    simp [keygenLeak, hideCoins, hide, he, monad_norm]

/-- B version of `sendArleak_hide`, fixing offline and online encapsulation at `e` to `kemMat` and
hiding output keys via `hide e`. -/
theorem sendBrleak_hide
    (kemMat : KEMMaterial leak) (e : ℕ) (selectedA : Bool)
    (keyS : Option (Option K)) (keyH : Option K) (stB : StB onoff Sym) :
    sendBrleak (simKem kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      (simOnOff kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      ecCt0 ecCt1 (simLeak kem onoff leak selectedA (decide (stB.t = e))
        kemMat.pk kemMat.ciphertext keyS) (hideB e stB) =
    (fun out => out.map (fun (key, msg, epoch, next, coins) =>
      (key.map (fun (t, k) => (t, hide e t k)), msg, epoch,
        hideB e next, hideCoins e stB.t coins))) <$>
      sendBrleak (Pinned.kem kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH)
        (Pinned.onOff kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH) ecCt0 ecCt1
        (Pinned.leakage leak kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH)
        stB := by
  cases hct0 : stB.ct0
  · cases hack : stB.ack.ctRec
    · by_cases he : stB.t = e <;>
        (simp only [sendBrleak, hideB, hct0]
         simp [offLeak, KEMMaterial.ciphertext, hideCoins, hide, he, hack, monad_norm])
    · cases hek : stB.ekA
      · by_cases he : stB.t = e <;>
          (simp only [sendBrleak, hideB, hct0, hek]
           simp [offLeak, KEMMaterial.ciphertext, hideCoins, hide, he, hack, monad_norm])
      · cases hct1 : stB.ct1 <;> by_cases he : stB.t = e <;>
          (simp only [sendBrleak, hideB, hct0, hek, hct1]
           simp only [KEMMaterial.ciphertext, offLeak, he, decide_true, ↓reduceIte,
               Equiv.apply_symm_apply, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue, onLeak,
               map_eq_bind_pure_comp, bind_pure_comp, pure_bind, hack, Bool.true_eq_false,
               Function.comp_apply, hide, hideCoins, Option.map_some, decide_false,
               Bool.false_eq_true, bind_assoc, Option.map_none])
  · cases hack : stB.ack.ctRec
    · by_cases he : stB.t = e <;>
        (simp only [sendBrleak, hideB, hct0]
         simp only [he, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue, bind_pure_comp,
             pure_bind, hack, ↓reduceIte, hide, hideCoins, decide_true, map_pure, hct0,
             Option.map_some, Option.map_none, decide_false, Bool.false_eq_true])
    · cases hek : stB.ekA
      · by_cases he : stB.t = e <;>
          (simp only [sendBrleak, hideB, hct0, hek]
           simp only [he, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue, bind_pure_comp,
               pure_bind, hack, Bool.true_eq_false, ↓reduceIte, hide, hideCoins, decide_true,
               map_pure, hek, Option.map_some, Option.map_none, hct0, decide_false,
               Bool.false_eq_true])
      · cases hct1 : stB.ct1
        · cases hst : stB.stCt <;> by_cases he : stB.t = e <;>
            (simp only [sendBrleak, hideB, hct0, hek, hct1, hst]
             simp only [KEMMaterial.ciphertext, he, Option.map_none, Bool.not_eq_eq_eq_not,
                 Bool.not_true, Fin.isValue, onLeak, Equiv.apply_symm_apply, map_eq_bind_pure_comp,
                 bind_pure_comp, pure_bind, hack, Bool.true_eq_false, ↓reduceIte, hide, hideCoins,
                 decide_true, hek, hct1, hst, Option.map_some, hct0, decide_false,
                 Bool.false_eq_true, Function.comp_apply, bind_assoc])
        · by_cases he : stB.t = e <;>
            (simp only [sendBrleak, hideB, hct0, hek, hct1]
             simp only [he, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue, bind_pure_comp,
                 pure_bind, hack, Bool.true_eq_false, ↓reduceIte, hide, hideCoins, decide_true,
                 map_pure, hek, hct1, hct0, Option.map_some, Option.map_none, decide_false,
                 Bool.false_eq_true])

/-- Ordinary-send version of `sendArleak_hide`. -/
theorem sendA_hide
    (kemMat : KEMMaterial leak) (e : ℕ) (selectedB : Bool)
    (keyS : Option (Option K)) (keyH : Option K) (stA : StA onoff Sym) :
    sendA (simKem kem onoff (decide (stA.t = e)) selectedB kemMat.pk kemMat.ciphertext keyS)
      (simOnOff kem onoff (decide (stA.t = e)) selectedB kemMat.pk kemMat.ciphertext keyS)
      ecEk (hideA e stA) =
    (fun out => out.map (fun (_, msg, epoch, next) => (none, msg, epoch, hideA e next))) <$>
      sendA (Pinned.kem kemMat (decide (stA.t = e)) selectedB selectedB keyH)
        (Pinned.onOff kemMat (decide (stA.t = e)) selectedB selectedB keyH) ecEk stA := by
  rw [sendA_eq_map_sendArleak _ _ ecEk
      (simLeak kem onoff leak (decide (stA.t = e)) selectedB kemMat.pk kemMat.ciphertext keyS),
    sendA_eq_map_sendArleak _ _ ecEk
      (Pinned.leakage leak kemMat (decide (stA.t = e)) selectedB selectedB keyH),
    sendArleak_hide kem onoff ecEk leak kemMat e selectedB keyS keyH stA,
    Functor.map_map, Functor.map_map]
  congr 1
  funext out
  rcases out with _ | ⟨key, msg, epoch, next, coins⟩ <;> rfl

/-- Ordinary-send version of `sendBrleak_hide`. -/
theorem sendB_hide
    (kemMat : KEMMaterial leak) (e : ℕ) (selectedA : Bool)
    (keyS : Option (Option K)) (keyH : Option K) (stB : StB onoff Sym) :
    sendB (simKem kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      (simOnOff kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      ecCt0 ecCt1 (hideB e stB) =
    (fun out => out.map (fun (key, msg, epoch, next) =>
      (key.map (fun (t, k) => (t, hide e t k)), msg, epoch, hideB e next))) <$>
      sendB (Pinned.kem kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH)
        (Pinned.onOff kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH)
        ecCt0 ecCt1 stB := by
  rw [sendB_eq_map_sendBrleak
      (simKem kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      (simOnOff kem onoff selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS)
      ecCt0 ecCt1
      (simLeak kem onoff leak selectedA (decide (stB.t = e)) kemMat.pk kemMat.ciphertext keyS),
    sendB_eq_map_sendBrleak
      (Pinned.kem kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH)
      (Pinned.onOff kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH) ecCt0 ecCt1
      (Pinned.leakage leak kemMat selectedA (decide (stB.t = e)) (decide (stB.t = e)) keyH),
    sendBrleak_hide kem onoff ecCt0 ecCt1 leak kemMat e selectedA keyS keyH stB,
    Functor.map_map, Functor.map_map]
  congr 1
  funext out
  rcases out with _ | ⟨key, msg, epoch, next, coins⟩ <;> rfl

end oppUniKemCKA.Security.Embedding
