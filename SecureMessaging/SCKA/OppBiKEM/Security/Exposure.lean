/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppBiKEM.Construction

/-!
# Opp-BiKEM — Exposure policy and leaking sends

This module defines the exposure policy `exposure role leak` of Opp-BiKEM's security game
and proves which epochs a corruption or an accepted leaking send exposes:

- a corruption of a party exposes the positive epochs whose secret keys it retains (`vuln`,
  `exposure_corrupt`, `mem_vuln_iff`);
- an accepted leaking send exposes the positive epochs of the key pair it generates and of the
  encapsulation it performs (`rleakEpochs`, `exposure_rleak`, `mem_rleakEpochs_iff`).

The epochs exposed by a successful leaking send from a local state `st` depend on `st` alone:
they are the epochs of the operations the send performs, decided by the guards
`sendKeygenGuard` and `sendEncapsGuard` defined here (`leakEpochs`, `sendWith_exposure`). Exposure
records which operations touched an epoch; it does not assert that the leaked coins reconstruct
a secret, and the security oracle's acceptance guard is a separate condition.

Dropping the returned randomness from a leaking send gives the ordinary send computation,
including effects preceding a failed send (`sendWith_rleak_forget`).
-/

@[expose] public section

open OracleSpec OracleComp KEMScheme

namespace oppBiKemCKA

variable {K PK SK C Sym : Type}

/-- The epochs that an accepted leaking send marks as exposed in the security game.

The set contains the positive key-generation and encapsulation epochs indicated by `rand`,
computed from the sender's state `st` before the send. Membership does not assert that the
leaked randomness reconstructs a key. -/
def rleakEpochs {RK RE : Type} (role : Role)
    (st : State PK SK C Sym) (rand : SendRand RK RE) : Finset ℕ :=
  let keyEpoch := st.res.resEpoch + 2 + role.offset
  let encEpoch := st.res.resEpoch + if rand.keygenRand.isSome then 2 else 0
  let epochs : Finset ℤ :=
    (if rand.keygenRand.isSome then {keyEpoch} else ∅) ∪
    (if rand.encapsRand.isSome then {encEpoch} else ∅)
  (epochs.filter fun e => 0 < e).image Int.toNat

/-- Opp-BiKEM's exposure policy for the SCKA security game. It specifies which epochs must be
excluded from key challenges after state corruption or leakage of send randomness. -/
def exposure {kem : KEMScheme ProbComp K PK SK C}
    (role : Role) (leak : kem.RandLeak) :
    SCKAScheme.VulnerableEpochs (State PK SK C Sym)
      (SendRand leak.KeygenRand leak.EncapsRand) where
  corrupt := vuln
  rleak := rleakEpochs role

/-- Whether the send control flow generates a key pair and advances the responder epoch.
This guard constrains the local public key and ciphertext acknowledgements. -/
def sendKeygenGuard (role : Role) (st : State PK SK C Sym) : Bool :=
  st.req.ek.isNone &&
    decide (st.res.resEpoch ∈ st.ack.ctRec ∧
      st.res.resEpoch + role.offset ∈ st.ack.ctRec)

/-- The encapsulation control-flow guard, after any key-generation epoch advance and before
peer-key lookup. It does not assert that the peer key exists or that the send succeeds. -/
def sendEncapsGuard (role : Role) (st : State PK SK C Sym) : Bool :=
  let tRes := st.res.resEpoch + if sendKeygenGuard role st then 2 else 0
  decide (tRes + role.offset ∈ st.ack.ekRec) &&
    decide (tRes ∉ st.ack.ctRec) &&
    st.res.ct.isNone &&
    decide (tRes ∈ st.ack.ekRec)

/-- For either role and every local state, dropping the returned coins from the leaking-send
engine gives the ordinary send computation, including effects preceding a failed send. -/
theorem sendWith_rleak_forget
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (kem : KEMScheme m K PK SK C)
    (role : Role)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (leak : kem.RandLeak)
    (st : State PK SK C Sym) :
    (do
      let out ←
        sendWith role leak.keygenRleak leak.encapsRleak ecEk ecCt st
      pure (out.map fun (key, msg, epoch, state, _) =>
        (key, msg, epoch, state))) =
      send role kem ecEk ecCt st := by
  simp only [send, sendWith, ← leak.keygen_fst, ← leak.encaps_fst, bind_assoc, pure_bind]
  split
  · simp only [bind_assoc]
    refine bind_congr fun _ => ?_
    split_ifs <;> (try split) <;> simp only [bind_pure_comp, map_pure, Option.map_some, zero_add,
        Fin.isValue, Functor.map_map, Option.map_none]
  · split_ifs <;> (try split) <;> simp only [bind_pure_comp, map_pure, Option.map_some, zero_add,
      Fin.isValue, Functor.map_map, Option.map_none]

/-- The corruption policy of `exposure` is `vuln`. -/
@[simp] lemma exposure_corrupt {kem : KEMScheme ProbComp K PK SK C}
    (role : Role) (leak : kem.RandLeak) :
    (exposure (Sym := Sym) role leak).corrupt = vuln :=
  rfl

/-- The leakage policy of `exposure` is `rleakEpochs role`. -/
@[simp] lemma exposure_rleak {kem : KEMScheme ProbComp K PK SK C}
    (role : Role) (leak : kem.RandLeak) :
    (exposure (Sym := Sym) role leak).rleak = rleakEpochs role :=
  rfl

/-- Positive epochs excluded by the send-operation guards in the initial state.
The unit values record presence only, rather than actual coins or key reconstruction. -/
def leakEpochs (role : Role) (st : State PK SK C Sym) : Finset ℕ :=
  rleakEpochs role st
    ({ keygenRand := if sendKeygenGuard role st then some () else none
       encapsRand := if sendEncapsGuard role st then some () else none } :
      SendRand Unit Unit)

/-- Membership in `vuln` means a positive epoch at which a decapsulation key is retained. -/
lemma mem_vuln_iff (st : State PK SK C Sym) (t : ℕ) :
    t ∈ vuln st ↔ 0 < t ∧ ∃ sk : SK, ((t : ℤ), sk) ∈ st.req.dk := by
  simp only [vuln, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, ⟨⟨⟨e', sk⟩, hmem, rfl⟩, hpos⟩, rfl⟩
    refine ⟨by omega, sk, ?_⟩
    rwa [Int.toNat_of_nonneg hpos.le]
  · rintro ⟨ht, sk, hmem⟩
    exact ⟨t, ⟨⟨(t, sk), hmem, rfl⟩, by omega⟩, by simp only [Int.toNat_natCast]⟩

/-- Membership in `rleakEpochs` means a positive epoch selected by a present randomness field. -/
theorem mem_rleakEpochs_iff
    {RK RE : Type} (role : Role)
    (st : State PK SK C Sym) (rand : SendRand RK RE) (t : ℕ) :
    t ∈ rleakEpochs role st rand ↔
      0 < t ∧
        ((rand.keygenRand.isSome = true ∧
            (t : ℤ) = st.res.resEpoch + 2 + role.offset) ∨
          (rand.encapsRand.isSome = true ∧
            (t : ℤ) =
              st.res.resEpoch + (if rand.keygenRand.isSome then 2 else 0))) := by
  simp only [rleakEpochs, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨e, ⟨he, hpos⟩, rfl⟩
    split_ifs at he <;> simp_all only [Finset.mem_singleton, Int.lt_toNat, CharP.cast_eq_zero,
        Int.ofNat_toNat, true_and, ↓reduceIte, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, Finset.notMem_empty, or_false, sup_eq_left, Option.isSome_none,
        Bool.false_eq_true, false_and, add_zero, false_or, or_self] <;> omega
  · rintro ⟨ht, h⟩
    exact ⟨t, ⟨by split_ifs <;> simp_all only [true_and, ↓reduceIte, Finset.mem_singleton,
        Bool.false_eq_true, false_and, or_false, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, Finset.notMem_empty, add_zero, false_or, or_true,
        or_self], by omega⟩, by simp only [Int.toNat_natCast]⟩

/-- Both state exposure and randomness leakage exclude only positive epochs. -/
theorem exposure_positive
    {kem : KEMScheme ProbComp K PK SK C}
    (role : Role) (leak : kem.RandLeak)
    (st : State PK SK C Sym)
    (rand : SendRand leak.KeygenRand leak.EncapsRand) :
    (∀ t ∈ (exposure role leak).corrupt st, 0 < t) ∧
      (∀ t ∈ (exposure role leak).rleak st rand, 0 < t) := by
  constructor
  · intro t ht
    exact ((mem_vuln_iff st t).mp ht).1
  · intro t ht
    exact ((mem_rleakEpochs_iff role st rand t).mp ht).1

/-- Assume:

* `some (key, msg, epoch, st', rand)` is a supported output of `sendWith`.

Then:

* the randomness flags equal the initial-state operation guards;
* the responder epoch records the key-generation advance;
* a generated secret key is stored at its integer epoch;
* a key is emitted exactly when encapsulation randomness is present;
* an emitted key's epoch is the responder epoch's `toNat`. -/
theorem sendWith_operation_facts
    {RK RE : Type} (role : Role)
    (keygen : ProbComp ((PK × SK) × RK))
    (encaps : PK → ProbComp ((C × K) × RE))
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (st : State PK SK C Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State PK SK C Sym) (rand : SendRand RK RE)
    (hout : some (key, msg, epoch, st', rand) ∈
      support (sendWith role keygen encaps ecEk ecCt st)) :
    rand.keygenRand.isSome = sendKeygenGuard role st ∧
      rand.encapsRand.isSome = sendEncapsGuard role st ∧
      st'.res.resEpoch =
        st.res.resEpoch + (if rand.keygenRand.isSome then 2 else 0) ∧
      (rand.keygenRand.isSome = true →
        ∃ sk : SK, (st.res.resEpoch + 2 + role.offset, sk) ∈ st'.req.dk) ∧
      rand.encapsRand.isSome = key.isSome ∧
      (∀ (t : ℕ) (k : K), key = some (t, k) →
        t = (st.res.resEpoch + (if rand.keygenRand.isSome then 2 else 0)).toNat) := by
  unfold sendWith at hout
  dsimp only at hout
  repeat' first
    | split at hout
    | (rw [mem_support_bind_iff] at hout; obtain ⟨x, _, hout⟩ := hout)
  all_goals simp only [support_pure, Set.mem_singleton_iff,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hout
  all_goals obtain ⟨rfl, rfl, rfl, rfl, hrand⟩ := hout
  all_goals
    have hkey : rand.keygenRand.isSome = sendKeygenGuard role st := by
      rw [hrand]
      simp_all only [Bool.decide_and, Bool.and_eq_true, Option.isNone_iff_eq_none,
          decide_eq_true_eq, MonadAttach.mem_support, Option.isSome_some, sendKeygenGuard,
          Option.isNone_none, and_self, decide_true, Bool.and_self, Decidable.not_not,
          Option.isNone_some, Bool.false_and, not_and,
          imp_false, Option.isSome_none, false_and, decide_false, Bool.and_false, true_and,
          Bool.false_eq, Bool.and_eq_false_imp, implies_true]
    refine ⟨hkey, ?_⟩
    simp only [sendEncapsGuard, ← hkey, hrand]
    simp_all

/-- Assume:

* `some (key, msg, epoch, st', rand)` is a successful supported output of `sendWith`.

Then its leaked-randomness exclusion set equals the initial-state guard-based set `leakEpochs`.
The security oracle's acceptance guard is a separate condition. -/
theorem sendWith_exposure
    {RK RE : Type} (role : Role)
    (keygen : ProbComp ((PK × SK) × RK))
    (encaps : PK → ProbComp ((C × K) × RE))
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt : ErasureCodePayload C Sym)
    (st : State PK SK C Sym)
    (key : Option (ℕ × K)) (msg : Message Sym) (epoch : ℕ)
    (st' : State PK SK C Sym) (rand : SendRand RK RE)
    (hout : some (key, msg, epoch, st', rand) ∈
      support (sendWith role keygen encaps ecEk ecCt st)) :
    rleakEpochs role st rand = leakEpochs role st := by
  obtain ⟨hkey, henc, _⟩ :=
    sendWith_operation_facts role keygen encaps ecEk ecCt st key msg epoch st' rand hout
  ext t
  by_cases hk : sendKeygenGuard role st <;>
    by_cases hr : sendEncapsGuard role st <;>
    simp only [mem_rleakEpochs_iff, hkey, hk, true_and, henc, hr, ↓reduceIte, leakEpochs,
        Option.isSome_some, Bool.false_eq_true, false_and, or_false, Option.isSome_none, add_zero,
        false_or, or_self, and_false]

end oppBiKemCKA
