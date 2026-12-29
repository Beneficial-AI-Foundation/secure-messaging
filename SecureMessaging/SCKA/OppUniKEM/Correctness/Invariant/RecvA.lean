/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant

/-!
# RecvA Preserves the Reachability Invariant

Assuming the ciphertext erasure codes are correct and `ecCt1.ec.nchunk > 0`, A's receive
preserves `reachableInv` whenever its decapsulation returns B's recorded key
(`oracleRecvA_preserves_reachableInv_of_recv`), in particular under `CurrentKEMCorrect`
(`oracleRecvA_preserves_reachableInv`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme

namespace oppUniKemCKA

universe u

variable {K PK SK C Sym : Type}

open SCKAScheme.sckaCorrectnessSpec
open ErasureCodePayload

section RecvA

variable [DecidableEq Sym]

omit [DecidableEq Sym] in
/-- Receiving a stale B-to-A message only advances A's receive index and
preserves the existing transcript witness. -/
private lemma reachableInv_after_recvA_stale
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (t : ℕ) (ht : t < s.stA.t) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        tcurA := max s.tcurA (t - 1)
        correct := s.correct && decide (t - 1 = t - 1) } := by
  have hrecv : t - 1 ≤ s.stA.t - 1 := by omega
  have hmax : max s.tcurA (t - 1) ≤ s.stA.t - 1 := max_le hInv.tcurA hrecv
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact hmax
  · exact hInv.tcurB
  · exact hInv.keypairAShape
  · exact hInv.offBShape
  · exact hInv.keypairA
  · exact hInv.offB
  · exact hInv.onB
  · exact hInv.decodedEk
  · exact hInv.decodedCt0
  · exact hInv.chunksA
  · exact hInv.chunksB
  · exact hInv.pastComplete
  · exact hInv.futureKeypair
  · exact hInv.futureOff
  · exact hInv.futureOn
  · exact hInv.zeroOn
  · exact hInv.keyA
  · exact hInv.keyB
  · exact hInv.msgA
  · exact hInv.msgB
  · exact hInv.msgAEpoch
  · exact hInv.msgBEpoch
  · exact hInv.ct0Ack

omit [DecidableEq Sym] in
/-- Replacing A's current-epoch local state preserves reachability when its key
material is unchanged, its decoded ciphertext and chunk buffer remain transcript-consistent,
any held `ct₀` remains present, and `ctRec = true` implies that `ct₀` is present. -/
private lemma reachableInv_after_recvA_same
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (stA' : StA onoff Sym)
    (ht : stA'.t = s.stA.t) (hdk : stA'.dkA = s.stA.dkA)
    (hek : stA'.ekA = s.stA.ekA)
    (hdecoded : ∀ ct0, stA'.ct0 = some ct0 →
      ∃ st, (T stA'.t).off = some (st, ct0))
    (hchunks : ChunksAConsistent kem onoff ecCt0 ecCt1 T stA')
    (hkeep : s.stA.ct0.isSome → stA'.ct0.isSome)
    (hack : stA'.ack.ctRec = true → stA'.ct0.isSome) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stA := stA'
        tcurA := max s.tcurA (s.stA.t - 1)
        correct := s.correct && decide (s.stA.t - 1 = s.stA.t - 1) } := by
  have htcur : max s.tcurA (s.stA.t - 1) = s.stA.t - 1 :=
    Nat.max_eq_right hInv.tcurA
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self]
  · simpa only [ht] using hInv.epochs
  · simpa only [ht] using hInv.epochPosA
  · exact hInv.epochPosB
  · simp only [htcur, ht, Std.le_refl]
  · exact hInv.tcurB
  · simpa only [hek, hdk] using hInv.keypairAShape
  · exact hInv.offBShape
  · simpa only [ht, hek, hdk] using hInv.keypairA
  · exact hInv.offB
  · exact hInv.onB
  · exact hInv.decodedEk
  · exact hdecoded
  · exact hchunks
  · exact hInv.chunksB
  · simpa only [ht] using hInv.pastComplete
  · simpa only [ht] using hInv.futureKeypair
  · exact hInv.futureOff
  · exact hInv.futureOn
  · exact hInv.zeroOn
  · intro t; simpa only [ht] using hInv.keyA t
  · exact hInv.keyB
  · exact hInv.msgA
  · exact hInv.msgB
  · intro n ρ tsnd hn
    simpa only [ht] using hInv.msgAEpoch n ρ tsnd hn
  · exact hInv.msgBEpoch
  · refine ⟨hack, ?_, ?_, ?_⟩
    · intro n ρ tsnd hn ha he
      exact hkeep (hInv.ct0Ack.2.1 n ρ tsnd hn ha (he.trans ht))
    · intro ha he
      exact hkeep (hInv.ct0Ack.2.2.1 ha (he.trans ht))
    · intro hon
      exact hkeep (hInv.ct0Ack.2.2.2 (by simpa only [ht] using hon))

/-- Apply the public-key acknowledgement from a current-epoch B-to-A message
to A without changing any other local state. -/
private def recvAAckStep
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) : StA onoff Sym :=
  if ack.ekRec && stA.t == t then
    { stA with ack := { stA.ack with ekRec := true } }
  else stA

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's offline-ciphertext acknowledgement. -/
@[simp] private lemma recvAAckStep_ctRec
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).ack.ctRec = stA.ack.ctRec := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's epoch. -/
@[simp] private lemma recvAAckStep_t
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).t = stA.t := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's decapsulation key. -/
@[simp] private lemma recvAAckStep_dkA
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).dkA = stA.dkA := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's encapsulation key. -/
@[simp] private lemma recvAAckStep_ekA
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).ekA = stA.ekA := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's decoded offline ciphertext. -/
@[simp] private lemma recvAAckStep_ct0
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).ct0 = stA.ct0 := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- `recvAAckStep` preserves A's ciphertext chunk buffer. -/
@[simp] private lemma recvAAckStep_lch
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stA : StA onoff Sym) (ack : Ack) (t : ℕ) :
    (recvAAckStep kem onoff stA ack t).lch = stA.lch := by
  by_cases h : ack.ekRec && stA.t == t <;> simp only [recvAAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

omit [DecidableEq Sym] in
/-- Completing current-epoch decapsulation records A's shared key, clears its
epoch-local receive state, and advances A while preserving `reachableInv`. -/
private lemma reachableInv_after_recvA_advance
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (key : K) (htAB : s.stA.t = s.stB.t)
    (hkey : (T s.stA.t).key = some key) :
    let stA' : StA onoff Sym :=
      { s.stA with
        dkA := none
        ekA := none
        ct0 := none
        t := s.stA.t + 1
        lch := ∅
        ack := { ekRec := false, ctRec := false } }
    let tcurA' := max s.tcurA (s.stA.t - 1)
    let keyA' := Function.update s.keyA s.stA.t (some key)
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stA := stA'
        tcurA := tcurA'
        keyA := keyA'
        correct := s.correct
          && decide (s.stA.t - 1 = s.stA.t - 1)
          && (s.keyA s.stA.t).isNone
          && ((s.keyB s.stA.t).isNone || s.keyB s.stA.t == some key)
          && SCKAScheme.knownPrefix keyA' tcurA' } := by
  dsimp only
  have htcur : max s.tcurA (s.stA.t - 1) = s.stA.t - 1 :=
    Nat.max_eq_right hInv.tcurA
  have hkeyAOld : s.keyA s.stA.t = none := by simp only [hInv.keyA, lt_self_iff_false, ↓reduceIte,
      ite_self]
  have hkeyBOld : s.keyB s.stA.t = some key := by simpa only [hInv.keyB] using hkey
  have hknown : SCKAScheme.knownPrefix
      (Function.update s.keyA s.stA.t (some key)) (max s.tcurA (s.stA.t - 1)) = true :=
    SCKAScheme.knownPrefix_update_some
      (hInv.knownPrefixA (max_le hInv.tcurA le_rfl)) s.stA.t key
  have hkpNext : (T (s.stA.t + 1)).keypair = none :=
    hInv.futureKeypair _ (by omega)
  have hoffNext : (T (s.stA.t + 1)).off = none := by
    apply hInv.futureOff
    omega
  have honNext : (T (s.stA.t + 1)).on = none := by
    apply hInv.futureOn
    omega
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self, hkeyAOld, Option.isNone_none, hkeyBOld,
      Option.isNone_some, BEq.rfl, Bool.or_true, hknown]
  · change s.stB.t ≤ s.stA.t + 1 ∧ s.stA.t + 1 ≤ s.stB.t + 1
    omega
  · change 0 < s.stA.t + 1
    omega
  · exact hInv.epochPosB
  · change max s.tcurA (s.stA.t - 1) ≤ (s.stA.t + 1) - 1
    rw [htcur]
    omega
  · exact hInv.tcurB
  · simp only [Option.isSome_none]
  · exact hInv.offBShape
  · simp only [hkpNext, Option.map₂_none_right]
  · exact hInv.offB
  · exact hInv.onB
  · exact hInv.decodedEk
  · simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true]
  · simp only [ChunksAConsistent, hoffNext]
  · exact hInv.chunksB
  · intro t ht0 hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with hltOld | rfl
    · exact hInv.pastComplete t ht0 hltOld
    · simp only [hkey, Option.isSome_some]
  · intro t hlt
    change s.stA.t + 1 < t at hlt
    exact hInv.futureKeypair t (by omega)
  · exact hInv.futureOff
  · exact hInv.futureOn
  · exact hInv.zeroOn
  · intro t
    change Function.update s.keyA s.stA.t (some key) t =
      if t = 0 then none
      else if t < s.stA.t + 1 then (T t).key else none
    have hcur0 : s.stA.t ≠ 0 := Nat.ne_of_gt hInv.epochPosA
    by_cases ht : t = s.stA.t
    · subst t
      simp only [Function.update, ↓reduceDIte, hcur0, ↓reduceIte, lt_add_iff_pos_right,
          Order.lt_one_iff, hkey]
    · by_cases ht0 : t = 0
      · subst t
        have hzeroCur : (0 : ℕ) ≠ s.stA.t := Ne.symm hcur0
        simpa only [Function.update, hzeroCur, ↓reduceDIte, ↓reduceIte] using hInv.keyA 0
      by_cases hlt : t < s.stA.t
      · have hltNext : t < s.stA.t + 1 := by omega
        simpa only [Function.update, ht, ↓reduceDIte, ht0, ↓reduceIte, hltNext,
            hlt] using hInv.keyA t
      · have hgt : s.stA.t < t := by omega
        have hnltNext : ¬t < s.stA.t + 1 := by omega
        simpa only [Function.update, ht, ↓reduceDIte, ht0, ↓reduceIte, hnltNext,
            hlt] using hInv.keyA t
  · exact hInv.keyB
  · exact hInv.msgA
  · exact hInv.msgB
  · intro n ρ tsnd hn
    change Message.epoch ρ ≤ s.stA.t + 1
    exact (hInv.msgAEpoch n ρ tsnd hn).trans (Nat.le_succ _)
  · exact hInv.msgBEpoch
  · refine ⟨by simp only [Bool.false_eq_true, Option.isSome_none, imp_self], ?_, ?_, ?_⟩
    · intro n ρ tsnd hn _ he
      have hle := hInv.msgAEpoch n ρ tsnd hn
      change Message.epoch ρ = s.stA.t + 1 at he
      omega
    · intro _ he
      change s.stB.t = s.stA.t + 1 at he
      omega
    · simp only [honNext, Option.isSome_none, Bool.false_eq_true, imp_self]

omit [DecidableEq Sym] in
/-- Processing a current-epoch message with no usable ciphertext chunk updates
only A's acknowledgement and receive index while preserving reachability. -/
private lemma reachableInv_after_recvA_ackOnly
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (ack : Ack) :
    let stA' := recvAAckStep kem onoff s.stA ack s.stA.t
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stA := stA'
        tcurA := max s.tcurA (s.stA.t - 1)
        correct := s.correct && decide (s.stA.t - 1 = s.stA.t - 1) } := by
  dsimp only
  apply reachableInv_after_recvA_same kem onoff ecEk ecCt0 ecCt1
    s T hInv (recvAAckStep kem onoff s.stA ack s.stA.t)
  · simp only [recvAAckStep_t]
  · simp only [recvAAckStep_dkA]
  · simp only [recvAAckStep_ekA]
  · intro ct0 hct0
    simpa only [recvAAckStep_t] using hInv.decodedCt0 ct0
        (by simpa only [recvAAckStep_ct0] using hct0)
  · simpa only [ChunksAConsistent, recvAAckStep_ct0, recvAAckStep_t,
      recvAAckStep_lch] using hInv.chunksA
  · simp only [recvAAckStep_ct0, imp_self]
  · simpa only [recvAAckStep_ctRec, recvAAckStep_ct0] using hInv.ct0Ack.1

/-- The `ct₀`-chunk case of `oracleRecvA_preserves_reachableInv_of_recv`. -/
private lemma oracleRecvA_reachableInv_ct0Chunk
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0Correct : ecCt0.ec.Correct)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (hCt1Pos : 0 < ecCt1.ec.nchunk)
    {Rand : Type}
    (scka : SCKAScheme ProbComp Unit (StA onoff Sym) (StB onoff Sym) K (Message Sym) Rand)
    (decapsDet : SK → C → Option K)
    (hRecv : scka.recvA = recvA kem onoff decapsDet ecCt0 ecCt1)
    (n : ℕ)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (ch : ℕ × Sym) (ack : Ack) (tsnd : ℕ)
    (hentry : s.msgB n = some ((some ch, ack, s.stA.t, some 0), tsnd))
    (hhon : HonestMessageB kem onoff ecCt0 ecCt1 T ((some ch, ack, s.stA.t, some 0), tsnd))
    (htsnd : tsnd = s.stA.t - 1)
    (z : Option (ℕ × Option ℕ) ×
      SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hz : z ∈ support ((SCKAScheme.oracleRecvA scka n).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 z.2 := by
  have hknown := hInv.knownPrefixA
    (tcur := max s.tcurA (s.stA.t - 1))
    (max_le hInv.tcurA le_rfl)
  cases hct0 : s.stA.ct0 with
  | some ct0 =>
      have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
            (some ch, ack, s.stA.t, some 0) =
          some (none, s.stA.t - 1, recvAAckStep kem onoff s.stA ack s.stA.t) := by
        simp only [recvA, ↓reduceIte, hct0, Fin.isValue, Bool.and_eq_true, beq_iff_eq,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true, recvAAckStep, BEq.rfl,
            Bool.and_true]
      rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
        mem_support_pure_iff] at hz
      subst z
      simpa only [SCKAScheme.recvAUpdate, htsnd, BEq.rfl, Bool.and_true, hknown, decide_true] using
        reachableInv_after_recvA_ackOnly kem onoff ecEk ecCt0 ecCt1
          s T hInv ack
  | none =>
      obtain ⟨st, ct0, i, hoff, hch⟩ : ∃ st ct0 i,
          (T s.stA.t).off = some (st, ct0) ∧
            ch = ecCt0.encode ct0 i := by
        simpa only [exists_and_left, HonestMessageB, htsnd, true_and] using hhon
      obtain ⟨I, hlch, hcard⟩ : ∃ I,
          s.stA.lch = payloadChunks ecCt0 ct0 I ∧
            I.card < ecCt0.ec.nchunk := by
        simpa only [ChunksAConsistent, hct0, hoff] using hInv.chunksA
      have hstep := decode_insert_honest ecCt0 hCt0Correct ct0 I i hcard
      rcases hstep with ⟨hcard', hdec⟩ | ⟨hcard', hdec⟩
      · let stA0 : StA onoff Sym :=
            { s.stA with ct0 := none, lch := insert ch s.stA.lch }
        let stA' := recvAAckStep kem onoff stA0 ack s.stA.t
        have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
              (some ch, ack, s.stA.t, some 0) =
            some (none, s.stA.t - 1, stA') := by
          simp only [recvA, ↓reduceIte, hct0, Fin.isValue, hch, hlch, hdec, Bool.and_eq_true,
              beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true,
              recvAAckStep, BEq.rfl, Bool.and_true, stA', stA0]
        rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
          mem_support_pure_iff] at hz
        subst z
        have hsame := reachableInv_after_recvA_same kem onoff ecEk ecCt0 ecCt1
          s T hInv stA'
        simp only [eq_self, decide_true, Bool.and_true] at hsame
        simp only [SCKAScheme.recvAUpdate,
          htsnd, hknown, Bool.and_true, beq_eq_decide, decide_true]
        apply hsame
        · simp only [recvAAckStep_t, stA', stA0]
        · simp only [recvAAckStep_dkA, stA', stA0]
        · simp only [recvAAckStep_ekA, stA', stA0]
        · intro ct0' hct0'
          simp only [recvAAckStep_ct0, reduceCtorEq, stA', stA0] at hct0'
        · unfold ChunksAConsistent
          rw [show stA'.ct0 = none by
            simp only [stA', recvAAckStep_ct0, stA0]]
          rw [show stA'.t = s.stA.t by
            simp only [stA', recvAAckStep_t, stA0], hoff]
          refine ⟨insert (counterIndex ecCt0 i) I, ?_, hcard'⟩
          rw [show stA'.lch = insert ch s.stA.lch by
            simp only [stA', recvAAckStep_lch, stA0], hch, hlch]
          exact insert_payloadChunks ecCt0 ct0 I i
        · simp only [hct0, Option.isSome_none, Bool.false_eq_true, recvAAckStep_ct0, imp_self, stA',
            stA0]
        · simpa [stA', stA0, hct0] using hInv.ct0Ack.1
      · let stA0 : StA onoff Sym :=
            { s.stA with
              ct0 := some ct0
              lch := ∅
              ack := { s.stA.ack with ctRec := true } }
        let stA' := recvAAckStep kem onoff stA0 ack s.stA.t
        have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
              (some ch, ack, s.stA.t, some 0) =
            some (none, s.stA.t - 1, stA') := by
          simp only [recvA, ↓reduceIte, hct0, Fin.isValue, hch, hlch, hdec, Bool.and_eq_true,
              beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true,
              recvAAckStep, BEq.rfl, Bool.and_true, stA', stA0]
        rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
          mem_support_pure_iff] at hz
        subst z
        have hsame := reachableInv_after_recvA_same kem onoff ecEk ecCt0 ecCt1
          s T hInv stA'
        simp only [eq_self, decide_true, Bool.and_true] at hsame
        simp only [SCKAScheme.recvAUpdate,
          htsnd, hknown, Bool.and_true, beq_eq_decide, decide_true]
        apply hsame
        · simp only [recvAAckStep_t, stA', stA0]
        · simp only [recvAAckStep_dkA, stA', stA0]
        · simp only [recvAAckStep_ekA, stA', stA0]
        · intro ct0' hct0'
          have : ct0' = ct0 := by
            have hback : ct0 = ct0' := by
              simpa [stA', stA0] using hct0'
            exact hback.symm
          subst ct0'
          exact ⟨st, by simpa only [recvAAckStep_t, stA', stA0] using hoff⟩
        · cases hon : (T s.stA.t).on with
          | none => simp only [ChunksAConsistent, recvAAckStep_ct0, recvAAckStep_t, hoff,
              Option.some.injEq, Prod.mk.injEq, and_true, exists_eq', hon, recvAAckStep_lch,
              and_self, stA', stA0]
          | some pair =>
              rcases pair with ⟨ct1, key⟩
              unfold ChunksAConsistent
              rw [show stA'.ct0 = some ct0 by
                simp only [stA', recvAAckStep_ct0, stA0]]
              rw [show stA'.t = s.stA.t by
                simp only [stA', recvAAckStep_t, stA0], hon]
              refine ⟨⟨st, hoff⟩, ∅, ?_, hCt1Pos⟩
              rw [show stA'.lch = ∅ by
                simp only [stA', recvAAckStep_lch, stA0]]
              simp only [payloadChunks, ErasureCode.encodeChunks, Finset.map_empty]
        · simp only [recvAAckStep_ct0, Option.isSome_some, implies_true, stA', stA0]
        · simp only [recvAAckStep_ctRec, recvAAckStep_ct0, Option.isSome_some, imp_self, stA', stA0]

/-- The `ct₁`-chunk case of `oracleRecvA_preserves_reachableInv_of_recv`. -/
private lemma oracleRecvA_reachableInv_ct1Chunk
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1Correct : ecCt1.ec.Correct)
    {Rand : Type}
    (scka : SCKAScheme ProbComp Unit (StA onoff Sym) (StB onoff Sym) K (Message Sym) Rand)
    (decapsDet : SK → C → Option K)
    (hRecv : scka.recvA = recvA kem onoff decapsDet ecCt0 ecCt1)
    (n : ℕ)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (hDecaps : ∀ dk ct0 ct1 key,
      s.stA.dkA = some dk → s.stA.ct0 = some ct0 →
      s.stB.ct1 = some ct1 → s.keyB s.stA.t = some key →
      decapsDet dk (onoff.split.symm (ct0, ct1)) = some key)
    (htAB : s.stA.t = s.stB.t)
    (ch : ℕ × Sym) (ack : Ack) (tsnd : ℕ)
    (hentry : s.msgB n = some ((some ch, ack, s.stA.t, some 1), tsnd))
    (hhon : HonestMessageB kem onoff ecCt0 ecCt1 T ((some ch, ack, s.stA.t, some 1), tsnd))
    (htsnd : tsnd = s.stA.t - 1)
    (z : Option (ℕ × Option ℕ) ×
      SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hz : z ∈ support ((SCKAScheme.oracleRecvA scka n).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 z.2 := by
  have hknown := hInv.knownPrefixA
    (tcur := max s.tcurA (s.stA.t - 1))
    (max_le hInv.tcurA le_rfl)
  cases hdk : s.stA.dkA with
  | none =>
      obtain ⟨ct1, key, i, hon, _⟩ : ∃ ct1 key i,
          (T s.stA.t).on = some (ct1, key) ∧
            ch = ecCt1.encode ct1 i := by
        simpa only [exists_and_left, exists_and_right, HonestMessageB, htsnd, true_and] using hhon
      have hkp := (T s.stA.t).on_keypair (by simp only [hon, Option.isSome_some])
      rw [hInv.keypairA] at hkp
      simp only [Option.map₂, hdk, Option.map_none, Option.bind_fun_none, Option.isSome_none,
          Bool.false_eq_true] at hkp
  | some dk =>
    cases hct0 : s.stA.ct0 with
    | none =>
        obtain ⟨ct1, key, i, hon, _⟩ : ∃ ct1 key i,
            (T s.stA.t).on = some (ct1, key) ∧
              ch = ecCt1.encode ct1 i := by
          simpa only [exists_and_left, exists_and_right, HonestMessageB, htsnd, true_and] using hhon
        have hsome := hInv.ct0Ack.2.2.2 (by simp only [hon, Option.isSome_some])
        simp only [hct0, Option.isSome_none, Bool.false_eq_true] at hsome
    | some ct0 =>
      obtain ⟨ct1, key, i, hon, hch⟩ : ∃ ct1 key i,
          (T s.stA.t).on = some (ct1, key) ∧
            ch = ecCt1.encode ct1 i := by
        simpa only [exists_and_left, exists_and_right, HonestMessageB, htsnd, true_and] using hhon
      obtain ⟨hoffWitness, I, hlch, hcard⟩ :
          (∃ st, (T s.stA.t).off = some (st, ct0)) ∧
          ∃ I, s.stA.lch = payloadChunks ecCt1 ct1 I ∧
            I.card < ecCt1.ec.nchunk := by
        simpa only [ChunksAConsistent, hct0, hon] using hInv.chunksA
      obtain ⟨st, hoff⟩ := hoffWitness
      have hstep := decode_insert_honest ecCt1 hCt1Correct ct1 I i hcard
      rcases hstep with ⟨hcard', hdec⟩ | ⟨hcard', hdec⟩
      · let stA0 : StA onoff Sym :=
            { s.stA with lch := insert ch s.stA.lch }
        let stA' := recvAAckStep kem onoff stA0 ack s.stA.t
        have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
              (some ch, ack, s.stA.t, some 1) =
            some (none, s.stA.t - 1, stA') := by
          simp only [recvA, ↓reduceIte, hct0, Fin.isValue, hch, hlch, hdec, hdk, Bool.and_eq_true,
              beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true,
              recvAAckStep, BEq.rfl, Bool.and_true, stA', stA0]
        rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
          mem_support_pure_iff] at hz
        subst z
        have hsame := reachableInv_after_recvA_same kem onoff ecEk ecCt0 ecCt1
          s T hInv stA'
        simp only [eq_self, decide_true, Bool.and_true] at hsame
        simp only [SCKAScheme.recvAUpdate,
          htsnd, hknown, Bool.and_true, beq_eq_decide, decide_true]
        apply hsame
        · simp only [recvAAckStep_t, stA', stA0]
        · simp only [recvAAckStep_dkA, stA', stA0]
        · simp only [recvAAckStep_ekA, stA', stA0]
        · intro ct0' hct0'
          have : ct0' = ct0 := by
            have hold : s.stA.ct0 = some ct0' := by
              simpa [stA', stA0] using hct0'
            exact (Option.some.inj (hct0.symm.trans hold)).symm
          subst ct0'
          exact ⟨st, by simpa only [recvAAckStep_t, stA', stA0] using hoff⟩
        · unfold ChunksAConsistent
          rw [show stA'.ct0 = some ct0 by
            simp only [stA', recvAAckStep_ct0, stA0, hct0]]
          rw [show stA'.t = s.stA.t by
            simp only [stA', recvAAckStep_t, stA0], hon]
          refine ⟨⟨st, hoff⟩, insert (counterIndex ecCt1 i) I, ?_, hcard'⟩
          rw [show stA'.lch = insert ch s.stA.lch by
            simp only [stA', recvAAckStep_lch, stA0], hch, hlch]
          exact insert_payloadChunks ecCt1 ct1 I i
        · simp only [recvAAckStep_ct0, imp_self, stA', stA0]
        · simpa [stA', stA0] using hInv.ct0Ack.1
      · have hct1B : s.stB.ct1 = some ct1 := by
          have hmap := hInv.onB
          rw [← htAB, hon] at hmap
          exact hmap.symm
        have hkeyB : s.keyB s.stA.t = some key := by
          rw [hInv.keyB]
          simp only [EpochTranscript.key, hon, Option.map_some]
        have hdecaps := hDecaps dk ct0 ct1 key hdk hct0 hct1B hkeyB
        have hkey : (T s.stA.t).key = some key := by
          simp only [EpochTranscript.key, hon, Option.map_some]
        have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
              (some ch, ack, s.stA.t, some 1) =
            some (some (s.stA.t, key), s.stA.t - 1,
              { s.stA with
                dkA := none
                ekA := none
                ct0 := none
                t := s.stA.t + 1
                lch := ∅
                ack := { ekRec := false, ctRec := false } }) := by
          simp only [recvA, ↓reduceIte, hct0, Fin.isValue, hch, hlch, hdec, hdk, hdecaps,
              Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
              Nat.add_eq_left, one_ne_zero, and_false]
        rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
          mem_support_pure_iff] at hz
        subst z
        simpa only [SCKAScheme.recvAUpdate, htsnd, BEq.rfl, Bool.and_true, beq_eq_decide,
            decide_true] using
          reachableInv_after_recvA_advance kem onoff ecEk ecCt0 ecCt1
            s T hInv key htAB hkey

/-- If the erasure codes `ecCt0` and `ecCt1` are correct, `ecCt1` has at least one chunk, and
`decapsDet` returns B's recorded key, then A's receive preserves `reachableInv`. -/
lemma oracleRecvA_preserves_reachableInv_of_recv
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0Correct : ecCt0.ec.Correct)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1Correct : ecCt1.ec.Correct)
    (hCt1Pos : 0 < ecCt1.ec.nchunk)
    {Rand : Type}
    (scka : SCKAScheme ProbComp Unit (StA onoff Sym) (StB onoff Sym) K (Message Sym) Rand)
    (decapsDet : SK → C → Option K)
    (hRecv : scka.recvA = recvA kem onoff decapsDet ecCt0 ecCt1)
    (n : ℕ)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hDecaps : ∀ dk ct0 ct1 key,
      s.stA.dkA = some dk → s.stA.ct0 = some ct0 →
      s.stB.ct1 = some ct1 → s.keyB s.stA.t = some key →
      decapsDet dk (onoff.split.symm (ct0, ct1)) = some key)
    (z : Option (ℕ × Option ℕ) ×
      SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hz : z ∈ support
      ((SCKAScheme.oracleRecvA scka n).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 z.2 := by
  rcases hs with ⟨T, hInv⟩
  cases hentry : s.msgB n with
  | none =>
      rw [SCKAScheme.oracleRecvA_run_eq_of_none _ _ hentry, mem_support_pure_iff] at hz
      subst z
      exact ⟨T, hInv⟩
  | some entry =>
      rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
      have hhon := hInv.msgB n ((ch?, ack, t, b?), tsnd) hentry
      have htsnd : tsnd = t - 1 := by
        have hparts := hhon
        simp only [HonestMessageB] at hparts
        exact hparts.1
      have htbound := hInv.msgBEpoch n (ch?, ack, t, b?) tsnd hentry
      change t ≤ s.stB.t at htbound
      by_cases ht : t = s.stA.t
      · subst t
        have htAB : s.stA.t = s.stB.t :=
          Nat.le_antisymm htbound hInv.epochs.1
        have hknown := hInv.knownPrefixA
          (tcur := max s.tcurA (s.stA.t - 1))
          (max_le hInv.tcurA le_rfl)
        cases ch? with
        | none =>
            have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA (none, ack, s.stA.t, b?) =
                some (none, s.stA.t - 1, recvAAckStep kem onoff s.stA ack s.stA.t) := by
              simp only [recvA, ↓reduceIte, Fin.isValue, reduceCtorEq, imp_self, implies_true,
                  Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.bind_eq_bind,
                  Option.bind_some, and_true, recvAAckStep, BEq.rfl, Bool.and_true]
            rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
              mem_support_pure_iff] at hz
            subst z
            simpa only [SCKAScheme.recvAUpdate, htsnd, BEq.rfl, Bool.and_true, hknown,
                decide_true] using
              reachableInv_after_recvA_ackOnly kem onoff ecEk ecCt0 ecCt1
                s T hInv ack
        | some ch =>
          cases b? with
          | none =>
              have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA
                    (some ch, ack, s.stA.t, none) =
                  some (none, s.stA.t - 1, recvAAckStep kem onoff s.stA ack s.stA.t) := by
                simp only [recvA, ↓reduceIte, Fin.isValue, reduceCtorEq, Option.some.injEq,
                    imp_false, IsEmpty.forall_iff, implies_true, Bool.and_eq_true, beq_iff_eq,
                    Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_true, recvAAckStep,
                    BEq.rfl, Bool.and_true]
              rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
                mem_support_pure_iff] at hz
              subst z
              simpa only [SCKAScheme.recvAUpdate, htsnd, BEq.rfl, Bool.and_true, hknown,
                  decide_true] using
                reachableInv_after_recvA_ackOnly kem onoff ecEk ecCt0 ecCt1
                  s T hInv ack
          | some b =>
            fin_cases b
            · exact oracleRecvA_reachableInv_ct0Chunk kem onoff ecEk ecCt0 hCt0Correct ecCt1
                hCt1Pos scka decapsDet hRecv n s T hInv ch ack tsnd hentry hhon htsnd z hz
            · exact oracleRecvA_reachableInv_ct1Chunk kem onoff ecEk ecCt0 ecCt1 hCt1Correct
                scka decapsDet hRecv n s T hInv hDecaps htAB ch ack tsnd hentry hhon htsnd z hz
      · have htle : t ≤ s.stA.t := htbound.trans hInv.epochs.1
        have htlt : t < s.stA.t := by omega
        have hne : s.stA.t ≠ t := Ne.symm ht
        have hknown := hInv.knownPrefixA
          (tcur := max s.tcurA (t - 1))
          (max_le hInv.tcurA (by omega))
        have hrecv : recvA kem onoff decapsDet ecCt0 ecCt1 s.stA (ch?, ack, t, b?) =
            some (none, t - 1, s.stA) := by
          simp only [recvA, hne, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        rw [SCKAScheme.oracleRecvA_run_eq_of_accept _ _ hentry (hRecv.symm ▸ hrecv),
          mem_support_pure_iff] at hz
        subst z
        simpa only [SCKAScheme.recvAUpdate, htsnd, BEq.rfl, Bool.and_true, hknown,
            decide_true] using
          reachableInv_after_recvA_stale kem onoff ecEk ecCt0 ecCt1
            s T hInv t htlt

/-- A's receive preserves `reachableInv` under `CurrentKEMCorrect`. -/
lemma oracleRecvA_preserves_reachableInv
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0Correct : ecCt0.ec.Correct)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1Correct : ecCt1.ec.Correct)
    (hCt1Pos : 0 < ecCt1.ec.nchunk)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (n : ℕ)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hs : reachableInv kem onoff ecEk ecCt0 ecCt1 s)
    (hCurrent : CurrentKEMCorrect kem onoff hDet s)
    (z : Option (ℕ × Option ℕ) ×
      SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (hz : z ∈ support
      ((SCKAScheme.oracleRecvA (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) n).run s)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1 z.2 :=
  oracleRecvA_preserves_reachableInv_of_recv kem onoff ecEk ecCt0 hCt0Correct ecCt1
    hCt1Correct hCt1Pos (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak) hDet.decapsDet
    rfl n s hs hCurrent z hz

end RecvA

end oppUniKemCKA
