/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant

/-!
# SendB Preserves the Reachability Invariant

With positive chunk counts for both ciphertext erasure codes, B's sends preserve `reachableInv`
and record newly sampled encapsulations in the transcript (`oracleSendB_preserves_reachableInv`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme

namespace oppUniKemCKA

universe u

variable {K PK SK C Sym : Type}

open SCKAScheme.sckaCorrectnessSpec
open ErasureCodePayload

section SendB

variable [DecidableEq Sym]

omit [DecidableEq Sym] in
/-- Recording B's next honest message without changing the transcript preserves
`reachableInv`. -/
private lemma reachableInv_after_sendB_same
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (ich : ℕ) (msg : Message Sym)
    (hhon : HonestMessageB kem onoff ecCt0 ecCt1 T (msg, s.stB.t - 1)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stB := { s.stB with ich := ich }
        tcurB := s.stB.t - 1
        msgB := Function.update s.msgB (s.nB + 1) (some (msg, s.stB.t - 1))
        nB := s.nB + 1
        correct := s.correct && decide (s.tcurB ≤ s.stB.t - 1) } := by
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, hInv.tcurB, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact hInv.tcurA
  · exact le_rfl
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
  · intro n entry hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hn
      subst entry
      exact hhon
    · simp only [Function.update_of_ne hnew] at hn
      exact hInv.msgB n entry hn
  · exact hInv.msgAEpoch
  · intro n ρ tsnd hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact HonestMessageB.epoch_le hInv.epochPosB hhon
    · simp only [Function.update_of_ne hnew] at hn
      exact hInv.msgBEpoch n ρ tsnd hn
  · exact hInv.ct0Ack

omit [DecidableEq Sym] in
/-- Adding a fresh offline encapsulation and recording B's honest message
preserves `reachableInv`. -/
private lemma reachableInv_after_sendB_newOff
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0Pos : 0 < ecCt0.ec.nchunk)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (st : onoff.St) (ct0 : onoff.C₀)
    (hmem : (st, ct0) ∈ support onoff.encapsOff)
    (hct0 : s.stB.ct0 = none)
    (honNone : (T s.stB.t).on = none)
    (ich : ℕ) (msg : Message Sym)
    (hhon : let tr' := (T s.stB.t).setOff st ct0 hmem honNone
      let T' := Function.update T s.stB.t tr'
      HonestMessageB kem onoff ecCt0 ecCt1 T' (msg, s.stB.t - 1)) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stB := { s.stB with stCt := some st, ct0 := some ct0, ich := ich }
        tcurB := s.stB.t - 1
        msgB := Function.update s.msgB (s.nB + 1) (some (msg, s.stB.t - 1))
        nB := s.nB + 1
        correct := s.correct && decide (s.tcurB ≤ s.stB.t - 1) } := by
  dsimp only at hhon ⊢
  have hst : s.stB.stCt = none := by
    simpa only [hct0, Option.isSome_none, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] using hInv.offBShape
  have hoff : (T s.stB.t).off = none := by
    simpa only [hst, hct0, Option.map₂_none_right] using hInv.offB
  let tr' := (T s.stB.t).setOff st ct0 hmem honNone
  let T' := Function.update T s.stB.t tr'
  have hTKey : ∀ t, (T' t).key = (T t).key := by
    intro t
    by_cases ht : t = s.stB.t
    · subst t
      simp only [EpochTranscript.key, EpochTranscript.setOff, honNone, Function.update_self,
          Option.map_none, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTKp : ∀ t, (T' t).keypair = (T t).keypair := by
    intro t
    by_cases ht : t = s.stB.t
    · subst t; simp only [EpochTranscript.setOff, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTOn : ∀ t, (T' t).on = (T t).on := by
    intro t
    by_cases ht : t = s.stB.t
    · subst t; simp only [EpochTranscript.setOff, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  refine ⟨T', ?_⟩
  constructor
  · simp only [hInv.correct, hInv.tcurB, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact hInv.tcurA
  · exact le_rfl
  · exact hInv.keypairAShape
  · simp only [Option.isSome_some]
  · simpa only [hTKp s.stA.t] using hInv.keypairA
  · simp only [EpochTranscript.setOff, Function.update_self, Option.map₂_coe_right, Option.map_some,
      T', tr']
  · simpa only [hTOn s.stB.t] using hInv.onB
  · intro pk hpk
    obtain ⟨sk, htr⟩ := hInv.decodedEk pk hpk
    exact ⟨sk, by simpa only [hTKp s.stB.t] using htr⟩
  · intro ct0' hct0'
    obtain ⟨st', htr⟩ := hInv.decodedCt0 ct0' hct0'
    refine ⟨st', ?_⟩
    by_cases ht : s.stA.t = s.stB.t
    · rw [ht, hoff] at htr
      contradiction
    · simpa [T', Function.update, ht] using htr
  · by_cases ht : s.stA.t = s.stB.t
    · cases hctA : s.stA.ct0 with
      | some ct0' =>
          obtain ⟨st', hbad⟩ := hInv.decodedCt0 ct0' hctA
          rw [ht] at hbad
          rw [hoff] at hbad
          contradiction
      | none =>
          have hlch : s.stA.lch = ∅ := by
            simpa only [ChunksAConsistent, hctA, ht, hoff] using hInv.chunksA
          simp only [ChunksAConsistent, hctA, ht]
          have hcurrentOff : (T' s.stB.t).off = some (st, ct0) := by
            simp only [EpochTranscript.setOff, Function.update_self, T', tr']
          rw [hcurrentOff]
          exact ⟨∅,
            by simp only [hlch, payloadChunks, ErasureCode.encodeChunks, Finset.map_empty], hCt0Pos⟩
    · simpa [ChunksAConsistent, T', Function.update, ht] using hInv.chunksA
  · simpa only [ChunksBConsistent, hTKp s.stB.t] using hInv.chunksB
  · intro t ht0 hlt
    simpa only [hTKey t] using hInv.pastComplete t ht0 hlt
  · intro t hlt
    simpa only [hTKp t] using hInv.futureKeypair t hlt
  · intro t hlt
    have hne : t ≠ s.stB.t := Nat.ne_of_gt hlt
    simpa [T', hne] using hInv.futureOff t hlt
  · intro t hlt
    simpa only [hTOn t] using hInv.futureOn t hlt
  · simpa only [hTOn 0] using hInv.zeroOn
  · intro t; simpa only [hTKey t] using hInv.keyA t
  · intro t; simpa only [hTKey t] using hInv.keyB t
  · intro n entry hn
    have hold := hInv.msgA n entry hn
    rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
    simp only [HonestMessageA] at hold ⊢
    rcases hold with ⟨htsnd, hb, hold⟩
    refine ⟨htsnd, hb, ?_⟩
    cases ch? with
    | none => trivial
    | some ch =>
        obtain ⟨pk, sk, i, htr, hch⟩ := hold
        exact ⟨pk, sk, i, by simpa only [hTKp t] using htr, hch⟩
  · intro n entry hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hn
      subst entry
      exact hhon
    · simp only [Function.update_of_ne hnew] at hn
      have hold := hInv.msgB n entry hn
      rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
      simp only [HonestMessageB] at hold ⊢
      rcases hold with ⟨htsnd, hold⟩
      refine ⟨htsnd, ?_⟩
      rcases ch? with _ | ch
      · trivial
      rcases b? with _ | b
      · exact hold
      fin_cases b
      · obtain ⟨st', ct0', i, htr, hch⟩ := hold
        by_cases ht : t = s.stB.t
        · subst t
          rw [hoff] at htr
          contradiction
        · exact ⟨st', ct0', i, by simpa only [ne_eq, ht, not_false_eq_true, Function.update_of_ne,
            T'] using htr, hch⟩
      · obtain ⟨ct1, key, i, htr, hch⟩ := hold
        exact ⟨ct1, key, i, by simpa only [hTOn t] using htr, hch⟩
  · exact hInv.msgAEpoch
  · intro n ρ tsnd hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact HonestMessageB.epoch_le hInv.epochPosB hhon
    · simp only [Function.update_of_ne hnew] at hn
      exact hInv.msgBEpoch n ρ tsnd hn
  · refine ⟨hInv.ct0Ack.1, hInv.ct0Ack.2.1, hInv.ct0Ack.2.2.1, ?_⟩
    simpa only [hTOn s.stA.t] using hInv.ct0Ack.2.2.2

omit [DecidableEq Sym] in
/-- Adding a fresh online encapsulation and derived key while recording B's
first online chunk preserves `reachableInv`. -/
private lemma reachableInv_after_sendB_newOn
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1Pos : 0 < ecCt1.ec.nchunk)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (pk : PK) (sk : SK) (st : onoff.St) (ct0 : onoff.C₀)
    (ct1 : onoff.C₁) (key : K)
    (hkp : (T s.stB.t).keypair = some (pk, sk))
    (hoff : (T s.stB.t).off = some (st, ct0))
    (hon : (T s.stB.t).on = none)
    (_hek : s.stB.ekA = some pk) (_hst : s.stB.stCt = some st)
    (_hct0 : s.stB.ct0 = some ct0)
    (hack : s.stB.ack.ctRec = true)
    (hmem : (ct1, key) ∈ support (onoff.encapsOn st pk)) :
    let msg : Message Sym :=
      (some (ecCt1.encode ct1 1), s.stB.ack, s.stB.t, some 1)
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stB := { s.stB with ct1 := some ct1, ich := 1 }
        tcurB := s.stB.t - 1
        keyB := Function.update s.keyB s.stB.t (some key)
        msgB := Function.update s.msgB (s.nB + 1) (some (msg, s.stB.t - 1))
        nB := s.nB + 1
        correct := s.correct
          && decide (s.tcurB ≤ s.stB.t - 1)
          && (s.keyB s.stB.t).isNone
          && ((s.keyA s.stB.t).isNone || s.keyA s.stB.t == some key)
          && SCKAScheme.knownPrefix (Function.update s.keyB s.stB.t (some key))
            (s.stB.t - 1) } := by
  dsimp only
  have htEq : s.stA.t = s.stB.t := by
    have hnlt : ¬ s.stB.t < s.stA.t := by
      intro hlt
      have hcomplete := hInv.pastComplete s.stB.t hInv.epochPosB hlt
      simp only [EpochTranscript.key, hon, Option.map_none, Option.isSome_none,
          Bool.false_eq_true] at hcomplete
    exact Nat.le_antisymm (Nat.le_of_not_gt hnlt) hInv.epochs.1
  have hctASome : s.stA.ct0.isSome := hInv.ct0Ack.2.2.1 hack htEq.symm
  -- `Nat.le_antisymm` above already closes the epoch equality; the following
  -- support fact determines the transcript installed at the current epoch.
  let tr' := (T s.stB.t).setOn ct1 key (by simp only [hkp, Option.isSome_some]) (by simp only [hoff,
      Option.isSome_some]) (by
    intro pk' sk' st' ct0' hkp' hoff'
    have hpairs := hkp'.symm.trans hkp
    have hoffs := hoff'.symm.trans hoff
    have hp : pk' = pk := congrArg Prod.fst (Option.some.inj hpairs)
    have hs : st' = st := congrArg Prod.fst (Option.some.inj hoffs)
    subst pk'; subst st'
    exact hmem)
  let T' := Function.update T s.stB.t tr'
  have hTKp : ∀ t, (T' t).keypair = (T t).keypair := by
    intro t
    by_cases ht : t = s.stB.t
    · subst t; simp only [EpochTranscript.setOn, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTOff : ∀ t, (T' t).off = (T t).off := by
    intro t
    by_cases ht : t = s.stB.t
    · subst t; simp only [EpochTranscript.setOn, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTKeyOther : ∀ t, t ≠ s.stB.t → (T' t).key = (T t).key := by
    intro t ht
    simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hkeyCurrent : (T' s.stB.t).key = some key := by
    simp only [EpochTranscript.key, EpochTranscript.setOn, Function.update_self, Option.map_some,
        T', tr']
  have hkeyBOld : s.keyB s.stB.t = none := by
    rw [hInv.keyB, EpochTranscript.key, hon]
    rfl
  have hkeyAOld : s.keyA s.stB.t = none := by
    simp only [hInv.keyA, htEq, lt_self_iff_false, ↓reduceIte, ite_self]
  have hknown :
      SCKAScheme.knownPrefix (Function.update s.keyB s.stB.t (some key)) (s.stB.t - 1) = true := by
    exact SCKAScheme.knownPrefix_update_some
      (hInv.knownPrefixB (tcur := s.stB.t - 1) le_rfl) s.stB.t key
  refine ⟨T', ?_⟩
  constructor
  · simp only [hInv.correct, hInv.tcurB, decide_true, Bool.and_self, hkeyBOld, Option.isNone_none,
      hkeyAOld, Option.none_beq_some, Bool.or_false, hknown]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact hInv.tcurA
  · exact le_rfl
  · exact hInv.keypairAShape
  · exact hInv.offBShape
  · simpa only [hTKp s.stA.t] using hInv.keypairA
  · simpa only [hTOff s.stB.t] using hInv.offB
  · simp only [EpochTranscript.setOn, Function.update_self, Option.map_some, T', tr']
  · intro pk' hpk'
    obtain ⟨sk', htr⟩ := hInv.decodedEk pk' hpk'
    exact ⟨sk', by simpa only [hTKp s.stB.t] using htr⟩
  · intro ct0' hct0'
    obtain ⟨st', htr⟩ := hInv.decodedCt0 ct0' hct0'
    exact ⟨st', by simpa only [hTOff s.stA.t] using htr⟩
  · cases hctA : s.stA.ct0 with
    | none => simp only [hctA, Option.isSome_none, Bool.false_eq_true] at hctASome
    | some ct0A =>
        have hlch : s.stA.lch = ∅ := by
          have hc : (∃ stA, (T s.stB.t).off = some (stA, ct0A)) ∧
              s.stA.lch = ∅ := by
            simpa only [ChunksAConsistent, hctA, htEq, hon] using hInv.chunksA
          exact hc.2
        have hoffA := hInv.decodedCt0 ct0A hctA
        rw [htEq] at hoffA
        rcases hoffA with ⟨stA, hoffA⟩
        have hct : ct0A = ct0 := by
          exact congrArg Prod.snd (Option.some.inj (hoffA.symm.trans hoff))
        subst ct0A
        unfold ChunksAConsistent
        rw [hctA]
        constructor
        · exact ⟨st, by simpa only [htEq, hTOff s.stB.t] using hoff⟩
        · have hon' : (T' s.stA.t).on = some (ct1, key) := by
            simp only [EpochTranscript.setOn, htEq, Function.update_self, T', tr']
          rw [hon']
          exact ⟨∅,
            by simp only [hlch, payloadChunks, ErasureCode.encodeChunks, Finset.map_empty], hCt1Pos⟩
  · simpa only [ChunksBConsistent, hTKp s.stB.t] using hInv.chunksB
  · intro t ht0 hlt
    have hne : t ≠ s.stB.t := Nat.ne_of_lt (by simpa only [htEq] using hlt)
    simpa only [hTKeyOther t hne] using hInv.pastComplete t ht0 hlt
  · intro t hlt
    simpa only [hTKp t] using hInv.futureKeypair t hlt
  · intro t hlt
    simpa only [hTOff t] using hInv.futureOff t hlt
  · intro t hlt
    have hne : t ≠ s.stB.t := Nat.ne_of_gt hlt
    simpa [T', hne] using hInv.futureOn t hlt
  · have hne : (0 : ℕ) ≠ s.stB.t := hInv.epochPosB.ne
    simpa [T', hne] using hInv.zeroOn
  · intro t
    by_cases ht0 : t = 0
    · simp only [ht0, hInv.keyA, ↓reduceIte]
    by_cases hlt : t < s.stA.t
    · have hne : t ≠ s.stB.t := by omega
      simpa only [ht0, ↓reduceIte, hlt, hTKeyOther t hne] using hInv.keyA t
    · simpa only [ht0, ↓reduceIte, hlt] using hInv.keyA t
  · intro t
    by_cases ht : t = s.stB.t
    · subst t
      simp only [Function.update, ↓reduceDIte, hkeyCurrent]
    · simp only [Function.update, ht, ↓reduceDIte, hInv.keyB, hTKeyOther t ht]
  · intro n entry hn
    have hold := hInv.msgA n entry hn
    rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
    simp only [HonestMessageA] at hold ⊢
    rcases hold with ⟨htsnd, hb, hold⟩
    refine ⟨htsnd, hb, ?_⟩
    cases ch? with
    | none => trivial
    | some ch =>
        obtain ⟨pk', sk', i, htr, hch⟩ := hold
        exact ⟨pk', sk', i, by simpa only [hTKp t] using htr, hch⟩
  · intro n entry hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hn
      subst entry
      change s.stB.t - 1 = s.stB.t - 1 ∧ ∃ ct1' key' i,
        (T' s.stB.t).on = some (ct1', key') ∧
          ecCt1.encode ct1 1 = ecCt1.encode ct1' i
      exact ⟨rfl, ct1, key, 1, by simp only [EpochTranscript.setOn, Function.update_self, T',
          tr'], rfl⟩
    · simp only [Function.update_of_ne hnew] at hn
      have hold := hInv.msgB n entry hn
      rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
      simp only [HonestMessageB] at hold ⊢
      rcases hold with ⟨htsnd, hold⟩
      refine ⟨htsnd, ?_⟩
      rcases ch? with _ | ch
      · trivial
      rcases b? with _ | b
      · exact hold
      fin_cases b
      · obtain ⟨st', ct0', i, htr, hch⟩ := hold
        exact ⟨st', ct0', i, by simpa only [hTOff t] using htr, hch⟩
      · obtain ⟨ct1', key', i, htr, hch⟩ := hold
        by_cases ht : t = s.stB.t
        · subst t
          rw [hon] at htr
          contradiction
        · exact ⟨ct1', key', i, by simpa only [ne_eq, ht, not_false_eq_true, Function.update_of_ne,
            T'] using htr, hch⟩
  · exact hInv.msgAEpoch
  · intro n ρ tsnd hn
    by_cases hnew : n = s.nB + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      change s.stB.t ≤ s.stB.t
      exact le_rfl
    · simp only [Function.update_of_ne hnew] at hn
      exact hInv.msgBEpoch n ρ tsnd hn
  · exact ⟨hInv.ct0Ack.1, hInv.ct0Ack.2.1, hInv.ct0Ack.2.2.1, fun _ => hctASome⟩

/-- With positive chunk counts for both ciphertext erasure codes, B's send preserves `reachableInv`.
-/
lemma oracleSendB_preserves_reachableInv
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym) (hCt0Pos : 0 < ecCt0.ec.nchunk)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym) (hCt1Pos : 0 < ecCt1.ec.nchunk)
    (leak : KEMScheme.OnOffRandLeak kem onoff) :
    QueryImpl.PreservesInv
      (SCKAScheme.oracleSendB (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
      (reachableInv kem onoff ecEk ecCt0 ecCt1) := by
  intro _ s hs z hz
  rcases hs with ⟨T, hInv⟩
  have hknown : SCKAScheme.knownPrefix s.keyB (s.stB.t - 1) = true :=
    hInv.knownPrefixB (tcur := s.stB.t - 1) le_rfl
  -- The query runs `sendB` on B's state; `out` is its result.
  obtain ⟨out, hout, rfl⟩ := (SCKAScheme.mem_support_oracleSendB_run_iff _ _ _).mp hz
  cases hct0 : s.stB.ct0 with
  | some ct0 =>
      have hstSome : s.stB.stCt.isSome := by simpa only [hct0,
          Option.isSome_some] using hInv.offBShape
      obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hstSome
      have hoff : (T s.stB.t).off = some (st, ct0) := by
        simpa only [hst, hct0, Option.map₂_coe_right, Option.map_some] using hInv.offB
      cases hack : !s.stB.ack.ctRec
      case true =>
        have hackFalse : s.stB.ack.ctRec = false := by
          cases h : s.stB.ack.ctRec <;> simp only [h, Bool.not_false, Bool.not_true,
              Bool.false_eq_true] at hack ⊢
        let ich := s.stB.ich + 1
        let msg : Message Sym :=
          (some (ecCt0.encode ct0 ich), s.stB.ack, s.stB.t, some 0)
        have hout' : out = some (none, msg, s.stB.t - 1, { s.stB with ich := ich }) := by
          simpa only [Fin.isValue, hct0, scheme, sendB, Bool.not_eq_eq_eq_not, Bool.not_true,
              bind_pure_comp, pure_bind, hackFalse, ↓reduceIte, MonadAttach.support_pure,
              Set.mem_singleton_iff] using hout
        subst hout'
        simp only [SCKAScheme.sendBUpdate, hknown, Bool.and_true]
        apply reachableInv_after_sendB_same kem onoff ecEk ecCt0 ecCt1
          s T hInv ich msg
        change s.stB.t - 1 = s.stB.t - 1 ∧ ∃ st' ct0' i,
          (T s.stB.t).off = some (st', ct0') ∧
            ecCt0.encode ct0 ich = ecCt0.encode ct0' i
        exact ⟨rfl, st, ct0, ich, hoff, rfl⟩
      case false =>
        have hackTrue : s.stB.ack.ctRec = true := by
          cases h : s.stB.ack.ctRec <;> simp only [h, Bool.not_false, Bool.true_eq_false,
              Bool.not_true] at hack ⊢
        cases hek : s.stB.ekA with
        | none =>
            let msg : Message Sym := (none, s.stB.ack, s.stB.t, none)
            have hout' : out = some (none, msg, s.stB.t - 1, s.stB) := by
              simpa only [scheme, sendB, hct0, Bool.not_eq_eq_eq_not, Bool.not_true, Fin.isValue,
                  bind_pure_comp, pure_bind, hackTrue, Bool.true_eq_false, ↓reduceIte, hek,
                  MonadAttach.support_pure, Set.mem_singleton_iff] using hout
            subst hout'
            simp only [SCKAScheme.sendBUpdate, hknown, Bool.and_true]
            apply reachableInv_after_sendB_same kem onoff ecEk ecCt0 ecCt1
              s T hInv s.stB.ich msg
            simp only [HonestMessageB, and_self, msg]
        | some pk =>
            have hkp := hInv.decodedEk pk hek
            obtain ⟨sk, hkp⟩ := hkp
            cases hct1 : s.stB.ct1 with
            | some ct1 =>
                have honSome : (T s.stB.t).on.isSome := by
                  by_contra hn
                  have hn' := Option.not_isSome_iff_eq_none.mp hn
                  simpa only [hn', Option.map_none, hct1, reduceCtorEq] using hInv.onB
                obtain ⟨pair, hon⟩ := Option.isSome_iff_exists.mp honSome
                rcases pair with ⟨ct1', key⟩
                have hct1eq : ct1' = ct1 := by
                  simpa only [hon, Option.map_some, hct1, Option.some.injEq] using hInv.onB
                subst ct1'
                let ich := s.stB.ich + 1
                let msg : Message Sym :=
                  (some (ecCt1.encode ct1 ich), s.stB.ack, s.stB.t, some 1)
                have hout' : out = some (none, msg, s.stB.t - 1, { s.stB with ich := ich }) := by
                  simpa only [Fin.isValue, hek, hct0, hct1, scheme, sendB, Bool.not_eq_eq_eq_not,
                      Bool.not_true, bind_pure_comp, pure_bind, hackTrue, Bool.true_eq_false,
                      ↓reduceIte, MonadAttach.support_pure, Set.mem_singleton_iff] using hout
                subst hout'
                simp only [SCKAScheme.sendBUpdate, hknown, Bool.and_true]
                apply reachableInv_after_sendB_same kem onoff ecEk ecCt0 ecCt1
                  s T hInv ich msg
                change s.stB.t - 1 = s.stB.t - 1 ∧ ∃ ct1' key' i,
                  (T s.stB.t).on = some (ct1', key') ∧
                    ecCt1.encode ct1 ich = ecCt1.encode ct1' i
                exact ⟨rfl, ct1, key, ich, hon, rfl⟩
            | none =>
                have hon : (T s.stB.t).on = none := by
                  cases h : (T s.stB.t).on with
                  | none => rfl
                  | some pair =>
                      rcases pair with ⟨ct1, key⟩
                      have hbad := hInv.onB
                      simp only [h, Option.map_some, hct1, reduceCtorEq] at hbad
                have hout' : ∃ ct1 key,
                    (ct1, key) ∈ support (onoff.encapsOn st pk) ∧
                    let msg : Message Sym :=
                      (some (ecCt1.encode ct1 1), s.stB.ack, s.stB.t, some 1)
                    some (some (s.stB.t, key), msg, s.stB.t - 1,
                      { s.stB with ct1 := some ct1, ich := 1 }) = out := by
                  simpa only [MonadAttach.mem_support, Fin.isValue, hek, hct0, hst, scheme, sendB,
                      Bool.not_eq_eq_eq_not, Bool.not_true, bind_pure_comp, pure_bind, hackTrue,
                      Bool.true_eq_false, ↓reduceIte, hct1, MonadAttach.support_map, Set.mem_image,
                      Prod.exists] using hout
                obtain ⟨ct1, key, hmem, rfl⟩ := hout'
                simp only [SCKAScheme.sendBUpdate]
                exact reachableInv_after_sendB_newOn kem onoff ecEk ecCt0 ecCt1 hCt1Pos
                  s T hInv pk sk st ct0 ct1 key hkp hoff hon hek hst hct0 hackTrue hmem
  | none =>
      have hstnone : s.stB.stCt = none := by
        simpa only [hct0, Option.isSome_none, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] using hInv.offBShape
      have hoffnone : (T s.stB.t).off = none := by
        simpa only [hstnone, hct0, Option.map₂_none_right] using hInv.offB
      have honnone : (T s.stB.t).on = none := by
        by_contra hn
        simpa only [hoffnone, Option.isSome_none, Bool.false_eq_true] using (T s.stB.t).on_off
          (Option.isSome_iff_ne_none.mpr hn)
      have hackFalse := hInv.ctRecB_eq_false_of_ct0_eq_none hct0
      have hout' : ∃ st ct0,
          (st, ct0) ∈ support onoff.encapsOff ∧
          let msg : Message Sym :=
            (some (ecCt0.encode ct0 1), s.stB.ack, s.stB.t, some 0)
          some (none, msg, s.stB.t - 1,
            { s.stB with stCt := some st, ct0 := some ct0, ich := 1 }) = out := by
        simpa only [MonadAttach.mem_support, Fin.isValue, scheme, sendB, hct0,
            Bool.not_eq_eq_eq_not, Bool.not_true, bind_pure_comp, pure_bind, hackFalse, ↓reduceIte,
            zero_add, MonadAttach.support_map, Set.mem_image, Prod.exists] using hout
      obtain ⟨st, ct0, hmem, rfl⟩ := hout'
      simp only [SCKAScheme.sendBUpdate, hknown, Bool.and_true]
      let old := T s.stB.t
      let tr' := old.setOff st ct0 hmem honnone
      let T' := Function.update T s.stB.t tr'
      apply reachableInv_after_sendB_newOff kem onoff ecEk ecCt0 hCt0Pos ecCt1
        s T hInv st ct0 hmem hct0 honnone 1
        (some (ecCt0.encode ct0 1), s.stB.ack, s.stB.t, some 0)
      change s.stB.t - 1 = s.stB.t - 1 ∧ ∃ st' ct0' i,
        (T' s.stB.t).off = some (st', ct0') ∧
          ecCt0.encode ct0 1 = ecCt0.encode ct0' i
      exact ⟨rfl, st, ct0, 1,
        by simp only [EpochTranscript.setOff, Function.update_self, T', tr'], rfl⟩

end SendB

end oppUniKemCKA
