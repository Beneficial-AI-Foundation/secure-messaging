/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant

/-!
# SendA Preserves the Reachability Invariant

With `ecEk.ec.nchunk > 0`, A's sends preserve `reachableInv` and record newly sampled key pairs
in the transcript (`oracleSendA_preserves_reachableInv`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme

namespace oppUniKemCKA

universe u

variable {K PK SK C Sym : Type}

open SCKAScheme.sckaCorrectnessSpec
open ErasureCodePayload

section SendA

variable [DecidableEq Sym]

omit [DecidableEq Sym] in
/-- If A already holds the current epoch's key pair, sending its next encoded
public-key chunk preserves the same transcript and the reachable invariant. -/
private lemma reachableInv_after_sendA_existing
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (pk : PK) (sk : SK) (hek : s.stA.ekA = some pk) (hdk : s.stA.dkA = some sk) :
    let ich := if s.stA.ack.ekRec then s.stA.ich else s.stA.ich + 1
    let ch? := if s.stA.ack.ekRec then none else some (ecEk.encode pk ich)
    let msg : Message Sym := (ch?, s.stA.ack, s.stA.t, none)
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stA := { s.stA with ich := ich }
        tcurA := s.stA.t - 1
        msgA := Function.update s.msgA (s.nA + 1) (some (msg, s.stA.t - 1))
        nA := s.nA + 1
        correct := s.correct && decide (s.tcurA ≤ s.stA.t - 1) } := by
  dsimp only
  refine ⟨T, ?_⟩
  have hmono : s.tcurA ≤ s.stA.t - 1 := hInv.tcurA
  have hkp : (T s.stA.t).keypair = some (pk, sk) := by
    simpa only [hek, hdk, Option.map₂_coe_right, Option.map_some] using hInv.keypairA
  constructor
  · simp only [hInv.correct, hmono, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact le_rfl
  · exact hInv.tcurB
  · simp only [hek, Option.isSome_some, hdk]
  · exact hInv.offBShape
  · simpa only [hek, hdk, Option.map₂_coe_right, Option.map_some] using hInv.keypairA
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
  · intro n entry hn
    by_cases hnew : n = s.nA + 1
    · subst n
      simp only [Function.update, ↓reduceDIte, Option.some.injEq] at hn
      subst entry
      by_cases hack : s.stA.ack.ekRec
      · simp only [HonestMessageA, hack, ↓reduceIte, and_self]
      · simp only [HonestMessageA, hack, Bool.false_eq_true, ↓reduceIte, hkp, Option.some.injEq,
          Prod.mk.injEq, exists_and_left, exists_and_right, ↓existsAndEq, and_true, exists_eq_left',
          exists_apply_eq_apply', and_self]
    · simp only [Function.update, hnew, ↓reduceDIte] at hn
      exact hInv.msgA n entry hn
  · exact hInv.msgB
  · intro n ρ tsnd hn
    by_cases hnew : n = s.nA + 1
    · subst n
      simp only [Function.update, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact le_rfl
    · simp only [Function.update, hnew, ↓reduceDIte] at hn
      exact hInv.msgAEpoch n ρ tsnd hn
  · exact hInv.msgBEpoch
  · refine ⟨hInv.ct0Ack.1, ?_, hInv.ct0Ack.2.2.1, hInv.ct0Ack.2.2.2⟩
    intro n ρ tsnd hn hack ht
    by_cases hnew : n = s.nA + 1
    · subst n
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact hInv.ct0Ack.1 hack
    · simp only [Function.update_of_ne hnew] at hn
      exact hInv.ct0Ack.2.1 n ρ tsnd hn hack ht

omit [DecidableEq Sym] in
/-- If A has no current key pair, sampling and recording a supported key pair,
then sending its first encoded public-key chunk, preserves `reachableInv`. -/
private lemma reachableInv_after_sendA_new
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (hEkPos : 0 < ecEk.ec.nchunk)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (pk : PK) (sk : SK) (hmem : (pk, sk) ∈ support kem.keygen)
    (hdk : s.stA.dkA = none) :
    let ich := if s.stA.ack.ekRec then 0 else 1
    let ch? := if s.stA.ack.ekRec then none else some (ecEk.encode pk ich)
    let msg : Message Sym := (ch?, s.stA.ack, s.stA.t, none)
    let old := T s.stA.t
    let _T' := Function.update T s.stA.t (old.setKeypair pk sk hmem (by
      have hkpnone : old.keypair = none := by
        have hekNone : s.stA.ekA = none := by
          have := hInv.keypairAShape
          simp only [hdk, Option.isSome_none, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at this
          exact this
        simpa only [hekNone, hdk, Option.map₂_none_right, old] using hInv.keypairA
      by_contra hon
      have : old.on.isSome := Option.isSome_iff_ne_none.mpr hon
      simpa only [hkpnone, Option.isSome_none, Bool.false_eq_true] using old.on_keypair this))
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stA := { s.stA with dkA := some sk, ekA := some pk, ich := ich }
        tcurA := s.stA.t - 1
        msgA := Function.update s.msgA (s.nA + 1) (some (msg, s.stA.t - 1))
        nA := s.nA + 1
        correct := s.correct && decide (s.tcurA ≤ s.stA.t - 1) } := by
  dsimp only
  have hekNone : s.stA.ekA = none := by
    have hshape := hInv.keypairAShape
    simp only [hdk, Option.isSome_none, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hshape
    exact hshape
  have hkpnone : (T s.stA.t).keypair = none := by
    simpa only [hekNone, hdk, Option.map₂_none_right] using hInv.keypairA
  have honnone : (T s.stA.t).on = none := by
    by_contra hon
    have his : (T s.stA.t).on.isSome := Option.isSome_iff_ne_none.mpr hon
    simpa only [hkpnone, Option.isSome_none, Bool.false_eq_true] using (T s.stA.t).on_keypair his
  let tr' := (T s.stA.t).setKeypair pk sk hmem honnone
  let T' := Function.update T s.stA.t tr'
  have hTKey : ∀ t, (T' t).key = (T t).key := by
    intro t
    by_cases ht : t = s.stA.t
    · subst t
      simp only [EpochTranscript.key, EpochTranscript.setKeypair, honnone, Function.update_self,
          Option.map_none, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTOff : ∀ t, (T' t).off = (T t).off := by
    intro t
    by_cases ht : t = s.stA.t
    · subst t
      simp only [EpochTranscript.setKeypair, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  have hTOn : ∀ t, (T' t).on = (T t).on := by
    intro t
    by_cases ht : t = s.stA.t
    · subst t
      simp only [EpochTranscript.setKeypair, Function.update_self, T', tr']
    · simp only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T']
  refine ⟨T', ?_⟩
  constructor
  · simp only [hInv.correct, hInv.tcurA, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact le_rfl
  · exact hInv.tcurB
  · simp only [Option.isSome_some]
  · exact hInv.offBShape
  · simp only [EpochTranscript.setKeypair, Function.update_self, Option.map₂_coe_right,
      Option.map_some, T', tr']
  · simpa only [hTOff s.stB.t] using hInv.offB
  · simpa only [hTOn s.stB.t] using hInv.onB
  · intro pk' hpk'
    obtain ⟨sk', htr⟩ := hInv.decodedEk pk' hpk'
    refine ⟨sk', ?_⟩
    by_cases ht : s.stB.t = s.stA.t
    · rw [ht] at htr
      rw [hkpnone] at htr
      contradiction
    · simpa [T', ht] using htr
  · intro ct0 hct0
    obtain ⟨st, htr⟩ := hInv.decodedCt0 ct0 hct0
    exact ⟨st, by simpa only [hTOff s.stA.t] using htr⟩
  · simpa only [ChunksAConsistent, hTOff s.stA.t, hTOn s.stA.t] using hInv.chunksA
  · by_cases ht : s.stB.t = s.stA.t
    · have hchunks : s.stB.ekA = none ∧ s.stB.lch = ∅ := by
        simpa only [ChunksBConsistent, ht, hkpnone] using hInv.chunksB
      rcases hchunks with ⟨hekB, hlch⟩
      simp only [ChunksBConsistent, EpochTranscript.setKeypair, ht, Function.update_self,
        hekB, hlch, T', tr']
      exact ⟨∅, by simp only [payloadChunks, ErasureCode.encodeChunks, Finset.map_empty], hEkPos⟩
    · simpa [ChunksBConsistent, T', ht] using hInv.chunksB
  · intro t ht0 hlt
    simpa only [hTKey t] using hInv.pastComplete t ht0 hlt
  · intro t hlt
    have hne : t ≠ s.stA.t := Nat.ne_of_gt hlt
    simpa [T', hne] using hInv.futureKeypair t hlt
  · intro t hlt
    simpa only [hTOff t] using hInv.futureOff t hlt
  · intro t hlt
    simpa only [hTOn t] using hInv.futureOn t hlt
  · simpa only [hTOn 0] using hInv.zeroOn
  · intro t
    simpa only [hTKey t] using hInv.keyA t
  · intro t
    simpa only [hTKey t] using hInv.keyB t
  · intro n entry hn
    by_cases hnew : n = s.nA + 1
    · subst n
      simp only [Function.update, ↓reduceDIte, Option.some.injEq] at hn
      subst entry
      by_cases hack : s.stA.ack.ekRec
      · simp only [HonestMessageA, hack, ↓reduceIte, and_self]
      · simp only [HonestMessageA, hack, Bool.false_eq_true, ↓reduceIte, EpochTranscript.setKeypair,
          Function.update_self, Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_and_right,
          ↓existsAndEq, and_true, exists_eq_left', exists_apply_eq_apply', and_self, T', tr']
    · simp only [Function.update, hnew, ↓reduceDIte] at hn
      have hold := hInv.msgA n entry hn
      rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
      simp only [HonestMessageA] at hold ⊢
      rcases hold with ⟨htsnd, hb, hold⟩
      refine ⟨htsnd, hb, ?_⟩
      cases ch? with
      | none => trivial
      | some ch =>
          obtain ⟨pk', sk', i, htr, hch⟩ := hold
          refine ⟨pk', sk', i, ?_, hch⟩
          by_cases ht : t = s.stA.t
          · subst t
            rw [hkpnone] at htr
            contradiction
          · simpa only [ne_eq, ht, not_false_eq_true, Function.update_of_ne, T'] using htr
  · intro n entry hn
    have hold := hInv.msgB n entry hn
    rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
    simp only [HonestMessageB] at hold ⊢
    rcases hold with ⟨htsnd, hold⟩
    refine ⟨htsnd, ?_⟩
    rcases ch? with _ | ch
    · exact trivial
    rcases b? with _ | b
    · exact hold
    fin_cases b
    · obtain ⟨st, ct0, i, htr, hch⟩ := hold
      exact ⟨st, ct0, i, by simpa only [hTOff t] using htr, hch⟩
    · obtain ⟨ct1, key, i, htr, hch⟩ := hold
      exact ⟨ct1, key, i, by simpa only [hTOn t] using htr, hch⟩
  · intro n ρ tsnd hn
    by_cases hnew : n = s.nA + 1
    · subst n
      simp only [Function.update, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact le_rfl
    · simp only [Function.update, hnew, ↓reduceDIte] at hn
      exact hInv.msgAEpoch n ρ tsnd hn
  · exact hInv.msgBEpoch
  · refine ⟨hInv.ct0Ack.1, ?_, hInv.ct0Ack.2.2.1, ?_⟩
    · intro n ρ tsnd hn hack ht
      by_cases hnew : n = s.nA + 1
      · subst n
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact hInv.ct0Ack.1 hack
      · simp only [Function.update_of_ne hnew] at hn
        exact hInv.ct0Ack.2.1 n ρ tsnd hn hack ht
    · simpa only [hTOn s.stA.t] using hInv.ct0Ack.2.2.2

/-- A's send preserves `reachableInv` when `ecEk.ec.nchunk > 0`. -/
lemma oracleSendA_preserves_reachableInv
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff)
    (hEkPos : 0 < ecEk.ec.nchunk) :
    QueryImpl.PreservesInv
      (SCKAScheme.oracleSendA (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
      (reachableInv kem onoff ecEk ecCt0 ecCt1) := by
  intro _ s hs z hz
  rcases hs with ⟨T, hInv⟩
  have hknown := hInv.knownPrefixA (tcur := s.stA.t - 1) le_rfl
  obtain ⟨out, hout, rfl⟩ := (SCKAScheme.mem_support_oracleSendA_run_iff _ s z).mp hz
  cases hdk : s.stA.dkA with
  | none =>
      have hout' : ∃ pk sk,
          (pk, sk) ∈ support kem.keygen ∧
          let ich := if s.stA.ack.ekRec then 0 else 1
          let ch? := if s.stA.ack.ekRec then none else some (ecEk.encode pk ich)
          let msg : Message Sym := (ch?, s.stA.ack, s.stA.t, none)
          some (none, msg, s.stA.t - 1,
            { s.stA with dkA := some sk, ekA := some pk, ich := ich }) = out := by
        simpa only [MonadAttach.mem_support, scheme, sendA, hdk, bind_pure_comp, map_pure, zero_add,
            MonadAttach.support_map, Set.mem_image, Prod.exists] using hout
      obtain ⟨pk, sk, hmem, rfl⟩ := hout'
      simpa only [SCKAScheme.sendAUpdate, hknown, Bool.and_true] using
        reachableInv_after_sendA_new kem onoff ecEk ecCt0 ecCt1 hEkPos
          s T hInv pk sk hmem hdk
  | some sk =>
      have hekSome : s.stA.ekA.isSome := by simpa only [hdk,
          Option.isSome_some] using hInv.keypairAShape
      obtain ⟨pk, hek⟩ := Option.isSome_iff_exists.mp hekSome
      have hout' :
          let ich := if s.stA.ack.ekRec then s.stA.ich else s.stA.ich + 1
          let ch? := if s.stA.ack.ekRec then none else some (ecEk.encode pk ich)
          let msg : Message Sym := (ch?, s.stA.ack, s.stA.t, none)
          out = some (none, msg, s.stA.t - 1, { s.stA with ich := ich }) := by
        simpa only [hdk, hek, scheme, sendA, bind_pure_comp, map_pure, MonadAttach.support_pure,
            Set.mem_singleton_iff] using hout
      subst out
      simpa only [SCKAScheme.sendAUpdate, hknown, Bool.and_true] using
        reachableInv_after_sendA_existing kem onoff ecEk ecCt0 ecCt1
          s T hInv pk sk hek hdk

end SendA

end oppUniKemCKA
