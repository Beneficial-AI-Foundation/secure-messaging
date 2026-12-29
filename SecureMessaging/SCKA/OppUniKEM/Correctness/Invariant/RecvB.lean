/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.SCKA.OppUniKEM.Correctness.Invariant

/-!
# RecvB Preserves the Reachability Invariant

B's receive preserves `reachableInv` when the public-key erasure code is correct and has a
positive chunk count (`oracleRecvB_preserves_reachableInv`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal KEMScheme

namespace oppUniKemCKA

variable {K PK SK C Sym : Type}

open SCKAScheme.sckaCorrectnessSpec
open ErasureCodePayload

/-- Propagate A's ciphertext-received acknowledgement when it refers to B's
current epoch. -/
private def recvBAckStep
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) : StB onoff Sym :=
  if ack.ctRec && stB.t == t then
    { stB with ack := { stB.ack with ctRec := true } }
  else stB

/-- `recvBAckStep` preserves B's epoch. -/
@[simp] private lemma recvBAckStep_t
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).t = stB.t := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- `recvBAckStep` preserves B's offline ciphertext. -/
@[simp] private lemma recvBAckStep_ct0
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).ct0 = stB.ct0 := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- `recvBAckStep` preserves B's online ciphertext. -/
@[simp] private lemma recvBAckStep_ct1
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).ct1 = stB.ct1 := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- `recvBAckStep` preserves B's offline encapsulation state. -/
@[simp] private lemma recvBAckStep_stCt
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).stCt = stB.stCt := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- `recvBAckStep` preserves B's decoded public key. -/
@[simp] private lemma recvBAckStep_ekA
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).ekA = stB.ekA := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- `recvBAckStep` preserves B's public-key chunk buffer. -/
@[simp] private lemma recvBAckStep_lch
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ) :
    (recvBAckStep kem onoff stB ack t).lch = stB.lch := by
  by_cases h : ack.ctRec && stB.t == t <;> simp only [recvBAckStep, h, ↓reduceIte,
      Bool.false_eq_true]

/-- Updating the ciphertext acknowledgement does not affect chunk consistency. -/
private lemma ChunksBConsistent.recvBAckStep
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (T : Transcript kem onoff)
    (stB : StB onoff Sym) (ack : Ack) (t : ℕ)
    (hchunks : ChunksBConsistent kem onoff ecEk T stB) :
    ChunksBConsistent kem onoff ecEk T (recvBAckStep kem onoff stB ack t) := by
  by_cases h : ack.ctRec && stB.t == t <;>
    simpa only [ChunksBConsistent, recvBAckStep_t, recvBAckStep_ekA, recvBAckStep_lch] using hchunks

section RecvB

variable [DecidableEq Sym]

/-- If B's public-key field is `none`, insert an optional public-key chunk into
the current buffer and apply the decoder. -/
private def recvBEkStep
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym)
    (ch? : Option (ℕ × Sym)) : StB onoff Sym :=
  if stB.ekA.isNone then
    let lch := match ch? with | none => stB.lch | some ch => insert ch stB.lch
    let ekA? := ecEk.decode lch
    { stB with
      ekA := ekA?
      lch := lch
      ack := { stB.ack with ekRec := ekA?.isSome } }
  else stB

/-- `recvBEkStep` preserves B's epoch. -/
@[simp] private lemma recvBEkStep_t
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym) (ch?) :
    (recvBEkStep kem onoff ecEk stB ch?).t = stB.t := by
  by_cases h : stB.ekA = none <;> simp only [recvBEkStep, h, Option.isNone_none, ↓reduceIte,
      Option.isNone_iff_eq_none]

/-- `recvBEkStep` preserves B's offline ciphertext. -/
@[simp] private lemma recvBEkStep_ct0
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym) (ch?) :
    (recvBEkStep kem onoff ecEk stB ch?).ct0 = stB.ct0 := by
  by_cases h : stB.ekA = none <;> simp only [recvBEkStep, h, Option.isNone_none, ↓reduceIte,
      Option.isNone_iff_eq_none]

/-- `recvBEkStep` preserves B's online ciphertext. -/
@[simp] private lemma recvBEkStep_ct1
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym) (ch?) :
    (recvBEkStep kem onoff ecEk stB ch?).ct1 = stB.ct1 := by
  by_cases h : stB.ekA = none <;> simp only [recvBEkStep, h, Option.isNone_none, ↓reduceIte,
      Option.isNone_iff_eq_none]

/-- `recvBEkStep` preserves B's offline encapsulation state. -/
@[simp] private lemma recvBEkStep_stCt
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym) (ch?) :
    (recvBEkStep kem onoff ecEk stB ch?).stCt = stB.stCt := by
  by_cases h : stB.ekA = none <;> simp only [recvBEkStep, h, Option.isNone_none, ↓reduceIte,
      Option.isNone_iff_eq_none]

/-- `recvBEkStep` preserves B's ciphertext acknowledgement. -/
@[simp] private lemma recvBEkStep_ctRec
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym) (ch?) :
    (recvBEkStep kem onoff ecEk stB ch?).ack.ctRec = stB.ack.ctRec := by
  by_cases h : stB.ekA = none <;> simp only [recvBEkStep, h, Option.isNone_none, ↓reduceIte,
      Option.isNone_iff_eq_none]

/-- Inserting an honest optional public-key chunk preserves B's honest-buffer
predicate, decoding exactly when the reconstruction threshold is reached. -/
private lemma chunksB_recvBEkStep
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (hcorrect : ecEk.ec.Correct)
    (hEkPos : 0 < ecEk.ec.nchunk)
    (T : Transcript kem onoff) (stB : StB onoff Sym)
    (ch? : Option (ℕ × Sym))
    (hchunks : ChunksBConsistent kem onoff ecEk T stB)
    (hmsg : ∀ ch, ch? = some ch → ∃ pk sk i,
      (T stB.t).keypair = some (pk, sk) ∧ ch = ecEk.encode pk i) :
    ChunksBConsistent kem onoff ecEk T (recvBEkStep kem onoff ecEk stB ch?) := by
  cases htr : (T stB.t).keypair with
  | none =>
      have hs : stB.ekA = none ∧ stB.lch = ∅ := by
        simpa only [ChunksBConsistent, htr] using hchunks
      rcases hs with ⟨hek, hlch⟩
      cases ch? with
      | none =>
          have hdec : ecEk.decode ∅ = none := by
            cases hd : ecEk.decode ∅ with
            | none => rfl
            | some pk =>
                have := decode_payloadChunks_none ecEk hcorrect pk ∅ hEkPos
                have hencempty : ecEk.ec.encodeChunks (ecEk.serialize pk) ∅ = ∅ := by
                  ext chunk
                  simp only [ErasureCode.encodeChunks, Finset.map_empty, Finset.notMem_empty]
                have hempty : payloadChunks ecEk pk ∅ = ∅ := by
                  simp only [payloadChunks, hencempty, Finset.map_empty]
                rw [hempty, hd] at this
                contradiction
          simp only [ChunksBConsistent, recvBEkStep, hek, Option.isNone_none, ↓reduceIte, hlch,
              hdec, Option.isSome_none, htr, and_self]
      | some ch =>
          obtain ⟨pk, sk, i, hkp, _⟩ := hmsg ch rfl
          rw [htr] at hkp
          contradiction
  | some pair =>
      rcases pair with ⟨pk, sk⟩
      cases hek : stB.ekA with
      | some pk' =>
          simpa only [ChunksBConsistent, recvBEkStep, hek, Option.isNone_some, Bool.false_eq_true,
              ↓reduceIte, htr] using hchunks
      | none =>
          obtain ⟨I, hlch, hcard⟩ : ∃ I,
              stB.lch = payloadChunks ecEk pk I ∧ I.card < ecEk.ec.nchunk := by
            simpa only [ChunksBConsistent, htr, hek] using hchunks
          cases ch? with
          | none =>
              have hdec := decode_payloadChunks_none ecEk hcorrect pk I hcard
              have hstepEk :
                  (recvBEkStep kem onoff ecEk stB none).ekA = none := by
                simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte, hlch, hdec,
                    Option.isSome_none]
              have hstepLch :
                  (recvBEkStep kem onoff ecEk stB none).lch =
                    payloadChunks ecEk pk I := by
                simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte, hlch]
              unfold ChunksBConsistent
              rw [recvBEkStep_t, htr, hstepEk]
              exact ⟨I, hstepLch, hcard⟩
          | some ch =>
              obtain ⟨pk', sk', i, hkp, hch⟩ := hmsg ch rfl
              have hpk : pk' = pk := by
                have hpairs : some (pk, sk) = some (pk', sk') := htr.symm.trans hkp
                exact (congrArg Prod.fst (Option.some.inj hpairs)).symm
              subst pk'
              have hstep := decode_insert_honest ecEk hcorrect pk I i hcard
              subst ch
              rcases hstep with ⟨hlt, hdec⟩ | ⟨heq, hdec⟩
              · have hstepEk :
                    (recvBEkStep kem onoff ecEk stB
                      (some (ecEk.encode pk i))).ekA = none := by
                  simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte, hlch, hdec,
                      Option.isSome_none]
                have hstepLch :
                    (recvBEkStep kem onoff ecEk stB
                      (some (ecEk.encode pk i))).lch =
                        payloadChunks ecEk pk (insert (counterIndex ecEk i) I) := by
                  calc
                    _ = insert (ecEk.encode pk i) stB.lch := by
                      simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte]
                    _ = insert (ecEk.encode pk i) (payloadChunks ecEk pk I) := by
                      rw [hlch]
                    _ = _ := insert_payloadChunks ecEk pk I i
                unfold ChunksBConsistent
                rw [recvBEkStep_t, htr, hstepEk]
                exact ⟨insert (counterIndex ecEk i) I, hstepLch, hlt⟩
              · have hstepEk :
                    (recvBEkStep kem onoff ecEk stB
                      (some (ecEk.encode pk i))).ekA = some pk := by
                  simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte, hlch, hdec,
                      Option.isSome_some]
                have hstepLch :
                    (recvBEkStep kem onoff ecEk stB
                      (some (ecEk.encode pk i))).lch =
                        payloadChunks ecEk pk (insert (counterIndex ecEk i) I) := by
                  calc
                    _ = insert (ecEk.encode pk i) stB.lch := by
                      simp only [recvBEkStep, hek, Option.isNone_none, ↓reduceIte]
                    _ = insert (ecEk.encode pk i) (payloadChunks ecEk pk I) := by
                      rw [hlch]
                    _ = _ := insert_payloadChunks ecEk pk I i
                unfold ChunksBConsistent
                rw [recvBEkStep_t, htr, hstepEk]
                exact ⟨rfl, insert (counterIndex ecEk i) I, hstepLch, heq⟩

omit [DecidableEq Sym] in
/-- If an honest B-side chunk buffer decodes to `pk`, then the current epoch
transcript contains `(pk, sk)` for some `sk`. -/
private lemma ChunksBConsistent.decodedEk
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (T : Transcript kem onoff) (stB : StB onoff Sym)
    (hchunks : ChunksBConsistent kem onoff ecEk T stB) :
    ∀ pk, stB.ekA = some pk → ∃ sk, (T stB.t).keypair = some (pk, sk) := by
  intro pk hpk
  cases htr : (T stB.t).keypair with
  | none => simp only [ChunksBConsistent, htr, hpk, reduceCtorEq, false_and] at hchunks
  | some pair =>
      rcases pair with ⟨pk', sk⟩
      have hc : pk = pk' ∧ ∃ I,
          stB.lch = payloadChunks ecEk pk' I ∧ I.card = ecEk.ec.nchunk := by
        simpa only [ChunksBConsistent, htr, hpk] using hchunks
      have : pk = pk' := hc.1
      subst pk'
      exact ⟨sk, rfl⟩

/-- An honest message for B's current epoch preserves `reachableInv` if an acknowledgement
for A's current epoch implies that A holds `ct₀`. -/
private lemma reachableInv_after_recvB_current
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (hcorrect : ecEk.ec.Correct)
    (hEkPos : 0 < ecEk.ec.nchunk)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (ch? : Option (ℕ × Sym)) (ack : Ack) (b? : Option Bit)
    (hmsg : HonestMessageA kem onoff ecEk T
      ((ch?, ack, s.stB.t, b?), s.stB.t - 1))
    (hAck : ack.ctRec = true → s.stB.t = s.stA.t → s.stA.ct0.isSome) :
    let stB' := recvBAckStep kem onoff
      (recvBEkStep kem onoff ecEk s.stB ch?) ack s.stB.t
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stB := stB'
        tcurB := max s.tcurB (s.stB.t - 1)
        correct := s.correct && decide (s.stB.t - 1 = s.stB.t - 1) } := by
  dsimp only
  have hchunkMsg : ∀ ch, ch? = some ch → ∃ pk sk i,
      (T s.stB.t).keypair = some (pk, sk) ∧ ch = ecEk.encode pk i := by
    intro ch hch
    subst ch?
    simpa only [exists_and_left, exists_and_right] using hmsg.2.2
  have hchunks := chunksB_recvBEkStep kem onoff ecEk hcorrect hEkPos
    T s.stB ch? hInv.chunksB hchunkMsg
  let stB0 := recvBEkStep kem onoff ecEk s.stB ch?
  let stB' := recvBAckStep kem onoff stB0 ack s.stB.t
  have htB0 : stB0.t = s.stB.t := by simp only [recvBEkStep_t, stB0]
  have htB' : stB'.t = s.stB.t := by simp only [recvBAckStep_t, htB0, stB']
  have hchunks' : ChunksBConsistent kem onoff ecEk T stB' :=
    ChunksBConsistent.recvBAckStep kem onoff ecEk T stB0 ack s.stB.t (by
      simpa only [stB0] using hchunks)
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self]
  · rw [htB']
    exact hInv.epochs
  · exact hInv.epochPosA
  · simpa only [recvBAckStep_t, recvBEkStep_t] using hInv.epochPosB
  · exact hInv.tcurA
  · rw [htB', Nat.max_eq_right hInv.tcurB]
  · exact hInv.keypairAShape
  · simpa only [recvBAckStep_stCt, recvBEkStep_stCt, recvBAckStep_ct0,
      recvBEkStep_ct0] using hInv.offBShape
  · exact hInv.keypairA
  · simpa only [recvBAckStep_t, recvBEkStep_t, recvBAckStep_stCt, recvBEkStep_stCt,
      recvBAckStep_ct0, recvBEkStep_ct0] using hInv.offB
  · simpa only [recvBAckStep_t, recvBEkStep_t, recvBAckStep_ct1, recvBEkStep_ct1] using hInv.onB
  · exact ChunksBConsistent.decodedEk kem onoff ecEk T stB' hchunks'
  · exact hInv.decodedCt0
  · exact hInv.chunksA
  · exact hchunks'
  · exact hInv.pastComplete
  · exact hInv.futureKeypair
  · simpa only [recvBAckStep_t, recvBEkStep_t] using hInv.futureOff
  · simpa only [recvBAckStep_t, recvBEkStep_t] using hInv.futureOn
  · exact hInv.zeroOn
  · exact hInv.keyA
  · exact hInv.keyB
  · exact hInv.msgA
  · exact hInv.msgB
  · exact hInv.msgAEpoch
  · simpa only [recvBAckStep_t, recvBEkStep_t, Prod.forall] using hInv.msgBEpoch
  · refine ⟨hInv.ct0Ack.1, hInv.ct0Ack.2.1, ?_, hInv.ct0Ack.2.2.2⟩
    intro hack hepoch
    have ht : s.stB.t = s.stA.t := htB'.symm.trans hepoch
    by_cases hrecv : ack.ctRec = true
    · exact hAck hrecv ht
    · apply hInv.ct0Ack.2.2.1 _ ht
      simpa only [recvBAckStep, hrecv, recvBEkStep_t, BEq.rfl, Bool.and_true, Bool.false_eq_true,
          ↓reduceIte, recvBEkStep_ctRec] using hack

omit [DecidableEq Sym] in
/-- Delivering a stale A-to-B message changes only B's receive index and
preserves `reachableInv`. -/
private lemma reachableInv_after_recvB_stale
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (t : ℕ) (ht : t < s.stB.t) :
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        tcurB := max s.tcurB (t - 1)
        correct := s.correct && decide (t - 1 = t - 1) } := by
  have hrecv : t - 1 ≤ s.stB.t - 1 := by omega
  have hmax : max s.tcurB (t - 1) ≤ s.stB.t - 1 :=
    max_le hInv.tcurB hrecv
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self]
  · exact hInv.epochs
  · exact hInv.epochPosA
  · exact hInv.epochPosB
  · exact hInv.tcurA
  · exact hmax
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

/-- Reset B's epoch-local state before processing a message for the next
epoch. -/
private def recvBNextBase
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (stB : StB onoff Sym) : StB onoff Sym :=
  { stB with
    t := stB.t + 1
    ct0 := none
    ct1 := none
    stCt := none
    ekA := none
    lch := ∅
    ack := { ekRec := false, ctRec := false } }

/-- On a message of B's current epoch, `recvB` outputs no key, reports the epoch before it, and
applies `recvBEkStep` and then `recvBAckStep` to B's state. -/
private lemma recvB_current_eq
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym)
    (ch? : Option (ℕ × Sym)) (ack : Ack) (t : ℕ) (b? : Option Bit)
    (ht : stB.t = t) :
    recvB kem onoff ecEk stB (ch?, ack, t, b?) =
      some (none, t - 1,
        recvBAckStep kem onoff (recvBEkStep kem onoff ecEk stB ch?) ack t) := by
  subst t
  by_cases hek : stB.ekA = none
  · by_cases hack : ack.ctRec
    · simp only [recvB, hack, lt_self_iff_false, ↓reduceIte, hek, Option.isNone_none,
        and_self, BEq.rfl, Bool.and_self, recvBAckStep, recvBEkStep, Option.some.injEq,
        Prod.mk.injEq, StateB.mk.injEq, Ack.mk.injEq, and_true, true_and]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [recvB, hack, lt_self_iff_false, ↓reduceIte, hek, Option.isNone_none,
        and_self, BEq.rfl, Bool.and_true, Bool.false_eq_true, recvBAckStep, recvBEkStep,
        Option.some.injEq, Prod.mk.injEq, StateB.mk.injEq, Ack.mk.injEq, and_true, true_and]
      exact ⟨rfl, rfl, rfl⟩
  · by_cases hack : ack.ctRec
    · simp only [recvB, hack, lt_self_iff_false, ↓reduceIte, Option.isNone_iff_eq_none, hek,
        and_false, BEq.rfl, Bool.and_self, recvBAckStep, recvBEkStep]
    · simp only [recvB, hack, lt_self_iff_false, ↓reduceIte, Option.isNone_iff_eq_none, hek,
        and_false, BEq.rfl, Bool.and_true, Bool.false_eq_true, recvBAckStep, recvBEkStep]

/-- The version of `recvB_current_eq` for the next epoch, starting from `recvBNextBase`. -/
private lemma recvB_next_eq
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (stB : StB onoff Sym)
    (ch? : Option (ℕ × Sym)) (ack : Ack) (t : ℕ) (b? : Option Bit)
    (ht : t = stB.t + 1) :
    recvB kem onoff ecEk stB (ch?, ack, t, b?) =
      some (none, t - 1,
        recvBAckStep kem onoff
          (recvBEkStep kem onoff ecEk (recvBNextBase kem onoff stB) ch?) ack t) := by
  subst t
  by_cases hack : ack.ctRec
  · simp only [recvB, add_tsub_cancel_right, hack, lt_add_iff_pos_right, Order.lt_one_iff,
      ↓reduceIte, Option.isNone_none, and_self, insert_empty_eq,
      BEq.rfl, Bool.and_self, recvBAckStep, recvBEkStep, recvBNextBase, Option.some.injEq,
      Prod.mk.injEq, StateB.mk.injEq, Ack.mk.injEq, and_true, true_and]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [recvB, add_tsub_cancel_right, hack, lt_add_iff_pos_right, Order.lt_one_iff,
      ↓reduceIte, Option.isNone_none, and_self, insert_empty_eq,
      BEq.rfl, Bool.and_true, Bool.false_eq_true, recvBAckStep, recvBEkStep, recvBNextBase,
      Option.some.injEq, Prod.mk.injEq, StateB.mk.injEq, Ack.mk.injEq, and_true, true_and]
    exact ⟨rfl, rfl, rfl⟩

/-- Advancing B to an honest message's epoch preserves `reachableInv` if its acknowledgement
for A's current epoch implies that A holds `ct₀`. -/
private lemma reachableInv_after_recvB_next
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (ecEk : ErasureCodePayload PK Sym) (hcorrect : ecEk.ec.Correct)
    (hEkPos : 0 < ecEk.ec.nchunk)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (s : SCKAScheme.GameState (StA onoff Sym) (StB onoff Sym) K (Message Sym))
    (T : Transcript kem onoff)
    (hInv : TranscriptConsistent kem onoff ecEk ecCt0 ecCt1 T s)
    (ch? : Option (ℕ × Sym)) (ack : Ack) (t : ℕ) (b? : Option Bit)
    (ht : t = s.stB.t + 1) (htA : s.stA.t = t)
    (hmsg : HonestMessageA kem onoff ecEk T ((ch?, ack, t, b?), t - 1))
    (hAck : ack.ctRec = true → t = s.stA.t → s.stA.ct0.isSome) :
    let base := recvBNextBase kem onoff s.stB
    let stB' := recvBAckStep kem onoff
      (recvBEkStep kem onoff ecEk base ch?) ack t
    reachableInv kem onoff ecEk ecCt0 ecCt1
      { s with
        stB := stB'
        tcurB := max s.tcurB (t - 1)
        correct := s.correct && decide (t - 1 = t - 1) } := by
  dsimp only
  let base := recvBNextBase kem onoff s.stB
  have hbaseT : base.t = t := by simp only [recvBNextBase, ht, base]
  have hoff : (T t).off = none := hInv.futureOff t (by omega)
  have hon : (T t).on = none := hInv.futureOn t (by omega)
  have hbaseChunks : ChunksBConsistent kem onoff ecEk T base := by
    cases hkp : (T t).keypair with
    | none =>
        unfold ChunksBConsistent
        rw [hbaseT, hkp]
        simp only [recvBNextBase, and_self, base]
    | some pair =>
        rcases pair with ⟨pk, sk⟩
        unfold ChunksBConsistent
        rw [hbaseT, hkp]
        have hbaseEk : base.ekA = none := by
          simp only [recvBNextBase, base]
        rw [hbaseEk]
        refine ⟨∅, ?_, hEkPos⟩
        simp only [recvBNextBase, payloadChunks, ErasureCode.encodeChunks, Finset.map_empty, base]
  have hchunkMsg : ∀ ch, ch? = some ch → ∃ pk sk i,
      (T t).keypair = some (pk, sk) ∧ ch = ecEk.encode pk i := by
    intro ch hch
    subst ch?
    simpa only [exists_and_left, exists_and_right] using hmsg.2.2
  have hchunks0 := chunksB_recvBEkStep kem onoff ecEk hcorrect hEkPos
    T base ch? hbaseChunks (by
      intro ch hch
      simpa only [hbaseT, exists_and_left, exists_and_right] using hchunkMsg ch hch)
  let stB0 := recvBEkStep kem onoff ecEk base ch?
  let stB' := recvBAckStep kem onoff stB0 ack t
  have htB' : stB'.t = t := by simp only [recvBAckStep_t, recvBEkStep_t, hbaseT, stB', stB0]
  have hchunks' : ChunksBConsistent kem onoff ecEk T stB' :=
    ChunksBConsistent.recvBAckStep kem onoff ecEk T stB0 ack t (by
      simpa only [stB0] using hchunks0)
  have htcur : max s.tcurB (t - 1) = t - 1 := by
    apply Nat.max_eq_right
    exact hInv.tcurB.trans (by omega)
  refine ⟨T, ?_⟩
  constructor
  · simp only [hInv.correct, decide_true, Bool.and_self]
  · change stB'.t ≤ s.stA.t ∧ s.stA.t ≤ stB'.t + 1
    simp only [htB', htA, Std.le_refl, le_add_iff_nonneg_right, zero_le, and_self]
  · exact hInv.epochPosA
  · change 0 < stB'.t
    simpa only [htB'] using hInv.epochPosA.trans_eq htA
  · exact hInv.tcurA
  · change max s.tcurB (t - 1) ≤ stB'.t - 1
    rw [htB', htcur]
  · exact hInv.keypairAShape
  · simp only [recvBNextBase, recvBAckStep_stCt, recvBEkStep_stCt, Option.isSome_none,
      recvBAckStep_ct0, recvBEkStep_ct0]
  · simpa only [htA] using hInv.keypairA
  · change (T stB'.t).off = Option.map₂ Prod.mk stB'.stCt stB'.ct0
    rw [htB']
    simp only [hoff, recvBNextBase, recvBAckStep_stCt, recvBEkStep_stCt, recvBAckStep_ct0,
        recvBEkStep_ct0, Option.map₂_none_right, stB', stB0, base]
  · change (T stB'.t).on.map Prod.fst = stB'.ct1
    rw [htB']
    simp only [hon, Option.map_none, recvBNextBase, recvBAckStep_ct1, recvBEkStep_ct1, stB', stB0,
        base]
  · exact ChunksBConsistent.decodedEk kem onoff ecEk T stB' hchunks'
  · exact hInv.decodedCt0
  · exact hInv.chunksA
  · exact hchunks'
  · exact hInv.pastComplete
  · exact hInv.futureKeypair
  · intro x hx
    apply hInv.futureOff x
    rw [htB'] at hx
    exact (hInv.epochs.1.trans_eq htA).trans_lt hx
  · intro x hx
    apply hInv.futureOn x
    rw [htB'] at hx
    exact (hInv.epochs.1.trans_eq htA).trans_lt hx
  · exact hInv.zeroOn
  · exact hInv.keyA
  · exact hInv.keyB
  · exact hInv.msgA
  · exact hInv.msgB
  · exact hInv.msgAEpoch
  · intro n ρ tsnd hn
    change Message.epoch ρ ≤ stB'.t
    rw [htB']
    exact (hInv.msgBEpoch n ρ tsnd hn).trans (by omega)
  · refine ⟨hInv.ct0Ack.1, hInv.ct0Ack.2.1, ?_, hInv.ct0Ack.2.2.2⟩
    intro hack _
    by_cases hrecv : ack.ctRec = true
    · exact hAck hrecv htA.symm
    · have hfalse : stB'.ack.ctRec = false := by
        simp only [recvBAckStep, hrecv, recvBNextBase, recvBEkStep_t, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, recvBEkStep_ctRec, stB', stB0, base]
      change stB'.ack.ctRec = true at hack
      simp only [hfalse, Bool.false_eq_true] at hack

/-- With a correct public-key erasure code and positive chunk count, B's receive preserves
`reachableInv`. -/
lemma oracleRecvB_preserves_reachableInv
    [DecidableEq K]
    (kem : KEMScheme ProbComp K PK SK C) (onoff : kem.OnOffStructure)
    (hDet : DeterministicDecaps kem)
    (ecEk : ErasureCodePayload PK Sym) (hcorrect : ecEk.ec.Correct)
    (hEkPos : 0 < ecEk.ec.nchunk)
    (ecCt0 : ErasureCodePayload onoff.C₀ Sym)
    (ecCt1 : ErasureCodePayload onoff.C₁ Sym)
    (leak : KEMScheme.OnOffRandLeak kem onoff) :
    QueryImpl.PreservesInv
      (SCKAScheme.oracleRecvB (scheme kem onoff hDet ecEk ecCt0 ecCt1 leak))
      (reachableInv kem onoff ecEk ecCt0 ecCt1) := by
  intro n s hs z hz
  rcases hs with ⟨T, hInv⟩
  cases hentry : s.msgA n with
  | none =>
      rw [SCKAScheme.oracleRecvB_run_eq_of_none _ _ hentry, mem_support_pure_iff] at hz
      subst z
      exact ⟨T, hInv⟩
  | some entry =>
      rcases entry with ⟨⟨ch?, ack, t, b?⟩, tsnd⟩
      have hhon := hInv.msgA n ((ch?, ack, t, b?), tsnd) hentry
      have htsnd : tsnd = t - 1 := by
        have hparts := hhon
        simp only [HonestMessageA] at hparts
        exact hparts.1
      have htbound := hInv.msgAEpoch n (ch?, ack, t, b?) tsnd hentry
      change t ≤ s.stA.t at htbound
      rcases lt_trichotomy t s.stB.t with ht | ht | ht
      · have hne : s.stB.t ≠ t := Nat.ne_of_gt ht
        have hknown := hInv.knownPrefixB
          (tcur := max s.tcurB (t - 1))
          (max_le hInv.tcurB (by omega))
        have hr : recvB kem onoff ecEk s.stB (ch?, ack, t, b?) =
            some (none, t - 1, s.stB) := by
          simp only [recvB, Nat.not_lt_of_ge (Nat.le_of_lt ht), ↓reduceIte, hne,
              Option.isNone_iff_eq_none, false_and, Bool.and_eq_true, beq_iff_eq, and_false]
        rw [SCKAScheme.oracleRecvB_run_eq_of_accept _ _ hentry hr,
          mem_support_pure_iff] at hz
        subst z
        simpa only [SCKAScheme.recvBUpdate, htsnd, BEq.rfl, Bool.and_true, hknown,
            decide_true] using
          reachableInv_after_recvB_stale kem onoff ecEk ecCt0 ecCt1 s T hInv t ht
      · subst t
        have hknown := hInv.knownPrefixB
          (tcur := max s.tcurB (s.stB.t - 1))
          (max_le hInv.tcurB le_rfl)
        rw [SCKAScheme.oracleRecvB_run_eq_of_accept _ _ hentry
          (recvB_current_eq kem onoff ecEk s.stB ch? ack s.stB.t b? rfl),
          mem_support_pure_iff] at hz
        subst z
        simpa only [SCKAScheme.recvBUpdate, htsnd, BEq.rfl, Bool.and_true, hknown,
            decide_true] using
          reachableInv_after_recvB_current kem onoff ecEk hcorrect hEkPos
            ecCt0 ecCt1 s T hInv ch? ack b? (by simpa only [htsnd] using hhon)
            (hInv.ct0Ack.2.1 n (ch?, ack, s.stB.t, b?) tsnd hentry)
      · have htNext : t = s.stB.t + 1 := by
          have := hInv.epochs.2
          omega
        have htA : s.stA.t = t := by
          apply Nat.le_antisymm
          · simpa only [htNext] using hInv.epochs.2
          · exact htbound
        have hBehind : s.stB.t < s.stA.t := by omega
        have htcur : max s.tcurB (t - 1) ≤ s.stB.t := by
          simp only [htNext, Nat.add_sub_cancel]
          exact max_le (hInv.tcurB.trans (Nat.sub_le _ _)) le_rfl
        have hknown := hInv.knownPrefixBThroughCurrent
          hBehind
          (tcur := max s.tcurB (t - 1))
          htcur
        have hknown' :
            SCKAScheme.knownPrefix s.keyB (max s.tcurB s.stB.t) = true := by
          simpa only [htNext, add_tsub_cancel_right] using hknown
        rw [SCKAScheme.oracleRecvB_run_eq_of_accept _ _ hentry
          (recvB_next_eq kem onoff ecEk s.stB ch? ack t b? htNext),
          mem_support_pure_iff] at hz
        subst z
        simpa only [SCKAScheme.recvBUpdate, htNext, add_tsub_cancel_right, htsnd, BEq.rfl,
            Bool.and_true, hknown', decide_true] using
          reachableInv_after_recvB_next kem onoff ecEk hcorrect hEkPos
            ecCt0 ecCt1 s T hInv ch? ack t b? htNext htA (by simpa only [htsnd] using hhon)
            (hInv.ct0Ack.2.1 n (ch?, ack, t, b?) tsnd hentry)

end RecvB

end oppUniKemCKA
