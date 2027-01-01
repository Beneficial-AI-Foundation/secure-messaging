/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.ErasureCode.Defs
public import Mathlib.Data.Fin.Embedding

/-!
# Erasure-code payloads

Protocol-independent helpers for natural-number-indexed payload chunks.

`ErasureCode` uses bounded positions `Fin N`, while protocol messages carry natural
number indices. This module relates those representations and lifts
`ErasureCode.Correct` to serialized payloads. Its incremental result,
`ErasureCodePayload.decode_insert_honest`, describes adding one honest chunk to an
honest sub-threshold chunk set.

## References

- [Signal ML-KEM Braid, §1.3: Chunking with Erasure Codes](https://signal.org/docs/specifications/mlkembraid/)
- [SparsePostQuantumRatchet indexed chunks and codec interfaces](https://github.com/signalapp/SparsePostQuantumRatchet/blob/fd320484dcec89004021e6fdc7481825f5f261fa/src/encoding.rs#L24-L47)
-/

@[expose] public section

namespace ErasureCode

variable {Sym : Type} [DecidableEq Sym]

/-- Convert a bounded chunk index to a natural number, forgetting the bound. -/
def chunkToNat {N : ℕ} : (Fin N × Sym) ↪ (ℕ × Sym) :=
  Fin.valEmbedding.prodMap (Function.Embedding.refl Sym)

/-- Encoding chunks at `insert i I` adds the chunk at `i` to the chunk set at `I`. -/
theorem encodeChunks_insert (ec : ErasureCode Sym)
    (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N)) (i : Fin ec.N) :
    ec.encodeChunks M (insert i I) = insert (i, ec.encode M i) (ec.encodeChunks M I) := by
  rw [ErasureCode.encodeChunks, Finset.map_insert]
  rfl

end ErasureCode

namespace ErasureCodePayload

/-- The payload code that sends a payload through the bijection `e` to the source blocks of the
erasure code `ec`. -/
def ofEquiv {M Sym : Type} (ec : ErasureCode Sym) (e : M ≃ (Fin ec.nchunk → Sym)) :
    ErasureCodePayload M Sym where
  ec := ec
  serialize := e
  parse block := some (e.symm block)
  parse_serialize payload := congrArg some (e.symm_apply_apply payload)

variable {Sym : Type}

-- ANCHOR: decodeChunk
/-- Insert the incoming chunk and try to decode the payload. Without a chunk, return
the unchanged buffer and no payload. -/
def insertChunkAndDecode {Payload : Type} [DecidableEq Sym]
    (ec : ErasureCodePayload Payload Sym) (receivedChunks : Finset (ℕ × Sym))
    (ch? : Option (ℕ × Sym)) : Finset (ℕ × Sym) × Option Payload :=
  match ch? with
  | none => (receivedChunks, none)
  | some ch =>
    let chunks := insert ch receivedChunks
    (chunks, ec.decode chunks)
-- ANCHOR_END: decodeChunk

variable [DecidableEq Sym]

/-- The natural-index representation of an honest subset of a payload's codeword. -/
-- ANCHOR: payloadChunks
noncomputable def payloadChunks {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M)
    (I : Finset (Fin ecp.ec.N)) : Finset (ℕ × Sym) :=
  (ecp.ec.encodeChunks (ecp.serialize payload) I).map ErasureCode.chunkToNat
-- ANCHOR_END: payloadChunks

omit [DecidableEq Sym] in
/-- The empty set of codeword positions gives no chunks. -/
@[simp] theorem payloadChunks_empty {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M) :
    payloadChunks ecp payload ∅ = ∅ := by
  simp only [payloadChunks, ErasureCode.encodeChunks, Finset.map_empty]

omit [DecidableEq Sym] in
/-- All chunk indices in `payloadChunks` satisfy the bound `< ecp.ec.N`. -/
theorem payloadChunks_valid {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M)
    (I : Finset (Fin ecp.ec.N)) :
    ∀ chunk ∈ payloadChunks ecp payload I, chunk.1 < ecp.ec.N := by
  classical
  intro chunk hchunk
  rw [payloadChunks, Finset.mem_map] at hchunk
  obtain ⟨bounded, _, rfl⟩ := hchunk
  exact bounded.1.isLt

omit [DecidableEq Sym] in
/-- Mapping `payloadChunks` to bounded indices with any validity proof recovers the
original bounded chunk set. This form matches the bounds check inside `decode`. -/
theorem payloadChunks_boundedMap {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M)
    (I : Finset (Fin ecp.ec.N))
    (hvalid : ∀ chunk ∈ payloadChunks ecp payload I, chunk.1 < ecp.ec.N) :
    ecp.boundedChunks (payloadChunks ecp payload I) hvalid =
      ecp.ec.encodeChunks (ecp.serialize payload) I := by
  ext chunk
  simp only [ErasureCodePayload.boundedChunks, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨_, hnat, rfl⟩
    obtain ⟨bounded, hbounded, rfl⟩ := Finset.mem_map.mp hnat
    exact hbounded
  · intro hchunk
    exact ⟨_, Finset.mem_map_of_mem _ hchunk, rfl⟩

omit [DecidableEq Sym] in
/-- Decoding an honest chunk set at or above the reconstruction threshold recovers
its payload. -/
-- ANCHOR: decode_payloadChunks
theorem decode_payloadChunks {M : Type}
    (ecp : ErasureCodePayload M Sym) (hcorrect : ecp.ec.Correct)
    (payload : M) (I : Finset (Fin ecp.ec.N))
    (hcard : ecp.ec.nchunk ≤ I.card) :
    ecp.decode (payloadChunks ecp payload I) = some payload
-- ANCHOR_END: decode_payloadChunks
    := by
  classical
  rw [ErasureCodePayload.decode]
  split
  next hvalid =>
    rw [payloadChunks_boundedMap ecp payload I hvalid]
    rw [(hcorrect (ecp.serialize payload) I).1 hcard]
    exact ecp.parse_serialize payload
  next hvalid => exact False.elim (hvalid (payloadChunks_valid ecp payload I))

omit [DecidableEq Sym] in
/-- Decoding an honest chunk set below the reconstruction threshold fails. -/
-- ANCHOR: decode_payloadChunks_none
theorem decode_payloadChunks_none {M : Type}
    (ecp : ErasureCodePayload M Sym) (hcorrect : ecp.ec.Correct)
    (payload : M) (I : Finset (Fin ecp.ec.N))
    (hcard : I.card < ecp.ec.nchunk) :
    ecp.decode (payloadChunks ecp payload I) = none
-- ANCHOR_END: decode_payloadChunks_none
    := by
  classical
  rw [ErasureCodePayload.decode]
  split
  next hvalid =>
    rw [payloadChunks_boundedMap ecp payload I hvalid]
    simp only [(hcorrect (ecp.serialize payload) I).2 hcard]
  next hvalid => exact False.elim (hvalid (payloadChunks_valid ecp payload I))

omit [DecidableEq Sym] in
/-- Encoding at counter `i` produces the natural representation of the bounded chunk. -/
theorem encode_eq_chunkToNat {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M) (i : ℕ) :
    ecp.encode payload i =
      ErasureCode.chunkToNat
        (counterIndex ecp i, ecp.ec.encode (ecp.serialize payload) (counterIndex ecp i)) :=
  rfl

/-- Inserting an encoded chunk into `payloadChunks` inserts its bounded position. -/
theorem insert_payloadChunks {M : Type}
    (ecp : ErasureCodePayload M Sym) (payload : M)
    (I : Finset (Fin ecp.ec.N)) (i : ℕ) :
    insert (ecp.encode payload i) (payloadChunks ecp payload I) =
      payloadChunks ecp payload (insert (counterIndex ecp i) I) := by
  rw [payloadChunks, payloadChunks, ErasureCode.encodeChunks_insert, Finset.map_insert,
    encode_eq_chunkToNat]

/-- Inserting one honest chunk into an honest sub-threshold set either remains below
the threshold or reaches it and decodes the original payload. -/
theorem decode_insert_honest {M : Type}
    (ecp : ErasureCodePayload M Sym) (hcorrect : ecp.ec.Correct)
    (payload : M) (I : Finset (Fin ecp.ec.N)) (i : ℕ)
    (hcard : I.card < ecp.ec.nchunk) :
    let I' := insert (counterIndex ecp i) I
    (I'.card < ecp.ec.nchunk ∧
        ecp.decode (insert (ecp.encode payload i) (payloadChunks ecp payload I)) = none) ∨
      (I'.card = ecp.ec.nchunk ∧
        ecp.decode (insert (ecp.encode payload i) (payloadChunks ecp payload I)) =
          some payload) := by
  dsimp only
  have hle : (insert (counterIndex ecp i) I).card ≤ ecp.ec.nchunk := by
    calc
      (insert (counterIndex ecp i) I).card ≤ I.card + 1 :=
        Finset.card_insert_le (counterIndex ecp i) I
      _ ≤ ecp.ec.nchunk := hcard
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · left
    exact ⟨hlt, by
      rw [insert_payloadChunks]
      exact decode_payloadChunks_none ecp hcorrect payload _ hlt⟩
  · right
    exact ⟨heq, by
      rw [insert_payloadChunks]
      exact decode_payloadChunks ecp hcorrect payload _ heq.ge⟩

end ErasureCodePayload
