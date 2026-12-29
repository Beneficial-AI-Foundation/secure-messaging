/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.ToAdditive

/-!
# Erasure Codes

Syntax and correctness of erasure codes following Definition A.6 from:

- [SCKA] Auerbach, Dodis, Jost, Katsumata, Schmidt.
  *How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols.*
  USENIX Security 2025, https://eprint.iacr.org/2025/2267.pdf

An *erasure code* over a set of symbols `Σ`, with block length `N` and message size
`0 < nchunk ≤ N`, consists of two algorithms:
- `Encode(M, i) → c`: maps a message `M ∈ Σ^nchunk` and an index `i : Fin N`
  to a symbol `c ∈ Σ`;
- `Decode(L) → M`: maps a chunk set `L ⊆ Fin N × Σ` to a message `M ∈ Σ^nchunk`,
  or fails with `⊥`.

This model restricts `Encode` and `Decode` to deterministic functions, covering
deterministic codes such as Reed-Solomon.

A received chunk set `L` is *decodable* for threshold `nchunk` when `nchunk ≤ |L|`
and the chunks of `L` have pairwise distinct positions.

Writing `L_I = {(i, Encode(M, i)) | i ∈ I}` for the chunks of `M` at indices
`I ⊆ Fin N`, correctness requires, for all `M` and all `I`:
- `Decode(L_I) = M, if nchunk ≤ |I|`;
- `Decode(L_I) = ⊥, if |I| < nchunk`.
-/

@[expose] public section

/-- An erasure code over an alphabet `Sym` (Definition A.6 of [SCKA]).

- `Sym`: the alphabet Σ of symbols;
- `N`: the number of valid encoded-chunk positions; valid indices are
  `0, …, N - 1`;
- `nchunk`: the number of source symbols and the number of distinct encoded
  chunks required to recover the message;
- `nchunk > 0`: at least one distinct encoded chunk is required for recovery;
- `encode M i`: maps message `M` and index `i` to a symbol;
- `decode L`: maps a chunk set `L` to a message, or fails (`none`).
-/
-- ANCHOR: ErasureCode
structure ErasureCode (Sym : Type) where
  /-- Number of valid encoded-chunk positions; valid indices are `0, …, N - 1`. -/
  N : ℕ
  /-- At least one encoded-chunk position is available. -/
  N_pos : 0 < N
  /-- Number of source symbols and distinct encoded chunks needed for recovery. -/
  nchunk : ℕ
  /-- At least one distinct encoded chunk is required for recovery. -/
  nchunk_pos : 0 < nchunk
  /-- The message fits within the codeword. -/
  nchunk_le_N : nchunk ≤ N
  /-- `Encode(M, i)`: maps message `M` and index `i` to a symbol. -/
  encode : (Fin nchunk → Sym) → Fin N → Sym
  /-- `Decode(L)`: maps a chunk set to a message, or fails (`none`). -/
  decode : Finset (Fin N × Sym) → Option (Fin nchunk → Sym)
-- ANCHOR_END: ErasureCode

/-- An erasure code over `Sym` equipped with serialization for payloads of type `M`. -/
-- ANCHOR: ErasureCodePayload
structure ErasureCodePayload (M Sym : Type) where
  /-- The erasure code used for this payload type. -/
  ec : ErasureCode Sym
  /-- Serialize a payload as the `nchunk`-symbol message consumed by `ec.encode`. -/
  serialize : M → Fin ec.nchunk → Sym
  /-- Parse a decoded `nchunk`-symbol message as a payload, or fail. -/
  parse : (Fin ec.nchunk → Sym) → Option M
  /-- Parsing a serialized payload recovers the original payload. -/
  parse_serialize : ∀ payload, parse (serialize payload) = some payload
-- ANCHOR_END: ErasureCodePayload

namespace ErasureCodePayload

variable {M Sym : Type}

/-- Map a natural counter index to a bounded chunk position modulo `N`. -/
-- ANCHOR: ErasureCodePayload_counterIndex
def counterIndex (ecp : ErasureCodePayload M Sym) (i : ℕ) : Fin ecp.ec.N :=
  ⟨i % ecp.ec.N, Nat.mod_lt i ecp.ec.N_pos⟩
-- ANCHOR_END: ErasureCodePayload_counterIndex

/-- Encode at counter `i` modulo `N`, returning the wrapped index and symbol.
This matches the `ℤ_N` indices in [SCKA] and SPQR's fixed-width chunk index. -/
-- ANCHOR: ErasureCodePayload_encode
def encode (ecp : ErasureCodePayload M Sym) (payload : M) (i : ℕ) : ℕ × Sym :=
  let j := counterIndex ecp i
  (j.val, ecp.ec.encode (ecp.serialize payload) j)
-- ANCHOR_END: ErasureCodePayload_encode

/-- A chunk set whose indices are all below `N`, with its indices as bounded positions `Fin N`. -/
def boundedChunks (ecp : ErasureCodePayload M Sym) (chunks : Finset (ℕ × Sym))
    (hvalid : ∀ chunk ∈ chunks, chunk.1 < ecp.ec.N) : Finset (Fin ecp.ec.N × Sym) :=
  chunks.attach.map
    { toFun := fun chunk => (⟨chunk.val.1, hvalid chunk.val chunk.property⟩, chunk.val.2)
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact Prod.ext
          (congrArg (fun chunk : Fin ecp.ec.N × Sym => chunk.1.val) hab)
          (congrArg (fun chunk : Fin ecp.ec.N × Sym => chunk.2) hab) }

/-- Decode received chunks to a payload, rejecting a set containing an index
outside the valid range `0, …, N - 1`. -/
-- ANCHOR: ErasureCodePayload_decode
def decode (ecp : ErasureCodePayload M Sym) (chunks : Finset (ℕ × Sym)) : Option M :=
  if hvalid : ∀ chunk ∈ chunks, chunk.1 < ecp.ec.N then
    match ecp.ec.decode (ecp.boundedChunks chunks hvalid) with
    | none => none
    | some block => ecp.parse block
  else
    none
-- ANCHOR_END: ErasureCodePayload_decode

end ErasureCodePayload

namespace ErasureCode

variable {Sym : Type}

/-- A received chunk set is *decodable* for threshold `nchunk` when it contains
at least `nchunk` chunks at pairwise distinct positions. -/
-- ANCHOR: Decodable
def Decodable {N : ℕ} (nchunk : ℕ) (chunks : Finset (Fin N × Sym)) : Prop :=
  nchunk ≤ chunks.card ∧ Set.InjOn Prod.fst (chunks : Set (Fin N × Sym))
-- ANCHOR_END: Decodable

/-- The honest chunk set of `M` at positions `I`:
`{(i, Encode(M, i)) | i ∈ I}`.

The index is retained in each chunk, so distinct positions remain distinct even
when their encoded symbols are equal. -/
-- ANCHOR: encodeChunks
def encodeChunks (ec : ErasureCode Sym)
    (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N)) :
    Finset (Fin ec.N × Sym) :=
  I.map {
    toFun := fun i => (i, ec.encode M i)
    inj' := fun _ _ h => congrArg Prod.fst h
  }
-- ANCHOR_END: encodeChunks

/-- `encodeChunks` contains exactly one indexed chunk for each position in `I`. -/
@[simp]
theorem card_encodeChunks (ec : ErasureCode Sym)
    (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N)) :
    (ec.encodeChunks M I).card = I.card := by
  simp only [encodeChunks, Finset.card_map]

/-- A pair `(i, c)` belongs to `encodeChunks M I` exactly when `i ∈ I` and
`c = Encode(M, i)`. -/
@[simp]
theorem mem_encodeChunks (ec : ErasureCode Sym)
    (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N)) (chunk : Fin ec.N × Sym) :
    chunk ∈ ec.encodeChunks M I ↔ chunk.1 ∈ I ∧ chunk.2 = ec.encode M chunk.1 := by
  simp only [encodeChunks, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, hvalue⟩
    exact ⟨chunk.1, hi, Prod.ext rfl hvalue.symm⟩

/-- Honest chunks at positions `I` are decodable exactly when `nchunk ≤ |I|`:
there is one chunk per index, so the indices are pairwise distinct. -/
theorem decodable_encodeChunks_of_nchunk_le_card (ec : ErasureCode Sym)
    (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N))
    (hcard : ec.nchunk ≤ I.card) :
    Decodable ec.nchunk (ec.encodeChunks M I) := by
  constructor
  · calc
      ec.nchunk ≤ I.card := hcard
      _ = (ec.encodeChunks M I).card := (ec.card_encodeChunks M I).symm
  · intro a ha b hb hab
    have ha' := (ec.mem_encodeChunks M I a).mp ha
    have hb' := (ec.mem_encodeChunks M I b).mp hb
    apply Prod.ext hab
    rw [ha'.2, hb'.2, hab]

/-- Correctness: decoding the chunk set `{(i, Encode(M, i)) | i ∈ I}` recovers
`M` when `nchunk ≤ |I|` and fails when `|I| < nchunk`. -/
-- ANCHOR: Correct
def Correct (ec : ErasureCode Sym) : Prop :=
  ∀ (M : Fin ec.nchunk → Sym) (I : Finset (Fin ec.N)),
    (ec.nchunk ≤ I.card → ec.decode (ec.encodeChunks M I) = some M) ∧
    (I.card < ec.nchunk → ec.decode (ec.encodeChunks M I) = none)
-- ANCHOR_END: Correct

end ErasureCode
