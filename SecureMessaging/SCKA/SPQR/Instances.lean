/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.ErasureCode.SPQRReedSolomon.Construction
public import SecureMessaging.KEM.IncrementalKEM.FromMLKEM
public import SecureMessaging.SCKA.SPQR.Construction

/-! # SPQR v1 instance

`v1Parameters` fixes the incremental KEM with explicit coins to ML-KEM-768 (`v1Det`), uses
`Chunk GF16` symbols, and supplies four SPQR Reed-Solomon codes. With 32-byte chunks, the 96-byte
header and MAC payload requires 3 chunks, the 1152-byte encapsulation-key vector requires 36,
`ct₁` at 960 bytes requires 30, and the 160-byte `ct₂` and MAC payload requires 5.

`v1InitKeyGen` models the shared SPQR authentication key derived from PQXDH as a uniform
32-byte string. `EpochKey`, `Mac`, `AuthState`, `kdfOK`, the four serializer triples, and `auth`
remain parameters.
-/

@[expose] public section

open ErasureCode.SPQRReedSolomon (Chunk GF16 erasureCode)
open Braid (SendRand)

namespace SPQR

/-- ML-KEM-768 with one 64-byte key-generation draw and one 32-byte encapsulation draw. -/
abbrev v1Det :=
  MLKEM.mlkemIncrementalDet .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
    MLKEM.Concrete.mlkem768Primitives

/-- The incremental structure of the KEM derived from `v1Det`. -/
-- ANCHOR: SPQR_v1Incremental
abbrev v1Incremental : v1Det.toKEM.IncrementalStructure := v1Det.toIncremental
-- ANCHOR_END: SPQR_v1Incremental

/-- The SPQR erasure code at threshold `k` with a caller-supplied payload layout. -/
-- ANCHOR: SPQR_v1ErasureCodePayload
noncomputable def v1ErasureCodePayload {M : Type} (k : ℕ) (hk : k ≤ 2 ^ 16) (hk_pos : 0 < k)
    (serialize : M → Fin k → Chunk GF16) (parse : (Fin k → Chunk GF16) → Option M)
    (parse_serialize : ∀ payload, parse (serialize payload) = some payload) :
    ErasureCodePayload M (Chunk GF16) :=
  { ec := erasureCode k hk hk_pos, serialize, parse, parse_serialize }
-- ANCHOR_END: SPQR_v1ErasureCodePayload

/-- SPQR v1 parameters at ML-KEM-768 with thresholds 3, 36, 30, and 5, and set-based decoders. -/
-- ANCHOR: SPQR_v1Parameters
noncomputable def v1Parameters {EpochKey Mac : Type}
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload) :
    Parameters ProbComp :=
  let ecpHdr := v1ErasureCodePayload 3 (by norm_num) (by norm_num) serializeHdr parseHdr
    parseHdr_serializeHdr
  let ecpEk := v1ErasureCodePayload 36 (by norm_num) (by norm_num) serializeEk parseEk
    parseEk_serializeEk
  let ecpCt1 := v1ErasureCodePayload 30 (by norm_num) (by norm_num) serializeCt1 parseCt1
    parseCt1_serializeCt1
  let ecpCt2 := v1ErasureCodePayload 5 (by norm_num) (by norm_num) serializeCt2 parseCt2
    parseCt2_serializeCt2
  { K := MLKEM.SharedSecret
    PK := MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    SK := MLKEM.DecapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    C := MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    det := v1Det
    EpochKey := EpochKey
    Mac := Mac
    Sym := Chunk GF16
    kdfOK := kdfOK
    ecpHdr, ecpEk, ecpCt1, ecpCt2
    decHdr := ErasureCodePayload.Streaming.setDecoder ecpHdr
    decEk := ErasureCodePayload.Streaming.setDecoder ecpEk
    decCt1 := ErasureCodePayload.Streaming.setDecoder ecpCt1
    decCt2 := ErasureCodePayload.Streaming.setDecoder ecpCt2 }
-- ANCHOR_END: SPQR_v1Parameters

/-- Draw the shared initial authentication key uniformly from the 32-byte strings. -/
-- ANCHOR: SPQR_v1InitKeyGen
def v1InitKeyGen : ProbComp (MLKEM.Bytes 32) := $ᵗ (MLKEM.Bytes 32)
-- ANCHOR_END: SPQR_v1InitKeyGen

/-- The SPQR v1 SCKA scheme with parameters `v1Parameters` and initial-key generator
`v1InitKeyGen`. -/
-- ANCHOR: SPQR_v1Scheme
noncomputable def v1Scheme {AuthState EpochKey Mac : Type}
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)
    (auth : RatchetedAuthenticator (MLKEM.Bytes 32) EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac) :
    SCKAScheme ProbComp (MLKEM.Bytes 32)
      (Chunked.PartyState (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
        serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
        serializeCt2 parseCt2 parseCt2_serializeCt2) AuthState)
      (Chunked.PartyState (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
        serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
        serializeCt2 parseCt2 parseCt2_serializeCt2) AuthState)
      EpochKey (Chunked.Message (Chunk GF16))
      (SendRand (MLKEM.Bytes 64) MLKEM.Message) :=
  scheme
    (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
      parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
      parseCt2_serializeCt2)
    auth v1InitKeyGen
-- ANCHOR_END: SPQR_v1Scheme

section Instances

variable {EpochKey Mac : Type} (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)

/-! The sampling and equality instances of the shared-secret, epoch-key, and chunk types of
`v1Parameters`. -/

instance : SampleableType (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
    serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
    serializeCt2 parseCt2 parseCt2_serializeCt2).K :=
  inferInstanceAs (SampleableType MLKEM.SharedSecret)

instance : DecidableEq (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
    serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
    serializeCt2 parseCt2 parseCt2_serializeCt2).K :=
  inferInstanceAs (DecidableEq MLKEM.SharedSecret)

instance [SampleableType EpochKey] : SampleableType (v1Parameters kdfOK serializeHdr parseHdr
    parseHdr_serializeHdr serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1
    parseCt1_serializeCt1 serializeCt2 parseCt2 parseCt2_serializeCt2).EpochKey :=
  inferInstanceAs (SampleableType EpochKey)

instance [DecidableEq EpochKey] : DecidableEq (v1Parameters kdfOK serializeHdr parseHdr
    parseHdr_serializeHdr serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1
    parseCt1_serializeCt1 serializeCt2 parseCt2 parseCt2_serializeCt2).EpochKey :=
  inferInstanceAs (DecidableEq EpochKey)

noncomputable instance : DecidableEq (v1Parameters kdfOK serializeHdr parseHdr
    parseHdr_serializeHdr serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1
    parseCt1_serializeCt1 serializeCt2 parseCt2 parseCt2_serializeCt2).Sym :=
  inferInstanceAs (DecidableEq (Chunk GF16))

end Instances

end SPQR
