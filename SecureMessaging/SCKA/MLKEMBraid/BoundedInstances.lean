/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.KEM.MLKEM.Bounded
public import SecureMessaging.KEM.IncrementalKEM.MLKEM
public import SecureMessaging.ErasureCode.SPQRReedSolomon.Payload
public import SecureMessaging.ErasureCode.SPQRReedSolomon.Correctness
public import SecureMessaging.ErasureCode.Payload
public import SecureMessaging.SCKA.MLKEMBraid.Construction

/-!
# Bounded ML-KEM Braid parameters

The four payloads use bijective byte representations and the abstract SPQR Reed–Solomon code.
Decoding inverts encoding for every bounded payload, with no condition of canonical encoding.
-/

@[expose] public section

namespace MLKEMBraid.Bounded

open ErasureCode.SPQRReedSolomon

/-- Concatenate the seed and hash, in that order, and restore the unique unit tag on reading. -/
def headerBytesEquiv :
    ((MLKEM.Seed32 × MLKEM.PublicKeyHash) × Unit) ≃ MLKEM.Bytes 64 :=
  let vectorFn (n : ℕ) : Vector UInt8 n ≃ (Fin n → UInt8) :=
    { toFun := fun v i => v[i.val]
      invFun := Vector.ofFn
      left_inv := by intro v; exact Vector.ofFn_getElem
      right_inv := by intro f; funext i; simp only [Vector.getElem_ofFn, Fin.eta] }
  (Equiv.prodPUnit _).trans <|
    ((vectorFn 32).prodCongr (vectorFn 32)).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin 32) (Fin 32) UInt8).symm.trans <|
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl UInt8)).trans (vectorFn 64).symm

/-- The two-chunk header code. -/
noncomputable def headerPayload :
    ErasureCodePayload ((MLKEM.Seed32 × MLKEM.PublicKeyHash) × Unit) (Chunk GF16) :=
  ErasureCodePayload.ofEquiv (erasureCode 2 (by decide) (by decide))
    (headerBytesEquiv.trans (byteBlocksEquiv 2))

/-- The public vector occupies twelve chunks per module rank. -/
noncomputable def publicKeyPayload (p : MLKEM.ParameterSet) :
    ErasureCodePayload (MLKEM.Bytes (384 * (MLKEM.ParameterSet.params p).k)) (Chunk GF16) :=
  ErasureCodePayload.ofEquiv
    (erasureCode (12 * (MLKEM.ParameterSet.params p).k)
      (by cases p <;> decide) (by cases p <;> decide))
    ((Equiv.cast (congrArg (Vector UInt8)
      (by omega : 384 * (MLKEM.ParameterSet.params p).k =
        32 * (12 * (MLKEM.ParameterSet.params p).k)))).trans
      (byteBlocksEquiv (12 * (MLKEM.ParameterSet.params p).k)))

/-- The first ciphertext component uses `du*k` source chunks. -/
noncomputable def ct1Payload (p : MLKEM.ParameterSet) :
    ErasureCodePayload
      (MLKEM.Bytes
        (32 * (MLKEM.ParameterSet.params p).du * (MLKEM.ParameterSet.params p).k))
      (Chunk GF16) :=
  ErasureCodePayload.ofEquiv
    (erasureCode ((MLKEM.ParameterSet.params p).du * (MLKEM.ParameterSet.params p).k)
      (by cases p <;> decide) (by cases p <;> decide))
    ((Equiv.cast (congrArg (Vector UInt8)
      (Nat.mul_assoc 32 (MLKEM.ParameterSet.params p).du (MLKEM.ParameterSet.params p).k))).trans
      (byteBlocksEquiv
        ((MLKEM.ParameterSet.params p).du * (MLKEM.ParameterSet.params p).k)))

/-- The second ciphertext component uses `dv` chunks and a unique unit tag. -/
noncomputable def ct2Payload (p : MLKEM.ParameterSet) :
    ErasureCodePayload (MLKEM.Bytes (32 * (MLKEM.ParameterSet.params p).dv) × Unit)
      (Chunk GF16) :=
  ErasureCodePayload.ofEquiv
    (erasureCode (MLKEM.ParameterSet.params p).dv
      (by cases p <;> decide) (by cases p <;> decide))
    ((Equiv.prodPUnit _).trans (byteBlocksEquiv (MLKEM.ParameterSet.params p).dv))

/-- The four payload codes are correct erasure codes. -/
theorem payloads_correct (p : MLKEM.ParameterSet) :
    headerPayload.ec.Correct ∧ (publicKeyPayload p).ec.Correct ∧
      (ct1Payload p).ec.Correct ∧ (ct2Payload p).ec.Correct := by
  exact ⟨erasureCode_correct _ _ _, erasureCode_correct _ _ _,
    erasureCode_correct _ _ _, erasureCode_correct _ _ _⟩

/-- The Braid parameters for bounded ML-KEM and the four Reed–Solomon payload codes. The KEM
samples its keys and messages as ML-KEM does. -/
noncomputable def parameters (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey) :
    Braid.Parameters ProbComp where
  K := MLKEM.SharedSecret
  PK := MLKEM.EncapsulationKey (MLKEM.ParameterSet.params p)
    (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
  SK := MLKEM.DecapsulationKey (MLKEM.ParameterSet.params p)
    (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
  C := MLKEM.Ciphertext (MLKEM.ParameterSet.params p)
    (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
  kem := MLKEM.Bounded.scheme p ring prims
  inc := MLKEM.incrementalStructure ring (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
    (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
  hDet := MLKEM.incrementalDeterministicDecaps ring
    (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
    (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
  hEnc2 := MLKEM.incrementalDeterministicEncaps2 ring
    (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
    (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
  EpochKey := EpochKey
  Mac := Unit
  Sym := Chunk GF16
  kdfOK := kdfOK
  ecpHdr := headerPayload
  ecpEk := publicKeyPayload p
  ecpCt1 := ct1Payload p
  ecpCt2 := ct2Payload p
  decHdr := ErasureCodePayload.Streaming.setDecoder headerPayload
  decEk := ErasureCodePayload.Streaming.setDecoder (publicKeyPayload p)
  decCt1 := ErasureCodePayload.Streaming.setDecoder (ct1Payload p)
  decCt2 := ErasureCodePayload.Streaming.setDecoder (ct2Payload p)

section Instances

variable (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)

/-! The sampling and equality instances of the shared-secret, epoch-key and chunk types of
`parameters`. -/

instance : SampleableType (parameters p ring prims kdfOK).K :=
  inferInstanceAs (SampleableType MLKEM.SharedSecret)

instance : DecidableEq (parameters p ring prims kdfOK).K :=
  inferInstanceAs (DecidableEq MLKEM.SharedSecret)

instance [SampleableType EpochKey] : SampleableType (parameters p ring prims kdfOK).EpochKey :=
  inferInstanceAs (SampleableType EpochKey)

instance [DecidableEq EpochKey] : DecidableEq (parameters p ring prims kdfOK).EpochKey :=
  inferInstanceAs (DecidableEq EpochKey)

noncomputable instance : DecidableEq (parameters p ring prims kdfOK).Sym :=
  inferInstanceAs (DecidableEq (Chunk GF16))

end Instances

end MLKEMBraid.Bounded
