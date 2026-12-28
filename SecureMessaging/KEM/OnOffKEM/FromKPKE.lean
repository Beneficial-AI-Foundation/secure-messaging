/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.KEM.OnOffKEM.Defs
public import LatticeCrypto.MLKEM.KPKE
public import Extern.MLKEM.Instance

/-!
# ML-KEM's K-PKE as an online-offline KEM

Online-offline KEM construction following [SCKA]:
Auerbach, Dodis, Jost, Katsumata, Schmidt,
*How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols*
(https://eprint.iacr.org/2025/2267.pdf).

The construction relies on the IND-CPA public-key encryption underlying ML-KEM (FIPS 203, §5),
specified by VCVio's K-PKE (`MLKEM.KPKE`). From this scheme, a basic KEM can be
constructed as follows:
- encapsulation: encrypt a uniformly random message;
- decapsulation:  decrypt the corresponding ciphertext.

The resulting shared secret key is the decrypted message.

This file provides this basic KEM instantiation from `MLKEM.KPKE` together with
a `KEMScheme.OnOffStructure` witnessing its online-offline split following the description
in [SCKA, Def. 2.1].

## Kyber PKE (`MLKEM.KPKE`)

All values are polynomials of the ML-KEM ring `R_q = ℤ_q[X] / (X^256 + 1)` with
`q = 3329`. Vectors and matrices are over `R_q` of dimension `k`. The `NTT` and
its inverse transform polynomial coefficients between two domains to make
multiplication efficient; a hat marks a value in the NTT domain, e.g. `ŷ = NTT y`.

The scheme fixes a `k × k` public matrix `Â`, expanded from a public seed `ρ`.

Key generation:

```
  keygen():
    sample s, e ∈ Rqᵏ       -- secret and error vectors
    ŝ, ê ← NTT s, NTT e
    t̂ ← Â ŝ + ê
    return (ek = t̂, dk = ŝ)
```

Encryption. Given a public key `ek = t̂` and a 32-byte message `m`:

```
  encrypt(t̂, m):
    sample y, e1 ∈ Rqᵏ and e2 ∈ Rq  -- ephemeral secret and noise vectors
    ŷ ← NTT y
    u ← invNTTVec (Âᵀ ŷ) + e1                                -- ct0
    v ← invNTT ⟨t̂, ŷ⟩ + e2 + decompress₁ (decode₁ m)         -- ct1
    return (u, v)
```

where `decompress₁ (decode₁ m)` is the polynomial that corresponds to message `m`.
The components `u`, `v` are compressed and byte-encoded into the ciphertext parts
`ct0`, `ct1`.

The noise `y`, `e1`, `e2` is not sampled independently but expanded from a single
32-byte seed `coins` (the encryption randomness) via PRFs. The online-offline
split below relies on this: the offline phase samples `coins`, and the online
phase re-derives `e2` from it.

Decryption. Given a secret key `dk = ŝ` and a ciphertext `(u, v)`:

```
  decrypt(ŝ, (u, v)):
    w ← v - invNTT ⟨ŝ, NTT u⟩        -- cancels the t̂-term, leaving ≈ decompress₁ (decode₁ m)
    return byteEncode₁ (compress₁ w)  -- ≈ m
```

## The KEM algorithms and their split

We build the KEM directly on `MLKEM.KPKE`, reusing the `keygen`, `encrypt`, and
`decrypt` above (with `Â` fixed, shared by all key pairs):

```
  keygen():                    -- as above
    return (ek = t̂, dk = ŝ)
  encaps(ek = t̂):
    sample coins, m            -- encryption randomness and message (the shared key)
    (ct0, ct1) ← encrypt(t̂, m; coins)
    return ((ct0, ct1), m)
  decaps(dk = ŝ, (ct0, ct1)):
    return some (decrypt(ŝ, (ct0, ct1)))
```

Here `encaps` and `decaps` call K-PKE encryption and decryption directly; only
`keygen` mirrors `KPKE.keygenFromSeed` rather than calling it, with `ρ` fixed
rather than drawn per key pair.

The on/off split is given by two phases that recompute the ciphertext components
separately (`u = ct0` offline, `v = ct1` online, as in `encrypt` above):

```
  encapsOff():                 -- offline; uses only Â, never ek
    sample coins               -- fixes y, e1, e2
    ŷ ← NTT y
    u ← invNTTVec (Âᵀ ŷ) + e1                                -- ct0
    return (st = (ŷ, e2), byteEncodeDUVec (compressDU u))
  encapsOn(st = (ŷ, e2), ek = t̂):
    sample m                                                 -- the shared key
    v ← invNTT ⟨t̂, ŷ⟩ + e2 + decompress₁ (decode₁ m)         -- ct1
    return (byteEncodeDV (compressDV v), m)
```

`onOff.factor` proves that running `encapsOff` then `encapsOn` equals `encaps`
(hence `KPKE.encrypt`), confirming the split is faithful; the ciphertext is
`ct = (ct0, ct1)` and the shared key is the encapsulated message `m`.

`schemeKyber768` / `onOffKyber768` fix the concrete Kyber-768 encoding, NTT, and
primitive bundles.
-/

@[expose] public section

open MLKEM

namespace KPKEOnOff

variable (params : Params) (encoding : Encoding params)
  (ring : NTTRingOps) (prims : Primitives params encoding)
  (rho : Seed32)

/-! ## KEM from K-PKE -/

/-- Deterministic K-PKE key generation against the fixed public matrix
`Â = publicMatrix ρ`, parameterized by the sampled seed `σ`. Mirrors
`MLKEM.KPKE.keygenFromSeed` with `ρ` fixed as a public parameter. -/
def keygenFromSigma (sigma : Seed32) : encoding.EncodedTHat × encoding.EncodedTHat :=
  let aHat := prims.publicMatrix rho
  let s := prims.sampleVecEta1 sigma 0
  let e := prims.sampleVecEta1 sigma params.k
  let sHat := ring.nttVec s
  let eHat := ring.nttVec e
  let tHat := ring.matVecMul aHat sHat + eHat
  (encoding.byteEncode12Vec tHat, encoding.byteEncode12Vec sHat)

/-- Key generation against the fixed public matrix `Â = publicMatrix ρ`.
Mirrors `MLKEM.KPKE.keygenFromSeed` with `ρ` fixed as a public parameter. -/
-- ANCHOR: keygenFromKPKE
def keygen : ProbComp (encoding.EncodedTHat × encoding.EncodedTHat) := do
  let sigma ← $ᵗ Seed32
  pure (keygenFromSigma params encoding ring prims rho sigma)
-- ANCHOR_END: keygenFromKPKE

/-- Encapsulation: encrypt a uniformly random message (the shared key) under
`MLKEM.KPKE.encrypt` with the fixed public seed `ρ`. -/
-- ANCHOR: encapsFromKPKE
def encaps (ek : encoding.EncodedTHat) :
    ProbComp ((encoding.EncodedU × encoding.EncodedV) × Message) := do
  let coins ← $ᵗ Coins
  let msg ← $ᵗ Message
  let ct := KPKE.encrypt ring encoding prims
    ({ tHatEncoded := ek, rho := rho } : KPKE.PublicKey params encoding) msg coins
  pure ((ct.uEncoded, ct.vEncoded), msg)
-- ANCHOR_END: encapsFromKPKE

/-- Decapsulation: reassemble the K-PKE ciphertext and run the total
`MLKEM.KPKE.decrypt`. The result is always wrapped in `some`; a K-PKE decryption
error means recovering `m' ≠ m`, not returning `none`. -/
-- ANCHOR: decapsFromKPKE
def decaps (dk : encoding.EncodedTHat) (c : encoding.EncodedU × encoding.EncodedV) :
    ProbComp (Option Message) :=
  pure (some (KPKE.decrypt ring encoding
    ({ sHatEncoded := dk } : KPKE.SecretKey params encoding)
    ({ uEncoded := c.1, vEncoded := c.2 } : KPKE.Ciphertext params encoding)))
-- ANCHOR_END: decapsFromKPKE

/-- The K-PKE KEM (IND-CPA, no FO transform) with ciphertext space
`C = C₀ × C₁ = EncodedU × EncodedV`. -/
-- ANCHOR: schemeFromKPKE
def scheme :
    KEMScheme ProbComp Message encoding.EncodedTHat encoding.EncodedTHat
      (encoding.EncodedU × encoding.EncodedV) where
  keygen := keygen params encoding ring prims rho
  encaps := encaps params encoding ring prims rho
  decaps := decaps params encoding ring
-- ANCHOR_END: schemeFromKPKE

/-! ## Online-offline split -/

/-- Deterministic offline encapsulation `Enc.Off`, parameterized by the sampled
coins. Computes the compressed encoding of `u = invNTTVec (Âᵀ ŷ) + e1` together
with the minimal online state `(ŷ, e2)`. -/
def encapsOffFromCoins (coins : Coins) :
    (TqVec params.k × Rq) × encoding.EncodedU :=
  let aHat := prims.publicMatrix rho
  let y := prims.sampleVecEta1 coins 0
  let e1 := prims.sampleVecEta2 coins params.k
  let e2 := prims.prfEta2 coins (2 * params.k)
  let yHat := ring.nttVec y
  let u := ring.invNTTVec (ring.matTransposeVecMul aHat yHat) + e1
  ((yHat, e2), encoding.byteEncodeDUVec (encoding.compressDU u))

/-- Offline encapsulation `Enc.Off`: sample fresh coins, derive the ephemeral
vector `y` and noise `e1`, `e2`, compute `u = invNTTVec (Âᵀ ŷ) + e1`, and output
its compressed encoding as `ct0` together with the minimal online state `(ŷ, e2)`.
Independent of the encapsulation key. -/
-- ANCHOR: encapsOffFromKPKE
def encapsOff : ProbComp ((TqVec params.k × Rq) × encoding.EncodedU) := do
  let coins ← $ᵗ Coins
  pure (encapsOffFromCoins params encoding ring prims rho coins)
-- ANCHOR_END: encapsOffFromKPKE

/-- Deterministic online encapsulation `Enc.On`, parameterized by the sampled
message `m` (the shared key). Computes the compressed encoding of
`v = invNTT ⟨t̂, ŷ⟩ + e2 + decompress₁ (decode₁ m)`. -/
def encapsOnFromMessage (st : TqVec params.k × Rq) (ek : encoding.EncodedTHat)
    (msg : Message) : encoding.EncodedV × Message :=
  let (yHat, e2) := st
  let tHat := encoding.byteDecode12Vec ek
  let mu := encoding.decompress1 (encoding.byteDecode1 msg)
  let v := ring.invNTT (ring.dot tHat yHat) + e2 + mu
  (encoding.byteEncodeDV (encoding.compressDV v), msg)

/-- Online encapsulation `Enc.On`: from the minimal offline state `(ŷ, e2)` and
the encapsulation key `ek = t̂`, sample the message `m` (the shared key), compute
`v = invNTT ⟨t̂, ŷ⟩ + e2 + decompress₁ (decode₁ m)`, and output its compressed
encoding as `ct1`. -/
-- ANCHOR: encapsOnFromKPKE
def encapsOn (st : TqVec params.k × Rq) (ek : encoding.EncodedTHat) :
    ProbComp (encoding.EncodedV × Message) := do
  let msg ← $ᵗ Message
  pure (encapsOnFromMessage params encoding ring st ek msg)
-- ANCHOR_END: encapsOnFromKPKE

/-- The online-offline structure for the K-PKE KEM: the ciphertext splits as
`ct = (ct0, ct1)`, and `factor` proves that the KEM's encapsulation
(`MLKEM.KPKE.encrypt`) equals the offline phase `encapsOff` followed by the
online phase `encapsOn`. -/
-- ANCHOR: onOffFromKPKE
def onOff : (scheme params encoding ring prims rho).OnOffStructure where
  St := TqVec params.k × Rq
  C₀ := encoding.EncodedU
  C₁ := encoding.EncodedV
  split := Equiv.refl (encoding.EncodedU × encoding.EncodedV)
  encapsOff := encapsOff params encoding ring prims rho
  encapsOn := encapsOn params encoding ring
  factor ek := by
    simp only [scheme, encaps, encapsOff, encapsOn, encapsOffFromCoins, encapsOnFromMessage,
      KPKE.encrypt, KPKE.encryptCore, KPKE.ciphertextOfUV, bind_assoc, pure_bind, Equiv.refl_symm,
      Equiv.coe_refl, id_eq]
-- ANCHOR_END: onOffFromKPKE

/-- Randomness-leakage package for `onOff`. Key generation leaks the seed
`σ`; offline encapsulation leaks the encryption coins; online encapsulation
leaks the sampled message (shared key). -/
-- ANCHOR: onOffRandLeakFromKPKE
def onOffRandLeak :
    (scheme params encoding ring prims rho).OnOffRandLeak
      (onOff params encoding ring prims rho) where
  KeygenRand := Seed32
  OffRand := Coins
  OnRand := Message
  keygenRleak := do
    let sigma ← $ᵗ Seed32
    pure (keygenFromSigma params encoding ring prims rho sigma, sigma)
  encapsOffRleak := do
    let coins ← $ᵗ Coins
    pure (encapsOffFromCoins params encoding ring prims rho coins, coins)
  encapsOnRleak := fun st ek => do
    let msg ← $ᵗ Message
    pure (encapsOnFromMessage params encoding ring st ek msg, msg)
  keygen_fst := by
    simp only [scheme, keygen, keygenFromSigma, bind_assoc, pure_bind]
  encapsOff_fst := by
    simp only [onOff, encapsOff, encapsOffFromCoins, bind_assoc, pure_bind]
  encapsOn_fst := fun st _ek => by
    cases st
    simp only [onOff, encapsOn, encapsOnFromMessage, bind_assoc, pure_bind]
-- ANCHOR_END: onOffRandLeakFromKPKE

/-! ## Concrete Kyber-768 instance -/

/-- The K-PKE-derived KEM at Kyber-768, with the concrete encoding, NTT, and
FFI-backed primitives; `rho` is the public matrix seed, treated as a public
parameter. -/
def schemeKyber768 (rho : Seed32) :
    KEMScheme ProbComp Message
      Concrete.mlkem768Encoding.EncodedTHat Concrete.mlkem768Encoding.EncodedTHat
      (Concrete.mlkem768Encoding.EncodedU × Concrete.mlkem768Encoding.EncodedV) :=
  scheme mlkem768 Concrete.mlkem768Encoding Concrete.concreteNTTRingOps
    Concrete.mlkem768Primitives rho

/-- The online-offline structure at Kyber-768. -/
def onOffKyber768 (rho : Seed32) : (schemeKyber768 rho).OnOffStructure :=
  onOff mlkem768 Concrete.mlkem768Encoding Concrete.concreteNTTRingOps
    Concrete.mlkem768Primitives rho

end KPKEOnOff
