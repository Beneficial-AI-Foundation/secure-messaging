/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ToVCVio.Probability.FiniteXOF
public import ToVCVio.LatticeCrypto.FrodoKEM.Correctness.IndepNoise
public import ToVCVio.LatticeCrypto.FrodoKEM.Correctness.FailureProbability

/-!
# Finite random-oracle model for FrodoKEM

Replaces SHAKE by a finite table of uniformly random answers. The function generating the
public matrix is fixed independently of that table.
-/

@[expose] public section

namespace FrodoKEM.ROM
open OracleComp LatticeCrypto

/-- Deterministic public-matrix generator, fixed and not reading the random table. -/
abbrev Generator (ps : ParameterSet) :=
  SeedABits → FrodoMatrix ps.params ps.params.n ps.params.n

/-- Roles of SHAKE calls used to classify raw inputs; roles are not oracle-table keys. -/
inductive QueryRole where
  /-- Expand key-generation coins into the public matrix seed. -/
  | seedA
  /-- Expand the key-generation sampling seed into secret and error bits. -/
  | keygenNoise
  /-- Hash the encoded public key. -/
  | publicKeyHash
  /-- Derive the encryption sampling seed and intermediate shared key. -/
  | seedAndKey
  /-- Expand the encryption sampling seed into three error streams. -/
  | encryptionNoise
  /-- Hash the ciphertext together with the selected intermediate or fallback key. -/
  | sharedSecret
deriving DecidableEq

/-- Raw input bit length of each SHAKE-call role. -/
def inputLength (ps : ParameterSet) : QueryRole → ℕ
  | .seedA => lenZ
  | .keygenNoise => 8 + ps.params.lenSeedSE
  | .publicKeyHash => lenSeedA + ps.params.n * nbar * ps.params.D
  | .seedAndKey => ps.params.ell + ps.params.ell + ps.params.lenSalt
  | .encryptionNoise => 8 + ps.params.lenSeedSE
  | .sharedSecret =>
      mbar * ps.params.n * ps.params.D +
        mbar * nbar * ps.params.D +
        ps.params.lenSalt + ps.params.ell

/-- Finite set of raw input lengths queried by the honest KEM algorithms. -/
def inputLengths (ps : ParameterSet) : Finset ℕ :=
  {inputLength ps .seedA,
   inputLength ps .keygenNoise,
   inputLength ps .publicKeyHash,
   inputLength ps .seedAndKey,
   inputLength ps .encryptionNoise,
   inputLength ps .sharedSecret}

/-- Common table-response length, equal to the longest error-expansion stream. -/
def outputBits (ps : ParameterSet) : ℕ :=
  mbar * ps.params.n * lenChi +
    (mbar * ps.params.n * lenChi + mbar * nbar * lenChi)

/-- Requested output prefix length for each SHAKE-call role. -/
def outputLength (ps : ParameterSet) : QueryRole → ℕ
  | .seedA => lenSeedA
  | .keygenNoise =>
      nbar * ps.params.n * lenChi + ps.params.n * nbar * lenChi
  | .publicKeyHash => ps.params.ell
  | .seedAndKey => ps.params.lenSeedSE + ps.params.ell
  | .encryptionNoise => outputBits ps
  | .sharedSecret => ps.params.ell

/-- Role-specific raw-input domain, determined by its length and applicable noise prefix. -/
def InDomain (ps : ParameterSet) (role : QueryRole)
    (x : List Bool) : Prop :=
  x.length = inputLength ps role ∧
    match role with
    | .keygenNoise => x.take 8 = keygenPrefix.toList
    | .encryptionNoise => x.take 8 = encryptionPrefix.toList
    | _ => True

/-- No raw input lies in the domains of two different SHAKE uses. The uses differ in input length,
and the two error expansions also differ in their 8-bit prefix. -/
theorem domain_disjoint (ps : ParameterSet)
    {r s : QueryRole} (hrs : r ≠ s) (x : List Bool) :
    ¬ (InDomain ps r x ∧ InDomain ps s x) := by
  cases ps <;> cases r <;> cases s <;>
    simp_all only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, InDomain, inputLength,
        lenZ, and_true, ParameterSet.params, Nat.reduceAdd, keygenPrefix, Vector.toList_mk, not_and,
        Nat.reduceEqDiff, false_and, implies_true, lenSeedA, nbar, Nat.reduceMul, encryptionPrefix,
        mbar, List.cons.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
        add_zero]

/-- Each SHAKE use has an input length that the table covers, and asks for at most
`outputBits ps` bits. -/
theorem query_bounds (ps : ParameterSet) (role : QueryRole) :
    inputLength ps role ∈ inputLengths ps ∧
      outputLength ps role ≤ outputBits ps := by
  cases ps <;> cases role <;> decide

/-- The random table: one `outputBits`-bit answer for each covered raw input. -/
abbrev Table (ps : ParameterSet) :=
  ToVCVio.FiniteXOF.Table (inputLengths ps) (outputBits ps)

/-- The deterministic operations with a fixed generator and a fixed random table. -/
def operations (ps : ParameterSet) (gen : Generator ps)
    (H : Table ps) : Operations ps :=
  { gen := gen
    shake := ToVCVio.FiniteXOF.answer H }

/-- Split key-generation and encryption bit streams into the five sampled error matrices. -/
def samplesFromStreams (ps : ParameterSet)
    (kg : Bits (outputLength ps .keygenNoise))
    (enc : Bits (outputBits ps)) : IndepNoise.NoiseSamples ps :=
  let kgParts := splitBits
    (a := nbar * ps.params.n * lenChi)
    (b := ps.params.n * nbar * lenChi) kg
  let encFirst := splitBits
    (a := mbar * ps.params.n * lenChi)
    (b := mbar * ps.params.n * lenChi + mbar * nbar * lenChi) enc
  let encRest := splitBits
    (a := mbar * ps.params.n * lenChi)
    (b := mbar * nbar * lenChi) encFirst.2
  {
    st := SampleMatrix ps.errorTable nbar ps.params.n kgParts.1
    e := SampleMatrix ps.errorTable ps.params.n nbar kgParts.2
    sp := SampleMatrix ps.errorTable mbar ps.params.n encFirst.1
    ep := SampleMatrix ps.errorTable mbar ps.params.n encRest.1
    epp := SampleMatrix ps.errorTable mbar nbar encRest.2
  }

/-- Error matrices used by honest key generation and encapsulation for fixed coins and table. -/
def samplesFromCoins (ps : ParameterSet) (gen : Generator ps)
    (H : Table ps) (fallback : SharedSecretBits ps)
    (keySeed : SeedSEBits ps) (z : Bits lenZ)
    (message : MessageBits ps) (salt : SaltBits ps) :
    IndepNoise.NoiseSamples ps :=
  let ops := operations ps gen H
  let pk := (KEM.keygenFromCoins ops fallback keySeed z).1
  let encSeed :=
    (KEM.deriveSeedAndKey ops (KEM.hashPublicKey ops pk) message salt).1
  samplesFromStreams ps
    (ops.shake (keygenPrefix.toList ++ keySeed.toList)
      (outputLength ps .keygenNoise))
    (ops.shake (encryptionPrefix.toList ++ encSeed.toList)
      (outputBits ps))

/-- For fixed coins and table, the noise matrix of `samplesFromCoins`, reduced mod `q`, is the
decryption noise of the honest KEM run. -/
theorem samplesFromCoins_residual_eq
    (ps : ParameterSet) (gen : Generator ps) (H : Table ps)
    (fallback : SharedSecretBits ps) (keySeed : SeedSEBits ps)
    (z : Bits lenZ) (message : MessageBits ps) (salt : SaltBits ps) :
    (IndepNoise.residual
      (samplesFromCoins ps gen H fallback keySeed z message salt)).map
        (fun a : ℤ => (a : ZMod ps.params.q)) =
      PKE.decryptionNoise (operations ps gen H) keySeed
        (KEM.deriveSeedAndKey (operations ps gen H)
          (KEM.hashPublicKey (operations ps gen H)
            (KEM.keygenFromCoins
              (operations ps gen H) fallback keySeed z).1)
          message salt).1 := by
  ext i j
  simp only [IndepNoise.residual, samplesFromCoins, samplesFromStreams, outputLength, outputBits,
      Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      PKE.decryptionNoise, PKE.encryptionSamples, PKE.keygenSamples]

end FrodoKEM.ROM
