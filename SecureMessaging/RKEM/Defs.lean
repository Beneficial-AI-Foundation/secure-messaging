/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.ProbCompLift
public import ToMathlib.MeasureTheory.Measure.TotalVariation
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Ratcheting Key Encapsulation Mechanism (RKEM)

A *forward-secure ratcheting key encapsulation mechanism (RKEM)* allows two parties `A` and `B`
to take turns establishing shared keys ([TripleRatchet, Def. 5.1]). Unlike in a KEM, a ciphertext
depends on the sender's fresh decapsulation key as well as on the receiver's encapsulation key,
and each round updates the sender's key pair for the next round.

## Algorithms

An RKEM scheme (`RKEMScheme`) consists of the following algorithms, for a party `P` with peer `Q`:

* `RSetup(1^λ) → par`: samples the shared public parameter.
* `RKeyGen-P(par) → (ek_P, dk_P)`: samples `P`'s *fresh key pair*, with encapsulation key `ek_P`
  and decapsulation key `dk_P`.
* `RKeyGen-P(par, updated) → (ek̂_P, dk̂_P)`: samples `P`'s *updated key pair*.
* `REnc-P(ek_Q, dk_P) → (ct_Q, K, dk̂_P)`: encapsulates a shared key `K` for `Q` and updates `P`'s
  decapsulation key.
* `RDec-Q(dk_Q, ct_Q, ek_P) → (K, ek̂_P)`: decapsulates `ct_Q` to recover `K` and updates `P`'s
  encapsulation key.

Encapsulation and decapsulation take `par` implicitly. The file also defines randomness leakage
(`RandLeak`), correctness (`deltaCorrect`), FS-IND-CPA and IND-CPA security (`FSINDCPASecure`,
`INDCPASecure`) and ratchet simulatability (`RatchetSimulatable`).

## References

- [TripleRatchet] Dodis, Jost, Katsumata, Prest, Schmidt.
  *Triple Ratchet: A Bandwidth Efficient Hybrid-Secure Signal Protocol.*
  EUROCRYPT 2025, https://eprint.iacr.org/2025/078.pdf
-/

@[expose] public section

open ENNReal

universe u

/-- A forward-secure ratcheting KEM ([TripleRatchet, Def. 5.1]) with public-parameter space `Par`,
encapsulation-key space `EK`, decapsulation-key space `DK`, ciphertext space `CT` and shared-key
space `K`. -/
-- ANCHOR: RKEMScheme
structure RKEMScheme (m : Type → Type u) [Monad m] (Par EK DK CT K : Type) where
  /-- `RSetup(1^λ) → par`: samples the shared public parameter. -/
  rsetup : m Par
  /-- `RKeyGen-A(par) → (ek_A, dk_A)`: samples `A`'s fresh key pair, with encapsulation key `ek_A`
  and decapsulation key `dk_A`. -/
  rkeygenAFresh : Par → m (EK × DK)
  /-- `RKeyGen-B(par) → (ek_B, dk_B)`: samples `B`'s fresh key pair. -/
  rkeygenBFresh : Par → m (EK × DK)
  /-- `RKeyGen-A(par, updated) → (ek̂_A, dk̂_A)`: samples `A`'s updated key pair. -/
  rkeygenAUpdated : Par → m (EK × DK)
  /-- `RKeyGen-B(par, updated) → (ek̂_B, dk̂_B)`: samples `B`'s updated key pair. -/
  rkeygenBUpdated : Par → m (EK × DK)
  /-- `REnc-A(ek_B, dk_A) → (ct_B, K, dk̂_A)`: encapsulates a shared key `K` for `B` and updates
  `A`'s decapsulation key. -/
  rencA : Par → EK → DK → m (CT × K × DK)
  /-- `REnc-B(ek_A, dk_B) → (ct_A, K, dk̂_B)`: encapsulates `K` for `A` and updates `B`'s
  decapsulation key. -/
  rencB : Par → EK → DK → m (CT × K × DK)
  /-- `RDec-A(dk_A, ct_A, ek_B) → (K, ek̂_B)`: decapsulates `ct_A` to recover `K` and updates
  `B`'s encapsulation key. -/
  rdecA : Par → DK → CT → EK → m (K × EK)
  /-- `RDec-B(dk_B, ct_B, ek_A) → (K, ek̂_A)`: decapsulates `ct_B` to recover `K` and updates
  `A`'s encapsulation key. -/
  rdecB : Par → DK → CT → EK → m (K × EK)
-- ANCHOR_END: RKEMScheme

namespace RKEMScheme

/-- Pure decapsulation functions agreeing with both RKEM decapsulation algorithms. -/
-- ANCHOR: DeterministicDecaps
structure DeterministicDecaps {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}
    (rkem : RKEMScheme m Par EK DK CT K) where
  /-- Party A's deterministic decapsulation. -/
  rdecADet : Par → DK → CT → EK → K × EK
  /-- Party B's deterministic decapsulation. -/
  rdecBDet : Par → DK → CT → EK → K × EK
  /-- A's monadic decapsulation returns the deterministic result. -/
  rdecA_eq : ∀ par dk ct ek, rkem.rdecA par dk ct ek = pure (rdecADet par dk ct ek)
  /-- B's monadic decapsulation returns the deterministic result. -/
  rdecB_eq : ∀ par dk ct ek, rkem.rdecB par dk ct ek = pure (rdecBDet par dk ct ek)
-- ANCHOR_END: DeterministicDecaps

/-! ## Randomness leakage

Fresh key generation and encapsulation admit randomness leakage variants, which return a pair
`(y, r)` consisting of the output `y` and the random coins `r` used to compute it:

* `RKeyGen-A-rleak(par) → ((ek_A, dk_A), r_K)` and `RKeyGen-B-rleak(par) → ((ek_B, dk_B), r_K)`;
* `REnc-A-rleak(ek_B, dk_A) → ((ct_B, K, dk̂_A), r_E)` and
  `REnc-B-rleak(ek_A, dk_B) → ((ct_A, K, dk̂_B), r_E)`.

Consistency condition: for each of these algorithms `F` and every input `x`,
`((y, r) ←$ F-rleak(x); return y) = F(x)`.
-/

section RandLeak

variable {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}

/-- Randomness leakage for `rkem` (compare `KEMScheme.RandLeak`):

* the spaces `KeygenRand` and `EncRand` of the coins `r_K` and `r_E`;
* the variants `RKeyGen-P-rleak` and `REnc-P-rleak` for both parties `P`;
* the consistency condition of each variant.

In [TripleRatchet, Figs. 11–12], the variants are `D_RKeyGen-P{rand}` and `REnc-P(…; rand)`. -/
-- ANCHOR: RandLeak
structure RandLeak (rkem : RKEMScheme m Par EK DK CT K) where
  /-- Space of the coins `r_K` of a fresh key generation. -/
  KeygenRand : Type
  /-- Space of the coins `r_E` of an encapsulation. -/
  EncRand : Type
  /-- `RKeyGen-A-rleak(par) → ((ek_A, dk_A), r_K)`: `RKeyGen-A(par)`, also returning its coins. -/
  rkeygenAFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `RKeyGen-B-rleak(par) → ((ek_B, dk_B), r_K)`: `RKeyGen-B(par)`, also returning its coins. -/
  rkeygenBFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `REnc-A-rleak(ek_B, dk_A) → ((ct_B, K, dk̂_A), r_E)`: `REnc-A`, also returning its coins. -/
  rencARleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- `REnc-B-rleak(ek_A, dk_B) → ((ct_A, K, dk̂_B), r_E)`: `REnc-B`, also returning its coins. -/
  rencBRleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- Consistency condition: `RKeyGen-A-rleak` without its coins is `RKeyGen-A`. -/
  rkeygenAFresh_fst : ∀ par,
    (do
      let out ← rkeygenAFreshRleak par
      pure out.1) = rkem.rkeygenAFresh par
  /-- Consistency condition: `RKeyGen-B-rleak` without its coins is `RKeyGen-B`. -/
  rkeygenBFresh_fst : ∀ par,
    (do
      let out ← rkeygenBFreshRleak par
      pure out.1) = rkem.rkeygenBFresh par
  /-- Consistency condition: `REnc-A-rleak` without its coins is `REnc-A`. -/
  rencA_fst : ∀ par ek dk,
    (do
      let out ← rencARleak par ek dk
      pure out.1) = rkem.rencA par ek dk
  /-- Consistency condition: `REnc-B-rleak` without its coins is `REnc-B`. -/
  rencB_fst : ∀ par ek dk,
    (do
      let out ← rencBRleak par ek dk
      pure out.1) = rkem.rencB par ek dk
-- ANCHOR_END: RandLeak

end RandLeak

/-! ## Distributions of an RKEM round

The communication diagram, for `par ←$ RSetup(1^λ)`:

```text
    A(par)                                       B(par)
0.                                               (ek̂_{B,0}, dk̂_{B,0}) ←$ RKeyGen-B(par, updated)
                        ◀────── ek̂_{B,0} ──────
1.  (ek_A, dk_A) ←$ RKeyGen-A(par)
    (ct_B, K_1, dk̂_A) ←$ REnc-A(ek̂_{B,0}, dk_A)
                        ────── ek_A, ct_B ─────▶
                                                 (K'_1, ek̂_A) ←$ RDec-B(dk̂_{B,0}, ct_B, ek_A)
2.                                               (ek_B, dk_B) ←$ RKeyGen-B(par)
                                                 (ct_A, K_2, dk̂_B) ←$ REnc-B(ek̂_A, dk_B)
                        ◀───── ek_B, ct_A ──────
    (K'_2, ek̂_B) ←$ RDec-A(dk̂_A, ct_A, ek_B)
```

In round 0, `B` samples its starting pair. In round 1, `A` generates its fresh pair, encapsulates
and updates its decapsulation key, and `B` decapsulates and updates `A`'s encapsulation key. In
round 2, `B` encapsulates to `A`'s updated encapsulation key, and `A` decapsulates with its
updated decapsulation key. The key distributions are:

* the generated key pair distribution `GenPair_B(1^λ) := {(ek̂_{B,0}, dk̂_{B,0}) | round 0}`
  (`genPairB`);
* the updated key pair distribution `UpdPair_A(1^λ) := {(ek̂_A, dk̂_A) | rounds 0–1}`
  (`updPairA`);
* the key agreement distribution `KeysAgree_A(1^λ) := {[K_1 = K'_1] | rounds 0–1}`
  (`keysAgreeA`);
* the party view distribution
  `View_A(1^λ) := {(par, ek_A, ek̂_A, ek̂_{B,0}, ct_B, dk̂_A, K_1) | rounds 0–1}` (`viewA`).

Interchanging `A` and `B` in rounds 0–1 defines `GenPair_A`, `UpdPair_B`, `KeysAgree_B` and
`View_B`.
-/

section Distributions

variable {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}

/-- The generated key pair distribution `GenPair_A(1^λ)`: `A`'s updated key pair, sampled by
`RKeyGen-A(par, updated)`. -/
-- ANCHOR: genPairA
def genPairA (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  rkem.rkeygenAUpdated par
-- ANCHOR_END: genPairA

/-- The generated key pair distribution `GenPair_B(1^λ)`: `B`'s updated key pair, sampled by
`RKeyGen-B(par, updated)`. -/
-- ANCHOR: genPairB
def genPairB (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  rkem.rkeygenBUpdated par
-- ANCHOR_END: genPairB

/-- The updated key pair distribution `UpdPair_A(1^λ)`: the pair `(ek̂_A, dk̂_A)` of rounds 0–1. -/
-- ANCHOR: updPairA
def updPairA (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, _, dkAHat) ← rkem.rencA par ekBHat dkA
  let (_, ekAHat) ← rkem.rdecB par dkBHat ctB ekA
  return (ekAHat, dkAHat)
-- ANCHOR_END: updPairA

/-- The updated key pair distribution `UpdPair_B(1^λ)`: as `updPairA`, with `A` and `B`
interchanged. -/
-- ANCHOR: updPairB
def updPairB (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, _, dkBHat) ← rkem.rencB par ekAHat dkB
  let (_, ekBHat) ← rkem.rdecA par dkAHat ctA ekB
  return (ekBHat, dkBHat)
-- ANCHOR_END: updPairB

/-- The key agreement distribution `KeysAgree_A(1^λ)`: the bit `[K_1 = K'_1]` of rounds 0–1. -/
-- ANCHOR: keysAgreeA
def keysAgreeA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, key, _) ← rkem.rencA par ekBHat dkA
  let (key', _) ← rkem.rdecB par dkBHat ctB ekA
  return decide (key = key')
-- ANCHOR_END: keysAgreeA

/-- The key agreement distribution `KeysAgree_B(1^λ)`: as `keysAgreeA`, with `A` and `B`
interchanged. -/
-- ANCHOR: keysAgreeB
def keysAgreeB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, key, _) ← rkem.rencB par ekAHat dkB
  let (key', _) ← rkem.rdecA par dkAHat ctA ekB
  return decide (key = key')
-- ANCHOR_END: keysAgreeB

/-- The party view distribution `View_A(1^λ)`: the tuple
`(par, ek_A, ek̂_A, ek̂_{B,0}, ct_B, dk̂_A, K_1)` of rounds 0–1. -/
-- ANCHOR: viewA
def viewA (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × EK × EK × CT × DK × K) := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, key, dkAHat) ← rkem.rencA par ekBHat dkA
  let (_, ekAHat) ← rkem.rdecB par dkBHat ctB ekA
  return (par, ekA, ekAHat, ekBHat, ctB, dkAHat, key)
-- ANCHOR_END: viewA

/-- The party view distribution `View_B(1^λ)`: as `viewA`, with `A` and `B` interchanged. -/
-- ANCHOR: viewB
def viewB (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × EK × EK × CT × DK × K) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, key, dkBHat) ← rkem.rencB par ekAHat dkB
  let (_, ekBHat) ← rkem.rdecA par dkAHat ctA ekB
  return (par, ekB, ekBHat, ekAHat, ctA, dkBHat, key)
-- ANCHOR_END: viewB

end Distributions

/-! ## Correctness

An RKEM is `(δ_corr, δ_dist)`-correct if the distributions of the communication diagram satisfy
the following bounds for both parties `P`:

* Shared-key agreement: `Pr[KeysAgree_P(1^λ) = 1] ≥ 1 - δ_corr`.
* Statistical closeness of generated and updated key pairs:
  `Δ_TV(UpdPair_P(1^λ), GenPair_P(1^λ)) ≤ δ_dist`.

Taking both errors negligible in `λ` gives the correctness notion of [TripleRatchet, Def. 5.3],
which names the two bounds *correctness with updated keys* and *correctness of update key
distribution*.
-/

section Correctness

variable {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}

/-- The shared-key agreement error of `A`: `1 - Pr[KeysAgree_A(1^λ) = 1]` under `runtime`. -/
-- ANCHOR: correctnessErrorA
noncomputable def correctnessErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.keysAgreeA {true}
-- ANCHOR_END: correctnessErrorA

/-- As `correctnessErrorA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: correctnessErrorB
noncomputable def correctnessErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.keysAgreeB {true}
-- ANCHOR_END: correctnessErrorB

/-- Shared-key agreement for both parties `P`: `Pr[KeysAgree_P(1^λ) = 1] ≥ 1 - delta`. -/
-- ANCHOR: deltaCorrectUpdatedKeys
def deltaCorrectUpdatedKeys (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (delta : ℝ≥0∞) [DecidableEq K] : Prop :=
  rkem.correctnessErrorA runtime ≤ delta ∧ rkem.correctnessErrorB runtime ≤ delta
-- ANCHOR_END: deltaCorrectUpdatedKeys

/-- The statistical distance `Δ_TV(UpdPair_A(1^λ), GenPair_A(1^λ))` under `runtime`. -/
-- ANCHOR: updateKeyDistErrorA
noncomputable def updateKeyDistErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (EK × DK) := ⊤
  (runtime.evalDist rkem.updPairA).statEDist
    (runtime.evalDist rkem.genPairA)
-- ANCHOR_END: updateKeyDistErrorA

/-- As `updateKeyDistErrorA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: updateKeyDistErrorB
noncomputable def updateKeyDistErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (EK × DK) := ⊤
  (runtime.evalDist rkem.updPairB).statEDist
    (runtime.evalDist rkem.genPairB)
-- ANCHOR_END: updateKeyDistErrorB

/-- Statistical closeness of generated and updated key pairs for both parties `P`:
`Δ_TV(UpdPair_P(1^λ), GenPair_P(1^λ)) ≤ delta`. -/
-- ANCHOR: deltaCloseUpdateKeyDist
def deltaCloseUpdateKeyDist (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (delta : ℝ≥0∞) : Prop :=
  rkem.updateKeyDistErrorA runtime ≤ delta ∧ rkem.updateKeyDistErrorB runtime ≤ delta
-- ANCHOR_END: deltaCloseUpdateKeyDist

/-- `rkem` is `(deltaCorr, deltaDist)`-correct ([TripleRatchet, Def. 5.3]): shared-key agreement
holds within `deltaCorr` (`deltaCorrectUpdatedKeys`), and generated and updated key pairs are
within statistical distance `deltaDist` (`deltaCloseUpdateKeyDist`). -/
-- ANCHOR: deltaCorrect
def deltaCorrect (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (deltaCorr : ℝ≥0∞) (deltaDist : ℝ≥0∞) [DecidableEq K] : Prop :=
  rkem.deltaCorrectUpdatedKeys runtime deltaCorr ∧ rkem.deltaCloseUpdateKeyDist runtime deltaDist
-- ANCHOR_END: deltaCorrect

end Correctness

/-! ## Forward-secure IND-CPA security

Fix a party `P` with peer `Q`. The experiment samples `P`'s view from `View_P(1^λ)`.
The adversary `𝒜` guesses whether the challenge key `K*` is the *shared key* `K_1` (`b = 0`) or an
*independent uniform key* (`b = 1`). Only FS-IND-CPA ([TripleRatchet, Def. 5.4]) reveals `P`'s
updated decapsulation key `dk̂_P`.
-/

section Security

variable {Par EK DK CT K : Type}

/-- An FS-IND-CPA adversary against `P`: it receives `(par, ek_P, ek̂_P, ek̂_{Q,0}, ct_Q, dk̂_P)`
and the challenge key `K*`, and outputs a guess bit. For `P = A`, Def. 5.4 writes its input
`𝒜(ek_A, ek̂_A, ek̂_B, ct_B, dk̂_A, K_b)`, with `par` implicit. -/
-- ANCHOR: FSINDCPAAdversary
abbrev FSINDCPAAdversary (Par EK DK CT K : Type) : Type :=
  (par : Par) → (ekP ekPHat ekPeerHat : EK) → (ctPeer : CT) → (dkPHat : DK) → (kb : K) →
    ProbComp Bool
-- ANCHOR_END: FSINDCPAAdversary

/-- `Exp^{FS-IND-CPA-A}(𝒜)`: the adversary receives `View_A(1^λ)` with the challenge key `K*` in
place of `K_1`, where `K*` is `K_1` if `b = 0` and an independent uniform key if `b = 1`. The
experiment returns `[b' = b]`. -/
-- ANCHOR: securityExpA
def securityExpA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ProbComp Bool := do
  let b ← $ᵗ Bool
  let uniformKey ← $ᵗ K
  let (par, ekA, ekAHat, ekBHat, ctB, dkAHat, key) ← rkem.viewA
  let b' ← adversary par ekA ekAHat ekBHat ctB dkAHat (if b then uniformKey else key)
  return b == b'
-- ANCHOR_END: securityExpA

/-- As `securityExpA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: securityExpB
def securityExpB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ProbComp Bool := do
  let b ← $ᵗ Bool
  let uniformKey ← $ᵗ K
  let (par, ekB, ekBHat, ekAHat, ctA, dkBHat, key) ← rkem.viewB
  let b' ← adversary par ekB ekBHat ekAHat ctA dkBHat (if b then uniformKey else key)
  return b == b'
-- ANCHOR_END: securityExpB

/-- `Adv^{FS-IND-CPA-A}`: `|Pr[securityExpA = true] - 1/2|`. -/
-- ANCHOR: fsIndCpaAdvantageA
noncomputable def fsIndCpaAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  |(Pr{let x ← rkem.securityExpA adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: fsIndCpaAdvantageA

/-- `Adv^{FS-IND-CPA-B}`: as `fsIndCpaAdvantageA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: fsIndCpaAdvantageB
noncomputable def fsIndCpaAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  |(Pr{let x ← rkem.securityExpB adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: fsIndCpaAdvantageB

/-- `Adv^{FS-IND-CPA} := max_{P ∈ {A,B}} Adv^{FS-IND-CPA-P}`. -/
-- ANCHOR: fsIndCpaAdvantage
noncomputable def fsIndCpaAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  max (rkem.fsIndCpaAdvantageA adversaryA) (rkem.fsIndCpaAdvantageB adversaryB)
-- ANCHOR_END: fsIndCpaAdvantage

/-- **Definition 5.4** (FS-IND-CPA security). `rkem` is `epsilon`-FS-IND-CPA-secure against
`adversaryA`, `adversaryB` if both per-party advantages are at most `epsilon`. Asymptotic
FS-IND-CPA security, as stated in [TripleRatchet], additionally quantifies this over every PPT
adversary and requires `epsilon` to be negligible in the security parameter. -/
-- ANCHOR: FSINDCPASecure
def FSINDCPASecure (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : FSINDCPAAdversary Par EK DK CT K) (epsilon : ℝ) [SampleableType K] :
    Prop :=
  rkem.fsIndCpaAdvantage adversaryA adversaryB ≤ epsilon
-- ANCHOR_END: FSINDCPASecure

/-! ### Non-forward-secure IND-CPA security

In a non-forward-secure RKEM ([TripleRatchet, Remark 5.2]), `REnc-P` returns `dk̂_P = dk_P` and
`RDec-Q` returns `ek̂_P = ek_P`. Correctness then requires updated key generation to be
statistically close to fresh key generation. Its security notion, defined after Def. 5.4, is
IND-CPA: the adversary does not receive `dk̂_P`. The IND-CPA advantage below is the FS-IND-CPA
advantage of an adversary that ignores `dk̂_P`. The adversary still receives `ek̂_P`.
-/

/-- An IND-CPA adversary against `P`: an `FSINDCPAAdversary` without the input `dk̂_P`. It
receives `(par, ek_P, ek̂_P, ek̂_{Q,0}, ct_Q)` and the challenge key `K*`, and outputs a guess
bit. -/
-- ANCHOR: INDCPAAdversary
abbrev INDCPAAdversary (Par EK CT K : Type) : Type :=
  (par : Par) → (ekP ekPHat ekPeerHat : EK) → (ctPeer : CT) → (kb : K) →
    ProbComp Bool
-- ANCHOR_END: INDCPAAdversary

/-- `Adv^{IND-CPA-A}`: the FS-IND-CPA advantage `fsIndCpaAdvantageA` of `adversary`, run as an
FS-IND-CPA adversary that ignores `dk̂_A`. -/
-- ANCHOR: indCpaAdvantageA
noncomputable def indCpaAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  rkem.fsIndCpaAdvantageA fun par ekA ekAHat ekBHat ctB _dkAHat kb =>
    adversary par ekA ekAHat ekBHat ctB kb
-- ANCHOR_END: indCpaAdvantageA

/-- `Adv^{IND-CPA-B}`: as `indCpaAdvantageA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: indCpaAdvantageB
noncomputable def indCpaAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  rkem.fsIndCpaAdvantageB fun par ekB ekBHat ekAHat ctA _dkBHat kb =>
    adversary par ekB ekBHat ekAHat ctA kb
-- ANCHOR_END: indCpaAdvantageB

/-- `Adv^{IND-CPA} := max_{P ∈ {A,B}} Adv^{IND-CPA-P}`. -/
-- ANCHOR: indCpaAdvantage
noncomputable def indCpaAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  max (rkem.indCpaAdvantageA adversaryA) (rkem.indCpaAdvantageB adversaryB)
-- ANCHOR_END: indCpaAdvantage

/-- **IND-CPA security** of a non-forward-secure RKEM ([TripleRatchet], remark after Def. 5.4).
`rkem` is `epsilon`-IND-CPA-secure against `adversaryA`, `adversaryB` if both per-party advantages
are at most `epsilon`. As for `FSINDCPASecure`, asymptotic IND-CPA security additionally quantifies
this over every PPT adversary and requires `epsilon` to be negligible. -/
-- ANCHOR: INDCPASecure
def INDCPASecure (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : INDCPAAdversary Par EK CT K) (epsilon : ℝ) [SampleableType K] :
    Prop :=
  rkem.indCpaAdvantage adversaryA adversaryB ≤ epsilon
-- ANCHOR_END: INDCPASecure

end Security

/-! ## Ratchet simulatability

Fix an RKEM with randomness leakage ([TripleRatchet, Def. 5.5]). A *view* `V` is the tuple of
values an experiment reveals alongside the public parameter `par`. A `RatchetSimulator` specifies
an auxiliary state space and three *simulators* per party. Each simulator is a probabilistic
algorithm that uses only its specified inputs to mimic the distribution of keys, ciphertexts,
or encapsulation coins.

For each party `P`, the *base-key* (`D^KeyBaseSim`, Fig. 10), *updated-key* (`D^KeyUpdSim`,
Fig. 11) and *ciphertext* (`D^CtxtSim`, Fig. 12) experiments compare a *real* (`b = 0`) and a
*simulated* (`b = 1`) distribution `D_{P,b}` of views. Each experiment draws a uniform bit `b` and
samples `V` from the corresponding distribution. A *distinguisher* `𝒜` receives `(par, V)` and
guesses `b`:

```text
Exp(𝒜):
  b ←$ {0,1}
  par ←$ RSetup(1^λ)
  V ←$ D_{P,b}(par)
  b' ←$ 𝒜(par, V)
  return [b' = b]
```

An RKEM is `ε`-ratchet-simulatable if there exist simulators such that, for both parties and in
each of the three experiments, every distinguisher `𝒜` has advantage `|Pr[Exp(𝒜) = 1] - 1/2|` at
most `ε`.

The diagrams follow [TripleRatchet, Figs. 10–12] using the coin-returning algorithms of `RandLeak`.
An asterisk marks the steps that differ between the real and simulated distributions.
Interchanging `A` and `B` gives the other three experiments.

**Figure 10. Base-key simulatability** (`keyBaseSimDistA`)

```text
┌─ Real distribution   D^KeyBaseSim_{A,0}(par) ────────────────┐
│ * 1: (ek̂_A, dk̂_A) ←$ RKeyGen-A(par, updated)                 │
│   2: return (ek̂_A, dk̂_A)                                     │
├─ Simulated distribution   D^KeyBaseSim_{A,1}(par) ───────────┤
│ * 1: (ek_A, dk_A) ←$ RKeyGen-A(par)                          │
│ * 2: (ek̂_A, dk̂_A, _) ←$ RSimKey-A₁(ek_A, dk_A)               │
│   3: return (ek̂_A, dk̂_A)                                     │
└──────────────────────────────────────────────────────────────┘
```

**Figure 11. Updated-key simulatability** (`keyUpdSimDistA`)

```text
┌─ Real distribution   D^KeyUpdSim_{A,0}(par) ─────────────────┐
│   1: ((ek_B, dk_B), rand₀) ←$ RKeyGen-B-rleak(par)           │
│   2: (ek̂_B, dk̂_B, aux₀) ←$ RSimKey-B₁(ek_B, dk_B)            │
│   3: ((ek_A, dk_A), rand₁) ←$ RKeyGen-A-rleak(par)           │
│ * 4: ((ct_B, K, dk̂_A), rand₂) ←$ REnc-A-rleak(ek̂_B, dk_A)    │
│ * 5: (K', ek̂_A) ←$ RDec-B(dk̂_B, ct_B, ek_A)                  │
│   6: return ((ek̂_B, dk̂_B), (ek̂_A, dk̂_A), ct_B, K, K',        │
│              aux₀, rand₀, rand₁, rand₂)                      │
├─ Simulated distribution   D^KeyUpdSim_{A,1}(par) ────────────┤
│   1: ((ek_B, dk_B), rand₀) ←$ RKeyGen-B-rleak(par)           │
│   2: (ek̂_B, dk̂_B, aux₀) ←$ RSimKey-B₁(ek_B, dk_B)            │
│   3: ((ek_A, dk_A), rand₁) ←$ RKeyGen-A-rleak(par)           │
│ * 4: (ek̂_A, dk̂_A, aux₁) ←$ RSimKey-A₁(ek_A, dk_A)            │
│ * 5: (ct_B, K, K', rand₂) ←$ RSimKey-A₂(ek̂_B, dk̂_B, aux₁)    │
│   6: return ((ek̂_B, dk̂_B), (ek̂_A, dk̂_A), ct_B, K, K',        │
│              aux₀, rand₀, rand₁, rand₂)                      │
└──────────────────────────────────────────────────────────────┘
```

**Figure 12. Ciphertext simulatability** (`ctxtSimDistB`)

```text
┌─ Real distribution   D^CtxtSim_{B,0}(par) ───────────────────┐
│   1: ((ek_A, dk_A), rand) ←$ RKeyGen-A-rleak(par)            │
│   2: (ek̂_A, dk̂_A, aux) ←$ RSimKey-A₁(ek_A, dk_A)             │
│ * 3: (ek_B, dk_B) ←$ RKeyGen-B(par)                          │
│ * 4: (ct_A, K, _) ←$ REnc-B(ek̂_A, dk_B)                      │
│ * 5: (K', ek̂_B) ←$ RDec-A(dk̂_A, ct_A, ek_B)                  │
│   6: return (aux, rand, (ek̂_A, dk̂_A), ct_A,                  │
│              (ek_B, ek̂_B), (K, K'))                          │
├─ Simulated distribution   D^CtxtSim_{B,1}(par) ──────────────┤
│   1: ((ek_A, dk_A), rand) ←$ RKeyGen-A-rleak(par)            │
│   2: (ek̂_A, dk̂_A, aux) ←$ RSimKey-A₁(ek_A, dk_A)             │
│ * 3: (ek̂_B, _) ←$ RKeyGen-B(par, updated)                    │
│ * 4: (ct_A, ek_B, K, K') ←$ RSimCtxt-B(ek̂_B, ek̂_A, dk̂_A)     │
│   5: return (aux, rand, (ek̂_A, dk̂_A), ct_A,                  │
│              (ek_B, ek̂_B), (K, K'))                          │
└──────────────────────────────────────────────────────────────┘
```
-/

section RatchetSimulatability

variable {Par EK DK CT K : Type}

/-- Ratchet simulators `RSimKey-P₁`, `RSimKey-P₂` and `RSimCtxt-P` for both parties `P`
([TripleRatchet, Def. 5.5]), for `rkem` with randomness leakage `leak`. Each takes `par` as its
first argument. -/
-- ANCHOR: RatchetSimulator
structure RatchetSimulator (rkem : RKEMScheme ProbComp Par EK DK CT K) (leak : rkem.RandLeak)
    where
  /-- Space of the auxiliary state `aux` that `RSimKey-P₁` passes to `RSimKey-P₂`. -/
  Aux : Type
  /-- `RSimKey-A₁(ek_A, dk_A) → (ek̂_A, dk̂_A, aux)`: simulates `A`'s updated key pair from its
  fresh key pair. -/
  rsimKeyA1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-A₂(ek̂_B, dk̂_B, aux) → (ct_B, K, K', rand₂)`: simulates the ciphertext for `B`,
  both shared keys, and `A`'s encapsulation coins. -/
  rsimKeyA2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-A(ek̂_A, ek̂_B, dk̂_B) → (ct_B, ek_A, K, K')`: simulates the ciphertext for `B`,
  `A`'s fresh encapsulation key, and both shared keys. -/
  rsimCtxtA : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
  /-- `RSimKey-B₁(ek_B, dk_B) → (ek̂_B, dk̂_B, aux)`: simulates `B`'s updated key pair from its
  fresh key pair. -/
  rsimKeyB1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-B₂(ek̂_A, dk̂_A, aux) → (ct_A, K, K', rand₂)`: simulates the ciphertext for `A`,
  both shared keys, and `B`'s encapsulation coins. -/
  rsimKeyB2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-B(ek̂_B, ek̂_A, dk̂_A) → (ct_A, ek_B, K, K')`: simulates the ciphertext for `A`,
  `B`'s fresh encapsulation key, and both shared keys. -/
  rsimCtxtB : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
-- ANCHOR_END: RatchetSimulator

/-! ### Base-key simulatability -/

/-- A distinguisher for base-key simulatability: it receives `par` and a view `(ek̂_P, dk̂_P)`,
and outputs a guess bit. -/
abbrev KeyBaseSimAdversary (Par EK DK : Type) : Type :=
  Par → EK × DK → ProbComp Bool

/-- `D^KeyBaseSim_{A,b}(par)` (Figure 10), real for `b = 0` and simulated for `b = 1`. The real
distribution runs `RKeyGen-A(par, updated)`, and the simulated one runs `RSimKey-A₁` on a fresh
key pair of `A`. -/
-- ANCHOR: keyBaseSimDistA
def keyBaseSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) : ProbComp (EK × DK) :=
  if b = false then
    rkem.rkeygenAUpdated par
  else do
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ekAHat, dkAHat, _) ← sim.rsimKeyA1 par ekA dkA
    return (ekAHat, dkAHat)
-- ANCHOR_END: keyBaseSimDistA

/-- As `keyBaseSimDistA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyBaseSimDistB
def keyBaseSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) : ProbComp (EK × DK) :=
  if b = false then
    rkem.rkeygenBUpdated par
  else do
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ekBHat, dkBHat, _) ← sim.rsimKeyB1 par ekB dkB
    return (ekBHat, dkBHat)
-- ANCHOR_END: keyBaseSimDistB

/-- `Exp^{KeyBaseSim-A}(𝒜)`: the guessing experiment for `D^KeyBaseSim_{A,b}`. -/
-- ANCHOR: keyBaseSimExpA
def keyBaseSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (adversary : KeyBaseSimAdversary Par EK DK) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.keyBaseSimDistA sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: keyBaseSimExpA

/-- As `keyBaseSimExpA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyBaseSimExpB
def keyBaseSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (adversary : KeyBaseSimAdversary Par EK DK) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.keyBaseSimDistB sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: keyBaseSimExpB

/-- `Adv^{KeyBaseSim-A}`: `|Pr[keyBaseSimExpA = true] - 1/2|`. -/
-- ANCHOR: keyBaseSimAdvantageA
noncomputable def keyBaseSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyBaseSimAdversary Par EK DK) : ℝ :=
  |(Pr{let x ← rkem.keyBaseSimExpA sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: keyBaseSimAdvantageA

/-- `Adv^{KeyBaseSim-B}`: as `keyBaseSimAdvantageA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyBaseSimAdvantageB
noncomputable def keyBaseSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyBaseSimAdversary Par EK DK) : ℝ :=
  |(Pr{let x ← rkem.keyBaseSimExpB sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: keyBaseSimAdvantageB

/-- `Adv^{KeyBaseSim} := max_{P ∈ {A,B}} Adv^{KeyBaseSim-P}`. -/
-- ANCHOR: keyBaseSimAdvantage
noncomputable def keyBaseSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : KeyBaseSimAdversary Par EK DK) : ℝ :=
  max (rkem.keyBaseSimAdvantageA sim adversaryA) (rkem.keyBaseSimAdvantageB sim adversaryB)
-- ANCHOR_END: keyBaseSimAdvantage

/-! ### Updated-key simulatability -/

/-- A view from `D^KeyUpdSim_{P,b}` (Fig. 11) for `P` with peer `Q`:
`((ek̂_Q, dk̂_Q), (ek̂_P, dk̂_P), ct_Q, K, K', aux₀, rand₀, rand₁, rand₂)`. The coins `rand₀` and
`rand₁` are those of the fresh key generations of `Q` and `P`, and `rand₂` those of `REnc-P`. -/
abbrev KeyUpdSimView (EK DK CT K Aux KeygenRand EncRand : Type) : Type :=
  (EK × DK) × (EK × DK) × CT × K × K × Aux × KeygenRand × KeygenRand × EncRand

/-- A distinguisher for updated-key simulatability: it receives `par` and a view from
`D^KeyUpdSim_{P,b}`, and outputs a guess bit. -/
abbrev KeyUpdSimAdversary (Par EK DK CT K Aux KeygenRand EncRand : Type) : Type :=
  Par → KeyUpdSimView EK DK CT K Aux KeygenRand EncRand → ProbComp Bool

/-- `D^KeyUpdSim_{A,b}(par)` (Figure 11), real for `b = 0` and simulated for `b = 1`. After
`RKeyGen-B-rleak`, `RSimKey-B₁` and `RKeyGen-A-rleak`, the real distribution runs `REnc-A-rleak`
and `RDec-B`, and the simulated one runs `RSimKey-A₁` and `RSimKey-A₂`. -/
-- ANCHOR: keyUpdSimDistA
def keyUpdSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) := do
  let ((ekB, dkB), rand0) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux0) ← sim.rsimKeyB1 par ekB dkB
  let ((ekA, dkA), rand1) ← leak.rkeygenAFreshRleak par
  if b = false then
    let ((ctB, key, dkAHat), rand2) ← leak.rencARleak par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return ((ekBHat, dkBHat), (ekAHat, dkAHat), ctB, key, key', aux0, rand0, rand1, rand2)
  else
    let (ekAHat, dkAHat, aux1) ← sim.rsimKeyA1 par ekA dkA
    let (ctB, key, key', rand2) ← sim.rsimKeyA2 par ekBHat dkBHat aux1
    return ((ekBHat, dkBHat), (ekAHat, dkAHat), ctB, key, key', aux0, rand0, rand1, rand2)
-- ANCHOR_END: keyUpdSimDistA

/-- As `keyUpdSimDistA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyUpdSimDistB
def keyUpdSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) := do
  let ((ekA, dkA), rand0) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux0) ← sim.rsimKeyA1 par ekA dkA
  let ((ekB, dkB), rand1) ← leak.rkeygenBFreshRleak par
  if b = false then
    let ((ctA, key, dkBHat), rand2) ← leak.rencBRleak par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return ((ekAHat, dkAHat), (ekBHat, dkBHat), ctA, key, key', aux0, rand0, rand1, rand2)
  else
    let (ekBHat, dkBHat, aux1) ← sim.rsimKeyB1 par ekB dkB
    let (ctA, key, key', rand2) ← sim.rsimKeyB2 par ekAHat dkAHat aux1
    return ((ekAHat, dkAHat), (ekBHat, dkBHat), ctA, key, key', aux0, rand0, rand1, rand2)
-- ANCHOR_END: keyUpdSimDistB

/-- `Exp^{KeyUpdSim-A}(𝒜)`: the guessing experiment for `D^KeyUpdSim_{A,b}`. -/
-- ANCHOR: keyUpdSimExpA
def keyUpdSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.keyUpdSimDistA sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: keyUpdSimExpA

/-- As `keyUpdSimExpA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyUpdSimExpB
def keyUpdSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.keyUpdSimDistB sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: keyUpdSimExpB

/-- `Adv^{KeyUpdSim-A}`: `|Pr[keyUpdSimExpA = true] - 1/2|`. -/
-- ANCHOR: keyUpdSimAdvantageA
noncomputable def keyUpdSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  |(Pr{let x ← rkem.keyUpdSimExpA sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: keyUpdSimAdvantageA

/-- `Adv^{KeyUpdSim-B}`: as `keyUpdSimAdvantageA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: keyUpdSimAdvantageB
noncomputable def keyUpdSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  |(Pr{let x ← rkem.keyUpdSimExpB sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: keyUpdSimAdvantageB

/-- `Adv^{KeyUpdSim} := max_{P ∈ {A,B}} Adv^{KeyUpdSim-P}`. -/
-- ANCHOR: keyUpdSimAdvantage
noncomputable def keyUpdSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB :
      KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  max (rkem.keyUpdSimAdvantageA sim adversaryA) (rkem.keyUpdSimAdvantageB sim adversaryB)
-- ANCHOR_END: keyUpdSimAdvantage

/-! ### Ciphertext simulatability -/

/-- A view from `D^CtxtSim_{P,b}` (Fig. 12) for `P` with peer `Q`:
`(aux, rand, (ek̂_Q, dk̂_Q), ct_Q, (ek_P, ek̂_P), (K, K'))`, where `rand` are the coins of the
fresh key generation of `Q`. It contains no decapsulation key of `P`. -/
abbrev CtxtSimView (EK DK CT K Aux KeygenRand : Type) : Type :=
  Aux × KeygenRand × (EK × DK) × CT × (EK × EK) × (K × K)

/-- A distinguisher for ciphertext simulatability: it receives `par` and a view from
`D^CtxtSim_{P,b}`, and outputs a guess bit. -/
abbrev CtxtSimAdversary (Par EK DK CT K Aux KeygenRand : Type) : Type :=
  Par → CtxtSimView EK DK CT K Aux KeygenRand → ProbComp Bool

/-- `D^CtxtSim_{A,b}(par)`: as `ctxtSimDistB`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: ctxtSimDistA
def ctxtSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekB, dkB), rand) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux) ← sim.rsimKeyB1 par ekB dkB
  if b = false then
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ctB, key, _) ← rkem.rencA par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return (aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key'))
  else
    let (ekAHat, _) ← rkem.rkeygenAUpdated par
    let (ctB, ekA, key, key') ← sim.rsimCtxtA par ekAHat ekBHat dkBHat
    return (aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key'))
-- ANCHOR_END: ctxtSimDistA

/-- `D^CtxtSim_{B,b}(par)` (Figure 12), real for `b = 0` and simulated for `b = 1`. After
`RKeyGen-A-rleak` and `RSimKey-A₁`, the real distribution runs `RKeyGen-B`, `REnc-B` and `RDec-A`,
and the simulated one runs `RKeyGen-B(par, updated)` and `RSimCtxt-B`. -/
-- ANCHOR: ctxtSimDistB
def ctxtSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekA, dkA), rand) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux) ← sim.rsimKeyA1 par ekA dkA
  if b = false then
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ctA, key, _) ← rkem.rencB par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return (aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key'))
  else
    let (ekBHat, _) ← rkem.rkeygenBUpdated par
    let (ctA, ekB, key, key') ← sim.rsimCtxtB par ekBHat ekAHat dkAHat
    return (aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key'))
-- ANCHOR_END: ctxtSimDistB

/-- `Exp^{CtxtSim-A}(𝒜)`: the guessing experiment for `D^CtxtSim_{A,b}`. -/
-- ANCHOR: ctxtSimExpA
def ctxtSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.ctxtSimDistA sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: ctxtSimExpA

/-- As `ctxtSimExpA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: ctxtSimExpB
def ctxtSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let V ← rkem.ctxtSimDistB sim par b
  let b' ← adversary par V
  return b == b'
-- ANCHOR_END: ctxtSimExpB

/-- `Adv^{CtxtSim-A}`: `|Pr[ctxtSimExpA = true] - 1/2|`. -/
-- ANCHOR: ctxtSimAdvantageA
noncomputable def ctxtSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  |(Pr{let x ← rkem.ctxtSimExpA sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: ctxtSimAdvantageA

/-- `Adv^{CtxtSim-B}`: as `ctxtSimAdvantageA`, with the roles of `A` and `B` swapped. -/
-- ANCHOR: ctxtSimAdvantageB
noncomputable def ctxtSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  |(Pr{let x ← rkem.ctxtSimExpB sim adversary}[x = true]).toReal - 1 / 2|
-- ANCHOR_END: ctxtSimAdvantageB

/-- `Adv^{CtxtSim} := max_{P ∈ {A,B}} Adv^{CtxtSim-P}`. -/
-- ANCHOR: ctxtSimAdvantage
noncomputable def ctxtSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (rkem.ctxtSimAdvantageA sim adversaryA) (rkem.ctxtSimAdvantageB sim adversaryB)
-- ANCHOR_END: ctxtSimAdvantage

/-! ### Ratchet simulatability -/

/-- `rkem` is `ε`-ratchet-simulatable with respect to `leak` ([TripleRatchet, Def. 5.5]) if there
exist simulators such that the advantage is at most `ε` in each of the three experiments, for
both parties and every distinguisher. -/
-- ANCHOR: RatchetSimulatable
def RatchetSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) (leak : rkem.RandLeak)
    (ε : ℝ) : Prop :=
    ∃ (sim : rkem.RatchetSimulator leak),
    ∀ (baseA baseB : KeyBaseSimAdversary Par EK DK)
      (updA updB : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand)
      (ctxtA ctxtB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand),
    rkem.keyBaseSimAdvantage sim baseA baseB ≤ ε ∧
    rkem.keyUpdSimAdvantage sim updA updB ≤ ε ∧
    rkem.ctxtSimAdvantage sim ctxtA ctxtB ≤ ε
-- ANCHOR_END: RatchetSimulatable

end RatchetSimulatability

end RKEMScheme
