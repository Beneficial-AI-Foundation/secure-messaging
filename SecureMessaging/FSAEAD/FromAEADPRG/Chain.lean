/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.FSAEAD.FromAEADPRG.Construction

/-!
# FS-AEAD from AEAD and PRG — the key chain

A and B derive their keys from the same chain. Let `G = (G_1, G_2, …)` be a generator family,
with `G_j : W → W × Kae`. The chain from the key `k` under `G` is the sequence of seeds `w_j`
(`chainState`) and keys `K_j` (`chainKey`) with
```text
w_0 = k,   (w_j, K_j) = G_j(w_{j-1})   for j ≥ 1
```
The construction uses the chain with `G_j = prg.gen` for every `j`. The hybrid games of the
security proof replace some steps by uniform pairs, and therefore need a generator per position.

- `fromAEADChain ae G`: the algorithms of `Construction` on the chain under `G`.
- `fromAEADPRG_eq_fromAEADChain`: the construction is `fromAEADChain ae fun _ => prg.gen`.

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.2.2, Figure 6.
-/

@[expose] public section

namespace FSAEADScheme

variable {W Kae Cae AD M : Type}

namespace FromAEADPRG

/-! ## The chain -/

/-- The seed `w_j` of the chain from `k`, with generator `G_j` at position `j`:
```text
w_0 = k,   (w_j, K_j) = G_j(w_{j-1})   for j ≥ 1
``` -/
def chainState (G : ℕ → W → W × Kae) (k : W) : ℕ → W
  | 0 => k
  | j + 1 => (G (j + 1) (chainState G k j)).1

/-- The key `K_j` of the chain from `k`, for `j ≥ 1`:
```text
(w_j, K_j) = G_j(w_{j-1})
```
The chain has no key at position 0. `chainKey G k 0` is a junk value. -/
def chainKey (G : ℕ → W → W × Kae) (k : W) (j : ℕ) : Kae :=
  (G j (chainState G k (j - 1))).2

/-- Let `w_0, w_1, …` be the chain from `k`. Then `w_0 = k`. -/
@[simp]
theorem chainState_zero (G : ℕ → W → W × Kae) (k : W) : chainState G k 0 = k :=
  rfl

/-- Let `w_0, w_1, …` and `K_1, K_2, …` be the chain from `k`. Then for every `j`,
`G_{j+1}(w_j) = (w_{j+1}, K_{j+1})`. -/
theorem gen_chainState (G : ℕ → W → W × Kae) (k : W) (j : ℕ) :
    G (j + 1) (chainState G k j) = (chainState G k (j + 1), chainKey G k (j + 1)) :=
  rfl

/-! ## The algorithms with a generator per position -/

/-- `send` with `G_{i_A}` at position `i_A`. -/
def sendAt (ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae) (G : ℕ → W → W × Kae)
    (st : SendState W) (a : AD) (m : M) : SendState W × (ℕ × Cae) :=
  let iA := st.iA + 1
  let (w, K) := G iA st.w
  ({ w, iA }, (iA, ae.encrypt K (iA, a) m))

/-- `skipSteps` with `G_{i_B}` at position `i_B`. -/
def skipStepsAt (G : ℕ → W → W × Kae) : ℕ → RecvState W Kae → RecvState W Kae
  | 0, st => st
  | n + 1, st =>
    let iB := st.iB + 1
    let (w, K) := G iB st.w
    skipStepsAt G n { w, iB, D := Function.update st.D iB (some K) }

/-- `skip` with `G_{i_B}` at position `i_B`. -/
def skipAt (G : ℕ → W → W × Kae) (u : ℕ) (st : RecvState W Kae) : RecvState W Kae :=
  skipStepsAt G (u - 1 - st.iB) st

/-- The part of `rcvAt` before decryption: B finds the key `K` of index `i` and moves its
state. It returns `none` for `error`.
```text
K ← try-skipped(i)
if K = ⊥:
  if i ≤ i_B: error
  skip(i)
  (w, K) ← G_i(w)
  i_B ← i
``` -/
def rcvKey (G : ℕ → W → W × Kae) (st : RecvState W Kae) (i : ℕ) :
    Option (RecvState W Kae × Kae) :=
  let (K?, st) := trySkipped st i
  match K? with
  | some K => some (st, K)
  | none => do
    if i ≤ st.iB then none
    let st := skipAt G i st
    let (w, K) := G i st.w
    some ({ st with w, iB := i }, K)

/-- `rcv` with `G_i` at position `i`. -/
def rcvAt (ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae) (G : ℕ → W → W × Kae)
    (st : RecvState W Kae) (a : AD) (c : ℕ × Cae) : Option (RecvState W Kae × ℕ × M) := do
  let (i, e) := c
  let (st, K) ← rcvKey G st i
  let m ← ae.decrypt K (i, a) e
  return (st, i, m)

/-- Let `G_i = G` for every `i`. Then `skipStepsAt` is `skipSteps` for `G`. -/
theorem skipSteps_eq_skipStepsAt (prg : PRGScheme W (W × Kae)) (n : ℕ)
    (st : RecvState W Kae) :
    skipSteps prg n st = skipStepsAt (fun _ => prg.gen) n st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => exact ih _

end FromAEADPRG

open FromAEADPRG

/-- Let `ae` be an AEAD scheme with associated data `(i, a)` and `G : ℕ → W → W × Kae` a
generator for each chain position. Then `fromAEADChain ae G` is the construction of
`fromAEADPRG` with `G i` at chain position `i`. -/
def fromAEADChain (ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae) (G : ℕ → W → W × Kae) :
    FSAEADScheme W (SendState W) (RecvState W Kae) AD M (ℕ × Cae) where
  initS := FromAEADPRG.initS
  initR := FromAEADPRG.initR
  send := sendAt ae G
  rcv := rcvAt ae G

/-- Let `ae` be an AEAD scheme and `prg` a PRG `G : W → W × Kae`. Then `fromAEADPRG ae prg` is
`fromAEADChain ae G` with `G_i = G` for every `i`. -/
theorem fromAEADPRG_eq_fromAEADChain (ae : AEADScheme ProbComp M (ℕ × AD) Kae Cae)
    (prg : PRGScheme W (W × Kae)) :
    fromAEADPRG ae prg = fromAEADChain ae fun _ => prg.gen := by
  have hskip : FromAEADPRG.skip prg = skipAt fun _ => prg.gen := by
    funext u st
    exact skipSteps_eq_skipStepsAt prg _ st
  unfold fromAEADPRG fromAEADChain
  congr 1
  funext st a c
  obtain ⟨i, e⟩ := c
  unfold FromAEADPRG.rcv rcvAt rcvKey
  rw [hskip]
  dsimp only
  obtain ⟨_ | K, st'⟩ := trySkipped st i
  · by_cases h : i ≤ st'.iB
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false]
  · rfl

end FSAEADScheme
