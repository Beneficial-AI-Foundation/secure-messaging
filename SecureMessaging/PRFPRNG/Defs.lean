/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.CryptoFoundations.PRG
public import ToVCVio.CryptoFoundations.PRP
public import ToVCVio.OracleComp.SimSemantics.UnifLift

/-!
# PRF-PRNGs

Formalization of PRF-PRNG syntax and security following:

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.3.1: Definition 16 (syntax), Figure 7 (security game), Definition 17 (security).

A PRF-PRNG is a pair of algorithms `(P-Init, P-Up)`. Security (Definition 17) asks for
two properties. On an uncorrupted state, or after `P-Up` absorbs a uniform input that the
game samples on `⊥`, the `chall-prng` outputs are pseudorandom (PRNG mode). On an
uncorrupted state, the map `I ↦ P-Up(σ, I).2` is pseudorandom, even given the next states
`P-Up(σ, I).1` (PRF mode). The game answers challenges of one mode only.

The construction `fromPRPPRG` (ACD19 §4.3.2) is in `SecureMessaging.PRFPRNG.FromPRPPRG`. Its
`security` theorem is not yet proved.

[NOTATION]
- The prose and the pseudocode use the notation of ACD19: `P-Init`, `P-Up`, `σ`,
  `sam-if-nec`, and `process`, `chall-prng`, `chall-prf`, `corr` for the oracles. The
  code uses Lean names: `init`, `up`, `sampleIfNecessary`, `oracleProcess`,
  `oracleChallPrng`, `oracleChallPrf`, `oracleCorr`.

[SPACES]
- `K`: key space.
- `Sigma`: state space.
- `I`: input space.
- `R`: output space.

[ALGORITHMS]
- `init : K → Sigma`. `σ ← P-Init(k)`: takes a key `k` and outputs the initial state.
- `up : Sigma → I → Sigma × R`. `(σ', R) ← P-Up(σ, I)`: takes a state `σ` and an input
  `I`, and produces a new state `σ'` and an output `R`.

[CORRECTIONS TO ACD19]
As printed, Figure 7 omits two guards, and every scheme then has advantage `1 - 1/|R|`.
The two corrections below are marked `[…]` in the pseudocode.
1. `corr` sets the flag `corr`.
   As printed, no oracle sets `corr ← true`, and the guard `req ¬corr` of `chall-prng` and
   `chall-prf` never fails. After `corr` reveals `σ`, the adversary computes the real
   answer `P-Up(σ, I).2` to `chall-prng(I)`.
2. `process` requires `¬prf`. §4.3.1 describes PRF mode as evaluating the current state
   without updating it, but as printed, `process` stays available after `chall-prf`.
   Attack: `chall-prf(I)` returns the real next state `σ'`, `process(I)` moves the game to
   `σ'`, and the adversary compares the output `R` in the answer `(σ'', R)` of
   `chall-prf(I₂)` with `P-Up(σ', I₂).2`. The proof of ACD19 Lemma 10 continues from the
   state `σ_{t*}` that `chall-prf` returns on the honest input `I_{t*}`. The process oracle
   returns `Option R` instead of `R`, with `none` for a refused query.

[CONVENTIONS]
- Advantage. Figure 7 samples a hidden bit `b`, and §2.1 defines the advantage as
  `2 · |Pr[b' = b] - 1/2|`. In our formalization, the bit `b` is a parameter of the
  oracles, and `pppAdvantage` is `|Pr[Exp_0 = 1] - Pr[Exp_1 = 1]|` for the real
  experiment `Exp_0` and the ideal experiment `Exp_1`. The two values are equal.
  `b = true` stands for `b = 1`.
- Random function. Our formalization samples `F : I → R` uniformly at the start, as
  Figure 7 does.

[ENCODING OF FIGURE 7]
- `req` follows §2.1: a failing `req` exits the oracle and undoes its actions. In the code,
  a failing `req` returns `none` and restores the game state. In `chall-prng(⊥)`, this also
  undoes `corr ← false` of `sam-if-nec` and discards the fresh input.
- `sam-if-nec(I)` encodes `⊥` as `none : Option I`.
- As in `FSAEADScheme`, the adversary also has a uniform-randomness oracle.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe u

/-- A PRF-PRNG scheme: key space `K`, state space `Sigma`, input space `I`,
output space `R`. -/
-- ANCHOR: PRFPRNGScheme
structure PRFPRNGScheme (K Sigma I R : Type) where
  /-- Initialize the scheme state from a key. -/
  init : K → Sigma
  /-- Update the state on an input, producing a new state and an output. -/
  up : Sigma → I → Sigma × R
-- ANCHOR_END: PRFPRNGScheme

namespace PRFPRNGScheme

section Game

variable {K Sigma I R : Type}

/-! ## Security game (Figure 7 of [ACD19]) -/

/-- State of the PRF-PRNG security game. The challenge bit `b` and the function `F` are
parameters of the oracles. -/
-- ANCHOR: GameState
structure GameState (Sigma I R : Type) where
  /-- Current state `σ`. -/
  σ : Sigma
  /-- Whether `σ` is corrupted. Set by `corr`, cleared by `sam-if-nec(⊥)`. -/
  corr : Bool
  /-- Whether `chall-prf` answered a query. -/
  prf : Bool
  /-- Whether `chall-prng` answered a query. -/
  prng : Bool
-- ANCHOR_END: GameState

/-- Oracle spec for the PRF-PRNG security game: uniform randomness, then `process`,
`chall-prf`, `chall-prng` and `corr`. Each of the last four answers `none` when its guard
fails. An input `none : Option I` stands for `⊥`. -/
-- ANCHOR: pppSecuritySpec
def pppSecuritySpec (Sigma I R : Type) :=
  unifSpec + (Option I →ₒ Option R) + (I →ₒ Option (Sigma × R))
    + (Option I →ₒ Option R) + (Unit →ₒ Option Sigma)
-- ANCHOR_END: pppSecuritySpec

namespace pppSecuritySpec

variable {Sigma I R : Type}

/-- Domain index selecting the uniform-randomness oracle. -/
@[match_pattern] abbrev OUnif (n : ℕ) : (pppSecuritySpec Sigma I R).Domain :=
  .inl (.inl (.inl (.inl n)))
/-- Domain index selecting `process`. -/
@[match_pattern] abbrev OProcess (i : Option I) : (pppSecuritySpec Sigma I R).Domain :=
  .inl (.inl (.inl (.inr i)))
/-- Domain index selecting `chall-prf`. -/
@[match_pattern] abbrev OChallPrf (i : I) : (pppSecuritySpec Sigma I R).Domain :=
  .inl (.inl (.inr i))
/-- Domain index selecting `chall-prng`. -/
@[match_pattern] abbrev OChallPrng (i : Option I) : (pppSecuritySpec Sigma I R).Domain :=
  .inl (.inr i)
/-- Domain index selecting `corr`. -/
@[match_pattern] abbrev OCorr : (pppSecuritySpec Sigma I R).Domain :=
  .inr ()

end pppSecuritySpec

/-- A PRF-PRNG adversary: a computation with access to the game oracles, outputting a
guess `b'` for the challenge bit. -/
abbrev PPPAdversary (Sigma I R : Type) := OracleComp (pppSecuritySpec Sigma I R) Bool

/-- **sam-if-nec(I)**. Returns `I` if the adversary gives one. Otherwise samples a uniform
input and clears `corr`. `process` and `chall-prng` absorb the input into `σ` with `P-Up`,
unless `chall-prng` refuses the query.
```text
sam-if-nec(I):
  if I = ⊥:
    I ←$ I
    corr ← false
  return I
``` -/
-- ANCHOR: sampleIfNecessary
def sampleIfNecessary [SampleableType I] (i : Option I) :
    StateT (GameState Sigma I R) ProbComp I :=
  match i with
  | some i => pure i
  | none => do
    let i ← ($ᵗ I : ProbComp I)
    modify fun s => { s with corr := false }
    return i
-- ANCHOR_END: sampleIfNecessary

/-- **process(I)**. Absorbs `I` into the state and returns the output. The guard
`req ¬prf` is correction 2 of the module docstring.
```text
process(I):
  [req ¬prf]
  I ← sam-if-nec(I)
  (σ, R) ← P-Up(σ, I)
  return R
``` -/
-- ANCHOR: oracleProcess
def oracleProcess [SampleableType I] (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (Option I →ₒ Option R) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    if (← get).prf then return none
    let i ← sampleIfNecessary i
    let s ← get
    let (σ, r) := ppp.up s.σ i
    set ({ s with σ } : GameState Sigma I R)
    return some r
-- ANCHOR_END: oracleProcess

/-- **chall-prf(I)**. Evaluates `(σ', R) ← P-Up(σ, I)` without updating `σ`.
Returns `σ'` with the real output `R` at `b = false`, and with `F(I)` at `b = true`.
```text
chall-prf(I):
  req ¬corr and ¬prng
  prf ← true
  (σ', R) ← P-Up(σ, I)
  if b = 1: R ← F(I)
  return (σ', R)
``` -/
-- ANCHOR: oracleChallPrf
def oracleChallPrf (b : Bool) (F : I → R)
    (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (I →ₒ Option (Sigma × R)) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    let s ← get
    if s.corr || s.prng then return none
    let (σ', r) := ppp.up s.σ i
    set ({ s with prf := true } : GameState Sigma I R)
    return some (σ', if b then F i else r)
-- ANCHOR_END: oracleChallPrf

/-- **chall-prng(I)**. Absorbs `I` into the state like `process(I)`, and returns the real
output at `b = false`, and a uniform output at `b = true`. A refused query also undoes
`sam-if-nec` (ACD19 §2.1).
```text
chall-prng(I):
  I ← sam-if-nec(I)
  req ¬corr and ¬prf
  prng ← true
  (σ, R) ← P-Up(σ, I)
  if b = 1: R ←$ R
  return R
``` -/
-- ANCHOR: oracleChallPrng
def oracleChallPrng [SampleableType I] [SampleableType R] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (Option I →ₒ Option R) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    let s₀ ← get
    let i ← sampleIfNecessary i
    let s ← get
    if s.corr || s.prf then
      set s₀
      return none
    let (σ, r) := ppp.up s.σ i
    set ({ s with σ, prng := true } : GameState Sigma I R)
    if b then return some (← ($ᵗ R : ProbComp R)) else return some r
-- ANCHOR_END: oracleChallPrng

/-- **corr**. Reveals the state. Setting `corr` is correction 1 of the module docstring.
```text
corr:
  req ¬prf
  [corr ← true]
  return σ
``` -/
-- ANCHOR: oracleCorr
def oracleCorr (Sigma I R : Type) :
    QueryImpl (Unit →ₒ Option Sigma) (StateT (GameState Sigma I R) ProbComp) :=
  fun () => do
    let s ← get
    if s.prf then return none
    set ({ s with corr := true } : GameState Sigma I R)
    return some s.σ
-- ANCHOR_END: oracleCorr

/-- Uniform-randomness oracle lifted to the game-state monad. -/
def oracleUnif (Sigma I R : Type) :
    QueryImpl unifSpec (StateT (GameState Sigma I R) ProbComp) :=
  ToVCVio.unifLiftStateT (GameState Sigma I R) unifSpec

/-- The oracles of the PRF-PRNG game for challenge bit `b` and function `F`. -/
def pppSecurityImpl [SampleableType I] [SampleableType R]
    (b : Bool) (F : I → R) (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (pppSecuritySpec Sigma I R) (StateT (GameState Sigma I R) ProbComp) :=
  oracleUnif Sigma I R
    + oracleProcess ppp
    + oracleChallPrf b F ppp
    + oracleChallPrng b ppp
    + oracleCorr Sigma I R

/-- The initial game state on state `σ`: `corr`, `prf` and `prng` are `false`. -/
def initGameState (σ : Sigma) : GameState Sigma I R :=
  { σ := σ, corr := false, prf := false, prng := false }

/-- The PRF-PRNG experiment `Exp_b` of Figure 7 for a fixed challenge bit `b`. It samples a
key `k` and a uniform function `F : I → R`, and runs the adversary on the initial state
`P-Init(k)`.
```text
Exp_b(A):
  k ←$ K
  σ ← P-Init(k)
  corr, prng, prf ← false
  F ←$ (I → R)
  b' ← A^O
  return b'
``` -/
-- ANCHOR: pppExp
def pppExp [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) :
    ProbComp Bool := do
  let k ← $ᵗ K
  let F ← $ᵗ (I → R)
  (simulateQ (pppSecurityImpl b F ppp) adversary).run' (initGameState (ppp.init k))
-- ANCHOR_END: pppExp

/-- The real experiment `Exp_0`. -/
def pppRealExp [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)]
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) :
    ProbComp Bool :=
  pppExp false ppp adversary

/-- The ideal experiment `Exp_1`. -/
def pppIdealExp [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)]
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) :
    ProbComp Bool :=
  pppExp true ppp adversary

/-- The PRF-PRNG advantage `Adv^PPP(A) = |Pr[Exp_0(A) = 1] - Pr[Exp_1(A) = 1]|` of
Definition 17. -/
-- ANCHOR: pppAdvantage
noncomputable def pppAdvantage [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)]
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) : ℝ :=
  |(Pr{let x ← pppRealExp ppp adversary}[x = true]).toReal -
    (Pr{let x ← pppIdealExp ppp adversary}[x = true]).toReal|
-- ANCHOR_END: pppAdvantage

end Game

end PRFPRNGScheme
