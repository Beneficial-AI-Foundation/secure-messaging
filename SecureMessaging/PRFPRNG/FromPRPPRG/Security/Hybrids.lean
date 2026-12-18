/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# The hybrid games of the PRF-PRNG security proof of `fromPRPPRG`

This module defines the hybrid games of the security proof of the PRF-PRNG
`P = fromPRPPRG prp prg` [ACD19, §4.3.2], and the vocabulary of that proof. The other modules of
`SecureMessaging.PRFPRNG.FromPRPPRG.Security` use both.

**Setting.**
- `Π` is a PRP with the key space `S` on the block space `X` (`prp : PRPScheme S X`), and `Π_σ` is
  its permutation for the key `σ`. `G : X → S × R` is a PRG (`prg`). The update of `P` is
  `P-Up(σ, I) = G(Π_σ(I))`. It returns the new state `σ'` and the output `R`.
- The *game* `Exp_b` (`pppExp`, `SecureMessaging.PRFPRNG.Defs`) is the PRF-PRNG game of
  [ACD19, Figure 7]. Its oracles are `process`, `chall-prng`, `chall-prf`, `corr` and the uniform
  oracle, and its flags are `corr`, `prng` and `prf`. On the input `⊥`, `process` and `chall-prng`
  draw the input `I ←$ X`. `A` is a PRF-PRNG adversary (`PPPAdversary S X R`).
- The *world* `b` is the challenge bit of the game. In world 0 (`b = false`) the challenge oracles
  return the real output. In world 1 (`b = true`) `chall-prng` returns a uniform output, and
  `chall-prf(I)` returns `F(I)` as its output, for the function `F ←$ (X → R)` that the game draws
  at the start.

**Terms.** The hybrid has the oracles and the flags of the game.
- A *counted query* (`isCountedQuery`) is one call of `process`, `chall-prng` or `chall-prf`,
  accepted or refused. A call of `corr` or of the uniform oracle is not a counted query.
- The *clock* (`HybState.clock`) is the number of counted queries so far. The counted query *at
  position* `k` is the counted query that finds the clock at `k`.
- An *update* is an accepted `process(I)` or `chall-prng(I)`. It replaces the current state `σ`
  with a new state `σ'` and returns an output `R`. A *fresh update* is an update with `I = ⊥` or
  `¬corr`. Every accepted `chall-prng` is a fresh update.
- The *PRF entry* is the first accepted `chall-prf`. The *terminal state* is the state `σ` at the
  PRF entry. After the PRF entry, `process`, `chall-prng` and `corr` refuse, and the state no
  longer changes.
- The *cache* (`HybState.cache`) maps an input `I` to the pair `(σ'_I, R_I)` that an accepted
  `chall-prf(I)` computed. A *cache miss* is an accepted `chall-prf(I)` with no pair at `I` in the
  cache. It computes a pair and caches it. A *cache hit* is an accepted `chall-prf(I)` with a pair
  at `I`, which it reuses. The PRF entry is a cache miss. The answer of `chall-prf(I)` is
  `(σ'_I, R_I)` in world 0 and `(σ'_I, F(I))` in world 1.
- A *`P-Up` call* is the computation of `(σ', R) = P-Up(σ, I)` in a fresh update or in a cache
  miss. A *level* (`UpLevel`) is a way to compute the new state `σ'` and the output `R` of a
  `P-Up` call. A *level function* `lvl : ℕ → UpLevel S R` gives the level `lvl k` of the `P-Up`
  call at each position `k`. An update that is not fresh always computes `G(Π_σ(I))`.
- The *evaluator* (`EvalMode`, stored in `HybState.mode`) is what a cache miss uses in place of
  `Π_σ`. The PRF entry at position `k` sets it by `lvl k` (`UpLevel.entryMode`), and it stays for
  all later cache misses. The evaluators are `Π_σ` for the terminal state `σ` (`perm`), the
  *fresh-seed evaluator*, which draws a fresh uniform seed for each cache miss (`freshSeed`), and
  the evaluator hook (`hook`).
- The *evaluator hook* `ev : X → m X` is a parameter of the hybrid: a computation that stands for
  `I ↦ Π_σ(I)`. It runs in the base monad `m` of the hybrid oracles, which is any monad with a
  lift from `ProbComp`.

**Levels.** The `P-Up` call at position `k` runs at the level `lvl k` (`hybUp` for a fresh update,
`hybUpMiss` for a cache miss).
```text
level         fresh update on I              cache miss on I     the PRF entry sets
real          G(Π_σ(I)), I ←$ X on ⊥         by the evaluator    perm
uniformSeed   G(x), x ←$ X                   by the evaluator    freshSeed
uniformPair   (σ', R) ←$ S × R               (σ', R) ←$ S × R    freshSeed
oracle        G(ev(I)); G(x), x ←$ X on ⊥    by the evaluator    hook
given y       y                              y                   freshSeed
```
For a cache miss, the level decides only at `uniformPair` and at `given y`. At every other level
the evaluator decides: the cache miss computes `G(Π_σ(I))` for `perm`, `G(x)` with `x ←$ X` for
`freshSeed`, and `G(ev(I))` for `hook`.

**Deferred and eager hybrid.** The current state `σ` of a hybrid state (`HybState`) is an
`Option S`. The value `none` stands for a uniform state that is not drawn yet, and every
computation that reads `σ` draws it first (`drawState`): a `corr` call, an update at level `real`,
and a cache miss that computes `G(Π_σ(I))`.
- The *eager hybrid* (`defer = false`) draws the initial state `σ₀ ←$ S` before the run, and an
  update at level `uniformPair` stores its new state.
- The *deferred hybrid* (`defer = true`) starts from `none`, and an update at level `uniformPair`
  stores `none` in place of its new state.

Over `ProbComp`, the two hybrids have the same output distribution (`hybExp_defer_evalDistEq`,
`Security.Deferral`).

**Hybrids.**
- The *hybrid experiment* `hybExp prp prg ev defer lvl b A` sets the initial state, draws
  `F ←$ (X → R)`, runs `A` on the hybrid oracles (`hybImpl`) in world `b`, and returns the output
  of `A`.
- The *hybrid* `H_j` (`hybGame prp prg j b A`) is the eager hybrid experiment in world `b` with
  the level function `hybLevel j`: level `uniformPair` below position `j`, and level `real` from
  `j` on.
- `hybLevelAt j ℓ` is `hybLevel j` with the level `ℓ` at position `j`. It is `hybLevel j` for
  `ℓ = real` (`hybLevelAt_real`), and `hybLevel (j + 1)` for `ℓ = uniformPair`
  (`hybLevelAt_uniformPair`).
- The hybrid `H_j^Π` (`hybGamePi prp prg j b A`) is the eager hybrid experiment in world `b` with
  the level function `hybLevelAt j uniformSeed`.

**Difference from the game.** `chall-prng` of the hybrid tests its guard before it draws the
input. `chall-prng(⊥)` of the game draws the input first, and a refused call discards the draw.
`Security.FirstHybrid` relates the two orders, and proves that `H_0` has the output distribution of
`Exp_b` (`hybGame_zero_evalDistEq`).

**Main results.** This module proves only one-step facts about its definitions.
- The level functions `hybLevelAt j ℓ` agree at every position `k ≠ j` (`hybLevelAt_of_ne`). Their
  level at `k ≠ j` is not `oracle` and does not select the evaluator hook
  (`hybLevelAt_ne_oracle`, `hybLevelAt_entryMode_ne_oracle`). Their level at `k < j` selects
  `freshSeed` (`hybLevelAt_entryMode_of_lt`).
- The run equations give one call of each hybrid oracle from a hybrid state `h` (`hybUnif_run`,
  `hybProcess_run`, `hybChallPrng_run`, `hybChallPrf_run`, `hybCorr_run`). A call from `h` reads
  the level function only at the clock of `h` (`hybImpl_run_congr_lvl`).

The reductions run these hybrid oracles: `prfRed` (`Security.Reduction.PRF`) runs the deferred
hybrid with `hybLevelAt j oracle`, and `prgRed` (`Security.Reduction.PRG`) runs the eager hybrid
with `hybLevelAt j (given y)`.

- [ACD19] Alwen, Coretti, Dodis.
  *The Double Ratchet: Security Notions, Proofs, and Modularization for the
  Signal Protocol.*
  EUROCRYPT 2019, https://eprint.iacr.org/2018/1037.pdf
  — §4.3.2, Figure 7.
-/

@[expose] public section

open OracleSpec OracleComp

namespace PRFPRNGScheme

variable {S X R : Type}

/-! ## Levels, evaluators and the hybrid state -/

/-- The *level* of the `P-Up` call at a position: the way the hybrid computes the new state and
the output `(σ', R)` of a fresh update or of a cache miss at that position, and the evaluator
that a PRF entry at that position sets. -/
inductive UpLevel (S R : Type) where
  /-- An update computes `G(Π_σ(I))`, as the game does, with `I ←$ X` on `⊥`. A cache miss
  uses the current evaluator. A PRF entry at this level sets the evaluator to `Π_σ`. -/
  | real
  /-- A fresh update computes `G(x)` for a uniform seed `x ←$ X`. A cache miss uses the current
  evaluator. A PRF entry at this level sets the evaluator to `freshSeed`. -/
  | uniformSeed
  /-- A fresh update and a cache miss draw a uniform pair `(σ', R) ←$ S × R`. A PRF entry at this
  level sets the evaluator to `freshSeed`. -/
  | uniformPair
  /-- A fresh update computes `G(ev(I))` for the evaluator hook `ev`, and `G(x)` for `x ←$ X` on
  `⊥`. A cache miss uses the current evaluator. A PRF entry at this level sets the evaluator to
  `ev`. -/
  | oracle
  /-- A fresh update and a cache miss return the given pair `y`. A PRF entry at this level sets the
  evaluator to `freshSeed`. -/
  | given (y : S × R)

/-- The *evaluator*: what a cache miss uses in place of `Π_σ` to get the seed `x`, where the cache
miss computes its pair as `G(x)`. The PRF entry sets it for all later cache misses. A cache miss
at level `uniformPair` or `given y` does not use the evaluator. -/
inductive EvalMode where
  /-- The seed is `Π_σ(I)` for the terminal state `σ`. -/
  | perm
  /-- The fresh-seed evaluator: the seed is a fresh uniform draw `x ←$ X` for each cache miss. -/
  | freshSeed
  /-- The seed is `ev(I)` for the evaluator hook `ev`. -/
  | hook

/-- The evaluator that a PRF entry at level `ℓ` sets: `Π_σ` for `real`, the evaluator hook for
`oracle`, and `freshSeed` for every other level. -/
def UpLevel.entryMode {S R : Type} : UpLevel S R → EvalMode
  | .real => .perm
  | .oracle => .hook
  | _ => .freshSeed

/-- The state of the hybrid oracles: the game state, the clock, the evaluator and the cache. -/
structure HybState (S X R : Type) where
  /-- The game state: the current state `σ` and the flags `corr`, `prf` and `prng`. The value
  `none` of `σ` stands for a uniform state that is not drawn yet. -/
  game : GameState (Option S) X R
  /-- The clock: the number of counted queries so far. -/
  clock : ℕ
  /-- The evaluator. The PRF entry sets it, and the hybrid does not read it while `prf` is not
  set. -/
  mode : EvalMode
  /-- The pairs `(σ'_I, R_I)` of the cache misses of `chall-prf`, keyed by `I`. -/
  cache : X → Option (S × R)

/-- The initial hybrid state with the current state `σ₀`: no flag is set, the clock is 0 and the
cache is empty. -/
def HybState.init (σ₀ : Option S) : HybState S X R :=
  { game := initGameState σ₀, clock := 0, mode := .perm, cache := fun _ => none }

/-- The hybrid state `h` with the clock advanced by one. -/
def HybState.tick (h : HybState S X R) : HybState S X R :=
  { h with clock := h.clock + 1 }

/-- The value of the current state `σ`: the stored value, or a uniform draw `σ ←$ S` if `σ` is
not drawn yet. -/
def drawState [SampleableType S] (σ : Option S) : ProbComp S :=
  σ.elim ($ᵗ S) pure

/-- The pair `G(x)` of an update with the seed `x`: the new state, which is drawn, and the
output. -/
def prgUp (prg : PRGScheme X (S × R)) (x : X) : Option S × R :=
  (some (prg.gen x).1, (prg.gen x).2)

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- The `P-Up` call of an update at level `ℓ` on the current state `σ` and the input `I`, where
`none` stands for `I = ⊥`. It returns the new state and the output.
- `real`: `G(Π_σ(I))`, with `σ` drawn if it is not drawn yet, and with `I ←$ X` on `⊥`.
- `uniformSeed`: `G(x)` for `x ←$ X`.
- `uniformPair`: `(σ', R) ←$ S × R`. The deferred hybrid returns `none` in place of `σ'`.
- `oracle`: `G(ev(I))` for the evaluator hook `ev`, and `G(x)` for `x ←$ X` on `⊥`. The update on
  `⊥` does not call the hook.
- `given y`: `y`. -/
def hybUp [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (defer : Bool)
    (ℓ : UpLevel S R) (σ : Option S) (i : Option X) : m (Option S × R) :=
  match ℓ with
  | .real => monadLift (do
    let s ← drawState σ
    let x ← i.elim ($ᵗ X) pure
    pure (prgUp prg (prp.perm s x)) : ProbComp (Option S × R))
  | .uniformSeed => monadLift (prgUp prg <$> ($ᵗ X : ProbComp X))
  | .uniformPair =>
    monadLift ((fun p => (if defer then none else some p.1, p.2)) <$>
      ($ᵗ (S × R) : ProbComp (S × R)))
  | .oracle => match i with
    | none => monadLift (prgUp prg <$> ($ᵗ X : ProbComp X))
    | some x => prgUp prg <$> ev x
  | .given y => pure (some y.1, y.2)

/-- The `P-Up` call of a cache miss of `chall-prf(I)` at level `ℓ`, with the evaluator `mode`, on
the terminal state `σ`. It returns the pair and the terminal state.
- `uniformPair`: `(σ', R) ←$ S × R`, for every evaluator.
- `given y`: `y`, for every evaluator.
- At every other level the evaluator decides:
  - `perm`: `G(Π_σ(I))`, with `σ` drawn and returned if it is not drawn yet.
  - `freshSeed`: `G(x)` for `x ←$ X`.
  - `hook`: `G(ev(I))` for the evaluator hook `ev`. -/
def hybUpMiss [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (ℓ : UpLevel S R)
    (mode : EvalMode) (σ : Option S) (i : X) : m ((S × R) × Option S) :=
  match ℓ, mode with
  | .uniformPair, _ =>
    monadLift ((fun p => (p, σ)) <$> ($ᵗ (S × R) : ProbComp (S × R)))
  | .given y, _ => pure (y, σ)
  | _, .perm => monadLift ((fun s => (prg.gen (prp.perm s i), some s)) <$> drawState σ)
  | _, .freshSeed => monadLift ((fun x => (prg.gen x, σ)) <$> ($ᵗ X : ProbComp X))
  | _, .hook => (fun x => (prg.gen x, σ)) <$> ev i

variable [SampleableType S] [SampleableType X] [SampleableType R]

/-! ## Hybrid oracles -/

/-- The uniform-randomness oracle of the hybrid: the uniform query lifted into `m`, which keeps
the state. -/
def hybUnif : QueryImpl unifSpec (StateT (HybState S X R) m) :=
  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget m).liftTarget _

/-- `process(I)` of the hybrid. It ticks the clock and refuses if `prf`. Otherwise it runs the
update at level `lvl k` for the clock position `k` if the update is fresh, and at level `real` if
not. It stores the new state, and clears `corr` if `I = ⊥`. -/
def hybProcess (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (defer : Bool)
    (lvl : ℕ → UpLevel S R) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.prf then pure (none, h.tick) else do
      let ℓ := if i.isSome && h.game.corr then .real else lvl h.clock
      let p ← hybUp prp prg ev defer ℓ h.game.σ i
      pure (some p.2,
        { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })

/-- `chall-prng(I)` of the hybrid. It tests its guard before it draws the input: it ticks the
clock and refuses if `I ≠ ⊥ ∧ corr` or `prf`. Otherwise it runs the update at level `lvl k` for the
clock position `k`, stores the new state, clears `corr` and sets `prng`. World 1 replaces the
output with a uniform draw. -/
def hybChallPrng (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (defer : Bool)
    (lvl : ℕ → UpLevel S R) (b : Bool) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else do
      let p ← hybUp prp prg ev defer (lvl h.clock) h.game.σ i
      let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
      pure (some r,
        { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })

/-- `chall-prf(I)` of the hybrid. It ticks the clock and refuses if `corr` or `prng`. Otherwise it
sets `prf`, and the PRF entry at the clock position `k` sets the evaluator by `lvl k`. A cache hit
answers with the cached pair. A cache miss runs `hybUpMiss` at level `lvl k`, caches the pair and
answers with it. World 1 replaces the output of the pair with `F(I)`. -/
def hybChallPrf (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X] (ev : X → m X)
    (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.corr || h.game.prng then pure (none, h.tick) else
      let mode := if h.game.prf then h.mode else (lvl h.clock).entryMode
      let h₁ : HybState S X R :=
        { h.tick with mode := mode, game := { h.game with prf := true } }
      match h.cache i with
      | some p => pure (some (p.1, if b then F i else p.2), h₁)
      | none => do
        let w ← hybUpMiss prp prg ev (lvl h.clock) mode h.game.σ i
        let h₂ : HybState S X R :=
          { h₁ with
            game := { h₁.game with σ := w.2 }
            cache := Function.update h.cache i (some w.1) }
        pure (some (w.1.1, if b then F i else w.1.2), h₂)

/-- `corr` of the hybrid. It refuses if `prf`, and otherwise draws `σ` if it is not drawn yet,
returns it and sets `corr`. It does not tick the clock. -/
def hybCorr : QueryImpl (Unit →ₒ Option S) (StateT (HybState S X R) m) :=
  fun () h =>
    if h.game.prf then pure (none, h) else do
      let σ ← monadLift (drawState h.game.σ)
      pure (some σ, { h with game := { h.game with σ := some σ, corr := true } })

/-- The oracles of the hybrid over the base monad `m`, with the evaluator hook `ev`, the level
function `lvl`, the world `b` and the function `F`. They are the deferred hybrid for
`defer = true` and the eager hybrid for `defer = false`. -/
def hybImpl (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X] (ev : X → m X)
    (defer : Bool) (lvl : ℕ → UpLevel S R) (b : Bool) (F : X → R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg ev defer lvl
    + hybChallPrf prp prg ev lvl b F
    + hybChallPrng prp prg ev defer lvl b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-! ## The hybrid experiment and the hybrids `H_j` and `H_j^Π` -/

/-- The *hybrid experiment* over `ProbComp` with the evaluator hook `ev`, the level function `lvl`
and the world `b`. The eager hybrid draws the initial state `σ₀ ←$ S` before the run. The deferred
hybrid starts with the state not drawn. Both draw `F ←$ (X → R)`, run the adversary on `hybImpl`
and return its output. -/
def hybExp [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (ev : X → ProbComp X) (defer : Bool) (lvl : ℕ → UpLevel S R)
    (b : Bool) (adversary : PPPAdversary S X R) : ProbComp Bool := do
  let σ₀ : Option S ← if defer then pure none else some <$> ($ᵗ S : ProbComp S)
  let F ← $ᵗ (X → R)
  (simulateQ (hybImpl prp prg ev defer lvl b F) adversary).run' (HybState.init σ₀)

/-- The level function of `H_j`: `uniformPair` below `j`, `real` from `j` on. -/
def hybLevel (j : ℕ) : ℕ → UpLevel S R :=
  fun k => if k < j then .uniformPair else .real

/-- The level function `hybLevel j` with the level `ℓ` at position `j`. -/
def hybLevelAt (j : ℕ) (ℓ : UpLevel S R) : ℕ → UpLevel S R :=
  Function.update (hybLevel j) j ℓ

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybLevelAt j real` is the level function of `H_j`. -/
theorem hybLevelAt_real (j : ℕ) : (hybLevelAt j .real : ℕ → UpLevel S R) = hybLevel j :=
  Function.update_eq_self_iff.2 (by simp only [hybLevel, lt_irrefl, ↓reduceIte])

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybLevelAt j uniformPair` is the level function of `H_{j+1}`. -/
theorem hybLevelAt_uniformPair (j : ℕ) :
    (hybLevelAt j .uniformPair : ℕ → UpLevel S R) = hybLevel (j + 1) := by
  funext k
  by_cases hk : k = j
  · simp only [hybLevelAt, Function.update_apply, hybLevel, hk, ↓reduceIte, Nat.lt_succ_self]
  · simp only [hybLevelAt, Function.update_apply, hybLevel, hk, ↓reduceIte,
      Nat.lt_succ_iff_lt_or_eq, or_false]

omit [SampleableType S] [SampleableType R] in
/-- Let `k < j` be positions and `ℓ` a level. Then a PRF entry at position `k` with the level
function `hybLevelAt j ℓ` sets the evaluator to `freshSeed`. -/
theorem hybLevelAt_entryMode_of_lt {j k : ℕ} (ℓ : UpLevel S R) (hk : k < j) :
    (hybLevelAt j ℓ k).entryMode = .freshSeed := by
  simp only [hybLevelAt, Function.update_apply, Nat.ne_of_lt hk, ↓reduceIte, hybLevel, hk,
      UpLevel.entryMode]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ` a level. Then a PRF entry at position `k` with the level
function `hybLevelAt j ℓ` does not set the evaluator to the evaluator hook. -/
theorem hybLevelAt_entryMode_ne_oracle (j : ℕ) {k : ℕ} (ℓ : UpLevel S R) (hk : k ≠ j) :
    (hybLevelAt j ℓ k).entryMode ≠ .hook := by
  by_cases hlt : k < j <;>
    simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte, hybLevel, hlt,
      UpLevel.entryMode, ne_eq, reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ` a level. Then the level of `hybLevelAt j ℓ` at `k` is not
`oracle`. -/
theorem hybLevelAt_ne_oracle (j : ℕ) {k : ℕ} (ℓ : UpLevel S R) (hk : k ≠ j) :
    hybLevelAt j ℓ k ≠ .oracle := by
  by_cases hlt : k < j <;>
    simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte, hybLevel, hlt, ne_eq,
        reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ₁`, `ℓ₂` levels. Then `hybLevelAt j ℓ₁` and `hybLevelAt j ℓ₂`
have the same level at `k`. -/
theorem hybLevelAt_of_ne (j : ℕ) {k : ℕ} (ℓ₁ ℓ₂ : UpLevel S R) (hk : k ≠ j) :
    hybLevelAt j ℓ₁ k = hybLevelAt j ℓ₂ k := by
  simp only [hybLevelAt, Function.update_apply, hk, ↓reduceIte]

/-- The *hybrid* `H_j` in world `b`: the eager hybrid experiment with the level function
`hybLevel j`. Its evaluator hook is `pure`. No level of `hybLevel j` is `oracle`, and the hybrid
never calls the hook. -/
def hybGame [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybLevel j) b adversary

/-- The hybrid `H_j^Π` in world `b`: the eager hybrid experiment with the level function
`hybLevelAt j uniformSeed`. It differs from `H_j` and from `H_{j+1}` only in the level at position
`j`, which is `real` in `H_j` and `uniformPair` in `H_{j+1}`. Its evaluator hook is `pure`. -/
def hybGamePi [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybLevelAt j .uniformSeed) b adversary

/-! ## Counted queries -/

-- ANCHOR: isCountedQuery
open pppSecuritySpec in
/-- Whether a query of the PRF-PRNG game is a *counted query*: a query of `process`,
`chall-prng` or `chall-prf`, accepted or refused. Queries of the uniform oracle and of `corr`
are not counted. -/
def isCountedQuery : (pppSecuritySpec S X R).Domain → Bool
  | OProcess _ | OChallPrng _ | OChallPrf _ => true
  | OUnif _ | OCorr => false
-- ANCHOR_END: isCountedQuery

/-! ## Run equations -/

section Run

variable [DecidableEq X] (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X)
  (defer : Bool) (lvl : ℕ → UpLevel S R)

omit [DecidableEq X] [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let `m` be a lawful monad and `h` a hybrid state. Then the uniform oracle of the hybrid answers
the query `n` from `h` with a uniform value and keeps `h`. -/
theorem hybUnif_run [LawfulMonad m] (n : ℕ) (h : HybState S X R) :
    (hybUnif n : StateT (HybState S X R) m _).run h =
      (fun a => (a, h)) <$> monadLift (QueryImpl.ofLift unifSpec ProbComp n) :=
  QueryImpl.liftTarget_apply_run _ n h

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `process(I)` from `h` ticks the clock and refuses if `prf`.
Otherwise it runs the update at level `real` if `I ≠ ⊥ ∧ corr`, and at level `lvl k` for the clock
`k` of `h` if not. -/
theorem hybProcess_run (i : Option X) (h : HybState S X R) :
    (hybProcess prp prg ev defer lvl i).run h =
      if h.game.prf then pure (none, h.tick) else (do
        let ℓ := if i.isSome && h.game.corr then .real else lvl h.clock
        let p ← hybUp prp prg ev defer ℓ h.game.σ i
        pure (some p.2,
          { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })) :=
  rfl

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `chall-prng(I)` from `h` ticks the clock and refuses if
`I ≠ ⊥ ∧ corr` or `prf`. Otherwise it runs the update at level `lvl k` for the clock `k` of `h`,
and world 1 replaces the output with a uniform draw. -/
theorem hybChallPrng_run (b : Bool) (i : Option X) (h : HybState S X R) :
    (hybChallPrng prp prg ev defer lvl b i).run h =
      if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else (do
        let p ← hybUp prp prg ev defer (lvl h.clock) h.game.σ i
        let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
        pure (some r,
          { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })) :=
  rfl

/-- Let `h` be a hybrid state. Then `chall-prf(I)` from `h` ticks the clock and refuses if `corr`
or `prng`. Otherwise it sets `prf`, and it sets the evaluator if `prf` is not set in `h`. On a
cache hit `(σ', r)` it answers `(σ', r)` in world 0 and `(σ', F(I))` in world 1. On a cache miss it
runs `hybUpMiss`, caches its pair `(σ', r)`, and answers `(σ', r)` in world 0 and `(σ', F(I))` in
world 1. -/
theorem hybChallPrf_run (b : Bool) (F : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg ev lvl b F i).run h =
      if h.game.corr || h.game.prng then pure (none, h.tick) else
        let mode := if h.game.prf then h.mode else (lvl h.clock).entryMode
        let h₁ : HybState S X R :=
          { h.tick with mode := mode, game := { h.game with prf := true } }
        match h.cache i with
        | some p => pure (some (p.1, if b then F i else p.2), h₁)
        | none => (do
          let w ← hybUpMiss prp prg ev (lvl h.clock) mode h.game.σ i
          pure (some (w.1.1, if b then F i else w.1.2),
            { h₁ with
              game := { h₁.game with σ := w.2 }
              cache := Function.update h.cache i (some w.1) })) :=
  rfl

omit [SampleableType X] [SampleableType R] [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `corr` from `h` refuses if `prf`, and otherwise draws `σ` if it
is not drawn yet, returns it and sets `corr`. -/
theorem hybCorr_run (h : HybState S X R) :
    (hybCorr () : StateT (HybState S X R) m _).run h =
      if h.game.prf then pure (none, h) else (do
        let σ ← monadLift (drawState h.game.σ)
        pure (some σ, { h with game := { h.game with σ := some σ, corr := true } })) :=
  rfl

/-- Let `h` be a hybrid state, and let the level functions `lvl₁` and `lvl₂` have the same level
at the clock of `h`. Then every query `t` has the same run from `h` in the hybrid with `lvl₁` and
in the hybrid with `lvl₂`. -/
theorem hybImpl_run_congr_lvl {lvl₁ lvl₂ : ℕ → UpLevel S R} (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R) (hl : lvl₁ h.clock = lvl₂ h.clock) :
    (hybImpl prp prg ev defer lvl₁ b F t).run h = (hybImpl prp prg ev defer lvl₂ b F t).run h := by
  rcases t with ((((n | i) | i) | i) | u)
  · rfl
  · change hybProcess prp prg ev defer lvl₁ i h = hybProcess prp prg ev defer lvl₂ i h
    simp only [hybProcess, hl]
  · change hybChallPrf prp prg ev lvl₁ b F i h = hybChallPrf prp prg ev lvl₂ b F i h
    simp only [hybChallPrf, hl]
  · change hybChallPrng prp prg ev defer lvl₁ b i h = hybChallPrng prp prg ev defer lvl₂ b i h
    simp only [hybChallPrng, hl]
  · rfl

end Run

end PRFPRNGScheme
