/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import SecureMessaging.PRFPRNG.FromPRPPRG
public import SecureMessaging.PRFPRNG.Security.GameFacts

/-!
# PRF-PRNG security of `fromPRPPRG` — hybrid games

The hybrid games `H_j` of the security proof of `fromPRPPRG prp prg`, for `P-Up(s, I) = G(Π_s(I))`
[ACD19, §4.3.2], in the game of Figure 7.

[TERMS]
- Attempt: one call of `process`, `chall-prng` or `chall-prf`, accepted or refused. The clock
  counts the attempts. The attempt at clock position `k` is the call that finds the clock at `k`.
- Fresh update: an accepted `process(I)` or `chall-prng(I)` with `I = ⊥` or `¬corr`.
- PRF entry: the first accepted `chall-prf`. Terminal state: the state at the PRF entry.
- Cache miss: an accepted `chall-prf(I)` on an input `I` that no earlier `chall-prf` used. The
  PRF entry is a cache miss.

[WORK LEVELS]
A level function `lvl : ℕ → WorkLevel S R` gives the level of the work at each clock position.
The work is a fresh update or a cache miss. A non-fresh update runs at level `real`, and a cache hit
does no work.
- `real`: an update computes `G(Π_σ(I))`. A cache miss uses the evaluator of the terminal state.
- `uniformSeed`: `G(x)` for `x ←$ X`.
- `uniformPair`: `(σ', R) ←$ S × R`.
- `oracle`: `G(ev(I))` for the evaluator hook `ev : X → m X`, and `G(x)` for `x ←$ X` on `⊥`.
- `given y`: the pair `y`.

The PRF entry at position `k` sets the evaluator of the terminal state for all later cache misses
(`EvalMode`): `Π_σ` if `lvl k = real`, the hook `ev` if `lvl k = oracle`, and otherwise the random
function `ρ`. The hybrid caches the pair of every cache miss, so `ρ` answers only new inputs, and
a cache miss with `ρ` draws a fresh seed `x ←$ X`.

[HYBRIDS]
- `H_j` (`hybGame`): `uniformPair` below `j`, `real` from `j` on (`hybLevel j`). `H_0` is the game
  `Exp_b` (`hybGame_zero_evalDistEq`, `SecureMessaging.PRFPRNG.Security.HybridZero`).
- `hybLevelAt j ℓ`: `hybLevel j` with level `ℓ` at position `j`. At `ℓ = real` it is `H_j`, at
  `ℓ = uniformPair` it is `H_{j+1}`. The hybrid `H_j^Π` between them takes `ℓ = uniformSeed`.
- The PRF reduction `B_{b,j}` runs the lazy hybrid with `ℓ = oracle` over the base monad of PRF
  adversaries, with `ev` the function oracle. The PRG reduction `P_{b,j}(y)` runs the hybrid with
  `ℓ = given y`.

[STATE]
`HybState S X R` holds the game state with the current state `σ` as `Option S`, the clock, the
evaluator of the terminal state, and the cache of `chall-prf` keyed by `I`. The value `none` of `σ`
stands for a uniform state that is not drawn yet. Every use of `σ` draws it first (`drawState`): a
`corr` call, an update at level `real` and a cache miss with the evaluator `Π_σ`. In the eager
hybrid (`lazy = false`), an update at level `uniformPair` stores its state. In the lazy hybrid
(`lazy = true`), it stores `none`, and the next use draws the state (Fact A,
`SecureMessaging.PRFPRNG.Security.DeferredKey`).

The cache stores the pair `(σ'_I, R_I)` of each cache miss. A later `chall-prf(I)` reuses it. In
world 1 the answer is `(σ'_I, F(I))`.

The oracles run over any monad `m` with a lift from `ProbComp`. The hybrid starts from
`pppSecurityImplGuardFirst` (Fact D), whose `chall-prng` refuses before `sam-if-nec`.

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

/-! ## Hybrid oracles -/

/-- The level of the work at a clock position. -/
inductive WorkLevel (S R : Type) where
  /-- The work of the game: `G(Π_σ(I))` for an update, and the current evaluator for a cache
  miss. At a PRF entry, the evaluator stays `Π_σ`. -/
  | real
  /-- `G(x)` for a uniform seed `x`. At a PRF entry, the evaluator switches to `ρ`. -/
  | uniformSeed
  /-- A uniform pair `(σ', R)`. At a PRF entry, the evaluator switches to `ρ`. -/
  | uniformPair
  /-- `G(ev(I))` for the evaluator hook `ev`, and `G(x)` for `x ←$ X` on `⊥`. At a PRF entry,
  the evaluator switches to `ev`. The PRF reduction puts its function oracle at this level. -/
  | oracle
  /-- The given pair `y`. At a PRF entry, the evaluator switches to `ρ`. The PRG reduction puts its
  challenge here. -/
  | given (y : S × R)

/-- The evaluator of the terminal state `σ` for the cache misses after the PRF entry: `Π_σ`, the
random function `ρ`, or the evaluator hook `ev`. -/
inductive EvalMode where
  /-- `I ↦ Π_σ(I)`. -/
  | pi
  /-- The random function `ρ`. A cache miss is a new input of `ρ`, which answers it with a fresh
  draw `x ←$ X`. -/
  | rho
  /-- The evaluator hook `ev`. -/
  | oracle

/-- The evaluator that a PRF entry at level `ℓ` selects. -/
def WorkLevel.entryMode {S R : Type} : WorkLevel S R → EvalMode
  | .real => .pi
  | .oracle => .oracle
  | _ => .rho

/-- State of the hybrid games. -/
structure HybState (S X R : Type) where
  /-- The game state. The current state `σ` is `none` while it is a uniform state not drawn
  yet. -/
  game : GameState (Option S) X R
  /-- The clock: the number of attempts so far. -/
  clock : ℕ
  /-- The evaluator of the terminal state, set at the PRF entry. -/
  mode : EvalMode
  /-- The pairs `(σ'_I, R_I)` of the cache misses of `chall-prf`, keyed by `I`. -/
  cache : X → Option (S × R)

/-- The initial hybrid state on the current state `σ₀`. -/
def HybState.init (σ₀ : Option S) : HybState S X R :=
  { game := initGameState σ₀, clock := 0, mode := .pi, cache := fun _ => none }

/-- The hybrid state `h` with the clock advanced by one. -/
def HybState.tick (h : HybState S X R) : HybState S X R :=
  { h with clock := h.clock + 1 }

/-- The current state `σ`: the stored value, or a uniform draw if it is not drawn yet. -/
def drawState [SampleableType S] (σ : Option S) : ProbComp S :=
  σ.elim ($ᵗ S) pure

/-- The new state and the output `G(x)` of an update on the seed `x`. -/
def seedPair (prg : PRGScheme X (S × R)) (x : X) : Option S × R :=
  (some (prg.gen x).1, (prg.gen x).2)

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- The work of an update at level `ℓ` on the current state `σ` and the input `I`, which is `⊥`
for `none`. It returns the new state and the output.
- `real`: `G(Π_σ(I))`, with `σ` drawn if it is not drawn yet and `I ←$ X` on `⊥`.
- `uniformSeed`: `G(x)` for `x ←$ X`.
- `uniformPair`: `(σ', R) ←$ S × R`. The lazy hybrid stores `none` for `σ'`.
- `oracle`: `G(ev(I))`, and `G(x)` for `x ←$ X` on `⊥`. The update on `⊥` does not use
  the hook, because `Π_σ(x)` is uniform for a uniform `x` (Fact C).
- `given y`: `y`. -/
def updateWork [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (lazy : Bool)
    (ℓ : WorkLevel S R) (σ : Option S) (i : Option X) : m (Option S × R) :=
  match ℓ with
  | .real => monadLift (do
    let s ← drawState σ
    let x ← i.elim ($ᵗ X) pure
    pure (seedPair prg (prp.perm s x)) : ProbComp (Option S × R))
  | .uniformSeed => monadLift (seedPair prg <$> ($ᵗ X : ProbComp X))
  | .uniformPair =>
    monadLift ((fun p => (if lazy then none else some p.1, p.2)) <$>
      ($ᵗ (S × R) : ProbComp (S × R)))
  | .oracle => match i with
    | none => monadLift (seedPair prg <$> ($ᵗ X : ProbComp X))
    | some x => seedPair prg <$> ev x
  | .given y => pure (some y.1, y.2)

/-- The work of a cache miss of `chall-prf(I)` at level `ℓ`, with the evaluator `mode`, on the
terminal state `σ`. It returns the pair and the terminal state.
- `uniformPair`: `(σ', R) ←$ S × R`.
- `given y`: `y`.
- otherwise `G(Π_σ(I))` with `σ` drawn and stored if it is not drawn yet, `G(x)` for `x ←$ X`, or
  `G(ev(I))`, by `mode`. -/
def missWork [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (ℓ : WorkLevel S R)
    (mode : EvalMode) (σ : Option S) (i : X) : m ((S × R) × Option S) :=
  match ℓ, mode with
  | .uniformPair, _ =>
    monadLift ((fun p => (p, σ)) <$> ($ᵗ (S × R) : ProbComp (S × R)))
  | .given y, _ => pure (y, σ)
  | _, .pi => monadLift ((fun s => (prg.gen (prp.perm s i), some s)) <$> drawState σ)
  | _, .rho => monadLift ((fun x => (prg.gen x, σ)) <$> ($ᵗ X : ProbComp X))
  | _, .oracle => (fun x => (prg.gen x, σ)) <$> ev i

variable [SampleableType S] [SampleableType X] [SampleableType R]

/-- The uniform-randomness oracle of the hybrid: the uniform query lifted into `m`, which keeps
the state. -/
def hybUnif : QueryImpl unifSpec (StateT (HybState S X R) m) :=
  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget m).liftTarget _

/-- `process(I)` of the hybrid. It ticks the clock, refuses if `prf`, and otherwise runs the update
at level `lvl k` for the clock position `k` if it is fresh, and at level `real` if not. -/
def hybProcess (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.prf then pure (none, h.tick) else do
      let ℓ := if i.isSome && h.game.corr then .real else lvl h.clock
      let p ← updateWork prp prg ev lazy ℓ h.game.σ i
      pure (some p.2,
        { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })

/-- `chall-prng(I)` of the hybrid, from `oracleChallPrngGuardFirst`. It ticks the clock, refuses
if `I ≠ ⊥ ∧ corr` or `prf`, and otherwise runs the update at level `lvl k` for the clock position
`k`. World 1 replaces the output with a uniform draw. -/
def hybChallPrng (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X) (lazy : Bool)
    (lvl : ℕ → WorkLevel S R) (b : Bool) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else do
      let p ← updateWork prp prg ev lazy (lvl h.clock) h.game.σ i
      let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
      pure (some r,
        { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })

/-- `chall-prf(I)` of the hybrid. It ticks the clock and refuses if `corr` or `prng`. The PRF
entry, at clock position `k`, sets the evaluator by `lvl k`. A cache hit answers from the cache.
A cache miss runs `missWork` at level `lvl k` and stores the pair. World 1 replaces the output with
`F(I)`. -/
def hybChallPrf (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X] (ev : X → m X)
    (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.corr || h.game.prng then pure (none, h.tick) else
      let mode := if h.game.prf then h.mode else (lvl h.clock).entryMode
      let h₁ : HybState S X R :=
        { h.tick with mode := mode, game := { h.game with prf := true } }
      match h.cache i with
      | some p => pure (some (p.1, if b then F i else p.2), h₁)
      | none => do
        let w ← missWork prp prg ev (lvl h.clock) mode h.game.σ i
        let h₂ : HybState S X R :=
          { h₁ with
            game := { h₁.game with σ := w.2 }
            cache := Function.update h.cache i (some w.1) }
        pure (some (w.1.1, if b then F i else w.1.2), h₂)

/-- `corr` of the hybrid. It refuses if `prf`, and otherwise draws `σ` if it is not drawn yet,
reveals it and sets `corr`. -/
def hybCorr : QueryImpl (Unit →ₒ Option S) (StateT (HybState S X R) m) :=
  fun () h =>
    if h.game.prf then pure (none, h) else do
      let σ ← monadLift (drawState h.game.σ)
      pure (some σ, { h with game := { h.game with σ := some σ, corr := true } })

/-- The oracles of the hybrid over the base monad `m`, with evaluator hook `ev`, level function
`lvl`, world `b` and function `F`. The flag `lazy` selects the lazy hybrid. -/
def hybImpl (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X] (ev : X → m X)
    (lazy : Bool) (lvl : ℕ → WorkLevel S R) (b : Bool) (F : X → R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg ev lazy lvl
    + hybChallPrf prp prg ev lvl b F
    + hybChallPrng prp prg ev lazy lvl b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-- The hybrid experiment over `ProbComp`. The eager hybrid draws the key `k ←$ S` at the start,
the lazy hybrid draws it at its first use. Both draw `F ←$ (X → R)` and run the adversary. -/
def hybExp [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (ev : X → ProbComp X) (lazy : Bool) (lvl : ℕ → WorkLevel S R)
    (b : Bool) (adversary : PPPAdversary S X R) : ProbComp Bool := do
  let σ₀ : Option S ← if lazy then pure none else some <$> ($ᵗ S : ProbComp S)
  let F ← $ᵗ (X → R)
  (simulateQ (hybImpl prp prg ev lazy lvl b F) adversary).run' (HybState.init σ₀)

/-- The level function of `H_j`: `uniformPair` below `j`, `real` from `j` on. -/
def hybLevel (j : ℕ) : ℕ → WorkLevel S R :=
  fun k => if k < j then .uniformPair else .real

/-- The level function `hybLevel j` with the level `ℓ` at position `j`. -/
def hybLevelAt (j : ℕ) (ℓ : WorkLevel S R) : ℕ → WorkLevel S R :=
  Function.update (hybLevel j) j ℓ

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybLevelAt j real` is the level function of `H_j`. -/
theorem hybLevelAt_real (j : ℕ) : (hybLevelAt j .real : ℕ → WorkLevel S R) = hybLevel j :=
  Function.update_eq_self_iff.2 (by simp only [hybLevel, lt_irrefl, ↓reduceIte])

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybLevelAt j uniformPair` is the level function of `H_{j+1}`. -/
theorem hybLevelAt_uniformPair (j : ℕ) :
    (hybLevelAt j .uniformPair : ℕ → WorkLevel S R) = hybLevel (j + 1) := by
  funext k
  by_cases hk : k = j
  · simp only [hybLevelAt, Function.update_apply, hybLevel, hk, ↓reduceIte, Nat.lt_succ_self]
  · simp only [hybLevelAt, Function.update_apply, hybLevel, hk, ↓reduceIte,
      Nat.lt_succ_iff_lt_or_eq, or_false]

/-- The hybrid `H_j` in world `b`: the eager hybrid with `hybLevel j`. The level function
`hybLevel j` never uses the evaluator hook, which is `pure`. -/
def hybGame [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybLevel j) b adversary

/-! ## Run equations -/

section Run

variable [DecidableEq X] (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (ev : X → m X)
  (lazy : Bool) (lvl : ℕ → WorkLevel S R)

omit [DecidableEq X] [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let `m` be a lawful monad and `h` a hybrid state. Then the uniform oracle of the hybrid answers
the query `n` from `h` with a uniform value and keeps `h`. -/
theorem hybUnif_run [LawfulMonad m] (n : ℕ) (h : HybState S X R) :
    (hybUnif n : StateT (HybState S X R) m _).run h =
      (fun a => (a, h)) <$> monadLift (QueryImpl.ofLift unifSpec ProbComp n) :=
  QueryImpl.liftTarget_apply_run _ n h

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `process(I)` from `h` refuses if `prf`, and otherwise runs
the update at level `real` if `I ≠ ⊥ ∧ corr`, and at level `lvl k` at the clock position `k` if
not. -/
theorem hybProcess_run (i : Option X) (h : HybState S X R) :
    (hybProcess prp prg ev lazy lvl i).run h =
      if h.game.prf then pure (none, h.tick) else (do
        let ℓ := if i.isSome && h.game.corr then .real else lvl h.clock
        let p ← updateWork prp prg ev lazy ℓ h.game.σ i
        pure (some p.2,
          { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })) :=
  rfl

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `chall-prng(I)` from `h` refuses if `I ≠ ⊥ ∧ corr` or `prf`,
and otherwise runs the update at level `lvl k` at the clock position `k`. -/
theorem hybChallPrng_run (b : Bool) (i : Option X) (h : HybState S X R) :
    (hybChallPrng prp prg ev lazy lvl b i).run h =
      if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else (do
        let p ← updateWork prp prg ev lazy (lvl h.clock) h.game.σ i
        let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
        pure (some r,
          { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })) :=
  rfl

/-- Let `h` be a hybrid state. Then `chall-prf(I)` from `h` refuses if `corr` or `prng`, and
otherwise sets the evaluator at the PRF entry. On a cache hit `(σ', r)` it answers `(σ', r)` in
world 0 and `(σ', F(I))` in world 1. On a cache miss it runs `missWork`, caches its pair `(σ', r)`,
and answers `(σ', r)` in world 0 and `(σ', F(I))` in world 1. -/
theorem hybChallPrf_run (b : Bool) (F : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg ev lvl b F i).run h =
      if h.game.corr || h.game.prng then pure (none, h.tick) else
        let mode := if h.game.prf then h.mode else (lvl h.clock).entryMode
        let h₁ : HybState S X R :=
          { h.tick with mode := mode, game := { h.game with prf := true } }
        match h.cache i with
        | some p => pure (some (p.1, if b then F i else p.2), h₁)
        | none => (do
          let w ← missWork prp prg ev (lvl h.clock) mode h.game.σ i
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

end Run

end PRFPRNGScheme
