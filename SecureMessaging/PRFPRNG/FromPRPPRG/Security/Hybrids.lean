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
- The *query counter* (`HybState.queryCount`) is the number of counted queries so far. The counted
  query *at position* `k` is the counted query that finds the query counter at `k`.
- An *update* is an accepted `process(I)` or `chall-prng(I)`. It replaces the current state `σ`
  with a new state `σ'` and returns an output `R`. A *fresh update* is an update with `I = ⊥` or
  `¬corr`. Every accepted `chall-prng` is a fresh update.
- The *PRF entry* is the first accepted `chall-prf`. The *fixed PRF state* is the state `σ` at the
  PRF entry. After the PRF entry, `process`, `chall-prng` and `corr` refuse, and the state no
  longer changes.
- The *cache* (`HybState.cache`) maps an input `I` to the pair `(σ'_I, R_I)` that an accepted
  `chall-prf(I)` computed. A *cache miss* is an accepted `chall-prf(I)` with no pair at `I` in the
  cache. It computes a pair and caches it. A *cache hit* is an accepted `chall-prf(I)` with a pair
  at `I`, which it reuses. The PRF entry is a cache miss. The answer of `chall-prf(I)` is
  `(σ'_I, R_I)` in world 0 and `(σ'_I, F(I))` in world 1.
- A *`P-Up` call* is the computation of `(σ', R) = P-Up(σ, I)` in a fresh update or in a cache miss.
  An *update rule* (`UpdateRule`) is a way to compute the new state `σ'` and the output `R` of a
  `P-Up` call. A *rule function* `rules : ℕ → UpdateRule S R` gives the rule `rules k` of the `P-Up`
  call at each position `k`. An update that is not fresh always computes `G(Π_σ(I))`.
- The *cache-miss mode* (`EvalMode`, stored in `HybState.mode`) is what a cache miss uses in place
  of `Π_σ`. The PRF entry at position `k` sets it by `rules k` (`UpdateRule.entryMode`), and it
  stays for all later cache misses. The cache-miss modes are `Π_σ` for the fixed PRF state `σ`
  (`perm`), the *fresh-seed cache-miss mode*, which draws a fresh uniform seed for each cache miss
  (`freshSeed`), and the seed evaluator (`hook`).
- The *seed evaluator* `evalSeed : X → m X` is a parameter of the hybrid: a computation that stands
  for `I ↦ Π_σ(I)`. It runs in the base monad `m` of the hybrid oracles, which is any monad with a
  lift from `ProbComp`.

**Update rules.** The `P-Up` call at position `k` runs at the rule `rules k` (`hybUp` for a fresh
update, `hybUpMiss` for a cache miss).
```text
rule         fresh update on I              cache miss on I     the PRF entry sets
real          G(Π_σ(I)), I ←$ X on ⊥         by the cache-miss mode    perm
uniformSeed   G(x), x ←$ X                   by the cache-miss mode    freshSeed
uniformPair   (σ', R) ←$ S × R               (σ', R) ←$ S × R    freshSeed
oracle        G(evalSeed(I)); G(x), x ←$ X on ⊥    by the cache-miss mode    hook
given y       y                              y                   freshSeed
```
For a cache miss, the rule decides only at `uniformPair` and at `given y`. At every other rule the
cache-miss mode decides: the cache miss computes `G(Π_σ(I))` for `perm`, `G(x)` with `x ←$ X` for
`freshSeed`, and `G(evalSeed(I))` for `hook`.

**Deferred and eager hybrid.** The current state `σ` of a hybrid state (`HybState`) is an
`Option S`. The value `none` stands for a uniform state that is not drawn yet, and every
computation that reads `σ` draws it first (`drawState`): a `corr` call, an update with rule `real`,
and a cache miss that computes `G(Π_σ(I))`.
- The *eager hybrid* (`defer = false`) draws the initial state `σ₀ ←$ S` before the run, and an
  update with rule `uniformPair` stores its new state.
- The *deferred hybrid* (`defer = true`) starts from `none`, and an update with rule `uniformPair`
  stores `none` in place of its new state.

Over `ProbComp`, the two hybrids have the same output distribution (`hybExp_defer_evalDistEq`,
`Security.Deferral`).

**Hybrids.**
- The *hybrid experiment* `hybExp prp prg evalSeed defer rules b A` sets the initial state, draws
  `F ←$ (X → R)`, runs `A` on the hybrid oracles (`hybImpl`) in world `b`, and returns the output
  of `A`.
- The *hybrid* `H_j` (`hybGame prp prg j b A`) is the eager hybrid experiment in world `b` with
  the rule function `hybRule j`: rule `uniformPair` below position `j`, and rule `real` from
  `j` on.
- `hybRuleAt j ℓ` is `hybRule j` with the rule `ℓ` at position `j`. It is `hybRule j` for
  `ℓ = real` (`hybRuleAt_real`), and `hybRule (j + 1)` for `ℓ = uniformPair`
  (`hybRuleAt_uniformPair`).
- The hybrid `H_j^Π` (`hybGamePi prp prg j b A`) is the eager hybrid experiment in world `b` with
  the rule function `hybRuleAt j uniformSeed`.

**Difference from the game.** `chall-prng` of the hybrid tests its guard before it draws the
input. `chall-prng(⊥)` of the game draws the input first, and a refused call discards the draw.
`Security.FirstHybrid` relates the two orders, and proves that `H_0` has the output distribution of
`Exp_b` (`hybGame_zero_evalDistEq`).

**Main results.** This module proves only one-step facts about its definitions.
- The rule functions `hybRuleAt j ℓ` agree at every position `k ≠ j` (`hybRuleAt_of_ne`). Their
  rule at `k ≠ j` is not `oracle` and does not select the seed evaluator
  (`hybRuleAt_ne_oracle`, `hybRuleAt_entryMode_ne_oracle`). Their rule at `k < j` selects
  `freshSeed` (`hybRuleAt_entryMode_of_lt`).
- The run equations give one call of each hybrid oracle from a hybrid state `h` (`hybUnif_run`,
  `hybProcess_run`, `hybChallPrng_run`, `hybChallPrf_run`, `hybCorr_run`). A call from `h` reads
  the rule function only at the query counter of `h` (`hybImpl_run_congr_lvl`).

The reductions run these hybrid oracles: `prfRed` (`Security.Reduction.PRF`) runs the deferred
hybrid with `hybRuleAt j oracle`, and `prgRed` (`Security.Reduction.PRG`) runs the eager hybrid
with `hybRuleAt j (given y)`.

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

/-! ## Update rules, cache-miss modes and the hybrid state -/

/-- The *rule* of the `P-Up` call at a position: the way the hybrid computes the new state and
the output `(σ', R)` of a fresh update or of a cache miss at that position, and the cache-miss mode
that a PRF entry at that position sets. -/
inductive UpdateRule (S R : Type) where
  /-- An update computes `G(Π_σ(I))`, as the game does, with `I ←$ X` on `⊥`. A cache miss
  uses the current cache-miss mode. A PRF entry at this rule sets the cache-miss mode to `Π_σ`. -/
  | real
  /-- A fresh update computes `G(x)` for a uniform seed `x ←$ X`. A cache miss uses the current
  cache-miss mode. A PRF entry at this rule sets the cache-miss mode to `freshSeed`. -/
  | uniformSeed
  /-- A fresh update and a cache miss draw a uniform pair `(σ', R) ←$ S × R`. A PRF entry at this
  rule sets the cache-miss mode to `freshSeed`. -/
  | uniformPair
  /-- A fresh update computes `G(evalSeed(I))` for the seed evaluator `evalSeed`, and `G(x)` for
  `x ←$ X` on `⊥`. A cache miss uses the current cache-miss mode. A PRF entry at this rule sets the
  cache-miss mode to `evalSeed`. -/
  | oracle
  /-- A fresh update and a cache miss return the given pair `y`. A PRF entry at this rule sets the
  cache-miss mode to `freshSeed`. -/
  | given (y : S × R)

/-- The *cache-miss mode*: what a cache miss uses in place of `Π_σ` to get the seed `x`, where the
cache miss computes its pair as `G(x)`. The PRF entry sets it for all later cache misses. A cache
miss with rule `uniformPair` or `given y` does not use the cache-miss mode. -/
inductive EvalMode where
  /-- The seed is `Π_σ(I)` for the fixed PRF state `σ`. -/
  | perm
  /-- The fresh-seed cache-miss mode: the seed is a fresh uniform draw `x ←$ X` for each cache
  miss. -/
  | freshSeed
  /-- The seed is `evalSeed(I)` for the seed evaluator `evalSeed`. -/
  | hook

/-- The cache-miss mode that a PRF entry with rule `ℓ` sets: `Π_σ` for `real`, the seed evaluator
for `oracle`, and `freshSeed` for every other rule. -/
def UpdateRule.entryMode {S R : Type} : UpdateRule S R → EvalMode
  | .real => .perm
  | .oracle => .hook
  | _ => .freshSeed

/-- The state of the hybrid oracles: the game state, the query counter, the cache-miss mode and the
cache. -/
structure HybState (S X R : Type) where
  /-- The game state: the current state `σ` and the flags `corr`, `prf` and `prng`. The value
  `none` of `σ` stands for a uniform state that is not drawn yet. -/
  game : GameState (Option S) X R
  /-- The query counter: the number of counted queries so far. -/
  queryCount : ℕ
  /-- The cache-miss mode. The PRF entry sets it, and the hybrid does not read it while `prf` is not
  set. -/
  mode : EvalMode
  /-- The pairs `(σ'_I, R_I)` of the cache misses of `chall-prf`, keyed by `I`. -/
  cache : X → Option (S × R)

/-- The initial hybrid state with the current state `σ₀`: no flag is set, the query counter is 0 and
the cache is empty. -/
def HybState.init (σ₀ : Option S) : HybState S X R :=
  { game := initGameState σ₀, queryCount := 0, mode := .perm, cache := fun _ => none }

/-- The hybrid state `h` with the query counter advanced by one. -/
def HybState.tick (h : HybState S X R) : HybState S X R :=
  { h with queryCount := h.queryCount + 1 }

/-- The value of the current state `σ`: the stored value, or a uniform draw `σ ←$ S` if `σ` is
not drawn yet. -/
def drawState [SampleableType S] (σ : Option S) : ProbComp S :=
  σ.elim ($ᵗ S) pure

/-- The pair `G(x)` of an update with the seed `x`: the new state, which is drawn, and the
output. -/
def prgUp (prg : PRGScheme X (S × R)) (x : X) : Option S × R :=
  (some (prg.gen x).1, (prg.gen x).2)

variable {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]

/-- The `P-Up` call of an update with rule `ℓ` on the current state `σ` and the input `I`, where
`none` stands for `I = ⊥`. It returns the new state and the output.
- `real`: `G(Π_σ(I))`, with `σ` drawn if it is not drawn yet, and with `I ←$ X` on `⊥`.
- `uniformSeed`: `G(x)` for `x ←$ X`.
- `uniformPair`: `(σ', R) ←$ S × R`. The deferred hybrid returns `none` in place of `σ'`.
- `oracle`: `G(evalSeed(I))` for the seed evaluator `evalSeed`, and `G(x)` for `x ←$ X` on `⊥`. The
  update on `⊥` does not call the hook.
- `given y`: `y`. -/
def hybUp [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → m X) (defer : Bool)
    (ℓ : UpdateRule S R) (σ : Option S) (i : Option X) : m (Option S × R) :=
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
    | some x => prgUp prg <$> evalSeed x
  | .given y => pure (some y.1, y.2)

/-- The `P-Up` call of a cache miss of `chall-prf(I)` with rule `ℓ`, with the cache-miss mode
`mode`, on the fixed PRF state `σ`. It returns the pair and the fixed PRF state.
- `uniformPair`: `(σ', R) ←$ S × R`, for every cache-miss mode.
- `given y`: `y`, for every cache-miss mode.
- At every other rule the cache-miss mode decides:
  - `perm`: `G(Π_σ(I))`, with `σ` drawn and returned if it is not drawn yet.
  - `freshSeed`: `G(x)` for `x ←$ X`.
  - `hook`: `G(evalSeed(I))` for the seed evaluator `evalSeed`. -/
def hybUpMiss [SampleableType S] [SampleableType X] [SampleableType R]
    (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → m X) (ℓ : UpdateRule S R)
    (mode : EvalMode) (σ : Option S) (i : X) : m ((S × R) × Option S) :=
  match ℓ, mode with
  | .uniformPair, _ =>
    monadLift ((fun p => (p, σ)) <$> ($ᵗ (S × R) : ProbComp (S × R)))
  | .given y, _ => pure (y, σ)
  | _, .perm => monadLift ((fun s => (prg.gen (prp.perm s i), some s)) <$> drawState σ)
  | _, .freshSeed => monadLift ((fun x => (prg.gen x, σ)) <$> ($ᵗ X : ProbComp X))
  | _, .hook => (fun x => (prg.gen x, σ)) <$> evalSeed i

variable [SampleableType S] [SampleableType X] [SampleableType R]

/-! ## Hybrid oracles -/

/-- The uniform-randomness oracle of the hybrid: the uniform query lifted into `m`, which keeps
the state. -/
def hybUnif : QueryImpl unifSpec (StateT (HybState S X R) m) :=
  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget m).liftTarget _

/-- `process(I)` of the hybrid. It ticks the query counter and refuses if `prf`. Otherwise it runs
the update with rule `rules k` for the query counter position `k` if the update is fresh, and with
rule `real` if not. It stores the new state, and clears `corr` if `I = ⊥`. -/
def hybProcess (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → m X) (defer : Bool)
    (rules : ℕ → UpdateRule S R) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.prf then pure (none, h.tick) else do
      let ℓ := if i.isSome && h.game.corr then .real else rules h.queryCount
      let p ← hybUp prp prg evalSeed defer ℓ h.game.σ i
      pure (some p.2,
        { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })

/-- `chall-prng(I)` of the hybrid. It tests its guard before it draws the input: it ticks the
queryCount and refuses if `I ≠ ⊥ ∧ corr` or `prf`. Otherwise it runs the update with rule `rules k`
for the queryCount position `k`, stores the new state, clears `corr` and sets `prng`. World 1
replaces the output with a uniform draw. -/
def hybChallPrng (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → m X)
    (defer : Bool)
    (rules : ℕ → UpdateRule S R) (b : Bool) :
    QueryImpl (Option X →ₒ Option R) (StateT (HybState S X R) m) :=
  fun i h =>
    if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else do
      let p ← hybUp prp prg evalSeed defer (rules h.queryCount) h.game.σ i
      let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
      pure (some r,
        { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })

/-- `chall-prf(I)` of the hybrid. It ticks the query counter and refuses if `corr` or `prng`.
Otherwise it sets `prf`, and the PRF entry at the query counter position `k` sets the cache-miss
mode by `rules k`. A cache hit answers with the cached pair. A cache miss runs `hybUpMiss` with rule
`rules k`, caches the pair and answers with it. World 1 replaces the output of the pair with `F(I)`.
-/
def hybChallPrf (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X]
    (evalSeed : X → m X)
    (rules : ℕ → UpdateRule S R) (b : Bool) (F : X → R) :
    QueryImpl (X →ₒ Option (S × R)) (StateT (HybState S X R) m) :=
  fun i h =>
    if h.game.corr || h.game.prng then pure (none, h.tick) else
      let mode := if h.game.prf then h.mode else (rules h.queryCount).entryMode
      let h₁ : HybState S X R :=
        { h.tick with mode := mode, game := { h.game with prf := true } }
      match h.cache i with
      | some p => pure (some (p.1, if b then F i else p.2), h₁)
      | none => do
        let w ← hybUpMiss prp prg evalSeed (rules h.queryCount) mode h.game.σ i
        let h₂ : HybState S X R :=
          { h₁ with
            game := { h₁.game with σ := w.2 }
            cache := Function.update h.cache i (some w.1) }
        pure (some (w.1.1, if b then F i else w.1.2), h₂)

/-- `corr` of the hybrid. It refuses if `prf`, and otherwise draws `σ` if it is not drawn yet,
returns it and sets `corr`. It does not tick the query counter. -/
def hybCorr : QueryImpl (Unit →ₒ Option S) (StateT (HybState S X R) m) :=
  fun () h =>
    if h.game.prf then pure (none, h) else do
      let σ ← monadLift (drawState h.game.σ)
      pure (some σ, { h with game := { h.game with σ := some σ, corr := true } })

/-- The oracles of the hybrid over the base monad `m`, with the seed evaluator `evalSeed`, the rule
function `rules`, the world `b` and the function `F`. They are the deferred hybrid for
`defer = true` and the eager hybrid for `defer = false`. -/
def hybImpl (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) [DecidableEq X] (evalSeed : X → m X)
    (defer : Bool) (rules : ℕ → UpdateRule S R) (b : Bool) (F : X → R) :
    QueryImpl (pppSecuritySpec S X R) (StateT (HybState S X R) m) :=
  hybUnif (S := S) (X := X) (R := R) (m := m)
    + hybProcess prp prg evalSeed defer rules
    + hybChallPrf prp prg evalSeed rules b F
    + hybChallPrng prp prg evalSeed defer rules b
    + hybCorr (S := S) (X := X) (R := R) (m := m)

/-! ## The hybrid experiment and the hybrids `H_j` and `H_j^Π` -/

/-- The *hybrid experiment* over `ProbComp` with the seed evaluator `evalSeed`, the rule function
`rules` and the world `b`. The eager hybrid draws the initial state `σ₀ ←$ S` before the run. The
deferred hybrid starts with the state not drawn. Both draw `F ←$ (X → R)`, run the adversary on
`hybImpl` and return its output. -/
def hybExp [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (evalSeed : X → ProbComp X) (defer : Bool)
    (rules : ℕ → UpdateRule S R)
    (b : Bool) (adversary : PPPAdversary S X R) : ProbComp Bool := do
  let σ₀ : Option S ← if defer then pure none else some <$> ($ᵗ S : ProbComp S)
  let F ← $ᵗ (X → R)
  (simulateQ (hybImpl prp prg evalSeed defer rules b F) adversary).run' (HybState.init σ₀)

/-- The rule function of `H_j`: `uniformPair` below `j`, `real` from `j` on. -/
def hybRule (j : ℕ) : ℕ → UpdateRule S R :=
  fun k => if k < j then .uniformPair else .real

/-- The rule function `hybRule j` with the rule `ℓ` at position `j`. -/
def hybRuleAt (j : ℕ) (ℓ : UpdateRule S R) : ℕ → UpdateRule S R :=
  Function.update (hybRule j) j ℓ

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybRuleAt j real` is the rule function of `H_j`. -/
theorem hybRuleAt_real (j : ℕ) : (hybRuleAt j .real : ℕ → UpdateRule S R) = hybRule j :=
  Function.update_eq_self_iff.2 (by simp only [hybRule, lt_irrefl, ↓reduceIte])

omit [SampleableType S] [SampleableType R] in
/-- Let `j` be a position. Then `hybRuleAt j uniformPair` is the rule function of `H_{j+1}`. -/
theorem hybRuleAt_uniformPair (j : ℕ) :
    (hybRuleAt j .uniformPair : ℕ → UpdateRule S R) = hybRule (j + 1) := by
  funext k
  by_cases hk : k = j
  · simp only [hybRuleAt, Function.update_apply, hybRule, hk, ↓reduceIte, Nat.lt_succ_self]
  · simp only [hybRuleAt, Function.update_apply, hybRule, hk, ↓reduceIte,
      Nat.lt_succ_iff_lt_or_eq, or_false]

omit [SampleableType S] [SampleableType R] in
/-- Let `k < j` be positions and `ℓ` a rule. Then a PRF entry at position `k` with the rule
function `hybRuleAt j ℓ` sets the cache-miss mode to `freshSeed`. -/
theorem hybRuleAt_entryMode_of_lt {j k : ℕ} (ℓ : UpdateRule S R) (hk : k < j) :
    (hybRuleAt j ℓ k).entryMode = .freshSeed := by
  simp only [hybRuleAt, Function.update_apply, Nat.ne_of_lt hk, ↓reduceIte, hybRule, hk,
      UpdateRule.entryMode]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ` a rule. Then a PRF entry at position `k` with the rule
function `hybRuleAt j ℓ` does not set the cache-miss mode to the seed evaluator. -/
theorem hybRuleAt_entryMode_ne_oracle (j : ℕ) {k : ℕ} (ℓ : UpdateRule S R) (hk : k ≠ j) :
    (hybRuleAt j ℓ k).entryMode ≠ .hook := by
  by_cases hlt : k < j <;>
    simp only [hybRuleAt, Function.update_apply, hk, ↓reduceIte, hybRule, hlt,
      UpdateRule.entryMode, ne_eq, reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ` a rule. Then the rule of `hybRuleAt j ℓ` at `k` is not
`oracle`. -/
theorem hybRuleAt_ne_oracle (j : ℕ) {k : ℕ} (ℓ : UpdateRule S R) (hk : k ≠ j) :
    hybRuleAt j ℓ k ≠ .oracle := by
  by_cases hlt : k < j <;>
    simp only [hybRuleAt, Function.update_apply, hk, ↓reduceIte, hybRule, hlt, ne_eq,
        reduceCtorEq, not_false_eq_true]

omit [SampleableType S] [SampleableType R] in
/-- Let `k ≠ j` be positions and `ℓ₁`, `ℓ₂` rules. Then `hybRuleAt j ℓ₁` and `hybRuleAt j ℓ₂`
have the same rule at `k`. -/
theorem hybRuleAt_of_ne (j : ℕ) {k : ℕ} (ℓ₁ ℓ₂ : UpdateRule S R) (hk : k ≠ j) :
    hybRuleAt j ℓ₁ k = hybRuleAt j ℓ₂ k := by
  simp only [hybRuleAt, Function.update_apply, hk, ↓reduceIte]

/-- The *hybrid* `H_j` in world `b`: the eager hybrid experiment with the rule function
`hybRule j`. Its seed evaluator is `pure`. No rule of `hybRule j` is `oracle`, and the hybrid
never calls the hook. -/
def hybGame [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybRule j) b adversary

/-- The hybrid `H_j^Π` in world `b`: the eager hybrid experiment with the rule function
`hybRuleAt j uniformSeed`. It differs from `H_j` and from `H_{j+1}` only in the rule at position
`j`, which is `real` in `H_j` and `uniformPair` in `H_{j+1}`. Its seed evaluator is `pure`. -/
def hybGamePi [DecidableEq X] [SampleableType (X → R)] (prp : PRPScheme S X)
    (prg : PRGScheme X (S × R)) (j : ℕ) (b : Bool) (adversary : PPPAdversary S X R) :
    ProbComp Bool :=
  hybExp prp prg pure false (hybRuleAt j .uniformSeed) b adversary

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

variable [DecidableEq X] (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) (evalSeed : X → m X)
  (defer : Bool) (rules : ℕ → UpdateRule S R)

omit [DecidableEq X] [SampleableType S] [SampleableType X] [SampleableType R] in
/-- Let `m` be a lawful monad and `h` a hybrid state. Then the uniform oracle of the hybrid answers
the query `n` from `h` with a uniform value and keeps `h`. -/
theorem hybUnif_run [LawfulMonad m] (n : ℕ) (h : HybState S X R) :
    (hybUnif n : StateT (HybState S X R) m _).run h =
      (fun a => (a, h)) <$> monadLift (QueryImpl.ofLift unifSpec ProbComp n) :=
  QueryImpl.liftTarget_apply_run _ n h

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `process(I)` from `h` ticks the query counter and refuses if
`prf`. Otherwise it runs the update with rule `real` if `I ≠ ⊥ ∧ corr`, and with rule `rules k` for
the query counter `k` of `h` if not. -/
theorem hybProcess_run (i : Option X) (h : HybState S X R) :
    (hybProcess prp prg evalSeed defer rules i).run h =
      if h.game.prf then pure (none, h.tick) else (do
        let ℓ := if i.isSome && h.game.corr then .real else rules h.queryCount
        let p ← hybUp prp prg evalSeed defer ℓ h.game.σ i
        pure (some p.2,
          { h.tick with game := { h.game with σ := p.1, corr := i.isSome && h.game.corr } })) :=
  rfl

omit [DecidableEq X] in
/-- Let `h` be a hybrid state. Then `chall-prng(I)` from `h` ticks the query counter and refuses if
`I ≠ ⊥ ∧ corr` or `prf`. Otherwise it runs the update with rule `rules k` for the query counter `k`
of `h`, and world 1 replaces the output with a uniform draw. -/
theorem hybChallPrng_run (b : Bool) (i : Option X) (h : HybState S X R) :
    (hybChallPrng prp prg evalSeed defer rules b i).run h =
      if (i.isSome && h.game.corr) || h.game.prf then pure (none, h.tick) else (do
        let p ← hybUp prp prg evalSeed defer (rules h.queryCount) h.game.σ i
        let r ← if b then monadLift ($ᵗ R : ProbComp R) else pure p.2
        pure (some r,
          { h.tick with game := { h.game with σ := p.1, corr := false, prng := true } })) :=
  rfl

/-- Let `h` be a hybrid state. Then `chall-prf(I)` from `h` ticks the query counter and refuses if
`corr` or `prng`. Otherwise it sets `prf`, and it sets the cache-miss mode if `prf` is not set in
`h`. On a cache hit `(σ', r)` it answers `(σ', r)` in world 0 and `(σ', F(I))` in world 1. On a
cache miss it runs `hybUpMiss`, caches its pair `(σ', r)`, and answers `(σ', r)` in world 0 and
`(σ', F(I))` in world 1. -/
theorem hybChallPrf_run (b : Bool) (F : X → R) (i : X) (h : HybState S X R) :
    (hybChallPrf prp prg evalSeed rules b F i).run h =
      if h.game.corr || h.game.prng then pure (none, h.tick) else
        let mode := if h.game.prf then h.mode else (rules h.queryCount).entryMode
        let h₁ : HybState S X R :=
          { h.tick with mode := mode, game := { h.game with prf := true } }
        match h.cache i with
        | some p => pure (some (p.1, if b then F i else p.2), h₁)
        | none => (do
          let w ← hybUpMiss prp prg evalSeed (rules h.queryCount) mode h.game.σ i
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

/-- Let `h` be a hybrid state, and let the rule functions `rules₁` and `rules₂` have the same rule
at the query counter of `h`. Then every query `t` has the same run from `h` in the hybrid with
`rules₁` and in the hybrid with `rules₂`. -/
theorem hybImpl_run_congr_lvl {rules₁ rules₂ : ℕ → UpdateRule S R} (b : Bool) (F : X → R)
    (t : (pppSecuritySpec S X R).Domain) (h : HybState S X R)
    (hl : rules₁ h.queryCount = rules₂ h.queryCount) :
    (hybImpl prp prg evalSeed defer rules₁ b F t).run h =
    (hybImpl prp prg evalSeed defer rules₂ b F t).run h := by
  rcases t with ((((n | i) | i) | i) | u)
  · rfl
  · change hybProcess prp prg evalSeed defer rules₁ i h = hybProcess prp prg evalSeed
      defer rules₂ i h
    simp only [hybProcess, hl]
  · change hybChallPrf prp prg evalSeed rules₁ b F i h = hybChallPrf prp prg evalSeed rules₂ b F i h
    simp only [hybChallPrf, hl]
  · change hybChallPrng prp prg evalSeed defer rules₁ b i h = hybChallPrng prp prg evalSeed defer
      rules₂ b i h
    simp only [hybChallPrng, hl]
  · rfl

end Run

end PRFPRNGScheme
