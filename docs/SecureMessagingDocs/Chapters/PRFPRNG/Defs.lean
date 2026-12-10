import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.PRFPRNGAdversary
import SecureMessaging.PRFPRNG.Defs

/-! # Blueprint chapter: PRF-PRNG Definitions -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "PRF-PRNG Definitions" =>

:::group "prf_prng"
Pseudorandom Function-Generator (PRF-PRNG).
:::

:::defTitle "prf_prng_scheme" "PRF-PRNG scheme"
:::

::::definition "prf_prng_scheme" (parent := "prf_prng") (lean := "PRFPRNGScheme") (tags := "gh-188")
Adapted from {Informal.citet ACD19}[], Definition 16.

A PRF-PRNG with key space $`\mathcal K`, state space $`\Sigma`, input space $`\mathcal I` and
output space $`\mathcal R` is a pair $`P = (\mathsf{P\text{-}Init}, \mathsf{P\text{-}Up})` of
deterministic algorithms:

- $`\mathsf{P\text{-}Init} : \mathcal K \to \Sigma` takes a key $`k` and outputs the
  initial state $`\sigma`.
- $`\mathsf{P\text{-}Up} : \Sigma \times \mathcal I \to \Sigma \times \mathcal R` takes a
  state $`\sigma` and an input $`I`, and outputs the next state $`\sigma'` and an output
  $`R`.

:::leanPillCaption "PRF-PRNG scheme"
:::

```anchor PRFPRNGScheme (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
structure PRFPRNGScheme (K Sigma I R : Type) where
  /-- Initialize the scheme state from a key. -/
  init : K → Sigma
  /-- Update the state on an input, producing a new state and an output. -/
  up : Sigma → I → Sigma × R
```
::::

:::defTitle "prf_prng_security" "PRF-PRNG security"
:::

:::::::definition "prf_prng_security" (parent := "prf_prng") (lean := "PRFPRNGScheme.GameState, PRFPRNGScheme.pppExp, PRFPRNGScheme.pppSecurityImpl, PRFPRNGScheme.pppAdvantage") (tags := "gh-189") (uses := "prf_prng_scheme")
Adapted from {Informal.citet ACD19}[], Figure 7 and Definition 17.

::::::gameGrid
:::::gameCell "\\textsf{Game state and notation}" (kind := "scheme-notation")
The game state consists of:

- $`\sigma`: the current state of the PRF-PRNG $`P = (\mathsf{P\text{-}Init}, \mathsf{P\text{-}Up})`.
- $`\mathsf{corr}`: whether $`\sigma` is corrupted.
- $`\mathsf{prf}`, $`\mathsf{prng}`: whether a PRF or a PRNG challenge was answered. The
  two modes exclude each other.

The game also has a uniform function $`F : \mathcal I \to \mathcal R` and a challenge bit
$`b`. An input $`\bot` asks the game to sample a uniform input.

In the oracles, $`\req\varphi` means: if $`\varphi` is false, the oracle returns
$`\bot` and the game state does not change.

:::leanPillCaption "Game state"
:::

```anchor GameState (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
structure GameState (Sigma I R : Type) where
  /-- Current state `σ`. -/
  σ : Sigma
  /-- Whether `σ` is corrupted. Set by `corr`, cleared by `sam-if-nec(⊥)`. -/
  corr : Bool
  /-- Whether `chall-prf` answered a query. -/
  prf : Bool
  /-- Whether `chall-prng` answered a query. -/
  prng : Bool
```
:::::

:::::gameCell "\\textsf{Deviations}" (kind := "scheme-notation")
As printed, Figure 7 of {Informal.citet ACD19}[] omits two guards, and every scheme then
has advantage $`1 - 1/|\mathcal R|`. Two corrections add them, marked by boxes in
pseudocode:

- $`\mathsf{corr}` sets $`\mathsf{corr} \gets \mathsf{true}`. As printed, no oracle sets
  this flag, and $`\req\neg\mathsf{corr}` never fails. After $`\mathsf{corr}` reveals
  $`\sigma`, the adversary computes the real answer to $`\mathsf{chall\text{-}prng}(I)`.
- $`\mathsf{process}` requires $`\neg\mathsf{prf}`. §4.3.1 describes PRF mode as evaluating
  the current state without updating it, but as printed, $`\mathsf{process}` stays available
  after $`\mathsf{chall\text{-}prf}`. Attack: $`\mathsf{chall\text{-}prf}(I)` returns the
  real next state $`\sigma'`, $`\mathsf{process}(I)` moves the game to $`\sigma'`, and the
  adversary computes the real answer to $`\mathsf{chall\text{-}prf}(I_2)` itself.

Instead of one game with a hidden bit $`b`, the Lean definition runs a real experiment
($`b = 0`) and an ideal experiment ($`b = 1`). The advantage is the gap between the two,
which equals the advantage $`2 \cdot |\Pr[b' = b] - 1/2|` of {Informal.citet ACD19}[], §2.1.
:::::
::::::

:::leanPillCaption "specification for oracle types"
:::

```anchor pppSecuritySpec (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def pppSecuritySpec (Sigma I R : Type) :=
  unifSpec + (Option I →ₒ Option R) + (I →ₒ Option (Sigma × R))
    + (Option I →ₒ Option R) + (Unit →ₒ Option Sigma)
```

::::::gameGrid
:::::gameCell "\\mathsf{sam\\text{-}if\\text{-}nec}(I)" (kind := "compact")
$`\begin{array}{l}
\pif\;I = \bot\;\pthen \\
\quad I \sample \mathcal I; \\
\quad \mathsf{corr} \gets \mathsf{false}; \\
\Return I
\end{array}`

```anchor sampleIfNecessary (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def sampleIfNecessary [SampleableType I] (i : Option I) :
    StateT (GameState Sigma I R) ProbComp I :=
  match i with
  | some i => pure i
  | none => do
    let i ← ($ᵗ I : ProbComp I)
    modify fun s => { s with corr := false }
    return i
```
:::::

:::::gameCell "\\mathsf{process}(I)" (kind := "compact")
$`\begin{array}{l}
\boxed{\req\neg\mathsf{prf};} \\
I \gets \mathsf{sam\text{-}if\text{-}nec}(I); \\
(\sigma, R) \gets \mathsf{P\text{-}Up}(\sigma, I); \\
\Return R
\end{array}`

```anchor oracleProcess (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def oracleProcess [SampleableType I] (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (Option I →ₒ Option R) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    if (← get).prf then return none
    let i ← sampleIfNecessary i
    let s ← get
    let (σ, r) := ppp.up s.σ i
    set ({ s with σ } : GameState Sigma I R)
    return some r
```
:::::

:::::gameCell "\\mathsf{chall\\text{-}prng}(I)" (kind := "compact")
$`\begin{array}{l}
I \gets \mathsf{sam\text{-}if\text{-}nec}(I); \\
\req\neg\mathsf{corr} \wedge \neg\mathsf{prf}; \\
\mathsf{prng} \gets \mathsf{true}; \\
(\sigma, R) \gets \mathsf{P\text{-}Up}(\sigma, I); \\
\pif\;b = 1\;\pthen \\
\quad R \sample \mathcal R; \\
\Return R
\end{array}`

```anchor oracleChallPrng (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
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
```
:::::

:::::gameCell "\\mathsf{chall\\text{-}prf}(I)" (kind := "compact")
$`\begin{array}{l}
\req\neg\mathsf{corr} \wedge \neg\mathsf{prng}; \\
\mathsf{prf} \gets \mathsf{true}; \\
(\sigma', R) \gets \mathsf{P\text{-}Up}(\sigma, I); \\
\pif\;b = 1\;\pthen \\
\quad R \gets F(I); \\
\Return (\sigma', R)
\end{array}`

```anchor oracleChallPrf (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def oracleChallPrf (b : Bool) (F : I → R)
    (ppp : PRFPRNGScheme K Sigma I R) :
    QueryImpl (I →ₒ Option (Sigma × R)) (StateT (GameState Sigma I R) ProbComp) :=
  fun i => do
    let s ← get
    if s.corr || s.prng then return none
    let (σ', r) := ppp.up s.σ i
    set ({ s with prf := true } : GameState Sigma I R)
    return some (σ', if b then F i else r)
```
:::::

:::::gameCell "\\mathsf{corr}" (kind := "compact")
$`\begin{array}{l}
\req\neg\mathsf{prf}; \\
\boxed{\mathsf{corr} \gets \mathsf{true};} \\
\Return \sigma
\end{array}`

```anchor oracleCorr (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def oracleCorr (Sigma I R : Type) :
    QueryImpl (Unit →ₒ Option Sigma) (StateT (GameState Sigma I R) ProbComp) :=
  fun () => do
    let s ← get
    if s.prf then return none
    set ({ s with corr := true } : GameState Sigma I R)
    return some s.σ
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\textsf{Example run of this game}" (kind := "scheme")
Each oracle call has a solid arrow for the adversary's query and a dashed arrow for the
oracle's reply. An X marks a query that the game refuses, and the reply is then $`\bot`.
Black arrows carry the state $`\sigma`. The notes on the right give the effect of each call
on the game state. After $`\mathsf{process}(\bot)` heals the state, the adversary enters
PRF mode: every $`\mathsf{chall\text{-}prf}` query evaluates the same $`\sigma`, which no
oracle can then update or reveal.

:::prfprngAdversaryIllustration
:::
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Exp}^{\\textsf{ppp}}_{P, b}(\\mathcal A)" (kind := "game")
$`\begin{array}{l}
k \sample \mathcal K;\quad \sigma \gets \mathsf{P\text{-}Init}(k); \\
\mathsf{corr}, \mathsf{prng}, \mathsf{prf} \gets \mathsf{false}; \\
F \sample (\mathcal I \to \mathcal R); \\
b' \gets \mathcal A^{\mathcal O}; \\
\Return b'
\end{array}`

:::leanPillCaption "Security experiment"
:::

```anchor pppExp (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
def pppExp [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)] (b : Bool)
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) :
    ProbComp Bool := do
  let k ← $ᵗ K
  let F ← $ᵗ (I → R)
  (simulateQ (pppSecurityImpl b F ppp) adversary).run' (initGameState (ppp.init k))
```

The advantage of $`\mathcal A` is
$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A) = \left|\Pr[\mathsf{Exp}^{\textsf{ppp}}_{P, 0}(\mathcal A) = 1] - \Pr[\mathsf{Exp}^{\textsf{ppp}}_{P, 1}(\mathcal A) = 1]\right|`.

:::leanPillCaption "Advantage"
:::

```anchor pppAdvantage (project := ".") (module := SecureMessaging.PRFPRNG.Defs)
noncomputable def pppAdvantage [SampleableType K] [SampleableType I] [SampleableType R]
    [SampleableType (I → R)]
    (ppp : PRFPRNGScheme K Sigma I R) (adversary : PPPAdversary Sigma I R) : ℝ :=
  |(Pr{let x ← pppRealExp ppp adversary}[x = true]).toReal -
    (Pr{let x ← pppIdealExp ppp adversary}[x = true]).toReal|
```
:::::
::::::
:::::::
