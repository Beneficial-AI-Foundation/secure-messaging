import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import VCVio.CryptoFoundations.PRF
import ToVCVio.CryptoFoundations.PRF

/-! # Blueprint chapter: Pseudorandom Functions -/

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

#doc (Manual) "Pseudorandom Functions" =>

*References:*

- {Informal.citet Ros26}[] — the lazy random function and the oracle form of the experiments
  (Definition 6.1.1).
- {Informal.citet BS23}[] — the PRF security definition (Section 4.4, Attack Game 4.2).

:::group "prf"
Pseudorandom function (PRF).
:::

:::defTitle "prf" "Pseudorandom function - PRF scheme and advantage"
:::

:::::::definition "prf" (parent := "prf") (lean := "PRFScheme, PRFScheme.prfAdvantage, PRFScheme.oneQuery")
A PRF scheme with key space $`\K`, domain $`\mathcal D` and range $`\mathcal R`
is a key generation algorithm $`\mathsf{keygen}() \to k \in \K` together with a
deterministic evaluation function $`F : \K \times \mathcal D \to \mathcal R`
([`PRFScheme` in VCVio](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/VCVio/CryptoFoundations/PRF.lean#L62)). We also write $`F` for the scheme.

An adversary $`\adv` is a randomized algorithm that outputs a bit. The experiments below give
$`\adv` access to an oracle $`\O` that takes an input $`x \in \mathcal D` and returns an
output in $`\mathcal R`. The experiment sets the state of $`\O` once, before $`\adv` starts.
The experiments consider two oracles:

- the *real* oracle $`\O_{\mathsf{real}}` has the state $`k` and returns $`F(k, x)`;
- the *ideal* oracle $`\O_{\mathsf{ideal}}` has the state $`T`, a table that is empty at the
  start, with $`T[x] = \bot` for an input $`x` not in $`T`. On such an input, it stores a fresh
  uniform value $`T[x] \sample \mathcal R`. It then returns $`T[x]`. For a finite nonempty
  $`\mathcal R`, $`\O_{\mathsf{ideal}}` is a uniformly random function, sampled lazily.

We write $`\adv^{\O}` for $`\adv` with oracle access to $`\O`. The PRF advantage of $`\adv`
against $`F` is

$$`\mathsf{Adv}^{\textsf{prf}}_{F}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{real}}{F}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{ideal}}{F}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{real}}{F}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
k \sample \mathsf{keygen}(); \\
b' \sample \adv^{\O_{\mathsf{real}}}; \\
\Return b'
\end{array}`

:::leanPillCaption "real experiment in VCVio"
:::

```quotedLean
-- begin shown
open PRFScheme in
def prfRealExperiment {K D R : Type} (prf : PRFScheme K D R)
    (adversary : PRFAdversary D R) : ProbComp Bool := do
  let k ← prf.keygen
  simulateQ (prfRealQueryImpl prf k) adversary
-- end shown
example : @prfRealExperiment = @PRFScheme.prfRealExperiment := rfl
```
:::::
:::::gameCell "\\O_{\\mathsf{real}}(x)" (kind := "compact") (state := "k") (open := true)
$`\begin{array}{l}
\Return F(k, x)
\end{array}`

:::leanPillCaption "real oracle in VCVio"
:::

```quotedLean
-- begin shown
open OracleSpec in
def prfRealQueryImpl {K D R : Type} (prf : PRFScheme K D R) (k : K) :
    QueryImpl (PRFScheme.PRFOracleSpec D R) ProbComp :=
  let so : QueryImpl (D →ₒ R) ProbComp := ⟨fun d => pure (prf.eval k d)⟩
  unifSpec.passthrough + so
-- end shown
example : @prfRealQueryImpl = @PRFScheme.prfRealQueryImpl := rfl
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{ideal}}{F}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
T \gets \emptyset; \\
b' \sample \adv^{\O_{\mathsf{ideal}}}; \\
\Return b'
\end{array}`

:::leanPillCaption "ideal experiment in VCVio"
:::

```quotedLean
-- begin shown
open PRFScheme in
def prfIdealExperiment {D R : Type} [DecidableEq D] [SampleableType R]
    (adversary : PRFAdversary D R) : ProbComp Bool :=
  (simulateQ (prfIdealQueryImpl (D := D) (R := R)) adversary).run' ∅
-- end shown
example : @prfIdealExperiment = @PRFScheme.prfIdealExperiment := rfl
```
:::::
:::::gameCell "\\O_{\\mathsf{ideal}}(x)" (kind := "compact") (state := "T") (tag := "prf-ideal-oracle") (open := true)
$`\begin{array}{l}
\pif\;T[x] = \bot\;\pthen \\
\quad T[x] \sample \mathcal R; \\
\Return T[x]
\end{array}`

:::leanPillCaption "lazy table in VCVio"
:::

```quotedLean
universe u v
-- begin shown
def withCaching {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι} {m : Type u → Type v}
    [Monad m] (so : QueryImpl spec m) : QueryImpl spec (StateT spec.QueryCache m) :=
  ⟨fun t => do match (← get) t with
    | Option.some u => return u
    | Option.none =>
        let u ← so t
        modifyGet fun cache => (u, cache.cacheQuery t u)⟩
-- end shown
example : @withCaching.{u, v} = @QueryImpl.withCaching.{u, v} := rfl
```
:::::
::::::

:::leanPillCaption "PRF advantage in VCVio"
:::

```quotedLean
-- begin shown
open PRFScheme in
noncomputable def prfAdvantage {K D R : Type} [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (adversary : PRFAdversary D R) : ENNReal :=
  𝒟[prf.prfRealExperiment adversary].boolDist 𝒟[prfIdealExperiment adversary]
-- end shown
example : @prfAdvantage = @PRFScheme.prfAdvantage := rfl
```

A _one-query adversary_ is given by two randomized algorithms,
$`\mathsf{context}() \to (x, \sigma)` with $`x \in \mathcal D`, and
$`\mathsf{guess}(\sigma, y) \to b'` with $`y \in \mathcal R`. It calls $`\O` once:

$$`\adv^{\O}:\quad (x, \sigma) \sample \mathsf{context}();\quad y \gets \O(x);\quad
  b' \sample \mathsf{guess}(\sigma, y);\quad \Return b'.`

:::leanPillCaption "one-query adversary"
:::

```anchor oneQuery (project := ".") (module := ToVCVio.CryptoFoundations.PRF)
def oneQuery {σ : Type} (context : ProbComp (D × σ)) (guess : σ → R → ProbComp Bool) :
    PRFAdversary D R :=
  (do
    let p ← OracleComp.liftComp context (PRFOracleSpec D R)
    let y ← functionQuery p.1
    OracleComp.liftComp (guess p.2 y) (PRFOracleSpec D R) :
      OracleComp (PRFOracleSpec D R) Bool)
```
:::::::
