import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import VCVio.CryptoFoundations.PRG
import ToVCVio.CryptoFoundations.PRG

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre Manual
open Informal
open Verso.Genre.Manual.InlineLean
open Verso.Code.External

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "Pseudorandom Generators" =>

*References:*

- {Informal.citet BS23}[] — the PRG security definition (Section 3.1, Attack Game 3.1).
- {Informal.citet ACD19}[] — the PRG $`G : \W \to \W \times \K` of the FS-AEAD
  construction (Section 4.2.2).

:::group "prg"
Pseudorandom generator (PRG).
:::

:::defTitle "prg" "Pseudorandom generator - PRG scheme and advantage"
:::

:::::::definition "prg" (parent := "prg") (lean := "PRGScheme, PRGScheme.prgAdvantage")
A PRG with seed space $`\mathcal S` and output space $`\mathcal R` is a deterministic map
$`G : \mathcal S \to \mathcal R` ([`PRGScheme` in VCVio](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/VCVio/CryptoFoundations/PRG.lean#L44)). A distinguisher $`\adv` is a
randomized algorithm that gets one value in $`\mathcal R` and outputs a bit. For finite
nonempty $`\mathcal S` and $`\mathcal R`, the advantage of $`G` against $`\adv` is

$$`\mathsf{Adv}^{\textsf{prg}}_{G}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prg}\text{-}\textsf{real}}{G}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prg}\text{-}\textsf{ideal}}{G}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prg}\\text{-}\\textsf{real}}{G}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
s \sample \mathcal S; \\
b' \sample \adv(G(s)); \\
\Return b'
\end{array}`

:::leanPillCaption "real experiment in VCVio"
:::

```quotedLean
-- begin shown
open PRGScheme in
def prgRealExperiment {S R : Type} [SampleableType S] (prg : PRGScheme S R)
    (adversary : PRGAdversary R) : ProbComp Bool := do
  let s ← $ᵗ S
  adversary (prg.gen s)
-- end shown
example : @prgRealExperiment = @PRGScheme.prgRealExperiment := rfl
```
:::::
:::::gameCell "\\Exp{\\textsf{prg}\\text{-}\\textsf{ideal}}{G}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
r \sample \mathcal R; \\
b' \sample \adv(r); \\
\Return b'
\end{array}`

:::leanPillCaption "ideal experiment in VCVio"
:::

```quotedLean
-- begin shown
open PRGScheme in
def prgIdealExperiment {R : Type} [SampleableType R] (adversary : PRGAdversary R) :
    ProbComp Bool := do
  let r ← $ᵗ R
  adversary r
-- end shown
example : @prgIdealExperiment = @PRGScheme.prgIdealExperiment := rfl
```
:::::
::::::

:::leanPillCaption "PRG advantage in VCVio"
:::

```quotedLean
-- begin shown
open PRGScheme in
noncomputable def prgAdvantage {S R : Type} [SampleableType S] [SampleableType R]
    (prg : PRGScheme S R) (adversary : PRGAdversary R) : ENNReal :=
  𝒟[prg.prgRealExperiment adversary].boolDist 𝒟[prgIdealExperiment adversary]
-- end shown
example : @prgAdvantage = @PRGScheme.prgAdvantage := rfl
```
:::::::

:::defTitle "kdf_context_game" "Key derivation with an adversarially chosen label"
:::

:::::::definition "kdf_context_game" (parent := "prg") (lean := "PRGScheme.kdfExp, PRGScheme.KDFContextAdversary, PRGScheme.kdfContextExp, PRGScheme.kdfAdvantage") (uses := "prg")
A *key-derivation function* with key space $`\mathcal K` and output space $`\mathcal R` is a
deterministic map $`F:\mathcal K\times\mathbb N\to\mathcal R`. The second argument of $`F` is
the _label_.

A _distinguisher_ $`\adv` consists of a state space $`\Sigma` and two randomized
algorithms:

- $`\adv.\mathsf{context}()\to(\ell,\sigma)` chooses a label $`\ell\in\mathbb N` and a
  state $`\sigma\in\Sigma`;
- $`\adv.\mathsf{guess}(\sigma,y)\to b` gets the state $`\sigma` and a value
  $`y\in\mathcal R`, and outputs a bit $`b`.

:::leanPillCaption "distinguisher"
:::

```anchor KDFContextAdversary (project := ".") (module := ToVCVio.CryptoFoundations.PRG)
structure KDFContextAdversary (R : Type) where
  /-- The information kept between choosing the label and guessing. -/
  State : Type
  /-- Choose the label and the kept information. -/
  context : ProbComp (ℕ × State)
  /-- Guess from the kept information and the value received. -/
  guess : State → R → ProbComp Bool
```

For finite nonempty $`\mathcal K` and $`\mathcal R`, the advantage of $`\adv` against $`F`
is

$$`\Adv{\mathsf{KDF}}{F}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{kdf}\text{-}\textsf{real}}{F}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{kdf}\text{-}\textsf{ideal}}{F}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{kdf}\\text{-}\\textsf{real}}{F}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
(\ell,\sigma) \sample \adv.\mathsf{context}(); \\
u \sample \mathcal K; \\
b' \sample \adv.\mathsf{guess}(\sigma, F(u,\ell)); \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\Exp{\\textsf{kdf}\\text{-}\\textsf{ideal}}{F}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
(\ell,\sigma) \sample \adv.\mathsf{context}(); \\
y \sample \mathcal R; \\
b' \sample \adv.\mathsf{guess}(\sigma, y); \\
\Return b'
\end{array}`
:::::
::::::

:::leanPillCaption "real and ideal experiments"
:::

```anchor kdfContextExp (project := ".") (module := ToVCVio.CryptoFoundations.PRG)
def kdfContextExp {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R]
    (adv : KDFContextAdversary R) (real : Bool) : ProbComp Bool := do
  let (ℓ, st) ← adv.context
  kdfExp kdf ℓ (adv.guess st) real
```

:::leanPillCaption "advantage"
:::

```anchor kdfAdvantage (project := ".") (module := ToVCVio.CryptoFoundations.PRG)
noncomputable def kdfAdvantage {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R] (adv : KDFContextAdversary R) : ℝ :=
  (𝒟[kdfContextExp kdf adv true].boolDist 𝒟[kdfContextExp kdf adv false]).toReal
```

After $`\adv.\mathsf{context}()` returns $`(\ell,\sigma)`, each experiment is the
{bpref "prg"}[PRG experiment] of the map $`u\mapsto F(u,\ell)` against the distinguisher
$`y\mapsto\adv.\mathsf{guess}(\sigma,y)`.

:::leanPillCaption "experiments at a fixed label"
:::

```anchor kdfExp (project := ".") (module := ToVCVio.CryptoFoundations.PRG)
def kdfExp {K R : Type} (kdf : K → ℕ → R)
    [SampleableType K] [SampleableType R]
    (ℓ : ℕ) (D : R → ProbComp Bool) (real : Bool) : ProbComp Bool :=
  if real then PRGScheme.prgRealExperiment ⟨(kdf · ℓ)⟩ D
  else PRGScheme.prgIdealExperiment D
```

:::::::
