import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import VCVio.CryptoFoundations.PRG

/-! # Blueprint chapter: Pseudorandom Generators -/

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
nonempty $`\mathcal S` and $`\mathcal R`, the advantage of $`\adv` against $`G` is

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
