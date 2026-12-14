import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import VCVio.CryptoFoundations.PRF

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

- {Informal.citet BS23}[] — the PRF security definition (Section 4.4, Attack Game 4.2).

:::group "prf"
Pseudorandom function (PRF).
:::

:::defTitle "prf" "Pseudorandom function - PRF scheme and advantage"
:::

:::::::definition "prf" (parent := "prf") (lean := "PRFScheme, PRFScheme.prfAdvantage")
Adapted from {Informal.citet BS23}[], Section 4.4, Attack Game 4.2, with an arbitrary
$`\mathsf{keygen}` instead of a uniform key.

A PRF scheme with key space $`\K`, domain $`\mathcal D` and finite nonempty range
$`\mathcal R` is a key generation algorithm $`\mathsf{keygen}() \to k \in \K` together with a
deterministic evaluation function $`F : \K \times \mathcal D \to \mathcal R`. We also write
$`F` for the scheme. Denote by $`\adv^{\O}` an adversary with oracle access to
$`\O : \mathcal D \to \mathcal R` that returns a bit. The PRF advantage of $`F` against
$`\adv` is

$$`\mathsf{Adv}^{\textsf{prf}}_{F}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{real}}{F}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{ideal}}{F}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below. In the real experiment, the oracle answers a query $`x` with
$`F(k, x)`, where $`k` is the key that $`\mathsf{keygen}` returns. In the ideal experiment, the
oracle $`\mathsf{RF}` is a uniformly random function from $`\mathcal D` to $`\mathcal R`,
sampled lazily in a table $`T` as in {Informal.citet BS23}[], Section 4.4.2, where
$`T[x] = \bot` for an input $`x` that is not in $`T`.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{real}}{F}(\\adv)" (kind := "compact-third")
$`\begin{array}{l}
k \sample \mathsf{keygen}(); \\
b' \gets \adv^{F(k, \cdot)}; \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{ideal}}{F}(\\adv)" (kind := "compact-third")
$`\begin{array}{l}
T \gets \emptyset; \\
b' \gets \adv^{\mathsf{RF}}; \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\mathsf{RF}(x)" (kind := "compact-third")
$`\begin{array}{l}
\pif\;T[x] = \bot\;\pthen \\
\quad T[x] \sample \mathcal R; \\
\Return T[x]
\end{array}`
:::::
::::::
:::::::
