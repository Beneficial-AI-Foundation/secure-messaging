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

- {Informal.citet NRS14}[] — the function family $`F` and its advantage
  $`\mathsf{Adv}^{\textsf{prf}}_F` (Section 2).

:::group "prf"
Pseudorandom function (PRF).
:::

:::defTitle "prf" "Pseudorandom function - PRF scheme and advantage"
:::

:::::::definition "prf" (parent := "prf") (lean := "PRFScheme, PRFScheme.prfAdvantage")
Adapted from {Informal.citet NRS14}[], Section 2.

A PRF scheme with key space $`\K`, domain $`\mathcal D` and finite nonempty range
$`\mathcal R` is a key generation algorithm $`\mathsf{keygen}() \to k \in \K` together with a
deterministic evaluation function $`F : \K \times \mathcal D \to \mathcal R`, which maps a
key $`k` and an input $`x` to the output $`F(k, x)`. We also write $`F` for the scheme. Denote
by $`\adv^{\O}` an adversary with oracle access to $`\O : \mathcal D \to \mathcal R` that
returns a bit. The PRF advantage of $`F` against $`\adv` is

$$`\mathsf{Adv}^{\textsf{prf}}_{F}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{real}}{F}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prf}\text{-}\textsf{ideal}}{F}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below, where $`\mathsf{Func}(\mathcal D, \mathcal R)` is the set of
functions from $`\mathcal D` to $`\mathcal R`. In the real experiment, the oracle answers a
query $`x` with $`F(k, x)`, where $`k` is the key that $`\mathsf{keygen}` returns. In the ideal
experiment, the oracle answers with $`\rho(x)`, where $`\rho` is a uniformly random function
in $`\mathsf{Func}(\mathcal D, \mathcal R)`. In Lean, the ideal experiment samples $`\rho(x)`
at the first query on $`x` and caches it.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{real}}{F}(\\adv)" (kind := "compact")
$`\begin{array}{l}
k \sample \mathsf{keygen}(); \\
b' \gets \adv^{F(k, \cdot)}; \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\Exp{\\textsf{prf}\\text{-}\\textsf{ideal}}{F}(\\adv)" (kind := "compact")
$`\begin{array}{l}
\rho \sample \mathsf{Func}(\mathcal D, \mathcal R); \\
b' \gets \adv^{\rho(\cdot)}; \\
\Return b'
\end{array}`
:::::
::::::
:::::::
