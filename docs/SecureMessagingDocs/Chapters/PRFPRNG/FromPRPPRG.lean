import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.PRFPRNGUpdate
import SecureMessaging.PRFPRNG.FromPRPPRG

/-! # Blueprint chapter: PRF-PRNG from PRP and PRG -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre
open Verso.Genre.Manual
open Verso.Code.External
open Informal

set_option doc.verso true

#doc (Manual) "PRF-PRNG from PRP and PRG" =>

*References:*

- {Informal.citet ACD19}[] — the construction (§4.3.2).

:::group "prf_prng_prf_prng_from_prp_prg"
PRF-PRNG from PRP and PRG.
:::

:::defTitle "prf_prng_from_prp_prg_spec" "PRF-PRNG from PRP and PRG construction"
:::

::::::definition "prf_prng_from_prp_prg_spec" (parent := "prf_prng_prf_prng_from_prp_prg") (lean := "PRFPRNGScheme.fromPRPPRG") (tags := "gh-36") (uses := "prf_prng_scheme, prp, prg")
Adapted from {Informal.citet ACD19}[], §4.3.2.

Let $`\Pi` be a {bpref "prp"}[PRP] with key space $`\mathcal S` on the block space
$`\mathcal X`, and write $`\Pi_s : \mathcal X \to \mathcal X` for its permutation under the
key $`s`. Let $`G : \mathcal X \to \mathcal S \times \mathcal R` be a {bpref "prg"}[PRG].
The {bpref "prf_prng_scheme"}[PRF-PRNG] below has key space and state space $`\mathcal S`,
input space $`\mathcal X` and output space $`\mathcal R`. The state is a key of $`\Pi`, and
$`\mathsf{P\text{-}Init}` returns the key as the first state. $`G` and
$`\mathsf{P\text{-}Up}` are deterministic.

:::::gameGrid
::::gameCell "\\mathsf{P\\text{-}Init}(k)" (kind := "compact")
$`\begin{array}{l}
\Return k
\end{array}`
::::
::::gameCell "\\mathsf{P\\text{-}Up}(s, I)" (kind := "compact")
$`\begin{array}{l}
(s', R) \gets G(\Pi_s(I)); \\
\Return (s', R)
\end{array}`
::::
:::::

:::::gameGrid
::::gameCell "\\textsf{Illustration: one update}" (kind := "scheme")
:::prfPrngUpdateIllustration
:::

The state $`s` is the key of $`\Pi`, which maps the input $`I` to $`\Pi_s(I)`. The PRG $`G`
expands $`\Pi_s(I)` into the next state $`s'` and the output $`R`. The next update uses
$`s'` as its key of $`\Pi`.
::::
:::::

:::leanPillCaption "The PRF-PRNG"
:::

```anchor fromPRPPRG (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG)
def fromPRPPRG (prp : PRPScheme S X) (prg : PRGScheme X (S × R)) :
    PRFPRNGScheme S S X R where
  init k := k
  up s I := prg.gen (prp.perm s I)
```
::::::

:::defTitle "prf_prng_from_prp_prg_security" "PRF-PRNG from PRP and PRG security"
:::

::::theorem "prf_prng_from_prp_prg_security" (parent := "prf_prng_prf_prng_from_prp_prg") (tags := "gh-37") (uses := "prf_prng_from_prp_prg_spec, prf_prng_scheme, prf_prng_security, prp, prg")
$`\todo`

:::leanPill "missing"
:::
::::
