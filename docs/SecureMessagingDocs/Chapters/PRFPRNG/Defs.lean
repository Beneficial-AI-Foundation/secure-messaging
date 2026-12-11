import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.PRFPRNG.Defs

/-! # Blueprint chapter: PRF-PRNG Definitions -/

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

::::definition "prf_prng_security" (parent := "prf_prng") (tags := "gh-189") (uses := "prf_prng_scheme")
$`\todo`

:::leanPill "missing"
:::
::::
