import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.PRFPRNGUpdate
import SecureMessaging.PRFPRNG.FromPRPPRG
import SecureMessaging.PRFPRNG.Security.SecurityOfPRP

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

Let $`\Pi` be a {bpref "prp"}[PRP] with key space $`\mathcal S` on the block space $`\mathcal X`,
and let $`G : \mathcal X \to \mathcal S \times \mathcal R` be a {bpref "prg"}[PRG]. Let $`P` be the
{bpref "prf_prng_from_prp_prg_spec"}[PRF-PRNG from $`\Pi` and $`G`], and let $`\mathcal A` be an
adversary in the {bpref "prf_prng_security"}[PRF-PRNG security game] of $`P`. The theorems
below count attempts. An attempt is a call of $`\mathsf{process}`, $`\mathsf{chall\text{-}prng}`
or $`\mathsf{chall\text{-}prf}`, accepted or refused. Calls of $`\mathsf{corr}` and of the
uniform oracle are not attempts.

:::defTitle "prf_prng_from_prp_prg_security_of_prf" "PRF-PRNG from PRP and PRG security with a PRF assumption"
:::

::::theorem "prf_prng_from_prp_prg_security_of_prf" (parent := "prf_prng_prf_prng_from_prp_prg") (lean := "PRFPRNGScheme.security_of_prf, PRFPRNGScheme.security_of_prf_uniform, PRFPRNGScheme.prfRedLazy, PRFPRNGScheme.prgRedLazy") (tags := "gh-37") (uses := "prf_prng_from_prp_prg_spec, prf_prng_security, prp, prf, prg")
Let $`\Pi`, $`G`, $`P` and $`\mathcal A` be as above. Assume that:

- the key generation of $`\Pi` has the distribution of $`k \sample \mathcal S`,
- $`\mathcal A` makes at most $`q` attempts on every path.

Then there are {bpref "prf"}[PRF] adversaries $`\mathcal B_{b,j}` against $`\Pi` and PRG
adversaries $`\mathcal P_{b,j}` against $`G`, built from $`\mathcal A`, such that

$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le \sum_{b \in \{0, 1\}} \sum_{j = 0}^{q - 1}
  \bigl(\mathsf{Adv}^{\textsf{prf}}_{\Pi}(\mathcal B_{b,j})
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P_{b,j})\bigr).`

In this bound, $`\mathsf{Adv}^{\textsf{prf}}_{\Pi}` is the PRF advantage of the keyed function
$`(s, x) \mapsto \Pi_s(x)`. The game draws a random function $`F : \mathcal X \to \mathcal R` at
the start. The reductions $`\mathcal B_{b,j}` and $`\mathcal P_{b,j}` instead draw
$`F(I) \sample \mathcal R` at the first use of $`I`. If each PRF term is at most
$`\varepsilon_{\textsf{prf}}` and each PRG term at most $`\varepsilon_{\textsf{prg}}`, the bound is
$`2q \cdot (\varepsilon_{\textsf{prf}} + \varepsilon_{\textsf{prg}})`.

:::leanPillCaption "security with a PRF assumption"
:::

```anchor security_of_prf (project := ".") (module := SecureMessaging.PRFPRNG.Security.SecurityOfPRF)
theorem security_of_prf (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal)
```

::::

:::defTitle "prf_prng_from_prp_prg_security" "PRF-PRNG from PRP and PRG security"
:::

::::theorem "prf_prng_from_prp_prg_security" (parent := "prf_prng_prf_prng_from_prp_prg") (lean := "PRFPRNGScheme.security, PRFPRNGScheme.security_uniform, PRFPRNGScheme.prfRedLazy, PRFPRNGScheme.prgRedLazy") (tags := "gh-37") (uses := "prf_prng_from_prp_prg_spec, prf_prng_scheme, prf_prng_security, prp, prg, prf_prng_from_prp_prg_security_of_prf, prp_switching")
{Informal.citet ACD19}[], §4.3.2, states that $`P` is a secure PRF-PRNG and gives no proof.

Let $`\Pi`, $`G`, $`P` and $`\mathcal A` be as above, with a finite block space $`\mathcal X`.
Assume that:

- the key generation of $`\Pi` has the distribution of $`k \sample \mathcal S`,
- $`\mathcal A` makes at most $`q` attempts on every path.

Then there are PRP adversaries $`\mathcal B_{b,j}` against $`\Pi` and PRG adversaries
$`\mathcal P_{b,j}` against $`G`, built from $`\mathcal A`, such that

$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le \sum_{b \in \{0, 1\}} \sum_{j = 0}^{q - 1}
  \bigl(\mathsf{Adv}^{\textsf{prp}}_{\Pi}(\mathcal B_{b,j})
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P_{b,j})\bigr)
  + \frac{q(q - 1)}{|\mathcal X|}.`

The reductions are those of {bpref "prf_prng_from_prp_prg_security_of_prf"}[]. If each PRP term
is at most $`\varepsilon_{\textsf{prp}}` and each PRG term at most $`\varepsilon_{\textsf{prg}}`,
the bound is
$`2q \cdot (\varepsilon_{\textsf{prp}} + \varepsilon_{\textsf{prg}}) + q(q - 1)/|\mathcal X|`.

:::leanPillCaption "security theorem"
:::

```anchor security (project := ".") (module := SecureMessaging.PRFPRNG.Security.SecurityOfPRP)
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isAttempt (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) +
        ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
```

::::
