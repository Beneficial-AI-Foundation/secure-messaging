import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.PRFPRNGUpdate
import SecureMessaging.PRFPRNG.FromPRPPRG
import SecureMessaging.PRFPRNG.FromPRPPRG.Security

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

Let $`\Pi` be a {bpref "prp"}[PRP scheme] with key space $`\mathcal S` on the block space
$`\mathcal X`. For a key $`s \in \mathcal S`, let $`\Pi_s` be the permutation of $`\mathcal X`
defined by $`x \mapsto \Pi.\mathsf{perm}(s, x)`. Let
$`G : \mathcal X \to \mathcal S \times \mathcal R` be a {bpref "prg"}[PRG].
The {bpref "prf_prng_scheme"}[PRF-PRNG] below has key space and state space $`\mathcal S`,
input space $`\mathcal X` and output space $`\mathcal R`.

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

::::theorem "prf_prng_from_prp_prg_security" (parent := "prf_prng_prf_prng_from_prp_prg") (lean := "PRFPRNGScheme.security, PRFPRNGScheme.security_of_prf, PRFPRNGScheme.prfRedAvg, PRFPRNGScheme.prgRedAvg, PRFPRNGScheme.prfRedAvg_isQueryBoundP, PRFPRNGScheme.prfRedLazy, PRFPRNGScheme.prgRedLazy") (tags := "gh-37") (uses := "prf_prng_from_prp_prg_spec, prf_prng_scheme, prf_prng_security, prp, prf, prg, prp_switching")
{Informal.citet ACD19}[], §4.3.2, proposes this construction without a proof. We prove the
following security bounds in the corrected {bpref "prf_prng_security"}[PRF-PRNG security game].

Let $`\mathcal S`, $`\mathcal X` and $`\mathcal R` be finite nonempty sets, and let
$`N = |\mathcal X|`. Let $`\Pi` be a {bpref "prp"}[PRP scheme] with key space $`\mathcal S` on
the block space $`\mathcal X`. Let $`G : \mathcal X \to \mathcal S \times \mathcal R` be a
{bpref "prg"}[PRG], and let $`P` be the {bpref "prf_prng_from_prp_prg_spec"}[PRF-PRNG from
$`\Pi` and $`G`]. Let $`\mathcal A` be an adversary in the PRF-PRNG security game of $`P`, and
let $`q \in \mathbb N`.
Assume that:

- $`\Pi.\mathsf{keygen}` returns a uniform key in $`\mathcal S`,
- $`\mathcal A` makes at most $`q` queries in total to $`\mathsf{process}`,
  $`\mathsf{chall\text{-}prng}` and $`\mathsf{chall\text{-}prf}`.

:::leanPillCaption "queries counted by q"
:::

```anchor isCountedQuery (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Hybrids)
open pppSecuritySpec in
/-- Whether a query of the PRF-PRNG game is a *counted query*: a query of `process`,
`chall-prng` or `chall-prf`, accepted or refused. Queries of the uniform oracle and of `corr`
are not counted. -/
def isCountedQuery : (pppSecuritySpec S X R).Domain → Bool
  | OProcess _ | OChallPrng _ | OChallPrf _ => true
  | OUnif _ | OCorr => false
```

Then the adversaries $`\mathcal B` against $`\Pi` and $`\mathcal P` against $`G`, constructed
from $`\mathcal A`, satisfy
$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le 2q \cdot \bigl(\mathsf{Adv}^{\textsf{prf}}_{\Pi}(\mathcal B)
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P)\bigr),`
where $`\mathsf{Adv}^{\textsf{prf}}_{\Pi}` is the {bpref "prf"}[PRF advantage] against the
{bpref "prf"}[PRF scheme] $`(\Pi.\mathsf{keygen}, \Pi.\mathsf{perm})`. With the
{bpref "prp"}[PRP advantage] of $`\Pi`, the same adversaries satisfy
$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le 2q \cdot \bigl(\mathsf{Adv}^{\textsf{prp}}_{\Pi}(\mathcal B)
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P)\bigr) + \frac{q(q - 1)}{N}.`
The term $`q(q - 1)/N` is an upper bound on
$`2q \cdot \Pr[\Exp{\textsf{coll}}{\mathcal X}(\mathcal B) = 1]`, the cost of
{bpref "prp_switching"}[PRP/PRF switching] for $`\mathcal B`.

:::leanPillCaption "security"
:::

```anchor security (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security)
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * ((prp.prpAdvantage (prfRedAvg prp prg q adversary)).toReal +
        (prg.prgAdvantage (prgRedAvg prp prg q adversary)).toReal) +
        ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
```

The adversaries $`\mathcal B` and $`\mathcal P` draw a challenge bit $`b \leftarrow \{0, 1\}` and a
position $`j \leftarrow \{0, \dots, q - 1\}`, with $`j = 0` if $`q = 0`. They run
$`\mathcal A` once against a simulation of the game with challenge bit $`b`. $`\mathcal P` reads its
challenge only at the counted query at position $`j`. Both return the bit of $`\mathcal A`,
negated if $`b = 1`. $`\mathcal B` makes at most $`q` queries to its function oracle.

:::leanPillCaption "The constructed adversary $`\\mathcal B`"
:::

```anchor prfRedAvg (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Average)
def prfRedAvg (q : ℕ) (adversary : PPPAdversary S X R) :
    OracleComp (PRFScheme.PRFOracleSpec X X) Bool :=
  drawHop q fun b j => prfRedLazy prp prg j b adversary
```

:::leanPillCaption "The constructed adversary $`\\mathcal P`"
:::

```anchor prgRedAvg (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Average)
def prgRedAvg (q : ℕ) (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => drawHop q fun b j => prgRedLazy prp prg j b adversary y
```

:::leanPillCaption "Query bound of $`\\mathcal B`"
:::

```anchor prfRedAvg_isQueryBoundP (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Average)
theorem prfRedAvg_isQueryBoundP (q : ℕ) (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    (prfRedAvg prp prg q adversary).IsQueryBoundP (fun t => t.isRight = true) q
```
::::
