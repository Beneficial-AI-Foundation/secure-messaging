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
$`\mathcal X`, and write $`\Pi_s(x) = \Pi.\mathsf{perm}(s, x)`. Let $`G : \mathcal X \to \mathcal S \times \mathcal R` be a {bpref "prg"}[PRG].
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

::::theorem "prf_prng_from_prp_prg_security" (parent := "prf_prng_prf_prng_from_prp_prg") (lean := "PRFPRNGScheme.security, PRFPRNGScheme.security_uniform, PRFPRNGScheme.security_of_prf, PRFPRNGScheme.security_of_prf_uniform, PRFPRNGScheme.prfRedLazy, PRFPRNGScheme.prgRedLazy") (tags := "gh-37") (uses := "prf_prng_from_prp_prg_spec, prf_prng_scheme, prf_prng_security, prp, prf, prg, prp_switching")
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

For each $`b \in \{0, 1\}` and $`0 \le j < q`, let $`\mathcal B_{b,j}` and
$`\mathcal P_{b,j}` be the adversaries constructed from $`\mathcal A` against $`\Pi` and $`G`,
respectively, as defined below.

:::leanPillCaption "PRF reduction"
:::

```anchor prfRedLazy (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Lazy)
/-- The *PRF reduction* `B_{b,j}` of the security theorems, for the world `b` and the position
`j`. It is an adversary in the PRF game for functions `X → X`: besides uniform sampling, its only
oracle is the function oracle `O : X → X`.

`B_{b,j}` runs the PRF-PRNG adversary `A` and returns the bit of `A`. Number the counted queries
of `A` from 0. `B_{b,j}` answers the oracles of `A` as the deferred hybrid in world `b` with level
`oracle` at position `j` and with `O` as the evaluator hook. The counted query at position `k`
computes, on the current state `σ`:
- A fresh update at `k < j` draws `(σ', R) ←$ S × R` and leaves the new state not drawn.
- A fresh update at `k = j` computes `G(O(I))`, and `G(x)` for `x ←$ X` if `I = ⊥`.
- A fresh update at `k > j` computes `G(Π_σ(I))`, with `I ←$ X` if `I = ⊥`. An update that is not
  fresh computes `G(Π_σ(I))` at every position.
- A cache miss at `k < j` draws `(σ', R) ←$ S × R`.
- A cache miss at `k ≥ j` computes `G(x)` for `x ←$ X` if the PRF entry is below `j`, `G(O(I))`
  if the PRF entry is at `j`, and `G(Π_σ(I))` if the PRF entry is above `j`.

Thus `B_{b,j}` queries `O` in two cases only: in a fresh update at position `j` with `I ≠ ⊥`,
and in each cache miss of a run whose PRF entry is at position `j`.

`B_{b,j}` samples the rest itself. It starts from a state that is not drawn, and it draws
`σ ←$ S` whenever `corr`, an update `G(Π_σ(I))` or a cache miss `G(Π_σ(I))` finds the state not
drawn. In world 1 it draws a uniform output for each accepted `chall-prng`. At each call
`chall-prf(I)`, accepted or refused and in both worlds, it reads `F(I)` from a lazy random
function: the first read of `I` draws `F(I) ←$ R`, and a later read returns the same value. Only
an accepted `chall-prf(I)` in world 1 outputs `F(I)`. -/
def prfRedLazy (adversary : PPPAdversary S X R) : OracleComp (PRFScheme.PRFOracleSpec X X) Bool :=
  (simulateQ lazyFwdImpl (prfRedOracle prp prg j b adversary)).run' ∅
```

:::leanPillCaption "PRG reduction"
:::

```anchor prgRedLazy (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security.Reduction.Lazy)
/-- The *PRG reduction* `P_{b,j}` of the security theorems, for the world `b` and the position
`j`. It is an adversary in the PRG game of `G : X → S × R`: it receives a challenge `y ∈ S × R`,
and it has no oracle besides uniform sampling.

On `y`, `P_{b,j}` draws the initial state `σ₀ ←$ S`, runs the PRF-PRNG adversary `A` and returns
the bit of `A`. Number the counted queries of `A` from 0. `P_{b,j}` answers the oracles of `A` as
the eager hybrid in world `b` with level `given y` at position `j`. The counted query at position
`k` computes, on the current state `σ`:
- A fresh update or a cache miss at `k < j` draws `(σ', R) ←$ S × R`.
- A fresh update or a cache miss at `k = j` returns the challenge `y`.
- A fresh update at `k > j` computes `G(Π_σ(I))`, with `I ←$ X` if `I = ⊥`. An update that is not
  fresh computes `G(Π_σ(I))` at every position.
- A cache miss at `k > j` computes `G(x)` for `x ←$ X` if the PRF entry is at `j` or below, and
  `G(Π_σ(I))` if the PRF entry is above `j`.

Thus only the counted query at position `j` reads the challenge `y`.

`P_{b,j}` samples the rest itself. In world 1 it draws a uniform output for each accepted
`chall-prng`. At each call `chall-prf(I)`, accepted or refused and in both worlds, it reads `F(I)`
from a lazy random function: the first read of `I` draws `F(I) ←$ R`, and a later read returns
the same value. Only an accepted `chall-prf(I)` in world 1 outputs `F(I)`. -/
def prgRedLazy (adversary : PPPAdversary S X R) : PRGScheme.PRGAdversary (S × R) :=
  fun y => do
    let σ₀ ← $ᵗ S
    (simulateQ (X →ₒ R).romImpl (prgRedOracle prp prg j b adversary y σ₀)).run' ∅
```

Then the following bounds hold.

*PRF form.* Let $`\mathsf{Adv}^{\textsf{prf}}_{\Pi}` be the {bpref "prf"}[PRF advantage] against
the {bpref "prf"}[PRF scheme] $`(\Pi.\mathsf{keygen}, \Pi.\mathsf{perm})`. Then
$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le \sum_{b \in \{0, 1\}} \sum_{j = 0}^{q - 1}
  \bigl(\mathsf{Adv}^{\textsf{prf}}_{\Pi}(\mathcal B_{b,j})
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P_{b,j})\bigr).`

:::leanPillCaption "PRF form"
:::

```anchor security_of_prf (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security)
theorem security_of_prf (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal)
```

*PRP form.* By {bpref "prp_switching"}[PRP/PRF switching] applied to the PRF form,
$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le \sum_{b \in \{0, 1\}} \sum_{j = 0}^{q - 1}
  \bigl(\mathsf{Adv}^{\textsf{prp}}_{\Pi}(\mathcal B_{b,j})
  + \mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P_{b,j})\bigr)
  + \frac{q(q - 1)}{N}.`

:::leanPillCaption "PRP form"
:::

```anchor security (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security)
theorem security (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      ∑ b : Bool, ∑ j ∈ Finset.range q,
        ((prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal +
          (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal) +
        ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
```

*Uniform PRP form.* If
$`\mathsf{Adv}^{\textsf{prp}}_{\Pi}(\mathcal B_{b,j}) \le \varepsilon_{\textsf{prp}}` and
$`\mathsf{Adv}^{\textsf{prg}}_{G}(\mathcal P_{b,j}) \le \varepsilon_{\textsf{prg}}` for every
$`b` and every $`j < q`, then
$$`\mathsf{Adv}^{\textsf{ppp}}_P(\mathcal A)
  \le 2q \cdot (\varepsilon_{\textsf{prp}} + \varepsilon_{\textsf{prg}}) + \frac{q(q - 1)}{N}.`

:::leanPillCaption "Uniform PRP form"
:::

```anchor security_uniform (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security)
theorem security_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q)
    (εprp εprg : ℝ)
    (hprp : ∀ b, ∀ j < q, (prp.prpAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprp)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤
      2 * q * (εprp + εprg) + ((q * (q - 1) : ℕ) : ℝ) / Fintype.card X
```

*Uniform PRF form.* With
$`\mathsf{Adv}^{\textsf{prf}}_{\Pi}(\mathcal B_{b,j}) \le \varepsilon_{\textsf{prf}}` in place of
the bound on the PRP advantage, the bound is
$`2q \cdot (\varepsilon_{\textsf{prf}} + \varepsilon_{\textsf{prg}})`.

:::leanPillCaption "Uniform PRF form"
:::

```anchor security_of_prf_uniform (project := ".") (module := SecureMessaging.PRFPRNG.FromPRPPRG.Security)
theorem security_of_prf_uniform (hkey : prp.keygen =ᵈ ($ᵗ S : ProbComp S)) (q : ℕ)
    (adversary : PPPAdversary S X R)
    (hq : adversary.IsQueryBoundP (fun t => isCountedQuery (S := S) (R := R) t = true) q)
    (εprf εprg : ℝ)
    (hprf : ∀ b, ∀ j < q,
      (prp.toPRFScheme.prfAdvantage (prfRedLazy prp prg j b adversary)).toReal ≤ εprf)
    (hprg : ∀ b, ∀ j < q, (prg.prgAdvantage (prgRedLazy prp prg j b adversary)).toReal ≤ εprg) :
    pppAdvantage (fromPRPPRG prp prg) adversary ≤ 2 * q * (εprf + εprg)
```

::::
