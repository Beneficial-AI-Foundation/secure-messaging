import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import ToVCVio.CryptoFoundations.PRP
import ToVCVio.CryptoFoundations.PRPSwitching

/-! # Blueprint chapter: Pseudorandom Permutations -/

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

#doc (Manual) "Pseudorandom Permutations" =>

*References:*

- {Informal.citet BS23}[] — the block cipher security definition (Section 4.1, Attack Game 4.1).
- {Informal.citet BR06}[] — the PRP/PRF switching lemma.
- {Informal.citet NIST_GCM}[] — the block cipher as a prerequisite of GCM (§5.1).

:::group "prp"
Pseudorandom permutation (PRP).
:::

:::defTitle "prp" "Pseudorandom permutation - PRP scheme and advantage"
:::

:::::::definition "prp" (parent := "prp") (lean := "BlockCipher, PRPScheme, PRPScheme.prpAdvantage") (tags := "gh-240") (uses := "prf")
Adapted from {Informal.citet BS23}[], Section 4.1, Attack Game 4.1, with an arbitrary
$`\mathsf{keygen}` instead of a uniform key.

A block cipher on a key space $`\K` and a block space $`\mathcal X` is a pair of
maps $`\mathsf{perm}, \mathsf{perm}^{-1} : \K \times \mathcal X \to \mathcal X` such that

$$`\forall k \in \K,\ \forall x \in \mathcal X:\quad
  \mathsf{perm}^{-1}(k, \mathsf{perm}(k, x)) = x
  \;\wedge\; \mathsf{perm}(k, \mathsf{perm}^{-1}(k, x)) = x.`

A PRP scheme is a block cipher together with a key generation algorithm
$`\mathsf{keygen}() \to k \in \K`. Denote by $`\adv^{\O}` an adversary with oracle access to
$`\O : \mathcal X \to \mathcal X` that returns a bit, as for a {bpref "prf"}[PRF] with domain
and range $`\mathcal X`. For a finite $`\mathcal X`, the PRP advantage of a PRP scheme
$`\textsf{PRP}` against $`\adv` is

$$`\mathsf{Adv}^{\textsf{prp}}_{\textsf{PRP}}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{real}}{\textsf{PRP}}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{ideal}}{\textsf{PRP}}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below, where $`\mathsf{Perm}(\mathcal X)` is the set of permutations
of $`\mathcal X`. In the real experiment, the oracle answers a query $`x` with
$`\mathsf{perm}(k, x)`, where $`k` is the key that $`\mathsf{keygen}` returns. In the ideal
experiment, the oracle answers with $`\pi(x)`, where $`\pi` is a uniformly random permutation
in $`\mathsf{Perm}(\mathcal X)`.

:::leanPillCaption "block cipher"
:::

```anchor BlockCipher (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
structure BlockCipher (K X : Type) where
  /-- The forward cipher function `CIPHₖ`. -/
  perm : K → X → X
  /-- The inverse cipher function `CIPHₖ⁻¹`. -/
  invPerm : K → X → X
  /-- `perm k` and `invPerm k` are mutually inverse for every key `k`. -/
  correct : ∀ k x, invPerm k (perm k x) = x ∧ perm k (invPerm k x) = x
```

:::leanPillCaption "PRP scheme"
:::

```anchor PRPScheme (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
structure PRPScheme (K X : Type) extends BlockCipher K X where
  /-- Randomized key generation. -/
  keygen : ProbComp K
```

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prp}\\text{-}\\textsf{real}}{\\textsf{PRP}}(\\adv)" (kind := "compact")
$`\begin{array}{l}
k \sample \mathsf{keygen}(); \\
b' \gets \adv^{\mathsf{perm}(k, \cdot)}; \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\Exp{\\textsf{prp}\\text{-}\\textsf{ideal}}{\\textsf{PRP}}(\\adv)" (kind := "compact")
$`\begin{array}{l}
\pi \sample \mathsf{Perm}(\mathcal X); \\
b' \gets \adv^{\pi(\cdot)}; \\
\Return b'
\end{array}`
:::::
::::::

:::leanPillCaption "PRP advantage"
:::

```anchor prpAdvantage (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
noncomputable def prpAdvantage [SampleableType (Equiv.Perm X)]
    (prp : PRPScheme K X) (adversary : PRPAdversary X) : ℝ≥0∞ :=
  𝒟[prpRealExp prp adversary].boolDist 𝒟[prpIdealExp adversary]
```

:::::::

:::defTitle "prp_switching" "PRP/PRF switching"
:::

:::::::theorem "prp_switching" (parent := "prp") (lean := "PRPScheme.collisionProb, PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb, PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_birthday") (uses := "prp, prf")
Adapted from {Informal.citet BR06}[], Lemma 1.

Let $`P` be a {bpref "prp"}[PRP scheme] on a finite nonempty block space $`\mathcal X` with
$`N = |\mathcal X|`, and let $`\mathcal B` be an adversary with oracle access to a function
$`\mathcal X \to \mathcal X`. Let $`\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)` be the
{bpref "prf"}[PRF advantage] of $`\mathcal B` against $`P` without $`\mathsf{perm}^{-1}`.

The collision experiment below runs $`\mathcal B` with the oracle $`\mathsf{RF}` of the
ideal PRF experiment for $`\mathcal D = \mathcal R = \mathcal X`. It ignores the output of
$`\mathcal B` and returns 1 if two distinct inputs have the same answer in $`T`.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{coll}}{\\mathcal X}(\\mathcal B)" (kind := "compact")
$`\begin{array}{l}
T \gets \emptyset; \\
\mathcal B^{\mathsf{RF}}; \\
\Return \exists\, x \ne x' :\; T[x] = T[x'] \ne \bot
\end{array}`
:::::
::::::

Then:

1. Collision form. The PRF advantage and the PRP advantage of $`\mathcal B` satisfy
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \Pr\bigl[\Exp{\textsf{coll}}{\mathcal X}(\mathcal B) = 1\bigr].`
2. Birthday form. If $`\mathcal B` makes at most $`q` queries to its oracle on every path
   of oracle answers, then
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \frac{q(q - 1)}{2N}.`
   The random coins of $`\mathcal B` do not count toward $`q`.

In Lean, `collisionProb` is the probability that the collision experiment returns 1, and
`CacheHasCollision` is VCVio's predicate for a collision in $`T`.

:::leanPillCaption "collision probability"
:::

```anchor collisionProb (project := ".") (module := ToVCVio.CryptoFoundations.PRPSwitching)
noncomputable def collisionProb (B : PRPAdversary X) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (PRFScheme.prfIdealQueryImpl (D := X) (R := X)) B).run ∅}[
    CacheHasCollision z.2]
```

:::leanPillCaption "collision form"
:::

```anchor abs_prfAdvantage_sub_prpAdvantage_le_collisionProb (project := ".") (module := ToVCVio.CryptoFoundations.PRPSwitching)
theorem abs_prfAdvantage_sub_prpAdvantage_le_collisionProb {K : Type}
    [SampleableType (Equiv.Perm X)] (prp : PRPScheme K X) (B : PRPAdversary X) :
    |(PRFScheme.prfAdvantage prp.toPRFScheme B).toReal - (prpAdvantage prp B).toReal| ≤
      (collisionProb B).toReal
```

:::leanPillCaption "birthday form"
:::

```anchor abs_prfAdvantage_sub_prpAdvantage_le_birthday (project := ".") (module := ToVCVio.CryptoFoundations.PRPSwitching)
theorem abs_prfAdvantage_sub_prpAdvantage_le_birthday {K : Type}
    [SampleableType (Equiv.Perm X)] (prp : PRPScheme K X) (B : PRPAdversary X) (n : ℕ)
    (hB : B.IsQueryBoundP (fun t => t.isRight = true) n) :
    |(PRFScheme.prfAdvantage prp.toPRFScheme B).toReal - (prpAdvantage prp B).toReal| ≤
      (n * (n - 1) : ℝ) / (2 * Fintype.card X)
```

:::::::
