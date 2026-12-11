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

- {Informal.citet BR06}[] — the PRP/PRF switching lemma.
- {Informal.citet NIST_GCM}[] — the block cipher as a prerequisite of GCM (§5.1).

:::group "prp"
Pseudorandom permutation (PRP).
:::

:::defTitle "prp" "Pseudorandom permutation - PRP scheme and advantage"
:::

:::::::definition "prp" (parent := "prp") (lean := "BlockCipher, PRPScheme, PRPScheme.prpAdvantage") (tags := "gh-240")
A block cipher on a key space $`\K` and a block space $`\mathcal X` is a pair of
maps $`\mathsf{perm}, \mathsf{perm}^{-1} : \K \times \mathcal X \to \mathcal X`
with $`\mathsf{perm}^{-1}(k, \mathsf{perm}(k, x)) = x` and
$`\mathsf{perm}(k, \mathsf{perm}^{-1}(k, x)) = x` for all $`k` and $`x`. A PRP scheme is a
block cipher together with a key generation algorithm $`\mathsf{keygen}`. Its PRP
advantage against an adversary $`\adv` is

$$`\mathsf{Adv}^{\textsf{prp}}_{\textsf{PRP}}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{real}}{\textsf{PRP}}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{ideal}}{\textsf{PRP}}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below, where $`\mathsf{Perm}(\mathcal X)` is the set of permutations
of $`\mathcal X`.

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
k \sample \mathsf{keygen}; \\
b' \gets \adv^{\mathsf{perm}\ k}; \\
\Return b'
\end{array}`
:::::
:::::gameCell "\\Exp{\\textsf{prp}\\text{-}\\textsf{ideal}}{\\textsf{PRP}}(\\adv)" (kind := "compact")
$`\begin{array}{l}
\pi \sample \mathsf{Perm}(\mathcal X); \\
b' \gets \adv^{\pi}; \\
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

::::theorem "prp_switching" (parent := "prp") (lean := "PRPScheme.collisionProb, PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_collisionProb, PRPScheme.abs_prfAdvantage_sub_prpAdvantage_le_birthday") (uses := "prp, prf")
Adapted from {Informal.citet BR06}[], Lemma 1.

Let $`P` be a PRP scheme on a finite nonempty block space $`\mathcal X` of $`N` blocks, and let
$`\mathcal B` be a PRP adversary. The adversary can choose each query from the answers to the
earlier queries. Run $`\mathcal B` with a lazily sampled random function
$`\rho : \mathcal X \to \mathcal X`, as in the ideal {bpref "prf"}[PRF] experiment. Let
$`\mathsf{Coll}(\mathcal B)` be the event that two distinct inputs of $`\rho` in this run get
the same answer. Then:

1. Collision form. The {bpref "prf"}[PRF advantage] and the {bpref "prp"}[PRP advantage] of
   $`\mathcal B` satisfy
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \Pr[\mathsf{Coll}(\mathcal B)].`
2. Birthday form. If $`\mathcal B` makes at most $`q` queries to its function oracle on every
   path, then
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \frac{q(q - 1)}{2N}.`
   Queries to the uniform oracle do not count toward $`q`.

Lemma 1 of {Informal.citet BR06}[] bounds the difference of the two ideal experiments by
$`q(q - 1)/2^{n+1}`. The two advantages share their real experiment, which gives the birthday
form with $`N = 2^n`. The collision form
keeps the event itself. A caller that knows more about $`\mathcal B` can then bound it, for
example when $`\mathcal B` makes more than one query only on some paths.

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

::::
