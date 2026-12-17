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

- {Informal.citet BS23}[] — the block cipher security definition with an eager random
  permutation and forward queries only (Section 4.1, Attack Game 4.1).
- {Informal.citet Ros26}[] — the oracle form of the experiments (Definition 7.1.2).
- {Informal.citet BR06}[] — the PRP/PRF switching lemma.
- {Informal.citet NIST_GCM}[] — the block cipher as a prerequisite of GCM (§5.1).

:::group "prp"
Pseudorandom permutation (PRP).
:::

:::defTitle "prp" "Pseudorandom permutation - PRP scheme and advantage"
:::

:::::::definition "prp" (parent := "prp") (lean := "BlockCipher, PRPScheme, PRPScheme.prpAdvantage") (tags := "gh-240") (uses := "prf")
A block cipher on a key space $`\K` and a block space $`\mathcal X` is a pair of
maps $`\mathsf{perm}, \mathsf{perm}^{-1} : \K \times \mathcal X \to \mathcal X` such that

$$`\forall k \in \K,\ \forall x \in \mathcal X:\quad
  \mathsf{perm}^{-1}(k, \mathsf{perm}(k, x)) = x
  \;\wedge\; \mathsf{perm}(k, \mathsf{perm}^{-1}(k, x)) = x.`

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

A PRP scheme is a block cipher together with a key generation algorithm
$`\mathsf{keygen}() \to k \in \K`.

:::leanPillCaption "PRP scheme"
:::

```anchor PRPScheme (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
structure PRPScheme (K X : Type) extends BlockCipher K X where
  /-- Randomized key generation. -/
  keygen : ProbComp K
```

An adversary $`\adv` is a randomized algorithm that outputs a bit. The experiments below give
$`\adv` access to an oracle $`\O` that takes an input $`x \in \mathcal X` and returns an
output in $`\mathcal X`. The experiment sets the state of $`\O` once, before $`\adv` starts.
The experiments consider two oracles:

- the *real* oracle $`\O_{\mathsf{real}}` has the state $`k` and returns
  $`\mathsf{perm}(k, x)`;
- the *ideal* oracle $`\O_{\mathsf{ideal}}` has the state $`\pi`, a uniformly random element
  of the set $`\mathsf{Perm}(\mathcal X)` of permutations of $`\mathcal X`. It returns
  $`\pi(x)`.

Both oracles answer forward queries only: $`\adv` cannot query $`\mathsf{perm}^{-1}`.
We write $`\adv^{\O}` for $`\adv` with oracle access to $`\O`. For a finite
$`\mathcal X`, the PRP advantage of a PRP scheme $`\textsf{PRP}` against $`\adv` is

$$`\mathsf{Adv}^{\textsf{prp}}_{\textsf{PRP}}(\adv)
  = \Bigl|\, \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{real}}{\textsf{PRP}}(\adv) = 1\bigr]
  - \Pr\bigl[\Exp{\textsf{prp}\text{-}\textsf{ideal}}{\textsf{PRP}}(\adv) = 1\bigr] \,\Bigr|`

for the experiments below.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prp}\\text{-}\\textsf{real}}{\\textsf{PRP}}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
k \sample \mathsf{keygen}(); \\
b' \sample \adv^{\O_{\mathsf{real}}}; \\
\Return b'
\end{array}`

:::leanPillCaption "real experiment"
:::

```anchor prpRealExp_eq (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
theorem prpRealExp_eq (prp : PRPScheme K X) (adversary : PRPAdversary X) :
    prpRealExp prp adversary =
      (do let k ← prp.keygen; simulateQ (prpQueryImpl (prp.perm k)) adversary)
```
:::::
:::::gameCell "\\O_{\\mathsf{real}}(x)" (kind := "compact") (state := "k") (open := true)
$`\begin{array}{l}
\Return \mathsf{perm}(k, x)
\end{array}`
:::::
::::::

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{prp}\\text{-}\\textsf{ideal}}{\\textsf{PRP}}(\\adv)" (kind := "compact") (open := true)
$`\begin{array}{l}
\pi \sample \mathsf{Perm}(\mathcal X); \\
b' \sample \adv^{\O_{\mathsf{ideal}}}; \\
\Return b'
\end{array}`

:::leanPillCaption "ideal experiment"
:::

```anchor prpIdealExp (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
def prpIdealExp [SampleableType (Equiv.Perm X)] (adversary : PRPAdversary X) :
    ProbComp Bool := do
  let π ← $ᵗ (Equiv.Perm X)
  simulateQ (prpQueryImpl fun x => π x) adversary
```
:::::
:::::gameCell "\\O_{\\mathsf{ideal}}(x)" (kind := "compact") (state := "\\pi") (open := true)
$`\begin{array}{l}
\Return \pi(x)
\end{array}`

:::leanPillCaption "permutation oracle"
:::

```anchor oraclePerm (project := ".") (module := ToVCVio.CryptoFoundations.PRP)
def oraclePerm (g : X → X) : QueryImpl (X →ₒ X) ProbComp :=
  fun x => pure (g x)
```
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
$`N = |\mathcal X|`, and let $`\mathcal B` be an adversary with oracle access to an oracle that
takes an input in $`\mathcal X` and returns an output in $`\mathcal X`. Let $`\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)` be the
{bpref "prf"}[PRF advantage] of $`\mathcal B` against the {bpref "prf"}[PRF scheme]
$`(P.\mathsf{keygen}, P.\mathsf{perm})`.

The collision experiment below runs $`\mathcal B` once with the oracle
{cellref "prf-ideal-oracle"}[$`\O_{\mathsf{ideal}}`] of the ideal PRF experiment for
$`\mathcal D = \mathcal R = \mathcal X` (copied next to the experiment), starting from an
empty table $`T`. It ignores the
output of $`\mathcal B` and returns 1 if the final table $`T` gives the same answer to two
distinct inputs.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{coll}}{\\mathcal X}(\\mathcal B)" (kind := "compact") (open := true)
$`\begin{array}{l}
T \gets \emptyset; \\
\_ \sample \mathcal B^{\O_{\mathsf{ideal}}}; \\
\Return \exists\, x \ne x' :\; T[x] = T[x'] \ne \bot
\end{array}`

:::leanPillCaption "collision in VCVio"
:::

```quotedLean
universe u
-- begin shown
open OracleSpec in
def CacheHasCollision {ι : Type u} {spec : OracleSpec.{u, u} ι} (cache : QueryCache spec) :
    Prop :=
  ∃ (t₁ t₂ : spec.Domain) (u₁ : spec.Range t₁) (u₂ : spec.Range t₂),
    t₁ ≠ t₂ ∧ cache t₁ = some u₁ ∧ cache t₂ = some u₂ ∧ HEq u₁ u₂
-- end shown
example : @CacheHasCollision.{u} = @OracleComp.CacheHasCollision.{u} := rfl
```
:::::
:::::gameCell "\\O_{\\mathsf{ideal}}(x)" (kind := "compact") (state := "T") (open := true)
$`\begin{array}{l}
\pif\;T[x] = \bot\;\pthen \\
\quad T[x] \sample \mathcal X; \\
\Return T[x]
\end{array}`
:::::
::::::

Then:

1. Collision form. The PRF advantage and the PRP advantage of $`\mathcal B` satisfy
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \Pr\bigl[\Exp{\textsf{coll}}{\mathcal X}(\mathcal B) = 1\bigr].`
2. Birthday form. Let $`q \in \mathbb N`. If $`\mathcal B` makes at most $`q` queries to
   its oracle for every choice of the internal randomness of $`\mathcal B` and every
   sequence of oracle answers, then
   $$`\bigl|\mathsf{Adv}^{\textsf{prf}}_{P}(\mathcal B)
     - \mathsf{Adv}^{\textsf{prp}}_{P}(\mathcal B)\bigr|
     \le \frac{q(q - 1)}{2N}.`
   $`q` counts every call of the oracle, repeated calls included.

In Lean, `collisionProb` is the probability that the collision experiment returns 1.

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
