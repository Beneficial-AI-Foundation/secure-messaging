import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.LinkedMath
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.RKEM.Defs

/-! # Blueprint chapter: RKEM Definitions -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

set_option doc.verso true
set_option pp.rawOnError true

#doc (Manual) "RKEM Definitions" =>

:::group "rkem"
Ratcheting Key Encapsulation Mechanism (RKEM).
:::

:::::::definition "rkem_scheme" (parent := "rkem") (lean := "RKEMScheme, RKEMScheme.RandLeak") (tags := "gh-176")
:::defTitle "rkem_scheme" "RKEM scheme"
{Informal.citet TR25 (index := "Def. 5.1")}[]
:::

In a *forward-secure ratcheting key encapsulation mechanism (RKEM)*, two parties $`\A` and $`\B` take turns establishing session keys.
For security parameter $`\lambda`, they sample a shared public parameter {ref "RKEMScheme.rsetup" (domain := Verso.Genre.Manual.example)}[$`\mathsf{par}\sample\mathsf{RSetup}(1^\lambda)`].

In each round, party $`P\in\{\A,\B\}` generates a *fresh key pair* consisting of a public key $`\ek_P` and a secret key $`\dk_P`.
During encapsulation, $`P` obtains the updated secret key $`\dkh{P}`. During decapsulation, the other party $`Q` obtains the matching public key $`\ekh{P}`.
The parties use $`P`’s *updated key pair* $`(\ekh{P},\dkh{P})` for the reply.

:::::cellAnchor "rkem-exchange"
::::cellAnchor "rkem-correctness-rounds"
:::cellAnchor "rkem-notation"
```linkedMath
\def\roundlabel#1{
  \textsf{Round #1}\,
  \smash{\left\{\vphantom{\begin{matrix}{}\\{}\\{}\\{}\\{}\end{matrix}}\right.}
}
\def\distlabel#1{\mathrlap{{\small\textsf{\textbf{#1}}}}\hspace{13.5em}}
\def\distrow#1#2{
  \mathrlap{\fcolorbox{699a91}{e6f7f2}{$\distlabel{#1}\displaystyle #2$}}
}

\begin{array}{rlcl}
  & \A(\mathsf{par}) && \B(\mathsf{par}) \\[.25em]
  \hline

  % Round 0 — B's initial key pair
  \rule{0pt}{2em} &&& \pcommentline{\text{Sample }\B\text{’s starting pair}} \\
  \textsf{Round 0}\,\Bigl\{
    && \xleftarrow{\widehat{\ek}_{\B,0}}
    & (\widehat{\ek}_{\B,0}, \widehat{\dk}_{\B,0})
        \sample \lean{RKEMScheme.rkeygenBUpdated}{\mathsf{RKeyGen}\text{-}\B}
                (\mathsf{par}, \mathsf{updated}) \\[.7em]

  & \distrow{Generated key pair distribution}{
      \mathsf{GenPair}_{\B}(1^\lambda) :=
      \bigl\{(\widehat{\ek}_{\B,0}, \widehat{\dk}_{\B,0}) \mid \text{round 0}\bigr\}
    } && \\[1em]

  % Round 1 — A to B
  & \pcommentline{\text{Generate }\A\text{’s fresh pair}} && \\
  & (\ekA, \dkA)
      \sample \lean{RKEMScheme.rkeygenAFresh}{\mathsf{RKeyGen}\text{-}\A}(\mathsf{par}) && \\

  \roundlabel{1}
    &  \pcommentline{\text{Encapsulate and retain }\A\text{’s updated secret key}}
    && \pcommentline{\text{Decapsulate and retain }\A\text{’s updated public key}} \\
  & (\ct_\B, K_1, \dkh{A})
      \sample \lean{RKEMScheme.rencA}{\REnc\text{-}\A}(\widehat{\ek}_{\B,0}, \dkA)
  & \xrightarrow{\ekA,\,\ct_\B}
  & (K'_1, \ekh{A})
      \sample \lean{RKEMScheme.rdecB}{\RDec\text{-}\B}(\widehat{\dk}_{\B,0}, \ct_\B, \ekA) \\
  & \textsf{output } K_1 \in \K && \textsf{output } K'_1 \in \K \\[1em]

  % Distributions from rounds 0 and 1
  & \distrow{Updated key pair distribution}{
      \mathsf{UpdPair}_{\A}(1^\lambda) :=
      \bigl\{(\ekh{A}, \dkh{A}) \mid \text{rounds 0–1}\bigr\}
    } && \\[.75em]

  & \distrow{Key agreement distribution}{
      \mathsf{KeysAgree}_{\A}(1^\lambda) :=
      \bigl\{[K_1 = K'_1] \mid \text{rounds 0–1}\bigr\}
    } && \\[.75em]

  & \distrow{Party view distribution}{
      \mathsf{View}_{\A}(1^\lambda) :=
      \bigl\{(\mathsf{par}, \ek_\A, \ekh{A}, \widehat{\ek}_{\B,0}, \ct_\B, \dkh{A}, K_1)
        \mid \text{rounds 0–1}\bigr\}
    } && \\

  % Round 2 — B to A
  \rule{0pt}{1.5em} &&& \pcommentline{\text{Generate }\B\text{’s fresh pair}} \\
  &&& (\ek_\B, \dk_\B)
        \sample \lean{RKEMScheme.rkeygenBFresh}{\mathsf{RKeyGen}\text{-}\B}(\mathsf{par}) \\

  \roundlabel{2}
    &  \pcommentline{\text{Decapsulate with }\A\text{’s updated secret key}}
    && \pcommentline{\text{Encapsulate to }\A\text{’s updated public key}} \\
  & (K'_2, \ekh{B})
      \sample \lean{RKEMScheme.rdecA}{\RDec\text{-}\A}(\dkh{A}, \ct_\A, \ek_\B)
  & \xleftarrow{\ek_\B,\,\ct_\A}
  & (\ct_\A, K_2, \dkh{B})
      \sample \lean{RKEMScheme.rencB}{\REnc\text{-}\B}(\ekh{A}, \dk_\B) \\
  & \textsf{output } K'_2 \in \K && \textsf{output } K_2 \in \K
\end{array}
```
:::

Interchanging $`\A` and $`\B` in rounds 0–1 defines $`\mathsf{GenPair}_{\A}`, $`\mathsf{UpdPair}_{\B}`, $`\mathsf{KeysAgree}_{\B}`, and $`\mathsf{View}_{\B}`.
::::
:::::

::::::gameGrid
:::::gameCell "\\textsf{Algorithms}" (kind := "scheme-algorithms") (tag := "rkem-algorithms")
The RKEM consists of the probabilistic polynomial-time algorithms

$$`\Pi_{\mathsf{RKEM}}=\bigl(\mathsf{RSetup},\;
  (\mathsf{RKeyGen}\text{-}\A,\REnc\text{-}\A,\RDec\text{-}\A),\;
  (\mathsf{RKeyGen}\text{-}\B,\REnc\text{-}\B,\RDec\text{-}\B)\bigr).`

{ref "RKEMScheme.rsetup" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RSetup}(1^\lambda)\xrightarrow{\$}\mathsf{par}`]
samples the shared public parameter at security parameter $`\lambda`. Encapsulation and decapsulation take $`\mathsf{par}` as an implicit input.
In the experiments, $`q\sample F(x)` means that one randomized call to $`F(x)` returns $`q`.

::::cellAnchor "rkem-proof-algorithms"
:::table -header
*
  * *Party $`\A`*

    {ref "RKEMScheme.rkeygenAFresh" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A(\mathsf{par})\xrightarrow{\$}(\ek_\A,\dk_\A)`].
    Generate a fresh public encapsulation key and its matching secret decapsulation key.

    {ref "RKEMScheme.rkeygenAUpdated" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A(\mathsf{par},\mathsf{updated})\xrightarrow{\$}(\ekh{A},\dkh{A})`].
    Generate both halves of an updated key pair in one call.

    {ref "RKEMScheme.rencA" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\A(\ek_\B,\dk_\A)\xrightarrow{\$}(\ct_\B,K,\dkh{A})`].
    Given $`\B`’s public key and $`\A`’s secret key, output a ciphertext for $`\B`, a session key, and $`\A`’s updated secret key.

    {ref "RKEMScheme.rdecA" (domain := Verso.Genre.Manual.example)}[$`\RDec\text{-}\A(\dk_\A,\ct_\A,\ek_\B)\xrightarrow{\$}(K,\ekh{B})`].
    Given $`\A`’s secret key, a ciphertext for $`\A`, and $`\B`’s public key, output a session key and $`\B`’s updated public key.

    {ref "RKEMScheme.RandLeak.rkeygenAFreshRleak" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par})\xrightarrow{\$}((\ek_\A,\dk_\A),r_K)`].
    Return the fresh key pair together with the generation coins {ref "RKEMScheme.RandLeak.KeygenRand" (domain := Verso.Genre.Manual.example)}[$`r_K`].

    {ref "RKEMScheme.RandLeak.rencARleak" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\A\text{-}\mathsf{rleak}(\ek_\B,\dk_\A)\xrightarrow{\$}((\ct_\B,K,\dkh{A}),r_E)`].
    Return the encapsulation output together with the encapsulation coins {ref "RKEMScheme.RandLeak.EncRand" (domain := Verso.Genre.Manual.example)}[$`r_E`].

  * *Party $`\B`*

    {ref "RKEMScheme.rkeygenBFresh" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B(\mathsf{par})\xrightarrow{\$}(\ek_\B,\dk_\B)`].
    Generate a fresh public encapsulation key and its matching secret decapsulation key.

    {ref "RKEMScheme.rkeygenBUpdated" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B(\mathsf{par},\mathsf{updated})\xrightarrow{\$}(\ekh{B},\dkh{B})`].
    Generate both halves of an updated key pair in one call.

    {ref "RKEMScheme.rencB" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\B(\ek_\A,\dk_\B)\xrightarrow{\$}(\ct_\A,K,\dkh{B})`].
    Given $`\A`’s public key and $`\B`’s secret key, output a ciphertext for $`\A`, a session key, and $`\B`’s updated secret key.

    {ref "RKEMScheme.rdecB" (domain := Verso.Genre.Manual.example)}[$`\RDec\text{-}\B(\dk_\B,\ct_\B,\ek_\A)\xrightarrow{\$}(K,\ekh{A})`].
    Given $`\B`’s secret key, a ciphertext for $`\B`, and $`\A`’s public key, output a session key and $`\A`’s updated public key.

    {ref "RKEMScheme.RandLeak.rkeygenBFreshRleak" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par})\xrightarrow{\$}((\ek_\B,\dk_\B),r_K)`].
    Return the fresh key pair together with the generation coins {ref "RKEMScheme.RandLeak.KeygenRand" (domain := Verso.Genre.Manual.example)}[$`r_K`].

    {ref "RKEMScheme.RandLeak.rencBRleak" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\B\text{-}\mathsf{rleak}(\ek_\A,\dk_\B)\xrightarrow{\$}((\ct_\A,K,\dkh{B}),r_E)`].
    Return the encapsulation output together with the encapsulation coins {ref "RKEMScheme.RandLeak.EncRand" (domain := Verso.Genre.Manual.example)}[$`r_E`].
:::
::::

:::leanPillCaption "RKEM algorithms for both parties"
:::

```anchor RKEMScheme (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RKEMScheme (m : Type → Type u) [Monad m] (Par EK DK CT K : Type) where
  /-- `RSetup(1^λ) → par`: samples the public parameter shared by both parties. -/
  rsetup : m Par
  /-- `RKeyGen-A(par) → (ekA, dkA)`: samples a fresh key pair for `A`. -/
  rkeygenAFresh : Par → m (EK × DK)
  /-- `RKeyGen-A(par, updated) → (ekA, dkA)`: samples an updated-distribution
  key pair for `A`. -/
  rkeygenAUpdated : Par → m (EK × DK)
  /-- `RKeyGen-B(par) → (ekB, dkB)`: samples a fresh key pair for `B`. -/
  rkeygenBFresh : Par → m (EK × DK)
  /-- `RKeyGen-B(par, updated) → (ekB, dkB)`: samples an updated-distribution
  key pair for `B`. -/
  rkeygenBUpdated : Par → m (EK × DK)
  /-- `REnc-A(par, ekB, dkA) → (ctB, K, dk̂A)`: encapsulates towards `B`'s
  encapsulation key using `A`'s decapsulation key, producing a ciphertext for
  `B`, the shared key, and `A`'s updated decapsulation key. -/
  rencA : Par → EK → DK → m (CT × K × DK)
  /-- `RDec-A(par, dkA, ctA, ekB) → (K, ek̂B)`: decapsulates using `A`'s
  decapsulation key and `B`'s encapsulation key, producing the shared key and
  `B`'s updated encapsulation key. Never fails. -/
  rdecA : Par → DK → CT → EK → m (K × EK)
  /-- `REnc-B(par, ekA, dkB) → (ctA, K, dk̂B)`: as `rencA`, with the roles of
  `A` and `B` swapped. -/
  rencB : Par → EK → DK → m (CT × K × DK)
  /-- `RDec-B(par, dkB, ctB, ekA) → (K, ek̂A)`: as `rdecA`, with the roles of
  `A` and `B` swapped. -/
  rdecB : Par → DK → CT → EK → m (K × EK)
```

::::cellAnchor "rkem-randomness-leakage"
:::leanPillCaption "RandLeak"
:::

```anchor RandLeak (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RandLeak (rkem : RKEMScheme m Par EK DK CT K) where
  /-- Randomness space of one fresh key generation `RKeyGen-P(par)`. -/
  KeygenRand : Type
  /-- Randomness space of one encapsulation `REnc-P`. -/
  EncRand : Type
  /-- `RKeyGen-A(par)`, also returning its coins. -/
  rkeygenAFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `RKeyGen-B(par)`, also returning its coins. -/
  rkeygenBFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `REnc-A(par, ekB, dkA)`, also returning its coins. -/
  rencARleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- `REnc-B(par, ekA, dkB)`, also returning its coins. -/
  rencBRleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- Ordinary fresh key generation for `A` is the first component of `rkeygenAFreshRleak`. -/
  rkeygenAFresh_fst : ∀ par,
    (do
      let out ← rkeygenAFreshRleak par
      pure out.1) = rkem.rkeygenAFresh par
  /-- Ordinary fresh key generation for `B` is the first component of `rkeygenBFreshRleak`. -/
  rkeygenBFresh_fst : ∀ par,
    (do
      let out ← rkeygenBFreshRleak par
      pure out.1) = rkem.rkeygenBFresh par
  /-- Ordinary encapsulation for `A` is the first component of `rencARleak`. -/
  rencA_fst : ∀ par ek dk,
    (do
      let out ← rencARleak par ek dk
      pure out.1) = rkem.rencA par ek dk
  /-- Ordinary encapsulation for `B` is the first component of `rencBRleak`. -/
  rencB_fst : ∀ par ek dk,
    (do
      let out ← rencBRleak par ek dk
      pure out.1) = rkem.rencB par ek dk
```
::::
:::::
::::::
:::::::

:::defTitle "rkem_correctness" "RKEM correctness"
:::

:::::::definition "rkem_correctness" (parent := "rkem") (lean := "RKEMScheme.correctExpA, RKEMScheme.correctExpB, RKEMScheme.correctnessErrorA, RKEMScheme.correctnessErrorB, RKEMScheme.deltaCorrectUpdatedKeys, RKEMScheme.ratchetRoundOutputA, RKEMScheme.ratchetRoundOutputB, RKEMScheme.updateKeyDistErrorA, RKEMScheme.updateKeyDistErrorB, RKEMScheme.deltaCloseUpdateKeyDist, RKEMScheme.deltaCorrect") (tags := "gh-177") (uses := "rkem_scheme")
An RKEM is $`(\delta_{\rm corr},\delta_{\rm dist})`-correct at security parameter $`\lambda` if and only if
the distributions in the {bpref "rkem_scheme"}[RKEM scheme definition] satisfy the following bounds for both parties.

*Session-key agreement.*

$$`\Pr[\mathsf{KeysAgree}_{\A}(1^\lambda)=1]\ge 1-\delta_{\rm corr}
\qquad\text{and}\qquad
\Pr[\mathsf{KeysAgree}_{\B}(1^\lambda)=1]\ge 1-\delta_{\rm corr}.`

:::cellAnchor "rkem-updated-pair-distribution"
*Statistical closeness of generated and updated key pairs.*

$$`\Delta_{\rm TV}(\mathsf{UpdPair}_{\A}(1^\lambda),\mathsf{GenPair}_{\A}(1^\lambda))\le\delta_{\rm dist}
\qquad\text{and}\qquad
\Delta_{\rm TV}(\mathsf{UpdPair}_{\B}(1^\lambda),\mathsf{GenPair}_{\B}(1^\lambda))\le\delta_{\rm dist}.`
:::

:::::gameGrid
::::gameCell "\\textsf{Statistical distance}" (tag := "rkem-statistical-distance")
For distributions $`\mu,\nu` on a discrete space $`\Omega`, their [statistical distance](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/ToMathlib/MeasureTheory/Measure/TotalVariation.lean#L58-L59) is

$$`\Delta_{\rm TV}(\mu,\nu):=\sup_{S\subseteq\Omega}
\left|\Pr_{x\sample\mu}[x\in S]-\Pr_{x\sample\nu}[x\in S]\right|.`

:::leanPillCaption "Statistical distance in VCVio"
:::

```quotedLean
example {Ω : Type*} [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω) :
    μ.statEDist ν = ⨆ S : {S : Set Ω // MeasurableSet S}, ENNReal.absDiff (μ S.1) (ν S.1) := rfl
```
::::
:::::

::::leanCompare "Key-agreement experiments and errors"
```anchor correctExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def correctExpA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  let (ctB, key, _) ← rkem.rencA par ekB dkA
  let (key', _) ← rkem.rdecB par dkB ctB ekA
  return decide (key = key')
```

```anchor correctExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def correctExpB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekA, dkA) ← rkem.rkeygenAUpdated par
  let (ctA, key, _) ← rkem.rencB par ekA dkB
  let (key', _) ← rkem.rdecA par dkA ctA ekB
  return decide (key = key')
```

```anchor correctnessErrorA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def correctnessErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.correctExpA {true}
```

```anchor correctnessErrorB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def correctnessErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.correctExpB {true}
```
::::

::::leanCompare "Updated-pair samplers and distances"
```anchor ratchetRoundOutputA (project := ".") (module := SecureMessaging.RKEM.Defs)
def ratchetRoundOutputA (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  let (ctB, _, dkAHat) ← rkem.rencA par ekB dkA
  let (_, ekAHat) ← rkem.rdecB par dkB ctB ekA
  return (ekAHat, dkAHat)
```

```anchor ratchetRoundOutputB (project := ".") (module := SecureMessaging.RKEM.Defs)
def ratchetRoundOutputB (rkem : RKEMScheme m Par EK DK CT K) : m (EK × DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekA, dkA) ← rkem.rkeygenAUpdated par
  let (ctA, _, dkBHat) ← rkem.rencB par ekA dkB
  let (_, ekBHat) ← rkem.rdecA par dkA ctA ekB
  return (ekBHat, dkBHat)
```

```anchor updateKeyDistErrorA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def updateKeyDistErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (EK × DK) := ⊤
  (runtime.evalDist rkem.ratchetRoundOutputA).statEDist
    (runtime.evalDist (do
      let par ← rkem.rsetup
      rkem.rkeygenAUpdated par))
```

```anchor updateKeyDistErrorB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def updateKeyDistErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (EK × DK) := ⊤
  (runtime.evalDist rkem.ratchetRoundOutputB).statEDist
    (runtime.evalDist (do
      let par ← rkem.rsetup
      rkem.rkeygenBUpdated par))
```
::::

::::leanCompare "Correctness bounds"
```anchor deltaCorrectUpdatedKeys (project := ".") (module := SecureMessaging.RKEM.Defs)
def deltaCorrectUpdatedKeys (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (delta : ℝ≥0∞) [DecidableEq K] : Prop :=
  rkem.correctnessErrorA runtime ≤ delta ∧ rkem.correctnessErrorB runtime ≤ delta
```

```anchor deltaCloseUpdateKeyDist (project := ".") (module := SecureMessaging.RKEM.Defs)
def deltaCloseUpdateKeyDist (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (delta : ℝ≥0∞) : Prop :=
  rkem.updateKeyDistErrorA runtime ≤ delta ∧ rkem.updateKeyDistErrorB runtime ≤ delta
```

```anchor deltaCorrect (project := ".") (module := SecureMessaging.RKEM.Defs)
def deltaCorrect (rkem : RKEMScheme m Par EK DK CT K) (runtime : ProbCompRuntime m)
    (deltaCorr : ℝ≥0∞) (deltaDist : ℝ≥0∞) [DecidableEq K] : Prop :=
  rkem.deltaCorrectUpdatedKeys runtime deltaCorr ∧ rkem.deltaCloseUpdateKeyDist runtime deltaDist
```
::::

Taking both errors negligible in $`\lambda` gives the correctness notion of
{Informal.citet TR25}[], Definition 5.3.
:::::::

:::::::definition "rkem_security" (parent := "rkem") (lean := "RKEMScheme.FSINDCPAAdversary, RKEMScheme.securityExpA, RKEMScheme.securityExpB, RKEMScheme.fsIndCpaAdvantageA, RKEMScheme.fsIndCpaAdvantageB, RKEMScheme.fsIndCpaAdvantage, RKEMScheme.FSINDCPASecure, RKEMScheme.INDCPAAdversary, RKEMScheme.indCpaAdvantageA, RKEMScheme.indCpaAdvantageB, RKEMScheme.indCpaAdvantage, RKEMScheme.INDCPASecure") (tags := "gh-178, gh-375") (uses := "rkem_scheme")
:::defTitle "rkem_security" "RKEM [FS]-IND-CPA"
{Informal.citet TR25 (index := "Def. 5.4 and following remark")}[]
:::

*Guessing experiment.* Fix a security parameter $`\lambda` and a party $`P\in\{\A,\B\}`. Write $`Q` for the other party.
Both variants sample from the {cellref "rkem-exchange"}[party view distribution] $`\mathsf{View}_P(1^\lambda)`.
The adversary guesses whether the challenge key $`K^\star` is $`P`’s session key $`K_1` ($`b=0`) or an independent uniform key ($`b=1`, the *ideal view*).
In FS-IND-CPA, the adversary also receives $`P`’s updated secret key, boxed below.

:::cellAnchor "rkem-security-experiments"
$$`\def\publicinputs{\mathsf{par},\ek_P,\widehat{\ek}_P,\widehat{\ek}_{Q,0},\ct_Q}
\begin{array}{l}
\mathsf{Exp}^{\textsf{[FS]-IND-CPA-}P}(\adv) \\[.15em]
\hline
\rule{0pt}{1.35em}\quad b\sample\bit \\
\quad (\publicinputs,\widehat{\dk}_P,K_1)\sample\mathsf{View}_P(1^\lambda) \\[.25em]
\quad \pif\ b=0\ \pthen\ K^\star\getsval K_1\ \pelse\ K^\star\sample\K \\[.25em]
\quad b'\sample\adv\bigl(\publicinputs,\boxed{\widehat{\dk}_P},K^\star\bigr) \\
\quad \Return [b'=b]
\end{array}`
:::

*Concrete security.* For each party $`P\in\{\A,\B\}`, fix an adversary $`\adv_P`.
The RKEM is $`\textsf{[FS]-IND-CPA}` secure with bound $`\varepsilon` if, for both parties,

$$`\mathsf{Adv}^{\textsf{[FS]-IND-CPA-}P}(\adv_P)
:=\left|\Pr[\mathsf{Exp}^{\textsf{[FS]-IND-CPA-}P}(\adv_P)=1]-\tfrac12\right|
\le\varepsilon.`

::::leanCompare "FS-IND-CPA"
```anchor FSINDCPAAdversary (project := ".") (module := SecureMessaging.RKEM.Defs)
abbrev FSINDCPAAdversary (Par EK DK CT K : Type) : Type :=
  (par : Par) → (ekP ekPHat ekPeerHat : EK) → (ctPeer : CT) → (dkPHat : DK) → (kb : K) →
    ProbComp Bool
```

```anchor securityExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def securityExpA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ProbComp Bool := do
  let b ← $ᵗ Bool
  let k1 ← $ᵗ K
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, k0, dkAHat) ← rkem.rencA par ekBHat dkA
  let (_, ekAHat) ← rkem.rdecB par dkBHat ctB ekA
  let b' ← adversary par ekA ekAHat ekBHat ctB dkAHat (if b then k1 else k0)
  return b == b'
```

```anchor securityExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def securityExpB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ProbComp Bool := do
  let b ← $ᵗ Bool
  let k1 ← $ᵗ K
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, k0, dkBHat) ← rkem.rencB par ekAHat dkB
  let (_, ekBHat) ← rkem.rdecA par dkAHat ctA ekB
  let b' ← adversary par ekB ekBHat ekAHat ctA dkBHat (if b then k1 else k0)
  return b == b'
```

```anchor fsIndCpaAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def fsIndCpaAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  |(Pr{let x ← rkem.securityExpA adversary}[x = true]).toReal - 1 / 2|
```

```anchor fsIndCpaAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def fsIndCpaAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  |(Pr{let x ← rkem.securityExpB adversary}[x = true]).toReal - 1 / 2|
```

```anchor fsIndCpaAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def fsIndCpaAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ℝ :=
  max (rkem.fsIndCpaAdvantageA adversaryA) (rkem.fsIndCpaAdvantageB adversaryB)
```

```anchor FSINDCPASecure (project := ".") (module := SecureMessaging.RKEM.Defs)
def FSINDCPASecure (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : FSINDCPAAdversary Par EK DK CT K) (epsilon : ℝ) [SampleableType K] :
    Prop :=
  rkem.fsIndCpaAdvantage adversaryA adversaryB ≤ epsilon
```
::::

::::leanCompare "IND-CPA"
```anchor INDCPAAdversary (project := ".") (module := SecureMessaging.RKEM.Defs)
abbrev INDCPAAdversary (Par EK CT K : Type) : Type :=
  (par : Par) → (ekP ekPHat ekPeerHat : EK) → (ctPeer : CT) → (kb : K) →
    ProbComp Bool
```

```anchor indCpaAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def indCpaAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  rkem.fsIndCpaAdvantageA fun par ekA ekAHat ekBHat ctB _dkAHat kb =>
    adversary par ekA ekAHat ekBHat ctB kb
```

```anchor indCpaAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def indCpaAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  rkem.fsIndCpaAdvantageB fun par ekB ekBHat ekAHat ctA _dkBHat kb =>
    adversary par ekB ekBHat ekAHat ctA kb
```

```anchor indCpaAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def indCpaAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : INDCPAAdversary Par EK CT K) [SampleableType K] : ℝ :=
  max (rkem.indCpaAdvantageA adversaryA) (rkem.indCpaAdvantageB adversaryB)
```

```anchor INDCPASecure (project := ".") (module := SecureMessaging.RKEM.Defs)
def INDCPASecure (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversaryA adversaryB : INDCPAAdversary Par EK CT K) (epsilon : ℝ) [SampleableType K] :
    Prop :=
  rkem.indCpaAdvantage adversaryA adversaryB ≤ epsilon
```
::::

:::::::

:::::::definition "rkem_ratchet_sim" (parent := "rkem") (lean := "RKEMScheme.RatchetSimulator, RKEMScheme.keyBaseSimDistA, RKEMScheme.keyBaseSimExpA, RKEMScheme.keyUpdSimDistA, RKEMScheme.keyUpdSimExpA, RKEMScheme.ctxtSimDistB, RKEMScheme.ctxtSimExpB, RKEMScheme.keyBaseSimAdvantageA, RKEMScheme.keyBaseSimAdvantage, RKEMScheme.keyUpdSimAdvantageA, RKEMScheme.keyUpdSimAdvantage, RKEMScheme.ctxtSimAdvantageB, RKEMScheme.ctxtSimAdvantage, RKEMScheme.RatchetSimulatable") (tags := "gh-179") (uses := "rkem_scheme")
:::defTitle "rkem_ratchet_sim" "RKEM ratchet simulatability"
{Informal.citet TR25 (index := "Def. 5.5 and Figs. 10–12")}[]
:::

:::cellAnchor "rkem-sim-views"
Fix an {bpref "rkem_scheme"}[RKEM] at security parameter $`\lambda`.
In each game, $`\adv` guesses whether its view is *real* ($`b=0`) or *simulated* ($`b=1`).
Blue highlights the steps that differ.
:::

:::leanPillCaption "RatchetSimulator"
:::

```anchor RatchetSimulator (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RatchetSimulator (rkem : RKEMScheme ProbComp Par EK DK CT K) (leak : rkem.RandLeak)
    where
  /-- Auxiliary state produced by `RSimKey-P₁` and consumed by `RSimKey-P₂`. -/
  Aux : Type
  /-- `RSimKey-A₁(par, ekA, dkA) → (ekÂ, dkÂ, aux)`: simulates `A`'s updated key pair from `A`'s
  fresh key pair. -/
  rsimKeyA1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-A₂(par, ekB̂, dkB̂, aux) → (ctB, K, K', rand₂)`: completes `A`'s round from `B`'s
  updated key pair, producing the ciphertext to `B`, `A`'s and `B`'s shared keys, and coins
  explaining `REnc-A`. -/
  rsimKeyA2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-A(par, ekÂ, ekB̂, dkB̂) → (ctB, ekA, K, K')`: simulates `A`'s ciphertext and
  fresh encapsulation key from `A`'s updated encapsulation key and `B`'s updated key pair. -/
  rsimCtxtA : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
  /-- `RSimKey-B₁`: as `rsimKeyA1`, with the roles of `A` and `B` swapped. -/
  rsimKeyB1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-B₂`: as `rsimKeyA2`, with the roles of `A` and `B` swapped. -/
  rsimKeyB2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-B`: as `rsimCtxtA`, with the roles of `A` and `B` swapped. -/
  rsimCtxtB : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
```

::::::gameGrid
:::::gameCell "\\textsf{Base-key simulatability}" (kind := "scheme-algorithms") (tag := "rkem-base-key-sim") (state := "\\mathsf{KeyBaseSim}")
$$`\begin{array}{l}
\textsf{\textbf{Real}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\A,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} \pchanged{(\ekh{A},\dkh{A})\sample\mathsf{RKeyGen}\text{-}\A(\mathsf{par},\mathsf{updated})} \\[2.25em]
\plineno{2} \Return(\ekh{A},\dkh{A})
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\A,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} \pchanged{(\ekA,\dkA)\sample\mathsf{RKeyGen}\text{-}\A(\mathsf{par})} \\[.25em]
\plineno{2} \pchanged{(\ekh{A},\dkh{A},\_)\sample\RSimKey\text{-}\A_1(\ekA,\dkA)} \\[.25em]
\plineno{3} \Return(\ekh{A},\dkh{A})
\end{array}`
$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{KeyBaseSim}\text{-}\A}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad v\sample\mathcal D^{\mathsf{KeyBaseSim}}_{\A,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},v) \\
\quad \Return [b'=b]
\end{array}`

$$`\mathsf{Adv}^{\mathsf{KeyBaseSim}\text{-}\A}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyBaseSim}\text{-}\A}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Base-key distributions"
:::

```anchor keyBaseSimDistA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyBaseSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) : ProbComp (EK × DK) :=
  if b = false then
    rkem.rkeygenAUpdated par
  else do
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ekAHat, dkAHat, _) ← sim.rsimKeyA1 par ekA dkA
    return (ekAHat, dkAHat)
```

:::leanPillCaption "Base-key experiment"
:::

```anchor keyBaseSimExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyBaseSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (adversary : KeyBaseSimAdversary Par EK DK) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.keyBaseSimDistA sim par b
  let b' ← adversary par x
  return b == b'
```

:::leanPillCaption "Base-key advantage"
:::

```anchor keyBaseSimAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyBaseSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyBaseSimAdversary Par EK DK) : ℝ :=
  |(Pr{let x ← rkem.keyBaseSimExpA sim adversary}[x = true]).toReal - 1 / 2|
```

:::leanPillCaption "Base-key advantage, maximum over both parties"
:::

```anchor keyBaseSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyBaseSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : KeyBaseSimAdversary Par EK DK) : ℝ :=
  max (rkem.keyBaseSimAdvantageA sim adversaryA) (rkem.keyBaseSimAdvantageB sim adversaryB)
```
:::::

:::::gameCell "\\textsf{Updated-key simulatability}" (kind := "scheme-algorithms") (tag := "rkem-updated-key-sim") (state := "\\mathsf{KeyUpdSim}")
$$`\begin{array}{l}
\textsf{\textbf{Real}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\A,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ek_\B,\dk_\B),\rand_0)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{B},\dkh{B},\aux_0)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B) \\[.12em]
\plineno{3} ((\ekA,\dkA),\rand_1)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{4} \pchanged{((\ct_\B,K,\dkh{A}),\rand_2)\sample\REnc\text{-}\A\text{-}\mathsf{rleak}(\ekh{B},\dkA)} \\[.25em]
\plineno{5} \pchanged{(K',\ekh{A})\sample\RDec\text{-}\B(\dkh{B},\ct_\B,\ekA)} \\[.25em]
\plineno{6} \Return\big((\ekh{B},\dkh{B}),(\ekh{A},\dkh{A}),\ct_\B,K,K', \\
\qquad\qquad \aux_0,\rand_0,\rand_1,\rand_2\big)
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\A,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ek_\B,\dk_\B),\rand_0)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{B},\dkh{B},\aux_0)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B) \\[.12em]
\plineno{3} ((\ekA,\dkA),\rand_1)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{4} \pchanged{(\ekh{A},\dkh{A},\aux_1)\sample\RSimKey\text{-}\A_1(\ekA,\dkA)} \\[.25em]
\plineno{5} \pchanged{(\ct_\B,K,K',\rand_2)\sample\RSimKey\text{-}\A_2(\ekh{B},\dkh{B},\aux_1)} \\[.25em]
\plineno{6} \Return\big((\ekh{B},\dkh{B}),(\ekh{A},\dkh{A}),\ct_\B,K,K', \\
\qquad\qquad \aux_0,\rand_0,\rand_1,\rand_2\big)
\end{array}`
$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{KeyUpdSim}\text{-}\A}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad v\sample\mathcal D^{\mathsf{KeyUpdSim}}_{\A,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},v) \\
\quad \Return [b'=b]
\end{array}`

$$`\mathsf{Adv}^{\mathsf{KeyUpdSim}\text{-}\A}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyUpdSim}\text{-}\A}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Updated-key distributions"
:::

```anchor keyUpdSimDistA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyUpdSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) := do
  let ((ekB, dkB), rand0) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux0) ← sim.rsimKeyB1 par ekB dkB
  let ((ekA, dkA), rand1) ← leak.rkeygenAFreshRleak par
  if b = false then
    let ((ctB, key, dkAHat), rand2) ← leak.rencARleak par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return ((ekBHat, dkBHat), (ekAHat, dkAHat), ctB, key, key', aux0, rand0, rand1, rand2)
  else
    let (ekAHat, dkAHat, aux1) ← sim.rsimKeyA1 par ekA dkA
    let (ctB, key, key', rand2) ← sim.rsimKeyA2 par ekBHat dkBHat aux1
    return ((ekBHat, dkBHat), (ekAHat, dkAHat), ctB, key, key', aux0, rand0, rand1, rand2)
```

:::leanPillCaption "Updated-key experiment"
:::

```anchor keyUpdSimExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyUpdSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.keyUpdSimDistA sim par b
  let b' ← adversary par x
  return b == b'
```

:::leanPillCaption "Updated-key advantage"
:::

```anchor keyUpdSimAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyUpdSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  |(Pr{let x ← rkem.keyUpdSimExpA sim adversary}[x = true]).toReal - 1 / 2|
```

:::leanPillCaption "Updated-key advantage, maximum over both parties"
:::

```anchor keyUpdSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyUpdSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB :
      KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  max (rkem.keyUpdSimAdvantageA sim adversaryA) (rkem.keyUpdSimAdvantageB sim adversaryB)
```
:::::

:::::gameCell "\\textsf{Ciphertext simulatability}" (kind := "scheme-algorithms") (tag := "rkem-ciphertext-sim") (state := "\\mathsf{CtxtSim}")
$$`\begin{array}{l}
\textsf{\textbf{Real}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\B,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ekA,\dkA),\rand)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{A},\dkh{A},\aux)\sample\RSimKey\text{-}\A_1(\ekA,\dkA) \\[.12em]
\plineno{3} \pchanged{(\ek_\B,\dk_\B)\sample\mathsf{RKeyGen}\text{-}\B(\mathsf{par})} \\[.25em]
\plineno{4} \pchanged{(\ct_\A,K,\_)\sample\REnc\text{-}\B(\ekh{A},\dk_\B)} \\[.25em]
\plineno{5} \pchanged{(K',\ekh{B})\sample\RDec\text{-}\A(\dkh{A},\ct_\A,\ek_\B)} \\[.25em]
\plineno{6} \Return\big(\aux,\rand,(\ekh{A},\dkh{A}),\ct_\A, \\
\qquad\qquad (\ek_\B,\ekh{B}),(K,K')\big)
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\B,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ekA,\dkA),\rand)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{A},\dkh{A},\aux)\sample\RSimKey\text{-}\A_1(\ekA,\dkA) \\[.12em]
\plineno{3} \pchanged{(\ekh{B},\_)\sample\mathsf{RKeyGen}\text{-}\B(\mathsf{par},\mathsf{updated})} \\[.25em]
\plineno{4} \pchanged{(\ct_\A,\ek_\B,K,K')\sample\RSimCtxt\text{-}\B(\ekh{B},\ekh{A},\dkh{A})} \\[2.25em]
\plineno{5} \Return\big(\aux,\rand,(\ekh{A},\dkh{A}),\ct_\A, \\
\qquad\qquad (\ek_\B,\ekh{B}),(K,K')\big)
\end{array}`
$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{CtxtSim}\text{-}\B}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad v\sample\mathcal D^{\mathsf{CtxtSim}}_{\B,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},v) \\
\quad \Return [b'=b]
\end{array}`

$$`\mathsf{Adv}^{\mathsf{CtxtSim}\text{-}\B}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{CtxtSim}\text{-}\B}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Ciphertext distributions"
:::

```anchor ctxtSimDistB (project := ".") (module := SecureMessaging.RKEM.Defs)
def ctxtSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekA, dkA), rand) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux) ← sim.rsimKeyA1 par ekA dkA
  if b = false then
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ctA, key, _) ← rkem.rencB par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return (aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key'))
  else
    let (ekBHat, _) ← rkem.rkeygenBUpdated par
    let (ctA, ekB, key, key') ← sim.rsimCtxtB par ekBHat ekAHat dkAHat
    return (aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key'))
```

:::leanPillCaption "Ciphertext experiment"
:::

```anchor ctxtSimExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def ctxtSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimDistB sim par b
  let b' ← adversary par x
  return b == b'
```

:::leanPillCaption "Ciphertext advantage"
:::

```anchor ctxtSimAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def ctxtSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  |(Pr{let x ← rkem.ctxtSimExpB sim adversary}[x = true]).toReal - 1 / 2|
```

:::leanPillCaption "Ciphertext advantage, maximum over both parties"
:::

```anchor ctxtSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def ctxtSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (rkem.ctxtSimAdvantageA sim adversaryA) (rkem.ctxtSimAdvantageB sim adversaryB)
```
:::::
::::::

*Concrete bound.* An RKEM is $`\varepsilon`-ratchet-simulatable if there exist simulators
such that all three bounds hold for both parties and every distinguisher $`\adv`.

:::leanPillCaption "RatchetSimulatable"
:::

```anchor RatchetSimulatable (project := ".") (module := SecureMessaging.RKEM.Defs)
def RatchetSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (ε : ℝ) : Prop :=
    ∃ (sim : rkem.RatchetSimulator leak),
    ∀ (baseA baseB : KeyBaseSimAdversary Par EK DK)
      (updA updB : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand)
      (ctxtA ctxtB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand),
    rkem.keyBaseSimAdvantage sim baseA baseB ≤ ε ∧
    rkem.keyUpdSimAdvantage sim updA updB ≤ ε ∧
    rkem.ctxtSimAdvantage sim ctxtA ctxtB ≤ ε
```
:::::::
