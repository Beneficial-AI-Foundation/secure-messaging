import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.LinkedMath
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.RKEM.Defs
import SecureMessaging.RKEM.RandLeak
import SecureMessaging.RKEM.Security.Simulation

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

:::::::::definition "rkem_scheme" (parent := "rkem") (lean := "RKEMScheme, RKEMScheme.RandLeak, RKEMScheme.genPairA, RKEMScheme.genPairB, RKEMScheme.updPairA, RKEMScheme.updPairB, RKEMScheme.keysAgreeA, RKEMScheme.keysAgreeB, RKEMScheme.viewA, RKEMScheme.viewB") (tags := "gh-176")
:::defTitle "rkem_scheme" "RKEM scheme"
{Informal.citet TR25 (index := "Def. 5.1")}[]
:::

A *forward-secure ratcheting key encapsulation mechanism (RKEM)* allows two parties $`\A` and $`\B` to take turns establishing shared keys.
For security parameter $`\lambda`, an RKEM scheme with encapsulation-key space $`\mathsf{EK}`, decapsulation-key space $`\mathsf{DK}`,
ciphertext space $`\mathsf{CT}`, and shared-key space $`\K` consists of the following probabilistic algorithms.

::::::::gameGrid
:::::::gameCell "\\textsf{Algorithms and randomness leakage}" (kind := "scheme-algorithms") (tag := "rkem-algorithms")
::::cellAnchor "rkem-proof-algorithms"
- {ref "RKEMScheme.rsetup" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RSetup}(1^\lambda)\to\mathsf{par}`]
  samples the *shared public parameter*. Encapsulation and decapsulation take $`\mathsf{par}` implicitly.
- {ref "RKEMScheme.rkeygenAFresh" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A(\mathsf{par})\to(\ek_\A,\dk_\A)`]
  samples $`\A`’s *fresh key pair*, with encapsulation key $`\ek_\A` and decapsulation key $`\dk_\A`.
- {ref "RKEMScheme.rkeygenBFresh" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B(\mathsf{par})\to(\ek_\B,\dk_\B)`]
  samples $`\B`’s *fresh key pair*.
- {ref "RKEMScheme.rkeygenAUpdated" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A(\mathsf{par},\mathsf{updated})\to(\ekh{A},\dkh{A})`]
  samples $`\A`’s *updated key pair*.
- {ref "RKEMScheme.rkeygenBUpdated" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B(\mathsf{par},\mathsf{updated})\to(\ekh{B},\dkh{B})`]
  samples $`\B`’s *updated key pair*.
- {ref "RKEMScheme.rencA" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\A(\ek_\B,\dk_\A)\to(\ct_\B,K,\dkh{A})`]
  *encapsulates* a shared key $`K\in\K` for $`\B` in a ciphertext $`\ct_\B` and updates $`\A`’s decapsulation key.
- {ref "RKEMScheme.rencB" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\B(\ek_\A,\dk_\B)\to(\ct_\A,K,\dkh{B})`]
  *encapsulates* $`K` for $`\A` and updates $`\B`’s decapsulation key.
- {ref "RKEMScheme.rdecA" (domain := Verso.Genre.Manual.example)}[$`\RDec\text{-}\A(\dk_\A,\ct_\A,\ek_\B)\to(K,\ekh{B})`]
  *decapsulates* $`\ct_\A` to recover $`K` and updates $`\B`’s encapsulation key.
- {ref "RKEMScheme.rdecB" (domain := Verso.Genre.Manual.example)}[$`\RDec\text{-}\B(\dk_\B,\ct_\B,\ek_\A)\to(K,\ekh{A})`]
  *decapsulates* $`\ct_\B` to recover $`K` and updates $`\A`’s encapsulation key.
::::

:::leanPillCaption "RKEM algorithms for both parties"
:::

```anchor RKEMScheme (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RKEMScheme (m : Type → Type u) [Monad m] (Par EK DK CT K : Type) where
  /-- `RSetup(1^λ) → par`: samples the shared public parameter. -/
  rsetup : m Par
  /-- `RKeyGen-A(par) → (ek_A, dk_A)`: samples `A`'s fresh key pair, with encapsulation key `ek_A`
  and decapsulation key `dk_A`. -/
  rkeygenAFresh : Par → m (EK × DK)
  /-- `RKeyGen-B(par) → (ek_B, dk_B)`: samples `B`'s fresh key pair. -/
  rkeygenBFresh : Par → m (EK × DK)
  /-- `RKeyGen-A(par, updated) → (ek̂_A, dk̂_A)`: samples `A`'s updated key pair. -/
  rkeygenAUpdated : Par → m (EK × DK)
  /-- `RKeyGen-B(par, updated) → (ek̂_B, dk̂_B)`: samples `B`'s updated key pair. -/
  rkeygenBUpdated : Par → m (EK × DK)
  /-- `REnc-A(ek_B, dk_A) → (ct_B, K, dk̂_A)`: encapsulates a shared key `K` for `B` and updates
  `A`'s decapsulation key. -/
  rencA : Par → EK → DK → m (CT × K × DK)
  /-- `REnc-B(ek_A, dk_B) → (ct_A, K, dk̂_B)`: encapsulates `K` for `A` and updates `B`'s
  decapsulation key. -/
  rencB : Par → EK → DK → m (CT × K × DK)
  /-- `RDec-A(dk_A, ct_A, ek_B) → (K, ek̂_B)`: decapsulates `ct_A` to recover `K` and updates
  `B`'s encapsulation key. -/
  rdecA : Par → DK → CT → EK → m (K × EK)
  /-- `RDec-B(dk_B, ct_B, ek_A) → (K, ek̂_A)`: decapsulates `ct_B` to recover `K` and updates
  `A`'s encapsulation key. -/
  rdecB : Par → DK → CT → EK → m (K × EK)
```

::::cellAnchor "rkem-randomness-leakage"
*Randomness leakage.* Fresh key generation and encapsulation admit randomness leakage variants, which return a pair $`(y,r)` consisting of the output $`y` and the random coins $`r` used to compute it.

- {ref "RKEMScheme.RandLeak.rkeygenAFreshRleak" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par})\to((\ek_\A,\dk_\A),r_K)`]
- {ref "RKEMScheme.RandLeak.rkeygenBFreshRleak" (domain := Verso.Genre.Manual.example)}[$`\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par})\to((\ek_\B,\dk_\B),r_K)`]
- {ref "RKEMScheme.RandLeak.rencARleak" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\A\text{-}\mathsf{rleak}(\ek_\B,\dk_\A)\to((\ct_\B,K,\dkh{A}),r_E)`]
- {ref "RKEMScheme.RandLeak.rencBRleak" (domain := Verso.Genre.Manual.example)}[$`\REnc\text{-}\B\text{-}\mathsf{rleak}(\ek_\A,\dk_\B)\to((\ct_\A,K,\dkh{B}),r_E)`]

*Consistency condition.* For each of these algorithms $`F` and every input $`x`,

$$`\bigl((y,r)\sample F\text{-}\mathsf{rleak}(x)\,;\ \Return y\bigr) = F(x).`

:::leanPillCaption "Randomness leakage"
:::

```anchor RandLeak (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RandLeak (rkem : RKEMScheme m Par EK DK CT K) where
  /-- Space of the coins `r_K` of a fresh key generation. -/
  KeygenRand : Type
  /-- Space of the coins `r_E` of an encapsulation. -/
  EncRand : Type
  /-- `RKeyGen-A-rleak(par) → ((ek_A, dk_A), r_K)`: `RKeyGen-A(par)`, also returning its coins. -/
  rkeygenAFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `RKeyGen-B-rleak(par) → ((ek_B, dk_B), r_K)`: `RKeyGen-B(par)`, also returning its coins. -/
  rkeygenBFreshRleak : Par → m ((EK × DK) × KeygenRand)
  /-- `REnc-A-rleak(ek_B, dk_A) → ((ct_B, K, dk̂_A), r_E)`: `REnc-A`, also returning its coins. -/
  rencARleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- `REnc-B-rleak(ek_A, dk_B) → ((ct_A, K, dk̂_B), r_E)`: `REnc-B`, also returning its coins. -/
  rencBRleak : Par → EK → DK → m ((CT × K × DK) × EncRand)
  /-- Consistency condition: `RKeyGen-A-rleak` without its coins is `RKeyGen-A`. -/
  rkeygenAFresh_fst : ∀ par,
    (do
      let out ← rkeygenAFreshRleak par
      pure out.1) = rkem.rkeygenAFresh par
  /-- Consistency condition: `RKeyGen-B-rleak` without its coins is `RKeyGen-B`. -/
  rkeygenBFresh_fst : ∀ par,
    (do
      let out ← rkeygenBFreshRleak par
      pure out.1) = rkem.rkeygenBFresh par
  /-- Consistency condition: `REnc-A-rleak` without its coins is `REnc-A`. -/
  rencA_fst : ∀ par ek dk,
    (do
      let out ← rencARleak par ek dk
      pure out.1) = rkem.rencA par ek dk
  /-- Consistency condition: `REnc-B-rleak` without its coins is `REnc-B`. -/
  rencB_fst : ∀ par ek dk,
    (do
      let out ← rencBRleak par ek dk
      pure out.1) = rkem.rencB par ek dk
```
::::
:::::::

:::::::gameCell "\\textsf{Communication diagram and key distributions}" (kind := "scheme-diagram") (tag := "rkem-exchange")
::::::cellAnchor "rkem-correctness-rounds"
:::::cellAnchor "rkem-notation"
Sample $`\mathsf{par}\sample\mathsf{RSetup}(1^\lambda)` once for all rounds.

```linkedMath
\begin{array}{rlcl}
  & \A(\mathsf{par}) && \B(\mathsf{par}) \\[.25em]
  \hline

  % Round 0 — B's initial key pair
  \rule{0pt}{2em} &&& \pcommentline{\text{Sample }\B\text{’s starting pair}} \\
  \textsf{Round 0}\,\Bigl\{
    && \xleftarrow{\widehat{\ek}_{\B,0}}
    & (\widehat{\ek}_{\B,0}, \widehat{\dk}_{\B,0})
        \sample \lean{RKEMScheme.rkeygenBUpdated}{\mathsf{RKeyGen}\text{-}\B}
                (\mathsf{par}, \mathsf{updated})
\end{array}
```

::::cellAnchor "rkem-dist-gen-pair"
```linkedMath
\lean{RKEMScheme.genPairB}{\mathsf{GenPair}_{\B}}(1^\lambda) :=
  \bigl\{(\mathsf{par}, \widehat{\ek}_{\B,0}, \widehat{\dk}_{\B,0}) \mid \text{round 0}\bigr\}
```

:::leanCompare "Generated key pair distribution"
```anchor genPairA (project := ".") (module := SecureMessaging.RKEM.Defs)
def genPairA (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × DK) := do
  let par ← rkem.rsetup
  let keys ← rkem.rkeygenAUpdated par
  return (par, keys)
```

```anchor genPairB (project := ".") (module := SecureMessaging.RKEM.Defs)
def genPairB (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × DK) := do
  let par ← rkem.rsetup
  let keys ← rkem.rkeygenBUpdated par
  return (par, keys)
```
:::
::::

```linkedMath
\def\roundlabel#1{
  \textsf{Round #1}\,
  \smash{\left\{\vphantom{\begin{matrix}{}\\{}\\{}\\{}\\{}\end{matrix}}\right.}
}
\begin{array}{rlcl}
  % Round 1 — A to B
  & \pcommentline{\text{Generate }\A\text{’s fresh pair}} && \\
  & (\ekA, \dkA)
      \sample \lean{RKEMScheme.rkeygenAFresh}{\mathsf{RKeyGen}\text{-}\A}(\mathsf{par}) && \\

  \roundlabel{1}
    &  \pcommentline{\text{Encapsulate and update }\A\text{’s decapsulation key}}
    && \pcommentline{\text{Decapsulate and update }\A\text{’s encapsulation key}} \\
  & (\ct_\B, K_1, \dkh{A})
      \sample \lean{RKEMScheme.rencA}{\REnc\text{-}\A}(\widehat{\ek}_{\B,0}, \dkA)
  & \xrightarrow{\ekA,\,\ct_\B}
  & (K'_1, \ekh{A})
      \sample \lean{RKEMScheme.rdecB}{\RDec\text{-}\B}(\widehat{\dk}_{\B,0}, \ct_\B, \ekA) \\
  & \textsf{output } K_1 \in \K && \textsf{output } K'_1 \in \K
\end{array}
```

::::cellAnchor "rkem-dist-upd-pair"
```linkedMath
\lean{RKEMScheme.updPairA}{\mathsf{UpdPair}_{\A}}(1^\lambda) :=
  \bigl\{(\mathsf{par}, \ekh{A}, \dkh{A}) \mid \text{rounds 0–1}\bigr\}
```

:::leanCompare "Updated key pair distribution"
```anchor updPairA (project := ".") (module := SecureMessaging.RKEM.Defs)
def updPairA (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × DK) := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, _, dkAHat) ← rkem.rencA par ekBHat dkA
  let (_, ekAHat) ← rkem.rdecB par dkBHat ctB ekA
  return (par, ekAHat, dkAHat)
```

```anchor updPairB (project := ".") (module := SecureMessaging.RKEM.Defs)
def updPairB (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, _, dkBHat) ← rkem.rencB par ekAHat dkB
  let (_, ekBHat) ← rkem.rdecA par dkAHat ctA ekB
  return (par, ekBHat, dkBHat)
```
:::
::::

::::cellAnchor "rkem-dist-keys-agree"
```linkedMath
\lean{RKEMScheme.keysAgreeA}{\mathsf{KeysAgree}_{\A}}(1^\lambda) :=
  \bigl\{[K_1 = K'_1] \mid \text{rounds 0–1}\bigr\}
```

:::leanCompare "Key agreement distribution"
```anchor keysAgreeA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keysAgreeA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, key, _) ← rkem.rencA par ekBHat dkA
  let (key', _) ← rkem.rdecB par dkBHat ctB ekA
  return decide (key = key')
```

```anchor keysAgreeB (project := ".") (module := SecureMessaging.RKEM.Defs)
def keysAgreeB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq K] : m Bool := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, key, _) ← rkem.rencB par ekAHat dkB
  let (key', _) ← rkem.rdecA par dkAHat ctA ekB
  return decide (key = key')
```
:::
::::

::::cellAnchor "rkem-dist-view"
```linkedMath
\lean{RKEMScheme.viewA}{\mathsf{View}_{\A}}(1^\lambda) :=
  \bigl\{(\mathsf{par}, \ek_\A, \ekh{A}, \widehat{\ek}_{\B,0}, \ct_\B, \dkh{A}, K_1)
    \mid \text{rounds 0–1}\bigr\}
```

:::leanCompare "Party view distribution"
```anchor viewA (project := ".") (module := SecureMessaging.RKEM.Defs)
def viewA (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × EK × EK × CT × DK × K) := do
  let par ← rkem.rsetup
  let (ekA, dkA) ← rkem.rkeygenAFresh par
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  let (ctB, key, dkAHat) ← rkem.rencA par ekBHat dkA
  let (_, ekAHat) ← rkem.rdecB par dkBHat ctB ekA
  return (par, ekA, ekAHat, ekBHat, ctB, dkAHat, key)
```

```anchor viewB (project := ".") (module := SecureMessaging.RKEM.Defs)
def viewB (rkem : RKEMScheme m Par EK DK CT K) : m (Par × EK × EK × EK × CT × DK × K) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBFresh par
  let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
  let (ctA, key, dkBHat) ← rkem.rencB par ekAHat dkB
  let (_, ekBHat) ← rkem.rdecA par dkAHat ctA ekB
  return (par, ekB, ekBHat, ekAHat, ctA, dkBHat, key)
```
:::
::::

```linkedMath
\def\roundlabel#1{
  \textsf{Round #1}\,
  \smash{\left\{\vphantom{\begin{matrix}{}\\{}\\{}\\{}\\{}\end{matrix}}\right.}
}
\begin{array}{rlcl}
  % Round 2 — B to A
  &&& \pcommentline{\text{Generate }\B\text{’s fresh pair}} \\
  &&& (\ek_\B, \dk_\B)
        \sample \lean{RKEMScheme.rkeygenBFresh}{\mathsf{RKeyGen}\text{-}\B}(\mathsf{par}) \\

  \roundlabel{2}
    &  \pcommentline{\text{Decapsulate with }\A\text{’s updated decapsulation key}}
    && \pcommentline{\text{Encapsulate to }\A\text{’s updated encapsulation key}} \\
  & (K'_2, \ekh{B})
      \sample \lean{RKEMScheme.rdecA}{\RDec\text{-}\A}(\dkh{A}, \ct_\A, \ek_\B)
  & \xleftarrow{\ek_\B,\,\ct_\A}
  & (\ct_\A, K_2, \dkh{B})
      \sample \lean{RKEMScheme.rencB}{\REnc\text{-}\B}(\ekh{A}, \dk_\B) \\
  & \textsf{output } K'_2 \in \K && \textsf{output } K_2 \in \K
\end{array}
```
:::::
::::::

Interchanging $`\A` and $`\B` in rounds 0–1 defines
{ref "RKEMScheme.genPairA" (domain := Verso.Genre.Manual.example)}[$`\mathsf{GenPair}_{\A}`],
{ref "RKEMScheme.updPairB" (domain := Verso.Genre.Manual.example)}[$`\mathsf{UpdPair}_{\B}`],
{ref "RKEMScheme.keysAgreeB" (domain := Verso.Genre.Manual.example)}[$`\mathsf{KeysAgree}_{\B}`], and
{ref "RKEMScheme.viewB" (domain := Verso.Genre.Manual.example)}[$`\mathsf{View}_{\B}`].
:::::::
::::::::
:::::::::

:::::::definition "rkem_correctness" (parent := "rkem") (lean := "RKEMScheme.correctnessErrorA, RKEMScheme.correctnessErrorB, RKEMScheme.deltaCorrectUpdatedKeys, RKEMScheme.updateKeyDistErrorA, RKEMScheme.updateKeyDistErrorB, RKEMScheme.deltaCloseUpdateKeyDist, RKEMScheme.deltaCorrect") (tags := "gh-177") (uses := "rkem_scheme")
:::defTitle "rkem_correctness" "RKEM correctness"
{Informal.citet TR25 (index := "Def. 5.3")}[]
:::

An RKEM is $`(\delta_{\rm corr},\delta_{\rm dist})`-correct at security parameter $`\lambda` if and only if
the distributions defined in the {cellref "rkem-exchange"}[communication diagram] from
{bpref "rkem_scheme"}[] satisfy the following bounds for both parties.

*Shared-key agreement.*

$$`\Pr[\mathsf{KeysAgree}_{\A}(1^\lambda)=1]\ge 1-\delta_{\rm corr}
\qquad\text{and}\qquad
\Pr[\mathsf{KeysAgree}_{\B}(1^\lambda)=1]\ge 1-\delta_{\rm corr}.`

:::cellAnchor "rkem-updated-pair-distribution"
*Statistical closeness of generated and updated key pairs.*
For each party $`P\in\{\A,\B\}`, the comparison between
{cellref "rkem-dist-gen-pair"}[$`\mathsf{GenPair}_P`] and
{cellref "rkem-dist-upd-pair"}[$`\mathsf{UpdPair}_P`] includes the public parameter
in the tuple $`(\mathsf{par},\widehat{\ek}_P,\widehat{\dk}_P)` because successive rounds reuse it.

$$`\Delta_{\rm TV}(\mathsf{UpdPair}_{\A}(1^\lambda),\mathsf{GenPair}_{\A}(1^\lambda))\le\delta_{\rm dist}
\qquad\text{and}\qquad
\Delta_{\rm TV}(\mathsf{UpdPair}_{\B}(1^\lambda),\mathsf{GenPair}_{\B}(1^\lambda))\le\delta_{\rm dist}.`
:::

:::::gameGrid
::::gameCell "\\textsf{Statistical distance}" (kind := "scheme-notation") (tag := "rkem-statistical-distance")
For distributions $`\mu,\nu` on a discrete space $`\Omega`, the [statistical distance](https://github.com/Verified-zkEVM/VCVio/blob/8781becff83faa559bfd1f1abf376d6e3ecd8f2d/ToMathlib/MeasureTheory/Measure/TotalVariation.lean#L58-L59) is
$`\displaystyle \Delta_{\rm TV}(\mu,\nu):=\sup_{S\subseteq\Omega}
\left|\Pr_{x\sample\mu}[x\in S]-\Pr_{x\sample\nu}[x\in S]\right|`.

:::leanPillCaption "Statistical distance in VCVio"
:::

```quotedLean
example {Ω : Type*} [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω) :
    μ.statEDist ν = ⨆ S : {S : Set Ω // MeasurableSet S}, ENNReal.absDiff (μ S.1) (ν S.1) := rfl
```
::::
:::::

::::leanCompare "Shared-key agreement error"
```anchor correctnessErrorA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def correctnessErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.keysAgreeA {true}
```

```anchor correctnessErrorB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def correctnessErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) [DecidableEq K] : ℝ≥0∞ :=
  1 - runtime.evalDist rkem.keysAgreeB {true}
```
::::

::::leanCompare "Statistical distances between generated and updated key pairs"
```anchor updateKeyDistErrorA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def updateKeyDistErrorA (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (Par × EK × DK) := ⊤
  (runtime.evalDist rkem.updPairA).statEDist
    (runtime.evalDist rkem.genPairA)
```

```anchor updateKeyDistErrorB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def updateKeyDistErrorB (rkem : RKEMScheme m Par EK DK CT K)
    (runtime : ProbCompRuntime m) : ℝ≥0∞ :=
  letI : MeasurableSpace (Par × EK × DK) := ⊤
  (runtime.evalDist rkem.updPairB).statEDist
    (runtime.evalDist rkem.genPairB)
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

In Definition 5.3, {Informal.citet TR25}[] take both errors negligible in $`\lambda`
and leave $`\mathsf{par}` implicit.
:::::::

:::::::definition "rkem_security" (parent := "rkem") (lean := "RKEMScheme.FSINDCPAAdversary, RKEMScheme.securityExpA, RKEMScheme.securityExpB, RKEMScheme.fsIndCpaAdvantageA, RKEMScheme.fsIndCpaAdvantageB, RKEMScheme.fsIndCpaAdvantage, RKEMScheme.FSINDCPASecure, RKEMScheme.INDCPAAdversary, RKEMScheme.indCpaAdvantageA, RKEMScheme.indCpaAdvantageB, RKEMScheme.indCpaAdvantage, RKEMScheme.INDCPASecure") (tags := "gh-178, gh-375") (uses := "rkem_scheme")
:::defTitle "rkem_security" "RKEM [FS]-IND-CPA"
{Informal.citet TR25 (index := "Def. 5.4 and following remark")}[]
:::

*Guessing experiment.* Fix a security parameter $`\lambda` and a party $`P\in\{\A,\B\}` with peer $`Q`.
The experiment samples $`P`’s {cellref "rkem-exchange"}[view] as in {bpref "rkem_scheme"}[].
The adversary $`\adv` guesses whether $`K^\star` is the *shared key* $`K_1` ($`b=0`) or an *independent uniform key* ($`b=1`).
Only FS-IND-CPA reveals $`P`’s updated decapsulation key (boxed).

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
  let uniformKey ← $ᵗ K
  let (par, ekA, ekAHat, ekBHat, ctB, dkAHat, key) ← rkem.viewA
  let b' ← adversary par ekA ekAHat ekBHat ctB dkAHat (if b then uniformKey else key)
  return b == b'
```

```anchor securityExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def securityExpB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    (adversary : FSINDCPAAdversary Par EK DK CT K) [SampleableType K] : ProbComp Bool := do
  let b ← $ᵗ Bool
  let uniformKey ← $ᵗ K
  let (par, ekB, ekBHat, ekAHat, ctA, dkBHat, key) ← rkem.viewB
  let b' ← adversary par ekB ekBHat ekAHat ctA dkBHat (if b then uniformKey else key)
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

:::::::definition "rkem_ratchet_sim" (parent := "rkem") (lean := "RKEMScheme.RatchetSimulator, RKEMScheme.keyBaseSimDistA, RKEMScheme.keyBaseSimExpA, RKEMScheme.keyBaseSimAdvantageA, RKEMScheme.keyBaseSimDistB, RKEMScheme.keyBaseSimExpB, RKEMScheme.keyBaseSimAdvantageB, RKEMScheme.keyUpdSimDistA, RKEMScheme.keyUpdSimExpA, RKEMScheme.keyUpdSimAdvantageA, RKEMScheme.keyUpdSimDistB, RKEMScheme.keyUpdSimExpB, RKEMScheme.keyUpdSimAdvantageB, RKEMScheme.ctxtSimDistA, RKEMScheme.ctxtSimExpA, RKEMScheme.ctxtSimAdvantageA, RKEMScheme.ctxtSimDistB, RKEMScheme.ctxtSimExpB, RKEMScheme.ctxtSimAdvantageB, RKEMScheme.keyBaseSimAdvantage, RKEMScheme.keyUpdSimAdvantage, RKEMScheme.ctxtSimAdvantage, RKEMScheme.RatchetSimulatable") (tags := "gh-179") (uses := "rkem_scheme")
:::defTitle "rkem_ratchet_sim" "RKEM ratchet simulatability"
{Informal.citet TR25 (index := "Def. 5.5 and Figs. 10–12")}[]
:::

:::cellAnchor "rkem-sim-views"
Fix a security parameter $`\lambda` and an {bpref "rkem_scheme"}[RKEM] with {cellref "rkem-randomness-leakage"}[randomness leakage].

A *view* is the tuple of values an experiment reveals alongside the public parameter $`\mathsf{par}`.
Depending on the experiment, the tuple may include key pairs, a ciphertext, shared keys, auxiliary state, and leaked random coins.

A {cellref "rkem-simulators"}[*simulator*] is a probabilistic algorithm that uses only its specified inputs
to mimic the distribution of keys, ciphertexts, or encapsulation coins.

For each party $`P\in\{\A,\B\}`, the *base-key*, *updated-key*, and *ciphertext* experiments compare two distributions of views.
The highlighted steps show how they differ.

- *Real view* ($`b=0`). These steps run RKEM key generation, encapsulation, and decapsulation, as required.
- *Simulated view* ($`b=1`). These steps run $`P`’s simulators, with RKEM key generation as required.
:::

:::::gameGrid
::::gameCell "\\textsf{Ratchet simulators}" (kind := "scheme-algorithms") (tag := "rkem-simulators")
For each party $`P`, $`\RSimKey\text{-}P_1` passes its auxiliary state $`\aux` to $`\RSimKey\text{-}P_2`.
All simulators take the public parameter $`\mathsf{par}` implicitly.

- {ref "RKEMScheme.RatchetSimulator.rsimKeyA1" (domain := Verso.Genre.Manual.example)}[$`\RSimKey\text{-}\A_1(\ek_\A,\dk_\A)\to(\ekh{A},\dkh{A},\aux)`]
  simulates $`\A`’s updated key pair from its fresh key pair.
- {ref "RKEMScheme.RatchetSimulator.rsimKeyB1" (domain := Verso.Genre.Manual.example)}[$`\RSimKey\text{-}\B_1(\ek_\B,\dk_\B)\to(\ekh{B},\dkh{B},\aux)`]
  simulates $`\B`’s updated key pair from its fresh key pair.
- {ref "RKEMScheme.RatchetSimulator.rsimKeyA2" (domain := Verso.Genre.Manual.example)}[$`\RSimKey\text{-}\A_2(\ekh{B},\dkh{B},\aux)\to(\ct_\B,K,K',\rand_2)`]
  simulates the ciphertext for $`\B`, both shared keys, and $`\A`’s encapsulation coins.
- {ref "RKEMScheme.RatchetSimulator.rsimKeyB2" (domain := Verso.Genre.Manual.example)}[$`\RSimKey\text{-}\B_2(\ekh{A},\dkh{A},\aux)\to(\ct_\A,K,K',\rand_2)`]
  simulates the ciphertext for $`\A`, both shared keys, and $`\B`’s encapsulation coins.
- {ref "RKEMScheme.RatchetSimulator.rsimCtxtA" (domain := Verso.Genre.Manual.example)}[$`\RSimCtxt\text{-}\A(\ekh{A},\ekh{B},\dkh{B})\to(\ct_\B,\ek_\A,K,K')`]
  simulates the ciphertext for $`\B`, $`\A`’s fresh encapsulation key, and both shared keys.
- {ref "RKEMScheme.RatchetSimulator.rsimCtxtB" (domain := Verso.Genre.Manual.example)}[$`\RSimCtxt\text{-}\B(\ekh{B},\ekh{A},\dkh{A})\to(\ct_\A,\ek_\B,K,K')`]
  simulates the ciphertext for $`\A`, $`\B`’s fresh encapsulation key, and both shared keys.

:::leanPillCaption "Ratchet simulators for both parties"
:::

```anchor RatchetSimulator (project := ".") (module := SecureMessaging.RKEM.Defs)
structure RatchetSimulator (rkem : RKEMScheme ProbComp Par EK DK CT K) (leak : rkem.RandLeak)
    where
  /-- Space of the auxiliary state `aux` that `RSimKey-P₁` passes to `RSimKey-P₂`. -/
  Aux : Type
  /-- `RSimKey-A₁(ek_A, dk_A) → (ek̂_A, dk̂_A, aux)`: simulates `A`'s updated key pair from its
  fresh key pair. -/
  rsimKeyA1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-A₂(ek̂_B, dk̂_B, aux) → (ct_B, K, K', rand₂)`: simulates the ciphertext for `B`,
  both shared keys, and `A`'s encapsulation coins. -/
  rsimKeyA2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-A(ek̂_A, ek̂_B, dk̂_B) → (ct_B, ek_A, K, K')`: simulates the ciphertext for `B`,
  `A`'s fresh encapsulation key, and both shared keys. -/
  rsimCtxtA : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
  /-- `RSimKey-B₁(ek_B, dk_B) → (ek̂_B, dk̂_B, aux)`: simulates `B`'s updated key pair from its
  fresh key pair. -/
  rsimKeyB1 : Par → EK → DK → ProbComp (EK × DK × Aux)
  /-- `RSimKey-B₂(ek̂_A, dk̂_A, aux) → (ct_A, K, K', rand₂)`: simulates the ciphertext for `A`,
  both shared keys, and `B`'s encapsulation coins. -/
  rsimKeyB2 : Par → EK → DK → Aux → ProbComp (CT × K × K × leak.EncRand)
  /-- `RSimCtxt-B(ek̂_B, ek̂_A, dk̂_A) → (ct_A, ek_B, K, K')`: simulates the ciphertext for `A`,
  `B`'s fresh encapsulation key, and both shared keys. -/
  rsimCtxtB : Par → EK → EK → DK → ProbComp (CT × EK × K × K)
```
::::
:::::

*Guessing experiments.* Each experiment draws a uniform bit $`b` and samples a view from the corresponding distribution.
A *distinguisher* $`\adv` receives $`(\mathsf{par},\mathsf{view})` and guesses $`b`.

::::::gameGrid
:::::gameCell "\\textsf{Base-key simulatability for A}" (kind := "scheme-algorithms") (tag := "rkem-base-key-sim") (state := "\\mathsf{KeyBaseSim}\\text{-}\\A")
The real distribution samples $`\A`’s updated key pair *directly*.
$`\RSimKey\text{-}\A_1` generates it *from $`\A`’s fresh key pair*. In both cases, the view contains only the updated pair.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\A,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} \pchanged{(\ekh{A},\dkh{A})\sample\mathsf{RKeyGen}\text{-}\A(\mathsf{par},\mathsf{updated})} \\[2.25em]
\plineno{2} \Return(\ekh{A},\dkh{A})
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\A,1}(\mathsf{par}) \\[.2em]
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
\quad \mathsf{view}\sample\mathcal D^{\mathsf{KeyBaseSim}}_{\A,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{KeyBaseSim}\text{-}\A}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyBaseSim}\text{-}\A}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Base-key distributions for A"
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

:::leanPillCaption "Base-key experiment for A"
:::

```anchor keyBaseSimExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyBaseSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (adversary : KeyBaseSimAdversary Par EK DK) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.keyBaseSimDistA sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Base-key advantage for A"
:::

```anchor keyBaseSimAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyBaseSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyBaseSimAdversary Par EK DK) : ℝ :=
  |(Pr{let x ← rkem.keyBaseSimExpA sim adversary}[x = true]).toReal - 1 / 2|
```
:::::

:::::gameCell "\\textsf{Base-key simulatability for B}" (kind := "scheme-algorithms") (tag := "rkem-base-key-sim-b") (state := "\\mathsf{KeyBaseSim}\\text{-}\\B")
The real distribution samples $`\B`’s updated key pair *directly*.
$`\RSimKey\text{-}\B_1` generates it *from $`\B`’s fresh key pair*. In both cases, the view contains only the updated pair.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\B,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} \pchanged{(\ekh{B},\dkh{B})\sample\mathsf{RKeyGen}\text{-}\B(\mathsf{par},\mathsf{updated})} \\[2.25em]
\plineno{2} \Return(\ekh{B},\dkh{B})
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{KeyBaseSim}}_{\B,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} \pchanged{(\ek_\B,\dk_\B)\sample\mathsf{RKeyGen}\text{-}\B(\mathsf{par})} \\[.25em]
\plineno{2} \pchanged{(\ekh{B},\dkh{B},\_)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B)} \\[.25em]
\plineno{3} \Return(\ekh{B},\dkh{B})
\end{array}`

$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{KeyBaseSim}\text{-}\B}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad \mathsf{view}\sample\mathcal D^{\mathsf{KeyBaseSim}}_{\B,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{KeyBaseSim}\text{-}\B}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyBaseSim}\text{-}\B}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Base-key distributions for B"
:::

```anchor keyBaseSimDistB (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyBaseSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) : ProbComp (EK × DK) :=
  if b = false then
    rkem.rkeygenBUpdated par
  else do
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ekBHat, dkBHat, _) ← sim.rsimKeyB1 par ekB dkB
    return (ekBHat, dkBHat)
```

:::leanPillCaption "Base-key experiment for B"
:::

```anchor keyBaseSimExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyBaseSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (adversary : KeyBaseSimAdversary Par EK DK) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.keyBaseSimDistB sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Base-key advantage for B"
:::

```anchor keyBaseSimAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyBaseSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyBaseSimAdversary Par EK DK) : ℝ :=
  |(Pr{let x ← rkem.keyBaseSimExpB sim adversary}[x = true]).toReal - 1 / 2|
```
:::::

:::::gameCell "\\textsf{Updated-key simulatability for A}" (kind := "scheme-algorithms") (tag := "rkem-updated-key-sim") (state := "\\mathsf{KeyUpdSim}\\text{-}\\A")
In the real distribution, $`\A`’s updated key pair can depend on $`\B`’s updated keys.
$`\RSimKey\text{-}\A_1` must fix $`\A`’s updated pair *without seeing $`\B`’s keys*.
$`\RSimKey\text{-}\A_2` then receives $`\B`’s updated pair and simulates the ciphertext, both shared keys, and $`\A`’s encapsulation coins.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\A,0}(\mathsf{par}) \\[.2em]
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
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\A,1}(\mathsf{par}) \\[.2em]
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
\quad \mathsf{view}\sample\mathcal D^{\mathsf{KeyUpdSim}}_{\A,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{KeyUpdSim}\text{-}\A}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyUpdSim}\text{-}\A}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Updated-key distributions for A"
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

:::leanPillCaption "Updated-key experiment for A"
:::

```anchor keyUpdSimExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyUpdSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.keyUpdSimDistA sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Updated-key advantage for A"
:::

```anchor keyUpdSimAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyUpdSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  |(Pr{let x ← rkem.keyUpdSimExpA sim adversary}[x = true]).toReal - 1 / 2|
```
:::::

:::::gameCell "\\textsf{Updated-key simulatability for B}" (kind := "scheme-algorithms") (tag := "rkem-updated-key-sim-b") (state := "\\mathsf{KeyUpdSim}\\text{-}\\B")
In the real distribution, $`\B`’s updated key pair can depend on $`\A`’s updated keys.
$`\RSimKey\text{-}\B_1` must fix $`\B`’s updated pair *without seeing $`\A`’s keys*.
$`\RSimKey\text{-}\B_2` then receives $`\A`’s updated pair and simulates the ciphertext, both shared keys, and $`\B`’s encapsulation coins.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\B,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ekA,\dkA),\rand_0)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{A},\dkh{A},\aux_0)\sample\RSimKey\text{-}\A_1(\ekA,\dkA) \\[.12em]
\plineno{3} ((\ek_\B,\dk_\B),\rand_1)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{4} \pchanged{((\ct_\A,K,\dkh{B}),\rand_2)\sample\REnc\text{-}\B\text{-}\mathsf{rleak}(\ekh{A},\dk_\B)} \\[.25em]
\plineno{5} \pchanged{(K',\ekh{B})\sample\RDec\text{-}\A(\dkh{A},\ct_\A,\ek_\B)} \\[.25em]
\plineno{6} \Return\big((\ekh{A},\dkh{A}),(\ekh{B},\dkh{B}),\ct_\A,K,K', \\
\qquad\qquad \aux_0,\rand_0,\rand_1,\rand_2\big)
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{KeyUpdSim}}_{\B,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ekA,\dkA),\rand_0)\sample\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{A},\dkh{A},\aux_0)\sample\RSimKey\text{-}\A_1(\ekA,\dkA) \\[.12em]
\plineno{3} ((\ek_\B,\dk_\B),\rand_1)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{4} \pchanged{(\ekh{B},\dkh{B},\aux_1)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B)} \\[.25em]
\plineno{5} \pchanged{(\ct_\A,K,K',\rand_2)\sample\RSimKey\text{-}\B_2(\ekh{A},\dkh{A},\aux_1)} \\[.25em]
\plineno{6} \Return\big((\ekh{A},\dkh{A}),(\ekh{B},\dkh{B}),\ct_\A,K,K', \\
\qquad\qquad \aux_0,\rand_0,\rand_1,\rand_2\big)
\end{array}`

$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{KeyUpdSim}\text{-}\B}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad \mathsf{view}\sample\mathcal D^{\mathsf{KeyUpdSim}}_{\B,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{KeyUpdSim}\text{-}\B}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{KeyUpdSim}\text{-}\B}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Updated-key distributions for B"
:::

```anchor keyUpdSimDistB (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyUpdSimDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (KeyUpdSimView EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) := do
  let ((ekA, dkA), rand0) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux0) ← sim.rsimKeyA1 par ekA dkA
  let ((ekB, dkB), rand1) ← leak.rkeygenBFreshRleak par
  if b = false then
    let ((ctA, key, dkBHat), rand2) ← leak.rencBRleak par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return ((ekAHat, dkAHat), (ekBHat, dkBHat), ctA, key, key', aux0, rand0, rand1, rand2)
  else
    let (ekBHat, dkBHat, aux1) ← sim.rsimKeyB1 par ekB dkB
    let (ctA, key, key', rand2) ← sim.rsimKeyB2 par ekAHat dkAHat aux1
    return ((ekAHat, dkAHat), (ekBHat, dkBHat), ctA, key, key', aux0, rand0, rand1, rand2)
```

:::leanPillCaption "Updated-key experiment for B"
:::

```anchor keyUpdSimExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def keyUpdSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.keyUpdSimDistB sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Updated-key advantage for B"
:::

```anchor keyUpdSimAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyUpdSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  |(Pr{let x ← rkem.keyUpdSimExpB sim adversary}[x = true]).toReal - 1 / 2|
```
:::::

:::::gameCell "\\textsf{Ciphertext simulatability for A}" (kind := "scheme-algorithms") (tag := "rkem-ciphertext-sim-a") (state := "\\mathsf{CtxtSim}\\text{-}\\A")
In the real distribution, $`\B` derives $`\A`’s updated encapsulation key by decapsulating the ciphertext.
In the simulated distribution, *that key is fixed first*. Given it and $`\B`’s updated pair,
$`\RSimCtxt\text{-}\A` simulates the ciphertext, $`\A`’s fresh encapsulation key, and both shared keys.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\A,0}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ek_\B,\dk_\B),\rand)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{B},\dkh{B},\aux)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B) \\[.12em]
\plineno{3} \pchanged{(\ekA,\dkA)\sample\mathsf{RKeyGen}\text{-}\A(\mathsf{par})} \\[.25em]
\plineno{4} \pchanged{(\ct_\B,K,\_)\sample\REnc\text{-}\A(\ekh{B},\dkA)} \\[.25em]
\plineno{5} \pchanged{(K',\ekh{A})\sample\RDec\text{-}\B(\dkh{B},\ct_\B,\ekA)} \\[.25em]
\plineno{6} \Return\big(\aux,\rand,(\ekh{B},\dkh{B}),\ct_\B, \\
\qquad\qquad (\ekA,\ekh{A}),(K,K')\big)
\end{array}`
$$`\begin{array}{l}
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\A,1}(\mathsf{par}) \\[.2em]
\hline
\rule{0pt}{1.65em}\plineno{1} ((\ek_\B,\dk_\B),\rand)\sample\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}(\mathsf{par}) \\[.12em]
\plineno{2} (\ekh{B},\dkh{B},\aux)\sample\RSimKey\text{-}\B_1(\ek_\B,\dk_\B) \\[.12em]
\plineno{3} \pchanged{(\ekh{A},\_)\sample\mathsf{RKeyGen}\text{-}\A(\mathsf{par},\mathsf{updated})} \\[.25em]
\plineno{4} \pchanged{(\ct_\B,\ekA,K,K')\sample\RSimCtxt\text{-}\A(\ekh{A},\ekh{B},\dkh{B})} \\[2.25em]
\plineno{5} \Return\big(\aux,\rand,(\ekh{B},\dkh{B}),\ct_\B, \\
\qquad\qquad (\ekA,\ekh{A}),(K,K')\big)
\end{array}`

$$`\begin{array}{l}
\mathsf{Exp}^{\mathsf{CtxtSim}\text{-}\A}(\adv) \\[.2em]
\hline
\rule{0pt}{1.5em}\quad b\sample\bit \\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda) \\
\quad \mathsf{view}\sample\mathcal D^{\mathsf{CtxtSim}}_{\A,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{CtxtSim}\text{-}\A}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{CtxtSim}\text{-}\A}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Ciphertext distributions for A"
:::

```anchor ctxtSimDistA (project := ".") (module := SecureMessaging.RKEM.Defs)
def ctxtSimDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekB, dkB), rand) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux) ← sim.rsimKeyB1 par ekB dkB
  if b = false then
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ctB, key, _) ← rkem.rencA par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return (aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key'))
  else
    let (ekAHat, _) ← rkem.rkeygenAUpdated par
    let (ctB, ekA, key, key') ← sim.rsimCtxtA par ekAHat ekBHat dkBHat
    return (aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key'))
```

:::leanPillCaption "Ciphertext experiment for A"
:::

```anchor ctxtSimExpA (project := ".") (module := SecureMessaging.RKEM.Defs)
def ctxtSimExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.ctxtSimDistA sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Ciphertext advantage for A"
:::

```anchor ctxtSimAdvantageA (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def ctxtSimAdvantageA (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  |(Pr{let x ← rkem.ctxtSimExpA sim adversary}[x = true]).toReal - 1 / 2|
```
:::::

:::::gameCell "\\textsf{Ciphertext simulatability for B}" (kind := "scheme-algorithms") (tag := "rkem-ciphertext-sim") (state := "\\mathsf{CtxtSim}\\text{-}\\B")
In the real distribution, $`\A` derives $`\B`’s updated encapsulation key by decapsulating the ciphertext.
In the simulated distribution, *that key is fixed first*. Given it and $`\A`’s updated pair,
$`\RSimCtxt\text{-}\B` simulates the ciphertext, $`\B`’s fresh encapsulation key, and both shared keys.

$$`\begin{array}{l}
\textsf{\textbf{Real distribution}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\B,0}(\mathsf{par}) \\[.2em]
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
\textsf{\textbf{Simulated distribution}}\quad \mathcal D^{\mathsf{CtxtSim}}_{\B,1}(\mathsf{par}) \\[.2em]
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
\quad \mathsf{view}\sample\mathcal D^{\mathsf{CtxtSim}}_{\B,b}(\mathsf{par}) \\
\quad b'\sample\adv(\mathsf{par},\mathsf{view}) \\
\quad \Return [b'=b]
\end{array}`
$$`\mathsf{Adv}^{\mathsf{CtxtSim}\text{-}\B}(\adv)
:=\left|\Pr[\mathsf{Exp}^{\mathsf{CtxtSim}\text{-}\B}(\adv)=1]-\tfrac12\right|
\le\varepsilon.`

:::leanPillCaption "Ciphertext distributions for B"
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

:::leanPillCaption "Ciphertext experiment for B"
:::

```anchor ctxtSimExpB (project := ".") (module := SecureMessaging.RKEM.Defs)
def ctxtSimExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) :
    ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let view ← rkem.ctxtSimDistB sim par b
  let b' ← adversary par view
  return b == b'
```

:::leanPillCaption "Ciphertext advantage for B"
:::

```anchor ctxtSimAdvantageB (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def ctxtSimAdvantageB (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversary : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  |(Pr{let x ← rkem.ctxtSimExpB sim adversary}[x = true]).toReal - 1 / 2|
```
:::::
::::::

*Concrete bound.* An RKEM is $`\varepsilon`-ratchet-simulatable if there exist simulators such that,
for both parties and in each of the three experiments, every distinguisher $`\adv` has advantage at most $`\varepsilon`.

::::leanCompare "Maximum advantages over both parties"
```anchor keyBaseSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyBaseSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : KeyBaseSimAdversary Par EK DK) : ℝ :=
  max (rkem.keyBaseSimAdvantageA sim adversaryA) (rkem.keyBaseSimAdvantageB sim adversaryB)
```

```anchor keyUpdSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def keyUpdSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB :
      KeyUpdSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand leak.EncRand) : ℝ :=
  max (rkem.keyUpdSimAdvantageA sim adversaryA) (rkem.keyUpdSimAdvantageB sim adversaryB)
```

```anchor ctxtSimAdvantage (project := ".") (module := SecureMessaging.RKEM.Defs)
noncomputable def ctxtSimAdvantage (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (adversaryA adversaryB : CtxtSimAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (rkem.ctxtSimAdvantageA sim adversaryA) (rkem.ctxtSimAdvantageB sim adversaryB)
```
::::

:::leanPillCaption "RatchetSimulatable"
:::

```anchor RatchetSimulatable (project := ".") (module := SecureMessaging.RKEM.Defs)
def RatchetSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) (leak : rkem.RandLeak)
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

::::definition "rkem_keygen_reconstruction" (parent := "rkem") (lean := "RKEMScheme.RandLeak.KeygenReconstruction") (tags := "gh-114") (uses := "rkem_scheme")
:::defTitle "rkem_keygen_reconstruction" "Fresh-key reconstruction"
:::

Let $`\Gamma` be an {bpref "rkem_scheme"}[RKEM] with {cellref "rkem-randomness-leakage"}[randomness leakage].
A *fresh-key reconstruction* for $`\Gamma` consists of a deterministic function $`\mathsf{KeyRec}\text{-}P`
for each party $`P\in\{\A,\B\}`. For every public parameter $`\mathsf{par}` and every possible output
$`((\ek_P,\dk_P),r_K)` of $`\mathsf{RKeyGen}\text{-}P\text{-}\mathsf{rleak}(\mathsf{par})`,

$$`\mathsf{KeyRec}\text{-}P(\mathsf{par},r_K)=(\ek_P,\dk_P).`

:::leanPillCaption "Fresh-key reconstruction for both parties"
:::

```anchor KeygenReconstruction (project := ".") (module := SecureMessaging.RKEM.RandLeak)
structure KeygenReconstruction (leak : rkem.RandLeak) where
  /-- A's fresh pair determined by its generation coins. -/
  keygenA : Par → leak.KeygenRand → EK × DK
  /-- B's fresh pair determined by its generation coins. -/
  keygenB : Par → leak.KeygenRand → EK × DK
  /-- Reconstruction agrees with every supported output of A's leaking key generation. -/
  keygenA_eq : ∀ par out, out ∈ support (leak.rkeygenAFreshRleak par) →
    keygenA par out.2 = out.1
  /-- Reconstruction agrees with every supported output of B's leaking key generation. -/
  keygenB_eq : ∀ par out, out ∈ support (leak.rkeygenBFreshRleak par) →
    keygenB par out.2 = out.1
```
::::

:::::definition "rkem_joint_ratchet_sim" (parent := "rkem") (lean := "RKEMScheme.ctxtSimJointDistA, RKEMScheme.ctxtSimJointDistB, RKEMScheme.ctxtSimJointExpA, RKEMScheme.ctxtSimJointExpB, RKEMScheme.ctxtSimJointAdvantage, RKEMScheme.JointCtxtSimulatable, RKEMScheme.SimulationBounds, RKEMScheme.SimulationBounds.ratchetSimulatable") (tags := "gh-114") (uses := "rkem_scheme, rkem_ratchet_sim")
:::defTitle "rkem_joint_ratchet_sim" "Joint ratchet simulatability"
:::

Fix an {bpref "rkem_scheme"}[RKEM] $`\Gamma` with {cellref "rkem-randomness-leakage"}[randomness leakage]
and a family $`S` of {cellref "rkem-simulators"}[ratchet simulators].

*Joint ciphertext experiment.* Let $`V` be the ciphertext simulation view for sender $`P`,
either {cellref "rkem-ciphertext-sim-a"}[$`\A`] or {cellref "rkem-ciphertext-sim"}[$`\B`].
The distinguisher receives the public parameter $`\mathsf{par}` and $`(V,\dkh{P})`, where
$`\dkh{P}` is the sender's updated decapsulation key from the same execution. The next round uses this key.

- In the real view ($`b=0`), $`\REnc\text{-}P` returns $`\dkh{P}` with the ciphertext and shared key.
- In the simulated view ($`b=1`), $`\mathsf{RKeyGen}\text{-}P(\mathsf{par},\mathsf{updated})`
  returns $`\dkh{P}` with $`\ekh{P}`.

::::leanCompare "Joint ciphertext distributions"
```anchor ctxtSimJointDistA (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
def ctxtSimJointDistA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekB, dkB), rand) ← leak.rkeygenBFreshRleak par
  let (ekBHat, dkBHat, aux) ← sim.rsimKeyB1 par ekB dkB
  if b = false then
    let (ekA, dkA) ← rkem.rkeygenAFresh par
    let (ctB, key, dkAHat) ← rkem.rencA par ekBHat dkA
    let (key', ekAHat) ← rkem.rdecB par dkBHat ctB ekA
    return ((aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key')), dkAHat)
  else
    let (ekAHat, dkAHat) ← rkem.rkeygenAUpdated par
    let (ctB, ekA, key, key') ← sim.rsimCtxtA par ekAHat ekBHat dkBHat
    return ((aux, rand, (ekBHat, dkBHat), ctB, (ekA, ekAHat), (key, key')), dkAHat)
```

```anchor ctxtSimJointDistB (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
def ctxtSimJointDistB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (par : Par) (b : Bool) :
    ProbComp (CtxtSimJointView EK DK CT K sim.Aux leak.KeygenRand) := do
  let ((ekA, dkA), rand) ← leak.rkeygenAFreshRleak par
  let (ekAHat, dkAHat, aux) ← sim.rsimKeyA1 par ekA dkA
  if b = false then
    let (ekB, dkB) ← rkem.rkeygenBFresh par
    let (ctA, key, dkBHat) ← rkem.rencB par ekAHat dkB
    let (key', ekBHat) ← rkem.rdecA par dkAHat ctA ekB
    return ((aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key')), dkBHat)
  else
    let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
    let (ctA, ekB, key, key') ← sim.rsimCtxtB par ekBHat ekAHat dkAHat
    return ((aux, rand, (ekAHat, dkAHat), ctA, (ekB, ekBHat), (key, key')), dkBHat)
```
::::

::::leanCompare "Joint ciphertext experiments"
```anchor ctxtSimJointExpA (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
def ctxtSimJointExpA (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistA sim par b
  let guess ← adv par x
  return b == guess
```

```anchor ctxtSimJointExpB (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
def ctxtSimJointExpB (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (adv : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let par ← rkem.rsetup
  let x ← rkem.ctxtSimJointDistB sim par b
  let guess ← adv par x
  return b == guess
```
::::

:::leanPillCaption "Maximum joint ciphertext advantage over both parties"
:::

```anchor ctxtSimJointAdvantage (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
noncomputable def ctxtSimJointAdvantage
    (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak)
    (advA advB : CtxtSimJointAdversary Par EK DK CT K sim.Aux leak.KeygenRand) : ℝ :=
  max (|(Pr{let x ← rkem.ctxtSimJointExpA sim advA}[x = true]).toReal - 1 / 2|)
    (|(Pr{let x ← rkem.ctxtSimJointExpB sim advB}[x = true]).toReal - 1 / 2|)
```

*Concrete bounds.* The base-key and updated-key experiments are those of
{bpref "rkem_ratchet_sim"}[ratchet simulatability]. In each experiment the advantage is
$`\left|\Pr[b'=b]-\tfrac12\right|`, where $`b'` is the distinguisher's guess of the uniform bit $`b`.

The RKEM $`\Gamma` is *jointly ratchet-simulatable* with simulators $`S` and errors
$`(\varepsilon_{\mathrm{base}},\varepsilon_{\mathrm{upd}},\varepsilon_{\mathrm{ctxt}})`
if, for each party $`P` and all distinguishers for the respective experiments,

$$`\begin{aligned}
\mathsf{Adv}^{\mathsf{KeyBaseSim}\text{-}P}_S(\adv_{\mathrm{base}})&\le\varepsilon_{\mathrm{base}},\\
\mathsf{Adv}^{\mathsf{KeyUpdSim}\text{-}P}_S(\adv_{\mathrm{upd}})&\le\varepsilon_{\mathrm{upd}},\\
\mathsf{Adv}^{\mathsf{JointCtxtSim}\text{-}P}_S(\adv_{\mathrm{ctxt}})&\le\varepsilon_{\mathrm{ctxt}}.
\end{aligned}`

:::leanPillCaption "Joint ciphertext advantage bound"
:::

```anchor JointCtxtSimulatable (project := ".") (module := SecureMessaging.RKEM.CiphertextSimulatability)
def JointCtxtSimulatable (rkem : RKEMScheme ProbComp Par EK DK CT K) {leak : rkem.RandLeak}
    (sim : rkem.RatchetSimulator leak) (ε : ℝ) : Prop :=
  ∀ advA advB, rkem.ctxtSimJointAdvantage sim advA advB ≤ ε
```

:::leanPillCaption "Three bounds for the same simulators"
:::

```anchor SimulationBounds (project := ".") (module := SecureMessaging.RKEM.Security.Simulation)
structure SimulationBounds (rkem : RKEMScheme ProbComp Par EK DK CT K)
    {leak : rkem.RandLeak} (sim : rkem.RatchetSimulator leak)
    (εbase εupd εctxt : ℝ) : Prop where
  /-- Base-key simulation bound. -/
  base : ∀ advA advB, rkem.keyBaseSimAdvantage sim advA advB ≤ εbase
  /-- Updated-key simulation bound. -/
  update : ∀ advA advB, rkem.keyUpdSimAdvantage sim advA advB ≤ εupd
  /-- Joint ciphertext simulation bound. -/
  ciphertext : rkem.JointCtxtSimulatable sim εctxt
```

Projecting $`(V,\dkh{P})` onto $`V` recovers the ordinary ciphertext view in both branches.
Thus a common bound $`\varepsilon` implies {bpref "rkem_ratchet_sim"}[$`\varepsilon`-ratchet simulatability].

:::leanPillCaption "Implication for ordinary ratchet simulatability"
:::

```anchor ratchetSimulatable (project := ".") (module := SecureMessaging.RKEM.Security.Simulation)
theorem SimulationBounds.ratchetSimulatable {ε : ℝ}
    (h : rkem.SimulationBounds sim ε ε ε) : rkem.RatchetSimulatable (leak := leak) ε
```
:::::
