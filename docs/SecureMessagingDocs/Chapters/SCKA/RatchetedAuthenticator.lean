import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.RatchetedAuthenticator.Defs
import SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding

/-! # Blueprint section: Ratcheted Authenticator -/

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

#doc (Manual) "Ratcheted Authenticator" =>

*References:*

- {Informal.citet MLKEM_Braid}[]

:::group "ratcheted_authenticator"
Ratcheted authenticator.
:::

:::defTitle "ratcheted_authenticator" "Ratcheted authenticator"
:::

::::definition "ratcheted_authenticator" (parent := "ratcheted_authenticator") (lean := "RatchetedAuthenticator") (tags := "gh-245") (uses := "scka_scheme")
Let $`\mathcal I_{\mathsf{CKA}}` be an initial-key space, $`E` an epoch-key space, $`H` and $`C`
message spaces, and $`T` a tag space. A *ratcheted authenticator* $`\mathsf{Auth}` is a pair of
message authentication codes, on $`H` and on $`C`, with tags in $`T` and a common state that is
initialized from an initial key and updated with an epoch key at each epoch. Formally,
$`\mathsf{Auth}` consists of a state space $`\mathcal S_{\mathsf{Auth}}` and the following
algorithms:

- $`\mathsf{Init}:\mathcal I_{\mathsf{CKA}}\times\mathbb N\to\mathcal S_{\mathsf{Auth}}`, the initial state
  for an initial key and an epoch;
- $`\mathsf{Update}:\mathcal S_{\mathsf{Auth}}\times\mathbb N\times E\to\mathcal S_{\mathsf{Auth}}`,
  where $`\mathsf{Update}(s,e,u)` is the successor of authenticator state $`s` after the update
  at epoch $`e` with epoch key $`u\in E`;
- $`\mathsf{Mac}_H:\mathcal S_{\mathsf{Auth}}\times\mathbb N\times H\to T` and
  $`\mathsf{Verify}_H:\mathcal S_{\mathsf{Auth}}\times\mathbb N\times H\times T\to\{\mathsf{true},\mathsf{false}\}`,
  computing and verifying the tag of a message in $`H` at an epoch;
- $`\mathsf{Mac}_C:\mathcal S_{\mathsf{Auth}}\times\mathbb N\times C\to T` and
  $`\mathsf{Verify}_C:\mathcal S_{\mathsf{Auth}}\times\mathbb N\times C\times T\to\{\mathsf{true},\mathsf{false}\}`,
  computing and verifying the tag of a message in $`C` at an epoch,

satisfying the correctness condition that, for all $`s\in\mathcal S_{\mathsf{Auth}}`, $`\mathsf{ep}\in\mathbb N`,
$`h\in H`, and $`c\in C`,

$$`\mathsf{Verify}_H(s,\mathsf{ep},h,\mathsf{Mac}_H(s,\mathsf{ep},h))
  =\mathsf{Verify}_C(s,\mathsf{ep},c,\mathsf{Mac}_C(s,\mathsf{ep},c))=\mathsf{true}.`

{bpref "mlkem_braid_spec"}[ML-KEM Braid] takes for $`H` and $`C=C_1\times C_2` the header and ciphertext spaces of its
{bpref "incremental_kem_scheme"}[incremental KEM].

:::leanPillCaption "ratcheted authenticator interface"
:::

```anchor RatchetedAuthenticator (project := ".") (module := SecureMessaging.SCKA.RatchetedAuthenticator.Defs)
structure RatchetedAuthenticator
    (InitKey EpochKey AuthState Header Ciphertext Mac : Type) where
  /-- Initialize authenticator state from an initial key and epoch. -/
  init : InitKey → ℕ → AuthState
  /-- Ratchet the authenticator state with an epoch key at the given epoch. -/
  update : AuthState → ℕ → EpochKey → AuthState
  /-- MAC a header at the given epoch. -/
  macHeader : AuthState → ℕ → Header → Mac
  /-- Verify a MAC on a header at the given epoch. -/
  verifyHeader : AuthState → ℕ → Header → Mac → Bool
  /-- MAC a ciphertext at the given epoch. -/
  macCiphertext : AuthState → ℕ → Ciphertext → Mac
  /-- Verify a MAC on a ciphertext at the given epoch. -/
  verifyCiphertext : AuthState → ℕ → Ciphertext → Mac → Bool
  /-- Honestly produced header MACs verify successfully. -/
  verifyHeader_correct :
    ∀ (s : AuthState) (ep : ℕ) (h : Header),
      verifyHeader s ep h (macHeader s ep h) = true
  /-- Honestly produced ciphertext MACs verify successfully. -/
  verifyCiphertext_correct :
    ∀ (s : AuthState) (ep : ℕ) (c : Ciphertext),
      verifyCiphertext s ep c (macCiphertext s ep c) = true
```
::::

:::defTitle "ratcheted_authenticator_key_hiding" "Key hiding of a ratcheted authenticator"
:::

:::::::definition "ratcheted_authenticator_key_hiding" (parent := "ratcheted_authenticator") (lean := "RatchetedAuthenticator.hiddenAuth, RatchetedAuthenticator.authHideExpWithInitKey, RatchetedAuthenticator.authHideExp, RatchetedAuthenticator.authHideAdvantage") (uses := "ratcheted_authenticator")
Let $`\mathsf{Auth}` be a {bpref "ratcheted_authenticator"}[ratcheted authenticator]
with initial-key space $`\mathcal I_{\mathsf{CKA}}` and epoch-key space $`E`, and fix an initial
key $`I_{\mathsf{CKA}}\in\mathcal I_{\mathsf{CKA}}`. The *key-hiding game*
$`\mathsf{Hide}^b_{\mathsf{Auth}}`, for a bit $`b`, captures that updating a hidden authenticator
state with a uniform epoch key reveals nothing about that key:
- an adversary chooses an epoch $`e`;
- the experiment draws uniform keys $`u_0,u_1,\kappa\in E`, where $`u_0` and $`\kappa` model the
  epoch keys of $`e` and $`e-1` and $`u_1` is independent of them;
- the adversary receives $`u_b` and may query, any number of times, oracles $`\O_{\mathsf{Auth}}`
  that, for an authenticator state $`a` of its choice, compute and verify tags under the hidden
  state $`s_a` of epoch $`e` and return its successor $`\mathsf{Update}(s_a,e,u_0)`;
- the adversary outputs a guess $`b'` for $`b`.

*Adversary.* A key-hiding adversary $`\mathcal B` consists of two probabilistic algorithms:

- $`\mathcal B.\mathsf{context}()` outputs the epoch $`e\in\mathbb N` and an adversary state
  $`\sigma`;
- $`\mathcal B.\mathsf{guess}^{\O_{\mathsf{Auth}}}(\sigma,k)` receives $`\sigma` and a challenge
  key $`k\in E`, queries $`\O_{\mathsf{Auth}}`, and outputs a bit.

::::::gameGrid
:::::gameCell "\\mathsf{Hide}^b_{\\mathsf{Auth}}(I_{\\mathsf{CKA}},\\mathcal B)" (kind := "compact") (open := true)
$`\begin{array}{l}
(e,\sigma)\sample\mathcal B.\mathsf{context}() \\
u_0,u_1,\kappa\sample E \\
b'\sample\mathcal B.\mathsf{guess}^{\O_{\mathsf{Auth}}}(\sigma,u_b) \\
\Return b'
\end{array}`

:::leanPillCaption "$`\\mathsf{Hide}^b_{\\mathsf{Auth}}(I_{\\mathsf{CKA}},\\mathcal B)`"
:::

```anchor authHideExpWithInitKey (project := ".") (module := SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding)
def authHideExpWithInitKey [SampleableType EpochKey] (ik : InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let (e, st) ← adv.context
  let u₀ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let u₁ ← ($ᵗ EpochKey : ProbComp EpochKey)
  let κ ← ($ᵗ EpochKey : ProbComp EpochKey)
  adv.guess st (if real then u₀ else u₁) (hiddenAuth auth e ik κ u₀)
```
:::::

:::::gameCell "\\O_{\\mathsf{Auth}}" (kind := "compact") (open := true) (state := "e,I_{\\mathsf{CKA}},\\kappa,u_0")
$`\begin{array}{l}
t=\max(0,e-1) \\
\pcommentline{\text{hidden state of epoch }e} \\
s_a=\begin{cases}\mathsf{Init}(I_{\mathsf{CKA}},1)&\text{if }e=1\\\mathsf{Update}(a,t,\kappa)&\text{otherwise}\end{cases} \\
\O^H_{\mathsf{Mac}}(a,h)=\mathsf{Mac}_H(s_a,e,h) \\[2pt]
\O^H_{\mathsf{Verify}}(a,h,\tau)=\mathsf{Verify}_H(s_a,e,h,\tau) \\
\pcommentline{\text{ciphertexts at }t\text{, as in ML-KEM Braid}} \\
\O^C_{\mathsf{Mac}}(a,c)=\mathsf{Mac}_C(s_a,t,c) \\[2pt]
\O^C_{\mathsf{Verify}}(a,c,\tau)=\mathsf{Verify}_C(s_a,t,c,\tau) \\[2pt]
\O_{\mathsf{Update}}(a)=\mathsf{Update}(s_a,e,u_0)
\end{array}`

:::leanPillCaption "$`\\O_{\\mathsf{Auth}}`"
:::

```anchor hiddenAuth (project := ".") (module := SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding)
def hiddenAuth (e : ℕ) (ik : InitKey) (κ u₀ : EpochKey) :
    HiddenAuth AuthState Header Ciphertext Mac :=
  let hidden a := if e = 1 then auth.init ik 1 else auth.update a (e - 1) κ
  { macHeader a h := auth.macHeader (hidden a) e h
    verifyHeader a h τ := auth.verifyHeader (hidden a) e h τ
    macCiphertext a c := auth.macCiphertext (hidden a) (e - 1) c
    verifyCiphertext a c τ := auth.verifyCiphertext (hidden a) (e - 1) c τ
    next a := auth.update (hidden a) e u₀
    verifyHeader_correct a h := auth.verifyHeader_correct (hidden a) e h
    verifyCiphertext_correct a c := auth.verifyCiphertext_correct (hidden a) (e - 1) c }
```
:::::
::::::

*Advantage.* Let $`\mathcal D` be a distribution on $`\mathcal I_{\mathsf{CKA}}`. The key-hiding
advantage of $`\mathcal B` for initial keys drawn from $`\mathcal D` is the absolute difference
between the acceptance probabilities $`p_0` and $`p_1` of the two games, each taken over a draw
of the initial key:

$$`\begin{aligned}
\Adv{\mathsf{hide}}{\mathsf{Auth}}(\mathcal B)
  &= \left|p_0-p_1\right|, \\
p_b &= \Pr\bigl[I_{\mathsf{CKA}}\sample\mathcal D;\
  \mathsf{Hide}^b_{\mathsf{Auth}}(I_{\mathsf{CKA}},\mathcal B)=1\bigr]
  \quad\text{for } b\in\{0,1\}.
\end{aligned}`

In the {bpref "spqr_protocol_security"}[SPQR security theorem], $`\mathcal D` is the distribution
of the initial keys sampled by $`\Init\text{-}\KeyGen`.

:::leanPillCaption "Experiment over the initial-key distribution"
:::

```anchor authHideExp (project := ".") (module := SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding)
def authHideExp [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) (real : Bool) :
    ProbComp Bool := do
  let ik ← sampleInitKey
  authHideExpWithInitKey auth ik adv real
```

:::leanPillCaption "Key-hiding advantage"
:::

```anchor authHideAdvantage (project := ".") (module := SecureMessaging.SCKA.RatchetedAuthenticator.KeyHiding)
noncomputable def authHideAdvantage [SampleableType EpochKey] (sampleInitKey : ProbComp InitKey)
    (adv : AuthHideAdversary EpochKey AuthState Header Ciphertext Mac) : ℝ :=
  (𝒟[authHideExp auth sampleInitKey adv true].boolDist
    𝒟[authHideExp auth sampleInitKey adv false]).toReal
```
:::::::
