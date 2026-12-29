import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.Notation
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.SCKAAdversary
import SecureMessagingDocs.Visuals.SCKAKeyMaterial
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.Defs
import SecureMessaging.SCKA.Security
import SecureMessaging.SCKA.Correctness.Transfer

/-! # Blueprint chapter: SCKA Definitions -/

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

#doc (Manual) "SCKA Definitions" =>

:::group "cka_protocols"
SCKA protocol constructions.
:::

:::group "cka_protocols_scka"
SCKA.
:::

:::defTitle "scka_scheme" "SCKA protocol scheme"
:::

:::::::definition "scka_scheme" (parent := "cka_protocols_scka") (lean := "SCKAScheme") (tags := "gh-183")
Adapted from {Informal.citet SCKA25}[], Definition 3.1 and Figure 1.

An SCKA scheme is defined by the parameters and algorithms described below, with explicit randomness-leaking send variants.

::::::gameGrid
:::::gameCell "\\textsf{Notation}" (kind := "scheme-notation")
::::table -header
*
  *
    * $`\lambda`: security parameter.
    * $`\mathcal{I}_{\mathsf{CKA}}`: initial key space.
    * $`\mathcal{I}`: derived key space.
    * $`\stA`, $`\stB`: local states of A and B.
    * $`\rho`: protocol message.
  *
    * $`(t,I)\in(\mathbb{N}\times\mathcal{I})\cup\{(\bot,\bot)\}`:
      an epoch and its derived key, or $`(\bot,\bot)` if no key is derived.
    * $`t_\A^\mathsf{snd},t_\B^\mathsf{snd}\in\mathbb{N}`: key epochs safe for sending messages.
    * $`t_\A^\mathsf{rcv},t_\B^\mathsf{rcv}\in\mathbb{N}`: sending epochs of received messages.
::::
:::::

:::::gameCell "\\textsf{Algorithms}" (kind := "scheme-algorithms")
$`\Init\text{-}\KeyGen(1^\lambda)` samples the initial key
$`I_{\mathsf{CKA}}\in\mathcal{I}_{\mathsf{CKA}}` shared by $`\InitA` and $`\InitB`.

::::table -header
*
  * *Party A*

    $`\InitA(I_{\mathsf{CKA}})\to\stA`: On input an initial key $`I_{\mathsf{CKA}}\in\mathcal{I}_{\mathsf{CKA}}`, output an initial state $`\stA` for party A.

    $`\SendA(\stA)\to((t_{I_\A},I_\A),\rho,t^\mathsf{snd}_\A,\stA')`: On input a state $`\stA` of party A, output a pair $`(t_{I_\A},I_\A)\in(\mathbb{N}\times\mathcal{I})\cup\{(\bot,\bot)\}` of epoch counter and key, a message $`\rho`, a sending epoch $`t^\mathsf{snd}_\A`, and an updated state $`\stA'`.

    $`\SendARLeak(\stA)\to((t_{I_\A},I_\A),\rho,t^\mathsf{snd}_\A,\stA',r)`: As $`\SendA`, also outputting the randomness $`r` used for the send.

    $`\RecA(\stA,\rho)\to((t_{I_\B},I_\B),t^\mathsf{rcv}_\A,\stA')`: On input a state $`\stA` of party A and a message $`\rho`, output a pair $`(t_{I_\B},I_\B)\in(\mathbb{N}\times\mathcal{I})\cup\{(\bot,\bot)\}` of epoch counter and key, a receiving epoch $`t^\mathsf{rcv}_\A`, and an updated state $`\stA'`. This algorithm is deterministic.

  * *Party B*

    $`\InitB(I_{\mathsf{CKA}})\to\stB`: On input an initial key $`I_{\mathsf{CKA}}\in\mathcal{I}_{\mathsf{CKA}}`, output an initial state $`\stB` for party B.

    $`\SendB(\stB)\to((t_{I_\B},I_\B),\rho,t^\mathsf{snd}_\B,\stB')`: On input a state $`\stB` of party B, output a pair $`(t_{I_\B},I_\B)\in(\mathbb{N}\times\mathcal{I})\cup\{(\bot,\bot)\}` of epoch counter and key, a message $`\rho`, a sending epoch $`t^\mathsf{snd}_\B`, and an updated state $`\stB'`.

    $`\SendBRLeak(\stB)\to((t_{I_\B},I_\B),\rho,t^\mathsf{snd}_\B,\stB',r)`: As $`\SendB`, also outputting the randomness $`r` used for the send.

    $`\RecB(\stB,\rho)\to((t_{I_\A},I_\A),t^\mathsf{rcv}_\B,\stB')`: On input a state $`\stB` of party B and a message $`\rho`, output a pair $`(t_{I_\A},I_\A)\in(\mathbb{N}\times\mathcal{I})\cup\{(\bot,\bot)\}` of epoch counter and key, a receiving epoch $`t^\mathsf{rcv}_\B`, and an updated state $`\stB'`. This algorithm is deterministic.
::::
:::::

::::::

:::leanPillCaption "SCKA algorithms and their input and output types"
:::

```anchor SCKAScheme (project := ".") (module := SecureMessaging.SCKA.Defs)
structure SCKAScheme (m : Type → Type u) [Monad m] (IK StA StB I Rho Rand : Type) where
  /-- Samples the initial common value. -/
  initKeyGen : m IK
  /-- Initializes A's local state from the initial key. -/
  initA : IK → m StA
  /-- Initializes B's local state from the initial key. -/
  initB : IK → m StB
  /-- Party A's send: returns an optional (epoch,key) pair, the message sent to B,
  the sending epoch, and A's next state. -/
  sendA : StA → m (Option (Option (ℕ × I) × Rho × ℕ × StA))
  /-- Party A's randomness-leaking send: also returns the randomness used for the send. -/
  sendArleak : StA → m (Option (Option (ℕ × I) × Rho × ℕ × StA × Rand))
  /-- Party A's receive: returns the optional derived (epoch,key) pair, the receiving
  epoch, and A's next state. -/
  recvA : StA → Rho → Option (Option (ℕ × I) × ℕ × StA)
  /-- Party B's send: returns an optional (epoch,key) pair, the message sent to A,
  the sending epoch, and B's next state. -/
  sendB : StB → m (Option (Option (ℕ × I) × Rho × ℕ × StB))
  /-- Party B's randomness-leaking send: also returns the randomness used for the send. -/
  sendBrleak : StB → m (Option (Option (ℕ × I) × Rho × ℕ × StB × Rand))
  /-- Party B's receive: returns the optional derived (epoch,key) pair, the receiving
  epoch, and B's next state. -/
  recvB : StB → Rho → Option (Option (ℕ × I) × ℕ × StB)
```

::::::gameGrid
:::::gameCell "\\textsf{Illustration}" (kind := "scheme-diagram")
One possible schedule: either party may send repeatedly without waiting for a reply.

$$`\begin{array}{rcccl}
 & \textsf{Party A} & & \textsf{Party B} & \\
 & \boxed{\InitA} & \xleftarrow{\hspace{1.5em}I\hspace{1.5em}}\boxed{\Init\text{-}\KeyGen}\xrightarrow{\hspace{1.5em}I\hspace{1.5em}} & \boxed{\InitB} & \\
 & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & \\
 & \boxed{\SendA} & \xrightarrow{\hspace{7em}\rho_1\hspace{7em}} & \boxed{\RecB} & \\
 & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & \\
 & \boxed{\SendA} & \xrightarrow{\hspace{7em}\rho_2\hspace{7em}} & \boxed{\RecB} & \\
 & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & \\
 & \boxed{\RecA} & \xleftarrow{\hspace{7em}\rho_3\hspace{7em}} & \boxed{\SendB}\mathrlap{\to(t,I_\B)} & \phantom{\to(t,I_\B)} \\
 & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & \\
 & \boxed{\RecA} & \xleftarrow{\hspace{7em}\rho_4\hspace{7em}} & \boxed{\SendB} & \\
 & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & & \Big\downarrow\mathrlap{\,\scriptstyle\mathsf{st}} & \\
 \phantom{(t,I_\A)\gets} & \mathllap{(t,I_\A)\gets}\boxed{\RecA} & \xleftarrow{\hspace{7em}\rho_5\hspace{7em}} & \boxed{\SendB} & \\
 & & I_\A\overset{?}{=}I_\B & &
\end{array}`
:::::
::::::
:::::::

:::defTitle "scka_oracles" "SCKA game state and oracles"
:::

:::::::definition "scka_oracles" (parent := "cka_protocols_scka") (lean := "SCKAScheme.VulnerableEpochs, SCKAScheme.GameState, SCKAScheme.initGameState, SCKAScheme.oracleSendA, SCKAScheme.oracleSendB, SCKAScheme.oracleSendArleak, SCKAScheme.oracleSendBrleak, SCKAScheme.oracleRecvA, SCKAScheme.oracleRecvB, SCKAScheme.oracleChall, SCKAScheme.oracleCorruptA, SCKAScheme.oracleCorruptB, SCKAScheme.sckaCorrectnessSpec, SCKAScheme.sckaCorrectnessImpl, SCKAScheme.SCKACorrectnessAdversary, SCKAScheme.sckaSecuritySpec, SCKAScheme.sckaSecurityImpl, SCKAScheme.SCKAAdversary, SCKAScheme.SendQueryBound, SCKAScheme.SecuritySendQueryBound") (uses := "scka_scheme")
Game state and oracles adapted from {Informal.citet SCKA25}[], Figure 1.
We extend the vulnerable-epoch model to randomness leakage and modify the leaking-send
oracles accordingly. The changes are boxed.

::::::gameGrid
:::::gameCell "\\textsf{Vulnerable epochs}" (kind := "scheme")
For each party $`X\in\{\A,\B\}`, let $`\mathsf{St}_X` be its state space and $`R_X` the
space of randomness values returned by its leaking-send algorithm. The game is
parametrised by

- $`\mathsf{vuln}^{\mathsf{corr}}_X:\mathsf{St}_X\to\mathcal P_{\mathrm{fin}}(\mathbb N)`, the epochs
  exposed by corruption of a state $`\mathsf{st}\in\mathsf{St}_X`;
- $`\boxed{\mathsf{vuln}^{\mathsf{rleak}}_X:\mathsf{St}_X\times R_X\to\mathcal P_{\mathrm{fin}}(\mathbb N)}`,
  the epochs exposed by leaking the randomness $`r\in R_X` of a send operation from
  state $`\mathsf{st}\in\mathsf{St}_X`.

:::leanPillCaption "Epochs exposed by corruption and randomness leakage"
:::

```anchor VulnerableEpochs (project := ".") (module := SecureMessaging.SCKA.Defs)
structure VulnerableEpochs (St Rand : Type) where
  /-- Vulnerable epochs following state exposure. -/
  corrupt : St → Finset ℕ
  /-- Vulnerable epochs following randomness leakage, for the coins of a send from the
  given state. -/
  rleak : St → Rand → Finset ℕ
```
:::::

:::::gameCell "\\textsf{Illustration: key material and vulnerable epochs}" (kind := "scheme")
:::sckaKeyMaterialIllustration
:::
:::::

:::::gameCell "\\textsf{Game state}" (kind := "scheme")
The game state consists of:

- $`\stA`, $`\stB`: local protocol states for parties A and B.
- $`\mathsf{Key}[\A,t]`, $`\mathsf{Key}[\B,t]`: keys output by A and B for epoch $`t`,
  retained in the game after local erasure.
- $`\mathsf{Msg}[\A,n]`, $`\mathsf{Msg}[\B,n]`: $`n`-th messages sent by A and B, with their sending epochs.
- $`n_\A`, $`n_\B`: numbers of successful sends by A and B.
- $`t^\mathsf{cur}_\A`, $`t^\mathsf{cur}_\B`: current epochs of A and B.
- $`\mathsf{Exposed}\subseteq\mathbb{N}`: epochs exposed by corruption and randomness leakage oracle calls.
- $`\mathsf{Challenged}\subseteq\mathbb{N}`: epochs $`t` for which $`\OChall(t)` has returned a key.
- $`\mathsf{correct}`: whether all correctness assertions have held.

:::leanPillCaption "Protocol states, key and message tables, and exposed and challenged epochs"
:::

```anchor SCKAGameState (project := ".") (module := SecureMessaging.SCKA.Defs)
structure GameState (StA StB I Rho : Type) where
  /-- Local protocol state for party A. -/
  stA : StA
  /-- Local protocol state for party B. -/
  stB : StB
  /-- Key table for A: `Key[A, t]`. -/
  keyA : ℕ → Option I
  /-- Key table for B: `Key[B, t]`. -/
  keyB : ℕ → Option I
  /-- Transit array for A's messages: `Msg[A, n] = (ρ, t^snd)`. -/
  msgA : ℕ → Option (Rho × ℕ)
  /-- Transit array for B's messages: `Msg[B, n] = (ρ, t^snd)`. -/
  msgB : ℕ → Option (Rho × ℕ)
  /-- Number of messages A has sent. -/
  nA : ℕ
  /-- Number of messages B has sent. -/
  nB : ℕ
  /-- A's current epoch `t^cur_A`. -/
  tcurA : ℕ
  /-- B's current epoch `t^cur_B`. -/
  tcurB : ℕ
  /-- Epochs exposed through corruption or randomness leakage. -/
  exposed : Finset ℕ
  /-- Epochs whose challenges were successfully answered. -/
  challenged : Finset ℕ
  /-- Whether all correctness asserts have held so far. -/
  correct : Bool
```
:::::

:::::gameCell "\\mathsf{Init}()" (kind := "game")
$`\begin{array}{l}
\pcommentline{\text{Initial game state of every experiment}} \\
I_{\mathsf{CKA}}\sample\Init\text{-}\KeyGen(1^\lambda);\quad
  \stA\sample\InitA(I_{\mathsf{CKA}});\quad\stB\sample\InitB(I_{\mathsf{CKA}}); \\
\mathsf{Key}[P,t]\gets\bot;\quad\mathsf{Msg}[P,n]\gets\bot;\quad
  n_\A,n_\B,t^\mathsf{cur}_\A,t^\mathsf{cur}_\B\gets0;\quad
  \mathsf{Exposed},\mathsf{Challenged}\gets\emptyset;\quad
  \mathsf{correct}\gets\mathsf{true}; \\
\Return(\stA,\stB,\mathsf{Key},\mathsf{Msg},n_\A,n_\B,
  t^\mathsf{cur}_\A,t^\mathsf{cur}_\B,\mathsf{Exposed},\mathsf{Challenged},\mathsf{correct})
\end{array}`

:::leanPillCaption "Initial game state"
:::

```anchor initGameState (project := ".") (module := SecureMessaging.SCKA.Defs)
def initGameState (stA : StA) (stB : StB) : GameState StA StB I Rho :=
  { stA, stB,
    keyA := fun _ => none, keyB := fun _ => none,
    msgA := fun _ => none, msgB := fun _ => none,
    nA := 0, nB := 0, tcurA := 0, tcurB := 0,
    exposed := ∅, challenged := ∅, correct := true }
```
:::::

:::::gameCell "\\textsf{Oracle sets for correctness and security}" (kind := "scheme")
$$`\Ocor=\{\OSendA,\OSendB,\ORecA(n),\ORecB(n)\}`

$`\begin{array}{ll}
\OSendA & \text{Trigger A to send a message to B.} \\
\OSendB & \text{Trigger B to send a message to A.} \\
\ORecA(n) & \text{Deliver B's recorded message }n\text{ to A.} \\
\ORecB(n) & \text{Deliver A's recorded message }n\text{ to B.}
\end{array}`
:::leanPillCaption "Correctness oracle interface"
:::

```anchor sckaCorrectnessSpec (project := ".") (module := SecureMessaging.SCKA.Defs)
abbrev sckaCorrectnessSpec (Rho : Type) :=
  unifSpec                                  -- Uniform randomness
  + (Unit →ₒ Option (ℕ × Option ℕ × Rho))       -- O-Send-A
  + (Unit →ₒ Option (ℕ × Option ℕ × Rho))       -- O-Send-B
  + (ℕ →ₒ Option (ℕ × Option ℕ))                -- O-Recv-A
  + (ℕ →ₒ Option (ℕ × Option ℕ))                -- O-Recv-B
```

:::leanPillCaption "Correctness oracle implementation"
:::

```anchor sckaCorrectnessImpl (project := ".") (module := SecureMessaging.SCKA.Defs)
def sckaCorrectnessImpl [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (sckaCorrectnessSpec Rho)
      (StateT (GameState StA StB I Rho) ProbComp) :=
  oracleUnif StA StB I Rho
    + oracleSendA scka + oracleSendB scka
    + oracleRecvA scka + oracleRecvB scka
```

:::leanPillCaption "Correctness adversary"
:::

```anchor SCKACorrectnessAdversary (project := ".") (module := SecureMessaging.SCKA.Defs)
abbrev SCKACorrectnessAdversary (Rho : Type) :=
  OracleComp (sckaCorrectnessSpec Rho) Bool
```

$$`\Osec=\Ocor\cup
\{\OSendARLeak,\OSendBRLeak,\OChall(t),\OCorrA,\OCorrB\}`

In addition to $`\Ocor`:

$`\begin{array}{ll}
\OSendARLeak & \text{Trigger A to send and reveal the randomness used.} \\
\OSendBRLeak & \text{Trigger B to send and reveal the randomness used.} \\
\OChall(t) & \text{Real or random key challenge for epoch }t\text{.} \\
\OCorrA & \text{Reveal A's current local state.} \\
\OCorrB & \text{Reveal B's current local state.}
\end{array}`

:::leanPillCaption "Security oracle interface"
:::

```anchor sckaSecuritySpec (project := ".") (module := SecureMessaging.SCKA.Defs)
abbrev sckaSecuritySpec (StA StB I Rho Rand : Type) :=
  sckaCorrectnessSpec Rho
  + (Unit →ₒ Option (ℕ × Option ℕ × Rho × Rand))    -- O-Send-A-rleak
  + (Unit →ₒ Option (ℕ × Option ℕ × Rho × Rand))    -- O-Send-B-rleak
  + (ℕ →ₒ Option I)                                  -- O-Chall t
  + (Unit →ₒ Option StA)                             -- O-Corrupt-A
  + (Unit →ₒ Option StB)                             -- O-Corrupt-B
```

:::leanPillCaption "Security oracle implementation"
:::

```anchor sckaSecurityImpl (project := ".") (module := SecureMessaging.SCKA.Defs)
def sckaSecurityImpl (isRandom : Bool) (vulnA : VulnerableEpochs StA Rand)
    (vulnB : VulnerableEpochs StB Rand)
    [SampleableType I] [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (sckaSecuritySpec StA StB I Rho Rand)
      (StateT (GameState StA StB I Rho) ProbComp) :=
  sckaCorrectnessImpl scka
    + oracleSendArleak vulnA.rleak scka + oracleSendBrleak vulnB.rleak scka
    + oracleChall isRandom StA StB I Rho
    + oracleCorruptA vulnA.corrupt StB I Rho + oracleCorruptB vulnB.corrupt StA I Rho
```

:::leanPillCaption "Security adversary"
:::

```anchor SCKAAdversary (project := ".") (module := SecureMessaging.SCKA.Defs)
abbrev SCKAAdversary (StA StB I Rho Rand : Type) :=
  OracleComp (sckaSecuritySpec StA StB I Rho Rand) Bool
```

An adversary makes *at most* $`q` *sends* if, on every path of oracle answers, it makes at most
$`q` queries in total to the send oracles of both parties, leaking sends included.

:::leanPillCaption "At most $`q` sends"
:::

```anchor SecuritySendQueryBound (project := ".") (module := SecureMessaging.SCKA.Defs)
def SecuritySendQueryBound (adv : SCKAAdversary StA StB I Rho Rand) (q : ℕ) : Prop :=
  adv.IsQueryBoundP (fun t => sckaSecuritySpec.isSendQuery t = true) q
```

:::::

:::::gameCell "\\OSendA" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Send from A to B}} \\
((t_{I_\A},I_\A),\rho,t^\mathsf{snd}_\A,\stA')
  \sample \SendA(\stA); \\
\pcommentline{\text{Correctness: }\textit{epoch monotonicity}} \\
\pcommentline{\text{the sending epoch is at least the current epoch}} \\
\mathsf{assert}\;t^\mathsf{snd}_\A\ge t^\mathsf{cur}_\A; \\
t^\mathsf{cur}_\A\gets t^\mathsf{snd}_\A; \\
\pif\;(t_{I_\A},I_\A)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\A}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\A}]\in\{I_\A,\bot\}; \\
\quad\mathsf{Key}[\A,t_{I_\A}]\gets I_\A; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{snd}_\A\},\;
  \mathsf{Key}[\A,t]\ne\bot; \\
\pcommentline{\text{Record message for delivery}} \\
\mathsf{Msg}[\A,{+}{+}n_\A]\gets(\rho,t^\mathsf{snd}_\A); \\
\stA\gets\stA'; \\
\Return(t^\mathsf{snd}_\A,t_{I_\A},\rho)
\end{array}`

:::leanPillCaption "A's send oracle and correctness checks"
:::

```anchor oracleSendA (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleSendA [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Rho))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    match ← liftM (scka.sendA state.stA) with
    | none => pure none
    | some (keyOpt, ρ, tsnd, stA') =>
      let assertMonotonicity := state.tcurA ≤ tsnd
      let assertKnownPrefix (keyA : ℕ → Option I) :=
        (List.range (tsnd + 1)).all (fun t => t = 0 || (keyA t).isSome)
      let nA' := state.nA + 1
      let msgA' := Function.update state.msgA nA' (some (ρ, tsnd))
      match keyOpt with
      | none =>
        set { state with
          stA := stA', tcurA := tsnd, msgA := msgA', nA := nA',
          correct := state.correct && assertMonotonicity && assertKnownPrefix state.keyA }
        return some (tsnd, none, ρ)
      | some (tI, key) =>
        let assertUniqueEpochs := (state.keyA tI).isNone
        let assertConsistentKeys := (state.keyB tI).isNone || state.keyB tI == some key
        let keyA' := Function.update state.keyA tI (some key)
        set { state with
          stA := stA', tcurA := tsnd, keyA := keyA', msgA := msgA', nA := nA',
          correct := state.correct
            && assertMonotonicity && assertUniqueEpochs
            && assertConsistentKeys && assertKnownPrefix keyA' }
        return some (tsnd, some tI, ρ)⟩
```
:::::

:::::gameCell "\\OSendB" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Send from B to A}} \\
((t_{I_\B},I_\B),\rho,t^\mathsf{snd}_\B,\stB')
  \sample \SendB(\stB); \\
\pcommentline{\text{Correctness: }\textit{epoch monotonicity}} \\
\pcommentline{\text{the sending epoch is at least the current epoch}} \\
\mathsf{assert}\;t^\mathsf{snd}_\B\ge t^\mathsf{cur}_\B; \\
t^\mathsf{cur}_\B\gets t^\mathsf{snd}_\B; \\
\pif\;(t_{I_\B},I_\B)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\B}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\B}]\in\{I_\B,\bot\}; \\
\quad\mathsf{Key}[\B,t_{I_\B}]\gets I_\B; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{snd}_\B\},\;
  \mathsf{Key}[\B,t]\ne\bot; \\
\pcommentline{\text{Record message for delivery}} \\
\mathsf{Msg}[\B,{+}{+}n_\B]\gets(\rho,t^\mathsf{snd}_\B); \\
\stB\gets\stB'; \\
\Return(t^\mathsf{snd}_\B,t_{I_\B},\rho)
\end{array}`

:::leanPillCaption "B's send oracle and correctness checks"
:::

```anchor oracleSendB (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleSendB [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Rho))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    match ← liftM (scka.sendB state.stB) with
    | none => pure none
    | some (keyOpt, ρ, tsnd, stB') =>
      let assertMonotonicity := state.tcurB ≤ tsnd
      let assertKnownPrefix (keyB : ℕ → Option I) :=
        (List.range (tsnd + 1)).all (fun t => t = 0 || (keyB t).isSome)
      let nB' := state.nB + 1
      let msgB' := Function.update state.msgB nB' (some (ρ, tsnd))
      match keyOpt with
      | none =>
        set { state with
          stB := stB', tcurB := tsnd, msgB := msgB', nB := nB',
          correct := state.correct && assertMonotonicity && assertKnownPrefix state.keyB }
        return some (tsnd, none, ρ)
      | some (tI, key) =>
        let assertUniqueEpochs := (state.keyB tI).isNone
        let assertConsistentKeys := (state.keyA tI).isNone || state.keyA tI == some key
        let keyB' := Function.update state.keyB tI (some key)
        set { state with
          stB := stB', tcurB := tsnd, keyB := keyB', msgB := msgB', nB := nB',
          correct := state.correct
            && assertMonotonicity && assertUniqueEpochs
              && assertConsistentKeys && assertKnownPrefix keyB' }
        return some (tsnd, some tI, ρ)⟩
```
:::::

:::::gameCell "\\OSendARLeak" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Send from A to B; reveal randomness}} \\
((t_{I_\A},I_\A),\rho,t^\mathsf{snd}_\A,\stA',r)
  \sample \SendARLeak(\stA); \\
\pcommentline{\text{Vulnerable epochs following randomness leakage}} \\
\boxed{\mathsf{vuln}\gets\mathsf{vuln}^{\mathsf{rleak}}_\A(\stA,r)}; \\
\pcommentline{\text{Reject exposure of challenged epochs}} \\
\req\;\mathsf{vuln}\cap\mathsf{Challenged}=\emptyset; \\
\mathsf{Exposed}\gets\mathsf{Exposed}\cup\mathsf{vuln}; \\
\pcommentline{\text{Correctness: }\textit{epoch monotonicity}} \\
\pcommentline{\text{the sending epoch is at least the current epoch}} \\
\mathsf{assert}\;t^\mathsf{snd}_\A\ge t^\mathsf{cur}_\A; \\
t^\mathsf{cur}_\A\gets t^\mathsf{snd}_\A; \\
\pif\;(t_{I_\A},I_\A)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\A}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\A}]\in\{I_\A,\bot\}; \\
\quad\mathsf{Key}[\A,t_{I_\A}]\gets I_\A; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{snd}_\A\},\;
  \mathsf{Key}[\A,t]\ne\bot; \\
\pcommentline{\text{Record message for delivery}} \\
\mathsf{Msg}[\A,{+}{+}n_\A]\gets(\rho,t^\mathsf{snd}_\A); \\
\stA\gets\stA'; \\
\Return(t^\mathsf{snd}_\A,t_{I_\A},\rho,r)
\end{array}`

:::leanPillCaption "A's leaking-send oracle and exposure guard"
:::

```anchor oracleSendArleak (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleSendArleak [DecidableEq I] (vulnRleakA : StA → Rand → Finset ℕ)
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Rho × Rand))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    match ← liftM (scka.sendArleak state.stA) with
    | none => pure none
    | some (keyOpt, ρ, tsnd, stA', rand) =>
      let vuln' := vulnRleakA state.stA rand
      -- req vuln' ∩ Challenged = ∅
      if vuln' ∩ state.challenged ≠ ∅ then pure none
      else
        let exposed' := state.exposed ∪ vuln'
        let assertMonotonicity := state.tcurA ≤ tsnd
        let assertKnownPrefix (keyA : ℕ → Option I) :=
          (List.range (tsnd + 1)).all (fun t => t = 0 || (keyA t).isSome)
        let nA' := state.nA + 1
        let msgA' := Function.update state.msgA nA' (some (ρ, tsnd))
        match keyOpt with
        | none =>
          set { state with
            stA := stA', tcurA := tsnd, exposed := exposed',
            msgA := msgA', nA := nA',
            correct := state.correct && assertMonotonicity && assertKnownPrefix state.keyA }
          return some (tsnd, none, ρ, rand)
        | some (tI, key) =>
          let assertUniqueEpochs := (state.keyA tI).isNone
          let assertConsistentKeys := (state.keyB tI).isNone || state.keyB tI == some key
          let keyA' := Function.update state.keyA tI (some key)
          set { state with
            stA := stA', tcurA := tsnd, exposed := exposed', keyA := keyA',
            msgA := msgA', nA := nA',
            correct := state.correct
              && assertMonotonicity && assertUniqueEpochs
              && assertConsistentKeys && assertKnownPrefix keyA' }
          return some (tsnd, some tI, ρ, rand)⟩
```
:::::

:::::gameCell "\\OSendBRLeak" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Send from B to A; reveal randomness}} \\
((t_{I_\B},I_\B),\rho,t^\mathsf{snd}_\B,\stB',r)
  \sample \SendBRLeak(\stB); \\
\pcommentline{\text{Vulnerable epochs following randomness leakage}} \\
\boxed{\mathsf{vuln}\gets\mathsf{vuln}^{\mathsf{rleak}}_\B(\stB,r)}; \\
\pcommentline{\text{Reject exposure of challenged epochs}} \\
\req\;\mathsf{vuln}\cap\mathsf{Challenged}=\emptyset; \\
\mathsf{Exposed}\gets\mathsf{Exposed}\cup\mathsf{vuln}; \\
\pcommentline{\text{Correctness: }\textit{epoch monotonicity}} \\
\pcommentline{\text{the sending epoch is at least the current epoch}} \\
\mathsf{assert}\;t^\mathsf{snd}_\B\ge t^\mathsf{cur}_\B; \\
t^\mathsf{cur}_\B\gets t^\mathsf{snd}_\B; \\
\pif\;(t_{I_\B},I_\B)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\B}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\B}]\in\{I_\B,\bot\}; \\
\quad\mathsf{Key}[\B,t_{I_\B}]\gets I_\B; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{snd}_\B\},\;
  \mathsf{Key}[\B,t]\ne\bot; \\
\pcommentline{\text{Record message for delivery}} \\
\mathsf{Msg}[\B,{+}{+}n_\B]\gets(\rho,t^\mathsf{snd}_\B); \\
\stB\gets\stB'; \\
\Return(t^\mathsf{snd}_\B,t_{I_\B},\rho,r)
\end{array}`

:::leanPillCaption "B's leaking-send oracle and exposure guard"
:::

```anchor oracleSendBrleak (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleSendBrleak [DecidableEq I] (vulnRleakB : StB → Rand → Finset ℕ)
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (Unit →ₒ Option (ℕ × Option ℕ × Rho × Rand))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    match ← liftM (scka.sendBrleak state.stB) with
    | none => pure none
    | some (keyOpt, ρ, tsnd, stB', rand) =>
      let vuln' := vulnRleakB state.stB rand
      if vuln' ∩ state.challenged ≠ ∅ then pure none
      else
        let exposed' := state.exposed ∪ vuln'
        let assertMonotonicity := state.tcurB ≤ tsnd
        let assertKnownPrefix (keyB : ℕ → Option I) :=
          (List.range (tsnd + 1)).all (fun t => t = 0 || (keyB t).isSome)
        let nB' := state.nB + 1
        let msgB' := Function.update state.msgB nB' (some (ρ, tsnd))
        match keyOpt with
        | none =>
          set { state with
            stB := stB', tcurB := tsnd, exposed := exposed',
            msgB := msgB', nB := nB',
            correct := state.correct && assertMonotonicity && assertKnownPrefix state.keyB }
          return some (tsnd, none, ρ, rand)
        | some (tI, key) =>
          let assertUniqueEpochs := (state.keyB tI).isNone
          let assertConsistentKeys := (state.keyA tI).isNone || state.keyA tI == some key
          let keyB' := Function.update state.keyB tI (some key)
          set { state with
            stB := stB', tcurB := tsnd, exposed := exposed', keyB := keyB',
            msgB := msgB', nB := nB',
            correct := state.correct
              && assertMonotonicity && assertUniqueEpochs
              && assertConsistentKeys && assertKnownPrefix keyB' }
          return some (tsnd, some tI, ρ, rand)⟩
```
:::::

:::::gameCell "\\ORecA(n)" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Deliver B's message n to A}} \\
\req\;\mathsf{Msg}[\B,n]\ne\bot; \\
(\rho,t^\mathsf{snd}_\B)\gets\mathsf{Msg}[\B,n]; \\
r\getsval\RecA(\stA,\rho); \\
\pcommentline{\text{Correctness: }\textit{successful delivery}} \\
\pcommentline{\text{a party accepts every message sent by the other party}} \\
\pif\;r=\bot\;\pthen\;
  \mathsf{correct}\gets\mathsf{false};\;\Return\bot; \\
((t_{I_\B},I_\B),t^\mathsf{rcv}_\A,\stA')\gets r; \\
\pcommentline{\text{Correctness: }\textit{matching epochs}} \\
\pcommentline{\text{the receiving epoch equals the sending epoch}} \\
\mathsf{assert}\;t^\mathsf{rcv}_\A=t^\mathsf{snd}_\B; \\
t^\mathsf{cur}_\A\gets
  \max(t^\mathsf{cur}_\A,t^\mathsf{rcv}_\A); \\
\pif\;(t_{I_\B},I_\B)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\B}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\B}]\in\{I_\B,\bot\}; \\
\quad\mathsf{Key}[\A,t_{I_\B}]\gets I_\B; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{cur}_\A\},\;
  \mathsf{Key}[\A,t]\ne\bot; \\
\stA\gets\stA'; \\
\Return(t^\mathsf{rcv}_\A,t_{I_\B})
\end{array}`

:::leanPillCaption "Delivery of a recorded message to A"
:::

```anchor oracleRecvA (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleRecvA [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (ℕ →ₒ Option (ℕ × Option ℕ))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun (n : ℕ) => do
    let state ← get
    -- req Msg[B, n] ≠ ⊥
    match state.msgB n with
    | none => pure none
    | some (ρ, tsndB) =>
      match scka.recvA state.stA ρ with
      | none =>
        -- honest delivery should succeed; failure is a correctness violation.
        set { state with correct := false }
        return none
      | some (keyOpt, trcv, stA') =>
        let tcurA' := max state.tcurA trcv
        let assertMatchingEpoch := trcv == tsndB
        let assertKnownPrefix (keyA : ℕ → Option I) :=
          (List.range (tcurA' + 1)).all (fun t => t = 0 || (keyA t).isSome)
        match keyOpt with
        | none =>
          set { state with
            stA := stA', tcurA := tcurA',
            correct := state.correct && assertMatchingEpoch && assertKnownPrefix state.keyA }
          return some (trcv, none)
        | some (tI, key) =>
          let assertUniqueEpochs := (state.keyA tI).isNone
          let assertConsistentKeys := (state.keyB tI).isNone || state.keyB tI == some key
          let keyA' := Function.update state.keyA tI (some key)
          set { state with
            stA := stA', tcurA := tcurA', keyA := keyA',
            correct := state.correct
              && assertMatchingEpoch && assertUniqueEpochs
              && assertConsistentKeys && assertKnownPrefix keyA' }
          return some (trcv, some tI)⟩
```
:::::

:::::gameCell "\\ORecB(n)" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Deliver A's message n to B}} \\
\req\;\mathsf{Msg}[\A,n]\ne\bot; \\
(\rho,t^\mathsf{snd}_\A)\gets\mathsf{Msg}[\A,n]; \\
r\getsval\RecB(\stB,\rho); \\
\pcommentline{\text{Correctness: }\textit{successful delivery}} \\
\pcommentline{\text{a party accepts every message sent by the other party}} \\
\pif\;r=\bot\;\pthen\;
  \mathsf{correct}\gets\mathsf{false};\;\Return\bot; \\
((t_{I_\A},I_\A),t^\mathsf{rcv}_\B,\stB')\gets r; \\
\pcommentline{\text{Correctness: }\textit{matching epochs}} \\
\pcommentline{\text{the receiving epoch equals the sending epoch}} \\
\mathsf{assert}\;t^\mathsf{rcv}_\B=t^\mathsf{snd}_\A; \\
t^\mathsf{cur}_\B\gets
  \max(t^\mathsf{cur}_\B,t^\mathsf{rcv}_\B); \\
\pif\;(t_{I_\A},I_\A)\ne(\bot,\bot)\;\pthen \\
\quad\pcommentline{\text{Correctness: }\textit{unique output}} \\
\quad\pcommentline{\text{a key for an epoch is output at most once}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\B,t_{I_\A}]=\bot; \\
\quad\pcommentline{\text{Correctness: }\textit{key agreement}} \\
\quad\pcommentline{\text{the two parties output the same key for an epoch}} \\
\quad\mathsf{assert}\;\mathsf{Key}[\A,t_{I_\A}]\in\{I_\A,\bot\}; \\
\quad\mathsf{Key}[\B,t_{I_\A}]\gets I_\A; \\
\pcommentline{\text{Correctness: }\textit{known keys}} \\
\pcommentline{\text{keys are output for every epoch up to the current one}} \\
\mathsf{assert}\;\forall t\in\{1,\ldots,t^\mathsf{cur}_\B\},\;
  \mathsf{Key}[\B,t]\ne\bot; \\
\stB\gets\stB'; \\
\Return(t^\mathsf{rcv}_\B,t_{I_\A})
\end{array}`

:::leanPillCaption "Delivery of a recorded message to B"
:::

```anchor oracleRecvB (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleRecvB [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand) :
    QueryImpl (ℕ →ₒ Option (ℕ × Option ℕ))
      (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun (n : ℕ) => do
    let state ← get
    match state.msgA n with
    | none => pure none
    | some (ρ, tsndA) =>
      match scka.recvB state.stB ρ with
      | none =>
        set { state with correct := false }
        return none
      | some (keyOpt, trcv, stB') =>
        let tcurB' := max state.tcurB trcv
        let assertMatchingEpoch := trcv == tsndA
        let assertKnownPrefix (keyB : ℕ → Option I) :=
          (List.range (tcurB' + 1)).all (fun t => t = 0 || (keyB t).isSome)
        match keyOpt with
        | none =>
          set { state with
            stB := stB', tcurB := tcurB',
            correct := state.correct && assertMatchingEpoch && assertKnownPrefix state.keyB }
          return some (trcv, none)
        | some (tI, key) =>
          let assertUniqueEpochs := (state.keyB tI).isNone
          let assertConsistentKeys := (state.keyA tI).isNone || state.keyA tI == some key
          let keyB' := Function.update state.keyB tI (some key)
          set { state with
            stB := stB', tcurB := tcurB', keyB := keyB',
            correct := state.correct
              && assertMatchingEpoch && assertUniqueEpochs
              && assertConsistentKeys && assertKnownPrefix keyB' }
          return some (trcv, some tI)⟩
```
:::::

:::::gameCell "\\OChall(t)" (kind := "challenge")
$`\begin{array}{l}
\pcommentline{\text{Return a real or random epoch key}} \\
\pcommentline{\text{Reject exposed or previously challenged epochs}} \\
\req\;t\notin\mathsf{Exposed}\cup\mathsf{Challenged}; \\
\pcommentline{\text{Use either party's derived key}} \\
\pif\;\mathsf{Key}[\A,t]\ne\bot\;\pthen \\
\quad K\gets\mathsf{Key}[\A,t]; \\
\pelse \\
\quad K\gets\mathsf{Key}[\B,t]; \\
\pcommentline{\text{A party must have derived the key}} \\
\req\;K\ne\bot; \\
\pcommentline{\text{Replace the key in the random case}} \\
\pif\;b=1\;\pthen\;K\sample I; \\
\pcommentline{\text{Record this epoch to prevent another challenge}} \\
\mathsf{Challenged}\gets\mathsf{Challenged}\cup\{t\}; \\
\Return K
\end{array}`

:::leanPillCaption "Real or random key challenge for an unexposed epoch"
:::

```anchor oracleChall (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleChall (isRandom : Bool) (StA StB I Rho : Type) [SampleableType I] :
    QueryImpl (ℕ →ₒ Option I) (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun (t : ℕ) => do
    let state ← get
    -- req t ∉ Exposed ∪ Challenged
    if t ∈ state.exposed ∨ t ∈ state.challenged then pure none
    else
      let key? := match state.keyA t with
        | some k => some k
        | none => state.keyB t
      match key? with
      | none => pure none -- req K ≠ ⊥
      | some k =>
        let outK ← if isRandom then liftM ($ᵗ I : ProbComp I) else pure k
        set { state with challenged := insert t state.challenged }
        return some outK⟩
```
:::::

:::::gameCell "\\OCorrA" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Vulnerable epochs following corruption of A}} \\
\mathsf{vuln}\gets\mathsf{vuln}^{\mathsf{corr}}_\A(\stA); \\
\pcommentline{\text{Reject exposure of challenged epochs}} \\
\req\;\mathsf{vuln}\cap\mathsf{Challenged}=\emptyset; \\
\pcommentline{\text{Record exposed epochs}} \\
\mathsf{Exposed}\gets\mathsf{Exposed}\cup\mathsf{vuln}; \\
\Return\stA
\end{array}`

:::leanPillCaption "A's state-corruption oracle and exposure guard"
:::

```anchor oracleCorruptA (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleCorruptA (vulnCorrA : StA → Finset ℕ) (StB I Rho : Type) :
    QueryImpl (Unit →ₒ Option StA) (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    let vuln := vulnCorrA state.stA
    if vuln ∩ state.challenged ≠ ∅ then pure none
    else
      set { state with exposed := state.exposed ∪ vuln }
      return some state.stA⟩
```
:::::

:::::gameCell "\\OCorrB" (kind := "compact")
$`\begin{array}{l}
\pcommentline{\text{Vulnerable epochs following corruption of B}} \\
\mathsf{vuln}\gets\mathsf{vuln}^{\mathsf{corr}}_\B(\stB); \\
\pcommentline{\text{Reject exposure of challenged epochs}} \\
\req\;\mathsf{vuln}\cap\mathsf{Challenged}=\emptyset; \\
\pcommentline{\text{Record exposed epochs}} \\
\mathsf{Exposed}\gets\mathsf{Exposed}\cup\mathsf{vuln}; \\
\Return\stB
\end{array}`

:::leanPillCaption "B's state-corruption oracle and exposure guard"
:::

```anchor oracleCorruptB (project := ".") (module := SecureMessaging.SCKA.Defs)
@[simps -isSimp]
def oracleCorruptB (vulnCorrB : StB → Finset ℕ) (StA I Rho : Type) :
    QueryImpl (Unit →ₒ Option StB) (StateT (GameState StA StB I Rho) ProbComp) :=
  ⟨fun () => do
    let state ← get
    let vuln := vulnCorrB state.stB
    if vuln ∩ state.challenged ≠ ∅ then pure none
    else
      set { state with exposed := state.exposed ∪ vuln }
      return some state.stB⟩
```
:::::

:::::gameCell "\\textsf{Illustration: adversarial scheduling and vulnerable epochs}" (kind := "scheme")
:::sckaAdversaryIllustration
:::
:::::
::::::
:::::::

:::defTitle "scka_correctness" "SCKA protocol correctness"
:::

:::::::definition "scka_correctness" (parent := "cka_protocols_scka") (lean := "SCKAScheme.correctnessExp") (tags := "gh-184") (uses := "scka_scheme, scka_oracles")
Let $`\adv` be an adversary with access to the oracles $`\Ocor` of {bpref "scka_oracles"}[]. The
_correctness experiment_ $`\Exp{\mathsf{cor}}{\mathsf{SCKA}}(\adv)` runs $`\adv` from the initial
game state $`\mathsf{Init}()` and returns $`\mathsf{correct}`, which is true if and only if every
assertion of the send and receive oracles holds:

- _successful delivery_: a party accepts every message sent by the other party;
- _matching epochs_: the receiving epoch of a message equals its sending epoch;
- _epoch monotonicity_: the sending epoch of a message is at least the current epoch of its
  sender;
- _unique output_: a party outputs a key for an epoch at most once;
- _key agreement_: the two parties output the same key for an epoch;
- _known keys_: a party has output a key for every epoch from $`1` to its current epoch.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{cor}}{\\textsf{SCKA}}(\\adv)" (kind := "game")
$`\begin{array}{l}
(\stA,\stB,\mathsf{Key},\mathsf{Msg},n_\A,n_\B,
  t^\mathsf{cur}_\A,t^\mathsf{cur}_\B,\mathsf{Exposed},\mathsf{Challenged},\mathsf{correct})
  \sample\mathsf{Init}(); \\
\adv^{\Ocor}; \\
\Return\mathsf{correct} \pcomment{\text{all correctness assertions held}}
\end{array}`
:::leanPillCaption "Correctness experiment"
:::

```anchor correctnessExp (project := ".") (module := SecureMessaging.SCKA.Defs)
def correctnessExp [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKACorrectnessAdversary Rho) : ProbComp Bool := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  let (_, state) ← (simulateQ (sckaCorrectnessImpl scka) adversary).run
    (initGameState stA stB)
  return state.correct
```
:::::
::::::
:::::::

:::defTitle "scka_correctness_potential" "Potential method for SCKA correctness"
:::

::::theorem "scka_correctness_potential" (parent := "cka_protocols_scka") (lean := "SCKAScheme.PotentialBound, SCKAScheme.correctness_error_le_of_potential, SCKAScheme.correctness_error_le_of_wp_le") (uses := "scka_correctness, scka_oracles")
Let $`\Pi` be an SCKA scheme and $`\varepsilon\ge 0`. A _potential argument_ for $`\Pi` with
error $`\varepsilon` consists of an invariant $`\mathsf{Inv}_{ik}` on game states for each initial
key $`ik` and a potential $`V` from game states to $`[0,\infty]`, such that:

- $`V(s)\ge 1` for every game state $`s` with $`\mathsf{correct}=\mathsf{false}`;
- every initial game state $`\mathsf{Init}()` for a key $`ik` satisfies $`\mathsf{Inv}_{ik}` and
  has potential $`0`;
- every oracle of $`\Ocor` preserves $`\mathsf{Inv}_{ik}`;
- from a game state $`s` that satisfies $`\mathsf{Inv}_{ik}`, the expected potential after one
  query is at most $`V(s)+\varepsilon` for a send query and at most $`V(s)` otherwise.

Then for every {bpref "scka_correctness"}[SCKA correctness] adversary $`\mathcal A` making at most
$`q` sends in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\mathcal A)=1\bigr]\le q\varepsilon.`

:::leanPillCaption "Potential argument"
:::

```anchor PotentialBound (project := ".") (module := SecureMessaging.SCKA.Correctness)
structure PotentialBound [DecidableEq I] (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (ε : ℝ≥0∞) where
  /-- The invariant of the game, for each initial key. -/
  Inv : IK → GameState StA StB I Rho → Prop
  /-- The potential of a game state. -/
  V : GameState StA StB I Rho → ℝ≥0∞
  one_le : ∀ s : GameState StA StB I Rho, s.correct = false → 1 ≤ V s
  init : ∀ ik ∈ support scka.initKeyGen, ∀ stA ∈ support (scka.initA ik),
    ∀ stB ∈ support (scka.initB ik),
      Inv ik (initGameState stA stB) ∧ V (initGameState stA stB) = 0
  pres : ∀ ik, QueryImpl.PreservesInv (sckaCorrectnessImpl scka) (Inv ik)
  step : ∀ ik (t : (sckaCorrectnessSpec Rho).Domain) s, Inv ik s →
    wp ((sckaCorrectnessImpl scka t).run s) (fun z => V z.2) ≤
      V s + if isSendQuery (Rho := Rho) t then ε else 0
```

:::leanPillCaption "Correctness bound from a potential argument"
:::

```anchor correctness_error_le_of_potential (project := ".") (module := SecureMessaging.SCKA.Correctness)
theorem correctness_error_le_of_potential [DecidableEq I] {ε : ℝ≥0∞}
    (pb : PotentialBound scka ε)
    (adv : SCKACorrectnessAdversary Rho) (q : ℕ) (hq : SendQueryBound adv q) :
    1 - Pr{let x ← correctnessExp scka adv}[x = true] ≤ q * ε
```
::::

:::defTitle "scka_correctness_transfer" "Transfer of SCKA correctness"
:::

::::theorem "scka_correctness_transfer" (parent := "cka_protocols_scka") (lean := "SCKAScheme.GameRel, SCKAScheme.SendRel, SCKAScheme.RecvRel, SCKAScheme.BudgetedTransferObligations, SCKAScheme.BudgetedTransferObligations.mono, SCKAScheme.transferPotential, SCKAScheme.correctness_error_le_of_budgeted_transfer") (uses := "scka_correctness_potential, scka_oracles")
Let $`\Pi_1` and $`\Pi_2` be SCKA schemes with the same epoch keys, and let a potential argument
$`(\mathsf{Inv},V)` for $`\Pi_2` with error $`\varepsilon` be given
({bpref "scka_correctness_potential"}[]). Let $`R_\A` and $`R_\B` relate the party states of the
two schemes and $`R_M` their messages. Two game states are _related_ if their party states are
related, the messages they record at each index are related and have the same sending epoch, and
their key tables, send counters, current epochs and correctness flags are equal. Let $`\mathsf{Inv}_1` be a predicate on the game states of $`\Pi_1` and let
$`B` be a send budget. Assume:

- every initial game state of $`\Pi_1` satisfies $`\mathsf{Inv}_1`, and its party states are
  related to those of an initial game state of $`\Pi_2`;
- every oracle of $`\Ocor` for $`\Pi_1` preserves $`\mathsf{Inv}_1`;
- from related game states $`s_1`, $`s_2` with $`s_1.\mathsf{correct}=\mathsf{true}`,
  $`\mathsf{Inv}_1(s_1)` and $`\mathsf{Inv}_{ik}(s_2)` for some $`ik`: if $`n_\A+n_\B<B`, the
  sends of each party in the two schemes have a coupling under which both refuse, or both succeed
  with equal key outputs, related messages, equal sending epochs and related states; if
  $`n_\A+n_\B\le B`, for the messages that $`s_1` and $`s_2` record at the same index, either
  the receive of $`\Pi_2` refuses, or both receives accept with equal key outputs, equal receiving
  epochs and related states. A key output is either no key or an epoch with its key.

Then for every SCKA correctness adversary $`\mathcal A` making at most $`q<B` sends in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi_1}(\mathcal A)=1\bigr]\le q\varepsilon.`

A refused receive of $`\Pi_2` allows any result of $`\Pi_1`, because it sets
$`\mathsf{correct}=\mathsf{false}` in the game of $`\Pi_2`, where $`V\ge 1`. The proof applies
the potential method to $`\Pi_1`. The potential of $`s_1` is $`1` if
$`s_1.\mathsf{correct}=\mathsf{false}`, and otherwise the minimum of $`1` and the infimum of
$`V(s_2)` over the related $`s_2` that satisfy $`\mathsf{Inv}_{ik}` for some $`ik`.

:::leanPillCaption "Obligations"
:::

```anchor BudgetedTransferObligations (project := ".") (module := SecureMessaging.SCKA.Correctness.Transfer)
structure BudgetedTransferObligations [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    (S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂)
    (Inv₂ : IK₂ → GameState StA₂ StB₂ I Rho₂ → Prop)
    (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop)
    (budget : ℕ) : Prop where
  init : ∀ ik₁ ∈ support S₁.initKeyGen, ∀ stA₁ ∈ support (S₁.initA ik₁),
    ∀ stB₁ ∈ support (S₁.initB ik₁),
      Inv₁ (initGameState stA₁ stB₁) ∧
      ∃ ik₂ ∈ support S₂.initKeyGen, ∃ stA₂ ∈ support (S₂.initA ik₂),
        ∃ stB₂ ∈ support (S₂.initB ik₂), RA stA₁ stA₂ ∧ RB stB₁ stB₂
  pres : QueryImpl.PreservesInv (sckaCorrectnessImpl S₁) Inv₁
  sendA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → RelTriple (S₁.sendA s₁.stA) (S₂.sendA s₂.stA) (SendRel RA RM)
  sendB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB < budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → RelTriple (S₁.sendB s₁.stB) (S₂.sendB s₂.stB) (SendRel RB RM)
  recvA : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgB n = some (ρ₁, tsnd) → s₂.msgB n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RA (S₁.recvA s₁.stA ρ₁) (S₂.recvA s₂.stA ρ₂)
  recvB : ∀ ik₂ (s₁ : GameState StA₁ StB₁ I Rho₁) (s₂ : GameState StA₂ StB₂ I Rho₂)
    (n tsnd : ℕ) (ρ₁ : Rho₁) (ρ₂ : Rho₂),
    s₁.correct = true → Inv₁ s₁ → s₁.nA + s₁.nB ≤ budget → GameRel RA RB RM s₁ s₂ →
      Inv₂ ik₂ s₂ → s₁.msgA n = some (ρ₁, tsnd) → s₂.msgA n = some (ρ₂, tsnd) → RM ρ₁ ρ₂ →
        RecvRel RB (S₁.recvB s₁.stB ρ₁) (S₂.recvB s₂.stB ρ₂)
```

:::leanPillCaption "Transfer theorem"
:::

```anchor correctness_error_le_of_budgeted_transfer (project := ".") (module := SecureMessaging.SCKA.Correctness.Transfer)
theorem correctness_error_le_of_budgeted_transfer [DecidableEq I]
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ I Rho₁ Rand₁)
    {S₂ : SCKAScheme ProbComp IK₂ StA₂ StB₂ I Rho₂ Rand₂} {ε : ℝ≥0∞}
    (pb : PotentialBound S₂ ε) (Inv₁ : GameState StA₁ StB₁ I Rho₁ → Prop)
    (RA : StA₁ → StA₂ → Prop) (RB : StB₁ → StB₂ → Prop) (RM : Rho₁ → Rho₂ → Prop) (budget : ℕ)
    (hob : BudgetedTransferObligations S₁ S₂ pb.Inv Inv₁ RA RB RM budget)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q)
    (hqB : q < budget) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤ q * ε
```
::::

:::defTitle "scka_security" "SCKA protocol security"
:::

:::::::definition "scka_security" (parent := "cka_protocols_scka") (lean := "SCKAScheme.indExp, SCKAScheme.sckaIndAdvantage, SCKAScheme.securityExp, SCKAScheme.sckaSecAdvantage, SCKAScheme.sckaSecAdvantage_le_add") (tags := "gh-185") (uses := "scka_scheme, scka_oracles")

Let $`\adv` be an adversary with access to the oracles $`\Osec` of {bpref "scka_oracles"}[]. Both
experiments run $`\adv` from the initial game state $`\mathsf{Init}()` with a uniform
_challenge bit_ $`b`, and $`\adv` outputs a guess $`b'`:

- the _indistinguishability experiment_ $`\Exp{\mathsf{ind}}{\mathsf{SCKA}}(\adv)` returns
  $`[b'=b]`;
- the _security experiment_ $`\Exp{\mathsf{sec}}{\mathsf{SCKA}}(\adv)`, adapted from Figure 1 of
  {Informal.citet SCKA25}[], returns $`[b'=b\lor\neg\mathsf{correct}]`.

Beyond the queries of $`\Ocor`, $`\adv` can make two kinds of queries:

- _challenge_: $`\OChall(t)` returns the key of epoch $`t` if $`b=0` and a uniform key if $`b=1`,
  provided that $`t\notin\mathsf{Exposed}\cup\mathsf{Challenged}` and the key is defined;
- _exposure_: a corruption returns the state of a party, and a leaking send returns the
  randomness of the send. The epochs whose keys this can reveal, its vulnerable epochs, are
  added to $`\mathsf{Exposed}`; the query is rejected if one of them is in $`\mathsf{Challenged}`.

::::::gameGrid
:::::gameCell "\\Exp{\\textsf{ind}}{\\textsf{SCKA}}(\\adv)" (kind := "compact")
$`\begin{array}{l}
(\stA,\stB,\mathsf{Key},\mathsf{Msg},n_\A,n_\B, \\
\quad t^\mathsf{cur}_\A,t^\mathsf{cur}_\B,\mathsf{Exposed},\mathsf{Challenged},\mathsf{correct})
  \sample\mathsf{Init}(); \\
b\sample\{0,1\}; \pcomment{0:\text{ real keys; }1:\text{ random keys}} \\
b'\getsval\adv^{\Osec}; \\
\Return[b'=b]
\end{array}`

:::leanPillCaption "Indistinguishability experiment"
:::

```anchor indExp (project := ".") (module := SecureMessaging.SCKA.Defs)
def indExp [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand)
      (vulnB : VulnerableEpochs StB Rand) : ProbComp Bool := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  let b ← $ᵗ Bool
  let (b', _) ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
    (initGameState stA stB)
  return (b == b')
```
:::::

:::::gameCell "\\Exp{\\textsf{sec}}{\\textsf{SCKA}}(\\adv)" (kind := "compact")
$`\begin{array}{l}
(\stA,\stB,\mathsf{Key},\mathsf{Msg},n_\A,n_\B, \\
\quad t^\mathsf{cur}_\A,t^\mathsf{cur}_\B,\mathsf{Exposed},\mathsf{Challenged},\mathsf{correct})
  \sample\mathsf{Init}(); \\
b\sample\{0,1\}; \pcomment{0:\text{ real keys; }1:\text{ random keys}} \\
b'\getsval\adv^{\Osec}; \\
\Return[b'=b\lor\neg\mathsf{correct}]
\end{array}`

:::leanPillCaption "Security experiment"
:::

```anchor securityExp (project := ".") (module := SecureMessaging.SCKA.Security)
def securityExp [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) :
    ProbComp Bool := do
  let ik ← scka.initKeyGen
  let stA ← scka.initA ik
  let stB ← scka.initB ik
  let b ← $ᵗ Bool
  let (b', state) ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
    (initGameState stA stB)
  return (b == b' || !state.correct)
```
:::::
::::::

For $`x\in\{\mathsf{ind},\mathsf{sec}\}`, the _advantage_ of $`\adv` is

$$`\mathsf{Adv}^{x}_{\mathsf{SCKA}}(\adv)
  =\left|\Pr\left[\Exp{x}{\mathsf{SCKA}}(\adv)=1\right]-\frac12\right|.`

:::leanPillCaption "Indistinguishability advantage"
:::

```anchor sckaIndAdvantage (project := ".") (module := SecureMessaging.SCKA.Defs)
noncomputable def sckaIndAdvantage [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) : ℝ :=
  |(Pr{let x ← indExp scka adversary vulnA vulnB}[x = true]).toReal - 1 / 2|
```

:::leanPillCaption "Security advantage"
:::

```anchor sckaSecAdvantage (project := ".") (module := SecureMessaging.SCKA.Security)
noncomputable def sckaSecAdvantage [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand) : ℝ :=
  |(Pr{let x ← securityExp scka adversary vulnA vulnB}[x = true]).toReal - 1 / 2|
```

If $`\delta` bounds the probability that a correctness assertion fails, whatever the challenge
bit and the initial states, then

$$`\mathsf{Adv}^{\mathsf{sec}}_{\mathsf{SCKA}}(\adv)
  \le\mathsf{Adv}^{\mathsf{ind}}_{\mathsf{SCKA}}(\adv)+\delta.`

:::leanPillCaption "Security bound ($`\\mathsf{Adv}^{\\mathsf{sec}}_{\\mathsf{SCKA}}\\le\\mathsf{Adv}^{\\mathsf{ind}}_{\\mathsf{SCKA}}+\\delta`)"
:::

```anchor sckaSecAdvantage_le_add (project := ".") (module := SecureMessaging.SCKA.Security)
theorem sckaSecAdvantage_le_add [SampleableType I] [DecidableEq I]
    (scka : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (adversary : SCKAAdversary StA StB I Rho Rand)
    (vulnA : VulnerableEpochs StA Rand) (vulnB : VulnerableEpochs StB Rand)
    {δ : ℝ≥0∞} (hδ : δ ≠ ∞)
    (h : ∀ ik, ∀ stA ∈ support (scka.initA ik), ∀ stB ∈ support (scka.initB ik), ∀ b,
      Pr{let z ← (simulateQ (sckaSecurityImpl b vulnA vulnB scka) adversary).run
          (initGameState stA stB)}[z.2.correct = false] ≤ δ) :
    sckaSecAdvantage scka adversary vulnA vulnB ≤
      sckaIndAdvantage scka adversary vulnA vulnB + δ.toReal
```
:::::::
