import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.LinkedMath
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.OppRKEMVulnerableEpochs
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.OppRKEM.Construction
import SecureMessaging.SCKA.OppRKEM.Correctness
import SecureMessaging.SCKA.OppRKEM.Security

/-! # Blueprint chapter: Opp-RKEM-CKA -/

set_option linter.style.setOption false
set_option linter.hashCommand false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option verso.docstring.allowMissing true

open Verso.Code.External
open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option doc.verso true

-- The protocol atom nests its game cells, pills, and Lean excerpts in one block, whose compiled
-- code nests deeper than the code generator's default recursion limit.
set_option maxRecDepth 50000

#doc (Manual) "Opp-RKEM-CKA" =>

:::group "cka_protocols_opp_rkem_cka"
Opp-RKEM-CKA.
:::

:::::::definition "opp_rkem_cka_spec" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.initKeyGen, oppRkemCKA.initA, oppRkemCKA.initB, oppRkemCKA.sendA, oppRkemCKA.sendB, oppRkemCKA.sendArleak, oppRkemCKA.sendBrleak, oppRkemCKA.send_eq_map_sendRleak, oppRkemCKA.recvA, oppRkemCKA.recvB, oppRkemCKA.scheme") (tags := "gh-112") (uses := "scka_scheme, erasure_code_payload, rkem_scheme")
:::defTitle "opp_rkem_cka_spec" "Opp-RKEM-CKA protocol"
{Informal.citet SCKA25 (index := "Fig. 19")}[]
:::

Assume given

- A {bpref "rkem_scheme"}[ratcheting key encapsulation mechanism (RKEM)] with
  {ref "RKEMScheme.DeterministicDecaps" (domain := Verso.Genre.Manual.example)}[deterministic decapsulation].
  - {cellref "rkem-algorithms"}[Algorithms]
    $`(\mathsf{RSetup},\mathsf{RKeyGen}\text{-}\A,\mathsf{RKeyGen}\text{-}\B,\REnc\text{-}\A,\REnc\text{-}\B,\RDec\text{-}\A,\RDec\text{-}\B)`.
  - {cellref "rkem-randomness-leakage"}[Randomness leakage variants]
    $`(\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak},\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak},\REnc\text{-}\A\text{-}\mathsf{rleak},\REnc\text{-}\B\text{-}\mathsf{rleak})`.
- Two {bpref "erasure_code_payload"}[erasure codes] over a common alphabet $`\Sigma`,
  one for encapsulation keys in $`\mathsf{EK}` and one for ciphertexts in $`\mathsf{CT}`.

The *Opp-RKEM-CKA protocol* is the {bpref "scka_scheme"}[sparse continuous key agreement scheme]
defined by the party states and algorithms below.

::::::gameGrid
:::::gameCell "\\textsf{Party states}" (kind := "game") (tag := "opp-rkem-state-message")
The parties switch roles between a *requester* and a *responder*.
In each epoch, the responder encapsulates to generate an epoch key and an *outgoing ciphertext*.
The requester decapsulates the *incoming ciphertext* and derives the *shared epoch key*.

:::table +header (align := left)
*
  * Stored by A
  * Stored by B
  * Explanation
*
  * $`\stA=(\stres{\A},\streq{\A},\ACK,\mathsf{par})`
  * $`\stB=(\stres{\B},\streq{\B},\ACK,\mathsf{par})`
  * *Local state*
*
  * $`\ACK[t]=(\ekrec,\ctxtrec)`
  * $`\ACK[t]=(\ekrec,\ctxtrec)`
  * Delivery flags for the encapsulation key and ciphertext.
*
  * $`\stres{\A}=(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich)`
  * $`\stres{\B}=(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich)`
  * *Responder state*
*
  * $`\tres{\A}\in\mathbb Z`
  * $`\tres{\B}\in\mathbb Z`
  * Epoch of the outgoing ciphertext.
*
  * $`\mathsf{EK}_\B[t]`
  * $`\mathsf{EK}_\A[t]`
  * The peer’s encapsulation key for epoch $`t`.
*
  * $`\ct_\A`
  * $`\ct_\B`
  * Outgoing ciphertext awaiting the peer’s acknowledgement.
*
  * $`\ich`
  * $`\ich`
  * Outgoing chunk index.
*
  * $`\streq{\A}=(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP})`
  * $`\streq{\B}=(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP})`
  * *Requester state*
*
  * $`\treq{\A}\in\mathbb Z`
  * $`\treq{\B}\in\mathbb Z`
  * Epoch of the incoming ciphertext.
*
  * $`\mathsf{DK}_\A[t]`
  * $`\mathsf{DK}_\B[t]`
  * The party’s decapsulation key for epoch $`t`.
*
  * $`\ek_\A`
  * $`\ek_\B`
  * Fresh encapsulation key awaiting the peer’s acknowledgement.
*
  * $`\Lch`
  * $`\Lch`
  * Chunks collected from the peer.
*
  * $`\mathsf{UP}[t]\in\{0,1\}`
  * $`\mathsf{UP}[t]\in\{0,1\}`
  * Update bit for the party’s decapsulation key in epoch $`t`.
:::

:::leanPillCaption "State"
:::

```anchor state (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Local table `ACK` of payloads decoded by this party or acknowledged by its peer. -/
structure Acknowledgements where
  /-- Epochs `t` with `ACK[t].ek-rec = 1`. -/
  ekRec : Finset ℤ
  /-- Epochs `t` with `ACK[t].ct-rec = 1`. -/
  ctRec : Finset ℤ

/-- Responder state `(tRes, EK_Q, ct_P, i_ch)` of party `P` with peer `Q`. -/
structure ResponderState (EK CT : Type) where
  /-- Outgoing ciphertext epoch counter. Advances at key generation. -/
  resEpoch : ℤ
  /-- The peer's encapsulation keys indexed by epoch. -/
  ekPeer : ℤ → Option EK
  /-- Outgoing ciphertext awaiting the peer's acknowledgement. -/
  ct : Option CT
  /-- Outgoing chunk index. -/
  ich : ℕ

/-- Requester state `(tReq, DK_P, ek_P, L_ch, UP)` of party `P`. -/
structure RequesterState (EK DK Sym : Type) where
  /-- Incoming ciphertext epoch counter. Tracks the peer's responder epoch. -/
  reqEpoch : ℤ
  /-- The party's own decapsulation keys indexed by epoch. -/
  dk : List (ℤ × DK)
  /-- Fresh encapsulation key awaiting the peer's acknowledgement. -/
  ek : Option EK
  /-- Indexed chunks collected from the peer. -/
  receivedChunks : Finset (ℕ × Sym)
  /-- Slots `t` with `UP[t] = 1`. Erasure leaves this flag unchanged. -/
  updated : Finset ℤ

/-- A party's local state `(st_res, st_req, ACK, par)`. -/
structure State (Par EK DK CT Sym : Type) where
  /-- Responder state for outgoing ciphertexts. -/
  res : ResponderState EK CT
  /-- Requester state for incoming ciphertexts. -/
  req : RequesterState EK DK Sym
  /-- Local acknowledgements for encapsulation keys and ciphertexts. -/
  ack : Acknowledgements
  /-- Public parameter shared by both parties. -/
  par : Par
```

:::leanPillCaption "Epoch table access"
:::

```anchor table (project := ".") (module := SecureMessaging.SCKA.EpochTable)
/-- A table `T` with one slot `T[t] : V` per epoch `t ∈ ℤ`. `T[t]` reads slot `t` and, in a
`do` block, `T[t] := v` writes it. -/
class EpochTable (T : Type) (V : outParam Type) where
  /-- `T[t]`. -/
  get : T → ℤ → V
  /-- `T[t] ← v`. -/
  set : T → ℤ → V → T
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\textsf{Communication diagram for odd epoch }t" (kind := "scheme-diagram") (tag := "opp-rkem-round")
For $`t>1`, the diagram assumes that epoch $`t-1` is complete,
though $`\A` may start epoch $`t` earlier.
The successful {bpref "rkem_scheme"}[RKEM] exchange shown establishes the
*shared epoch key* $`K_t=K_\A=K_\B` for epoch $`t`
and prepares $`\A`’s *updated key pair* $`(\ekh{A},\dkh{A})` for epoch $`t+1`.

$`\A` generates a *fresh key pair* $`(\ek_\A,\dk_\A)` and stores $`\dk_\A` in $`\mathsf{DK}_\A[t+1]` with $`\mathsf{UP}[t+1]=0`.
On encapsulation, $`\A` replaces $`\dk_\A` with $`\dkh{A}` and sets $`\mathsf{UP}[t+1]` to $`1`.
$`\B` obtains $`\ekh{A}` on decapsulation.
In epoch $`t+1`, $`\A` decapsulates with $`\dkh{A}`, then erases it and leaves $`\mathsf{UP}[t+1]` at $`1`.

```linkedMath
\def\keyout#1{
  \fcolorbox{8197c0}{eaf0ff}{$\displaystyle\textsf{\textbf{output}}\quad(t, K_{#1})$}
}

\begin{array}{lcl}
  \stA\colon\quad \tres{\A}=t-2, \quad \mathsf{EK}_\B[t]=\ekh{B}
    & \textsf{Before epoch } t
    & \stB\colon\quad \treq{\B}=t-2, \quad \mathsf{DK}_\B[t]=\dkh{B} \\[.45em]
  \hline
  \rule{0pt}{1.6em}\A\ \textsf{encapsulates with }\ekh{B}
    & \textsf{Epoch } t
    & \B\ \textsf{decapsulates with }\dkh{B} \\[.35em]
  \hline

  % A generates the key pair for epoch t + 1
  \rule{0pt}{1.7em}\pcommentline{\text{Generate the key pair for epoch } t+1} && \\
  \tres{\A} \gets \tres{\A}+2, \quad \ich \gets 0 \pcomment{\text{Now }\tres{\A}=t} && \\
  (\ek_\A, \dk_\A)
    \sample \cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\A}(\mathsf{par}) && \\
  \mathsf{DK}_\A[t+1] \gets \dk_\A, \quad \mathsf{UP}[t+1] \gets 0
    && \pcommentline{\text{Advance on the first message of epoch }t} \\[.35em]

  % Encapsulation-key chunks and acknowledgement
  \ich \gets \ich + 1 \pcomment{\text{One chunk of }\ek_\A\text{ per message}}
    & \xrightarrow{\Encode(\ek_\A, \ich)}
    & \treq{\B} \gets \treq{\B}+2 \pcomment{\text{Now }\treq{\B}=t} \\
    && \ek_\A \gets \Decode(\Lch) \pcomment{\text{Collect chunks in }\Lch} \\
    && \Lch \gets \emptyset, \quad \mathsf{EK}_\A[t+1] \gets \ek_\A \\
  \ACK[t+1].\ekrec \gets 1, \quad \ek_\A \gets \bot
    & \xleftarrow{\ack.\ekrec = 1}
    & \ACK[t+1].\ekrec \gets 1 \\[.65em]

  % A encapsulates in epoch t
  \pcommentline{\text{Encapsulate and update }\dk_\A} && \\
  \ich \gets 0 && \\
  (\ct_\A, K_\A, \dkh{A})
    \sample \cellref{rkem-algorithms}{\REnc\text{-}\A}
            (\mathsf{EK}_\B[t], \mathsf{DK}_\A[t+1]) && \\
  \mathsf{DK}_\A[t+1] \gets \dkh{A}, \quad \mathsf{UP}[t+1] \gets 1 && \\[.3em]

  % Ciphertext chunks and decapsulation at B
  \keyout{\A}
    && \pcommentline{\text{Collect ciphertext chunks in }\Lch} \\[.4em]
  \ich \gets \ich + 1 \pcomment{\text{One chunk of }\ct_\A\text{ per message}}
    & \xrightarrow{\Encode(\ct_\A, \ich)}
    & \ct_\A \gets \Decode(\Lch) \\
    && \Lch \gets \emptyset, \quad \ACK[t].\ctxtrec \gets 1 \\
    && (K_\B, \ekh{A})
         \gets \cellref{rkem-algorithms}{\RDec\text{-}\B}
               (\mathsf{DK}_\B[t], \ct_\A, \mathsf{EK}_\A[t+1]) \\
    && \mathsf{EK}_\A[t+1] \gets \ekh{A}, \quad \mathsf{DK}_\B[t] \gets \bot \\[.3em]
    && \keyout{\B} \\[.15em]

  \ACK[t].\ctxtrec \gets 1, \quad \ct_\A \gets \bot
    & \xleftarrow{\ack.\ctxtrec = 1} & \\[.55em]
  \hline

  \rule{0pt}{1.6em}\A\ \textsf{decapsulates with }\mathsf{DK}_\A[t+1] = \dkh{A}
    & \textsf{Epoch } t+1
    & \B\ \textsf{encapsulates with }\mathsf{EK}_\A[t+1] = \ekh{A}
\end{array}
```
:::::
::::::

::::::gameGrid

:::::gameCell "\\textsf{Differences from Figure 19}" (kind := "game") (tag := "opp-rkem-figure-19")
- *Initial key (correction).* {cellref "opp-rkem-init-b"}[$`\InitB`] sets $`\mathsf{UP}[1]=1`
  because $`\B`’s initial key is already updated.
- *{cellref "opp-rkem-receiving-epoch"}[Receiving epoch] (correction).* The receiver returns the
  sender’s epoch $`t^{\mathrm{snd}}` from the message.
- *No chunk (completion).* While waiting to encapsulate, the sender sets $`b=1` and $`\chunk=\bot`.
  The receiver processes acknowledgements but skips chunk collection and decoding.
- *Missing keys (explicit checks).* Send returns $`\bot` if a key needed for encoding or encapsulation
  is absent. Receive returns $`\bot` if a key needed for decapsulation is absent.
:::::

:::::gameCell "\\Init\\text{-}\\mathsf{KeyGen}(1^\\lambda)" (kind := "compact-three-up") (tag := "opp-rkem-init-keygen")
```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \mathsf{par}\sample\cellref{rkem-algorithms}{\mathsf{RSetup}}(1^\lambda) \\[.5em]
             & \pcommentline{\text{Sample }\B\text{’s updated pair for epoch }1} \\
\plineno{2}  & (\ekh{B},\dkh{B})\sample\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\B}(\mathsf{par},\mathsf{updated}) \\[.5em]
\plineno{3}  & I_{\mathsf{CKA}}\gets(\mathsf{par},\ekh{B},\dkh{B}) \\
\plineno{4}  & \Return I_{\mathsf{CKA}}
\end{array}
```

:::leanPillCaption "Sample the initial key material"
:::

```anchor initKeyGen (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekBHat, dkBHat) ← rkem.rkeygenBUpdated par
  pure (par, ekBHat, dkBHat)
```
:::::

:::::gameCell "\\InitA(I_{\\mathsf{CKA}})" (kind := "compact-three-up") (tag := "opp-rkem-init-a") (state := "\\textsf{Responder in epoch 1}")
$$`\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\mathsf{par},\ekh{B},\_)\gets I_{\mathsf{CKA}} \\[.5em]
\plineno{2}  & \textbf{initialize}\ \text{for all }t\in\mathbb Z \\
\plineno{3}  & \quad \mathsf{EK}_\B[t]\gets\bot,\quad\mathsf{DK}_\A[t]\gets\bot \\
\plineno{4}  & \quad \ACK[t]\gets(0,0) \\
\plineno{5}  & \quad \mathsf{UP}[t]\gets 0 \\[.5em]
             & \pcommentline{\text{Initialize acknowledgements}} \\
\plineno{6}  & \ACK[-1].\ctxtrec\gets 1 \\
\plineno{7}  & \ACK[0]\gets(1,1) \\
\plineno{8}  & \ACK[1].\ekrec\gets 1 \\[.5em]
             & \pcommentline{\text{Store }\B\text{’s updated encapsulation key}} \\
\plineno{9}  & \mathsf{EK}_\B[1]\gets\ekh{B} \\
\plineno{10} & (\tres{\A},\treq{\A})\gets(-1,0) \\[.5em]
\plineno{11} & \stres{\A}\gets(\tres{\A},\mathsf{EK}_\B,\bot,0) \\
\plineno{12} & \streq{\A}\gets(\treq{\A},\mathsf{DK}_\A,\bot,\emptyset,\mathsf{UP}) \\
\plineno{13} & \Return (\stres{\A},\streq{\A},\ACK,\mathsf{par})
\end{array}`
:::::

:::::gameCell "\\InitB(I_{\\mathsf{CKA}})" (kind := "compact-three-up") (tag := "opp-rkem-init-b") (state := "\\textsf{Requester in epoch 1}")
$$`\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\mathsf{par},\_,\dkh{B})\gets I_{\mathsf{CKA}} \\[.5em]
\plineno{2}  & \textbf{initialize}\ \text{for all }t\in\mathbb Z \\
\plineno{3}  & \quad \mathsf{EK}_\A[t]\gets\bot,\quad\mathsf{DK}_\B[t]\gets\bot \\
\plineno{4}  & \quad \ACK[t]\gets(0,0) \\
\plineno{5}  & \quad \mathsf{UP}[t]\gets 0 \\[.5em]
             & \pcommentline{\text{Initialize acknowledgements}} \\
\plineno{6}  & \ACK[-1].\ctxtrec\gets 1 \\
\plineno{7}  & \ACK[0]\gets(1,1) \\
\plineno{8}  & \ACK[1].\ekrec\gets 1 \\[.5em]
             & \pcommentline{\text{Updated at setup (Fig. 19 correction)}} \\
\plineno{9}  & \mathsf{DK}_\B[1]\gets\dkh{B},\quad\mathsf{UP}[1]\gets\boxed{1} \\
\plineno{10} & (\tres{\B},\treq{\B})\gets(0,-1) \\[.5em]
\plineno{11} & \stres{\B}\gets(\tres{\B},\mathsf{EK}_\A,\bot,0) \\
\plineno{12} & \streq{\B}\gets(\treq{\B},\mathsf{DK}_\B,\bot,\emptyset,\mathsf{UP}) \\
\plineno{13} & \Return (\stres{\B},\streq{\B},\ACK,\mathsf{par})
\end{array}`
:::::

::::leanCompare "Initial local states of A and B" (left := "Party A") (right := "Party B")
```anchor initA (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def initA (ik : InitKey Par EK DK) : StA Par EK DK CT Sym :=
  let (par, ekBHat, _) := ik
  let ACK : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  let EK_B : ℤ → Option EK := Function.update (fun _ => none) 1 (some ekBHat)
  let st_res : ResponderState EK CT := ⟨-1, EK_B, none, 0⟩
  let st_req : RequesterState EK DK Sym := ⟨0, [], none, ∅, ∅⟩
  ⟨st_res, st_req, ACK, par⟩
```

```anchor initB (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def initB (ik : InitKey Par EK DK) : StB Par EK DK CT Sym :=
  let (par, _, dkBHat) := ik
  let ACK : Acknowledgements := { ekRec := {0, 1}, ctRec := {-1, 0} }
  let DK_B : List (ℤ × DK) := [(1, dkBHat)]
  let UP : Finset ℤ := {1}
  let st_res : ResponderState EK CT := ⟨0, fun _ => none, none, 0⟩
  let st_req : RequesterState EK DK Sym := ⟨-1, DK_B, none, ∅, UP⟩
  ⟨st_res, st_req, ACK, par⟩
```
::::

::::::

::::::gameGrid

:::::gameCell "\\mathsf{Send}\\text{-}\\A(\\stA)" (kind := "compact") (tag := "opp-rkem-send-a")
:::cellAnchor "opp-rkem-send"
:::

```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\A},\streq{\A},\ACK,\mathsf{par})\gets\stA \\
\plineno{2}  & \textbf{parse}\;(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich)\gets\stres{\A} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP})\gets\streq{\A} \pcomment{\text{requester state}} \\
\plineno{4}  & I\gets\bot,\quad b\gets\bot,\quad\chunk\gets\bot \\[.65em]
             & \pcommentline{\text{Advance once }\B\text{ has acknowledged both payloads}} \\
\plineno{5}  & \pif\ \ek_\A=\bot\land\ACK[\tres{\A}].\ctxtrec\land\ACK[\tres{\A}+1].\ekrec\ \pthen \\
\plineno{6}  & \quad \tres{\A}\gets\tres{\A}+2 \\
\plineno{7}  & \quad \ich\gets 0 \\
\plineno{8}  & \quad (\ek_\A,\dk_\A)\sample\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\A}(\mathsf{par}) \\
\plineno{9}  & \quad \mathsf{DK}_\A[\tres{\A}+1]\gets\dk_\A \\
\plineno{10} & \quad \mathsf{UP}[\tres{\A}+1]\gets 0 \\[.65em]
\plineno{11} & \pif\ \neg\ACK[\tres{\A}+1].\ekrec\ \pthen \pcomment{\ek_\A\text{ not yet received by }\B} \\
\plineno{12} & \quad \pif\ \ek_\A=\bot\ \pthen\ \Return\bot \\
\plineno{13} & \quad \ich\gets\ich+1 \\
\plineno{14} & \quad b\gets 0 \\
\plineno{15} & \quad \chunk\gets\Encode(\ek_\A,\ich) \\[.45em]
\plineno{16} & \pelse\ \pif\ \neg\ACK[\tres{\A}].\ctxtrec\ \pthen \pcomment{\ct_\A\text{ not yet received by }\B} \\
             & \quad \pcommentline{\text{Encapsulate once and update the decapsulation key}} \\
\plineno{17} & \quad \pif\ \ct_\A=\bot\land\ACK[\tres{\A}].\ekrec\land\ACK[\tres{\A}-1].\ctxtrec\ \pthen \\
\plineno{18} & \qquad \ich\gets 0 \\
\plineno{19} & \qquad t_I\gets\max(0,\tres{\A}) \\
\plineno{20} & \qquad \ek\gets\mathsf{EK}_\B[\tres{\A}] \\
\plineno{21} & \qquad \dk\gets\mathsf{DK}_\A[\tres{\A}+1] \\
\plineno{22} & \qquad \pif\ \ek=\bot\lor\dk=\bot\ \pthen\ \Return\bot \\
\plineno{23} & \qquad (\ct_\A,K,\widehat{\dk})\sample\cellref{rkem-algorithms}{\REnc\text{-}\A}(\ek,\dk) \\
\plineno{24} & \qquad I\gets(t_I,K) \\
\plineno{25} & \qquad \mathsf{DK}_\A[\tres{\A}+1]\gets\widehat{\dk} \\
\plineno{26} & \qquad \mathsf{UP}[\tres{\A}+1]\gets 1 \\[.45em]
             & \quad \pcommentline{\text{Send one ciphertext chunk if the ciphertext is ready}} \\
\plineno{27} & \quad \ich\gets\ich+1 \\
\plineno{28} & \quad b\gets 1 \\
\plineno{29} & \quad \pif\ \ct_\A\ne\bot\ \pthen\ \chunk\gets\Encode(\ct_\A,\ich) \\[.65em]
\plineno{30} & t_\A^{\mathrm{snd}}\gets\max\bigl(\{0\}\cup\{t\ge0\mid\ACK[t-1].\ctxtrec\land\ACK[t].\ctxtrec\}\bigr) \\
\plineno{31} & \ack\gets(\ACK[\treq{\A}+1].\ekrec,\ACK[\treq{\A}].\ctxtrec) \\
\plineno{32} & \rho\gets(\chunk,\tres{\A},\treq{\A},t_\A^{\mathrm{snd}},\ack,b) \\[.65em]
\plineno{33} & \stres{\A}\gets(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich) \\
\plineno{34} & \streq{\A}\gets(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP}) \\
\plineno{35} & \mathsf{st}'\gets(\stres{\A},\streq{\A},\ACK,\mathsf{par}) \\
\plineno{36} & \Return (I,\rho,t_\A^{\mathrm{snd}},\mathsf{st}')
\end{array}
```

:::leanPillCaption "Ordinary send for A"
:::

```anchor sendA (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendA (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) := send .A rkem ecEk ecCt st
```
:::::

:::::gameCell "\\mathsf{Send}\\text{-}\\B(\\stB)" (kind := "compact") (tag := "opp-rkem-send-b")
```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\B},\streq{\B},\ACK,\mathsf{par})\gets\stB \\
\plineno{2}  & \textbf{parse}\;(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich)\gets\stres{\B} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP})\gets\streq{\B} \pcomment{\text{requester state}} \\
\plineno{4}  & I\gets\bot,\quad b\gets\bot,\quad\chunk\gets\bot \\[.65em]
             & \pcommentline{\text{Advance once }\A\text{ has acknowledged both payloads}} \\
\plineno{5}  & \pif\ \ek_\B=\bot\land\ACK[\tres{\B}].\ctxtrec\land\ACK[\tres{\B}+1].\ekrec\ \pthen \\
\plineno{6}  & \quad \tres{\B}\gets\tres{\B}+2 \\
\plineno{7}  & \quad \ich\gets 0 \\
\plineno{8}  & \quad (\ek_\B,\dk_\B)\sample\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\B}(\mathsf{par}) \\
\plineno{9}  & \quad \mathsf{DK}_\B[\tres{\B}+1]\gets\dk_\B \\
\plineno{10} & \quad \mathsf{UP}[\tres{\B}+1]\gets 0 \\[.65em]
\plineno{11} & \pif\ \neg\ACK[\tres{\B}+1].\ekrec\ \pthen \pcomment{\ek_\B\text{ not yet received by }\A} \\
\plineno{12} & \quad \pif\ \ek_\B=\bot\ \pthen\ \Return\bot \\
\plineno{13} & \quad \ich\gets\ich+1 \\
\plineno{14} & \quad b\gets 0 \\
\plineno{15} & \quad \chunk\gets\Encode(\ek_\B,\ich) \\[.45em]
\plineno{16} & \pelse\ \pif\ \neg\ACK[\tres{\B}].\ctxtrec\ \pthen \pcomment{\ct_\B\text{ not yet received by }\A} \\
             & \quad \pcommentline{\text{Encapsulate once and update the decapsulation key}} \\
\plineno{17} & \quad \pif\ \ct_\B=\bot\land\ACK[\tres{\B}].\ekrec\land\ACK[\tres{\B}-1].\ctxtrec\ \pthen \\
\plineno{18} & \qquad \ich\gets 0 \\
\plineno{19} & \qquad t_I\gets\max(0,\tres{\B}) \\
\plineno{20} & \qquad \ek\gets\mathsf{EK}_\A[\tres{\B}] \\
\plineno{21} & \qquad \dk\gets\mathsf{DK}_\B[\tres{\B}+1] \\
\plineno{22} & \qquad \pif\ \ek=\bot\lor\dk=\bot\ \pthen\ \Return\bot \\
\plineno{23} & \qquad (\ct_\B,K,\widehat{\dk})\sample\cellref{rkem-algorithms}{\REnc\text{-}\B}(\ek,\dk) \\
\plineno{24} & \qquad I\gets(t_I,K) \\
\plineno{25} & \qquad \mathsf{DK}_\B[\tres{\B}+1]\gets\widehat{\dk} \\
\plineno{26} & \qquad \mathsf{UP}[\tres{\B}+1]\gets 1 \\[.45em]
             & \quad \pcommentline{\text{Send one ciphertext chunk if the ciphertext is ready}} \\
\plineno{27} & \quad \ich\gets\ich+1 \\
\plineno{28} & \quad b\gets 1 \\
\plineno{29} & \quad \pif\ \ct_\B\ne\bot\ \pthen\ \chunk\gets\Encode(\ct_\B,\ich) \\[.65em]
\plineno{30} & t_\B^{\mathrm{snd}}\gets\max\bigl(\{0\}\cup\{t\ge0\mid\ACK[t-1].\ctxtrec\land\ACK[t].\ctxtrec\}\bigr) \\
\plineno{31} & \ack\gets(\ACK[\treq{\B}+1].\ekrec,\ACK[\treq{\B}].\ctxtrec) \\
\plineno{32} & \rho\gets(\chunk,\tres{\B},\treq{\B},t_\B^{\mathrm{snd}},\ack,b) \\[.65em]
\plineno{33} & \stres{\B}\gets(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich) \\
\plineno{34} & \streq{\B}\gets(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP}) \\
\plineno{35} & \mathsf{st}'\gets(\stres{\B},\streq{\B},\ACK,\mathsf{par}) \\
\plineno{36} & \Return (I,\rho,t_\B^{\mathrm{snd}},\mathsf{st}')
\end{array}
```

:::leanPillCaption "Ordinary send for B"
:::

```anchor sendB (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendB (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) := send .B rkem ecEk ecCt st
```
:::::

:::leanPillCaption "Shared send procedure"
:::

```anchor send (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def send (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym)) := do
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let mut (I, b, ch) : Option (ℕ × K) × Option Bit × Option (ℕ × Sym) := (none, none, none)
  -- Advance once Q has acknowledged both payloads.
  if ek_P = none ∧ ACK[tRes].ctRec ∧ ACK[tRes + 1].ekRec then
    tRes := tRes + 2
    i_ch := 0
    let (ek, dk_P) ← role.keygen rkem par         -- `(ek_P, dk_P) ←$ RKeyGen-P(par)`
    ek_P := some ek
    DK_P[tRes + 1] := some dk_P
    UP[tRes + 1] := false
  -- Send one chunk of the first unacknowledged payload.
  if ¬ACK[tRes + 1].ekRec then                    -- awaiting Q's acknowledgement of ek_P
    let some ek := ek_P | return none             -- `if ek_P = ⊥ then return ⊥`
    i_ch := i_ch + 1
    b := some 0
    ch := some (ecEk.encode ek i_ch)              -- `ch ← Encode(ek_P, i_ch)`
  else if ¬ACK[tRes].ctRec then                   -- awaiting Q's acknowledgement of ct_P
    -- Encapsulate once and update the decapsulation key.
    if ct_P = none ∧ ACK[tRes].ekRec ∧ ACK[tRes - 1].ctRec then
      i_ch := 0
      let t_I := tRes.toNat                       -- `t_I ← max(0, tRes)`
      let (some ek, some dk) := (EK_Q[tRes], DK_P[tRes + 1])
        | return none                             -- `if ek = ⊥ ∨ dk = ⊥ then return ⊥`
      let (ct, k, dkHat) ← role.encaps rkem par ek dk  -- `(ct_P, K, dk̂) ←$ REnc-P(ek, dk)`
      ct_P := some ct
      I := some (t_I, k)
      DK_P[tRes + 1] := some dkHat
      UP[tRes + 1] := true
    -- Advance the counter and select the ciphertext even while waiting to encapsulate.
    i_ch := i_ch + 1
    b := some 1
    if let some ct := ct_P then                   -- `if ct_P ≠ ⊥ then ch ← Encode(ct_P, i_ch)`
      ch := some (ecCt.encode ct i_ch)
  -- `t_snd ← max({0} ∪ {t | ACK[t].ct-rec ∧ ACK[t - 1].ct-rec})`
  let t_snd := ACK.sendingHorizon
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st')
```

::::leanCompare "Key generation and encapsulation by party"
```anchor role_keygen (project := ".") (module := SecureMessaging.RKEM.Role)
/-- Fresh key generation for the selected party. -/
def Role.keygen (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAFresh
  | .B => rkem.rkeygenBFresh
```

```anchor role_encaps (project := ".") (module := SecureMessaging.RKEM.Role)
/-- Encapsulation for the selected party. -/
def Role.encaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rencA
  | .B => rkem.rencB
```
::::

:::::gameCell "\\mathsf{Send}\\text{-}\\A\\text{-}\\mathsf{rleak}(\\stA)" (kind := "compact") (tag := "opp-rkem-send-a-rleak")
:::cellAnchor "opp-rkem-send-rleak"
:::

```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\A},\streq{\A},\ACK,\mathsf{par})\gets\stA \\
\plineno{2}  & \textbf{parse}\;(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich)\gets\stres{\A} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP})\gets\streq{\A} \pcomment{\text{requester state}} \\
\plineno{4}  & I\gets\bot,\quad b\gets\bot,\quad\chunk\gets\bot \\
\plineno{5}  & (r_K,r_E)\gets(\bot,\bot) \\[.65em]
             & \pcommentline{\text{Advance once }\B\text{ has acknowledged both payloads}} \\
\plineno{6}  & \pif\ \ek_\A=\bot\land\ACK[\tres{\A}].\ctxtrec\land\ACK[\tres{\A}+1].\ekrec\ \pthen \\
\plineno{7}  & \quad \tres{\A}\gets\tres{\A}+2 \\
\plineno{8}  & \quad \ich\gets 0 \\
\plineno{9}  & \quad ((\ek_\A,\dk_\A),\boxed{r_K})\sample\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\A\text{-}\mathsf{rleak}}(\mathsf{par}) \\
\plineno{10} & \quad \mathsf{DK}_\A[\tres{\A}+1]\gets\dk_\A \\
\plineno{11} & \quad \mathsf{UP}[\tres{\A}+1]\gets 0 \\[.65em]
\plineno{12} & \pif\ \neg\ACK[\tres{\A}+1].\ekrec\ \pthen \pcomment{\ek_\A\text{ not yet received by }\B} \\
\plineno{13} & \quad \pif\ \ek_\A=\bot\ \pthen\ \Return\bot \\
\plineno{14} & \quad \ich\gets\ich+1 \\
\plineno{15} & \quad b\gets 0 \\
\plineno{16} & \quad \chunk\gets\Encode(\ek_\A,\ich) \\[.45em]
\plineno{17} & \pelse\ \pif\ \neg\ACK[\tres{\A}].\ctxtrec\ \pthen \pcomment{\ct_\A\text{ not yet received by }\B} \\
             & \quad \pcommentline{\text{Encapsulate once and update the decapsulation key}} \\
\plineno{18} & \quad \pif\ \ct_\A=\bot\land\ACK[\tres{\A}].\ekrec\land\ACK[\tres{\A}-1].\ctxtrec\ \pthen \\
\plineno{19} & \qquad \ich\gets 0 \\
\plineno{20} & \qquad t_I\gets\max(0,\tres{\A}) \\
\plineno{21} & \qquad \ek\gets\mathsf{EK}_\B[\tres{\A}] \\
\plineno{22} & \qquad \dk\gets\mathsf{DK}_\A[\tres{\A}+1] \\
\plineno{23} & \qquad \pif\ \ek=\bot\lor\dk=\bot\ \pthen\ \Return\bot \\
\plineno{24} & \qquad ((\ct_\A,K,\widehat{\dk}),\boxed{r_E})\sample\cellref{rkem-algorithms}{\REnc\text{-}\A\text{-}\mathsf{rleak}}(\ek,\dk) \\
\plineno{25} & \qquad I\gets(t_I,K) \\
\plineno{26} & \qquad \mathsf{DK}_\A[\tres{\A}+1]\gets\widehat{\dk} \\
\plineno{27} & \qquad \mathsf{UP}[\tres{\A}+1]\gets 1 \\[.45em]
             & \quad \pcommentline{\text{Send one ciphertext chunk if the ciphertext is ready}} \\
\plineno{28} & \quad \ich\gets\ich+1 \\
\plineno{29} & \quad b\gets 1 \\
\plineno{30} & \quad \pif\ \ct_\A\ne\bot\ \pthen\ \chunk\gets\Encode(\ct_\A,\ich) \\[.65em]
\plineno{31} & t_\A^{\mathrm{snd}}\gets\max\bigl(\{0\}\cup\{t\ge0\mid\ACK[t-1].\ctxtrec\land\ACK[t].\ctxtrec\}\bigr) \\
\plineno{32} & \ack\gets(\ACK[\treq{\A}+1].\ekrec,\ACK[\treq{\A}].\ctxtrec) \\
\plineno{33} & \rho\gets(\chunk,\tres{\A},\treq{\A},t_\A^{\mathrm{snd}},\ack,b) \\[.65em]
\plineno{34} & \stres{\A}\gets(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich) \\
\plineno{35} & \streq{\A}\gets(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP}) \\
\plineno{36} & \mathsf{st}'\gets(\stres{\A},\streq{\A},\ACK,\mathsf{par}) \\
\plineno{37} & \Return (I,\rho,t_\A^{\mathrm{snd}},\mathsf{st}',\boxed{(r_K,r_E)})
\end{array}
```

:::leanPillCaption "Send-rleak for A"
:::

```anchor sendArleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendArleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :=
  sendRleak .A rkem leak ecEk ecCt st
```
:::::

:::::gameCell "\\mathsf{Send}\\text{-}\\B\\text{-}\\mathsf{rleak}(\\stB)" (kind := "compact") (tag := "opp-rkem-send-b-rleak")
```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\B},\streq{\B},\ACK,\mathsf{par})\gets\stB \\
\plineno{2}  & \textbf{parse}\;(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich)\gets\stres{\B} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP})\gets\streq{\B} \pcomment{\text{requester state}} \\
\plineno{4}  & I\gets\bot,\quad b\gets\bot,\quad\chunk\gets\bot \\
\plineno{5}  & (r_K,r_E)\gets(\bot,\bot) \\[.65em]
             & \pcommentline{\text{Advance once }\A\text{ has acknowledged both payloads}} \\
\plineno{6}  & \pif\ \ek_\B=\bot\land\ACK[\tres{\B}].\ctxtrec\land\ACK[\tres{\B}+1].\ekrec\ \pthen \\
\plineno{7}  & \quad \tres{\B}\gets\tres{\B}+2 \\
\plineno{8}  & \quad \ich\gets 0 \\
\plineno{9}  & \quad ((\ek_\B,\dk_\B),\boxed{r_K})\sample\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\B\text{-}\mathsf{rleak}}(\mathsf{par}) \\
\plineno{10} & \quad \mathsf{DK}_\B[\tres{\B}+1]\gets\dk_\B \\
\plineno{11} & \quad \mathsf{UP}[\tres{\B}+1]\gets 0 \\[.65em]
\plineno{12} & \pif\ \neg\ACK[\tres{\B}+1].\ekrec\ \pthen \pcomment{\ek_\B\text{ not yet received by }\A} \\
\plineno{13} & \quad \pif\ \ek_\B=\bot\ \pthen\ \Return\bot \\
\plineno{14} & \quad \ich\gets\ich+1 \\
\plineno{15} & \quad b\gets 0 \\
\plineno{16} & \quad \chunk\gets\Encode(\ek_\B,\ich) \\[.45em]
\plineno{17} & \pelse\ \pif\ \neg\ACK[\tres{\B}].\ctxtrec\ \pthen \pcomment{\ct_\B\text{ not yet received by }\A} \\
             & \quad \pcommentline{\text{Encapsulate once and update the decapsulation key}} \\
\plineno{18} & \quad \pif\ \ct_\B=\bot\land\ACK[\tres{\B}].\ekrec\land\ACK[\tres{\B}-1].\ctxtrec\ \pthen \\
\plineno{19} & \qquad \ich\gets 0 \\
\plineno{20} & \qquad t_I\gets\max(0,\tres{\B}) \\
\plineno{21} & \qquad \ek\gets\mathsf{EK}_\A[\tres{\B}] \\
\plineno{22} & \qquad \dk\gets\mathsf{DK}_\B[\tres{\B}+1] \\
\plineno{23} & \qquad \pif\ \ek=\bot\lor\dk=\bot\ \pthen\ \Return\bot \\
\plineno{24} & \qquad ((\ct_\B,K,\widehat{\dk}),\boxed{r_E})\sample\cellref{rkem-algorithms}{\REnc\text{-}\B\text{-}\mathsf{rleak}}(\ek,\dk) \\
\plineno{25} & \qquad I\gets(t_I,K) \\
\plineno{26} & \qquad \mathsf{DK}_\B[\tres{\B}+1]\gets\widehat{\dk} \\
\plineno{27} & \qquad \mathsf{UP}[\tres{\B}+1]\gets 1 \\[.45em]
             & \quad \pcommentline{\text{Send one ciphertext chunk if the ciphertext is ready}} \\
\plineno{28} & \quad \ich\gets\ich+1 \\
\plineno{29} & \quad b\gets 1 \\
\plineno{30} & \quad \pif\ \ct_\B\ne\bot\ \pthen\ \chunk\gets\Encode(\ct_\B,\ich) \\[.65em]
\plineno{31} & t_\B^{\mathrm{snd}}\gets\max\bigl(\{0\}\cup\{t\ge0\mid\ACK[t-1].\ctxtrec\land\ACK[t].\ctxtrec\}\bigr) \\
\plineno{32} & \ack\gets(\ACK[\treq{\B}+1].\ekrec,\ACK[\treq{\B}].\ctxtrec) \\
\plineno{33} & \rho\gets(\chunk,\tres{\B},\treq{\B},t_\B^{\mathrm{snd}},\ack,b) \\[.65em]
\plineno{34} & \stres{\B}\gets(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich) \\
\plineno{35} & \streq{\B}\gets(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP}) \\
\plineno{36} & \mathsf{st}'\gets(\stres{\B},\streq{\B},\ACK,\mathsf{par}) \\
\plineno{37} & \Return (I,\rho,t_\B^{\mathrm{snd}},\mathsf{st}',\boxed{(r_K,r_E)})
\end{array}
```

:::leanPillCaption "Send-rleak for B"
:::

```anchor sendBrleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendBrleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :=
  sendRleak .B rkem leak ecEk ecCt st
```
:::::

:::leanPillCaption "Shared leaking send procedure"
:::

```anchor sendRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendRleak (role : Role) (rkem : RKEMScheme m Par EK DK CT K) (leak : rkem.RandLeak)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) :
    m (Option (Option (ℕ × K) × Message Sym × ℕ × State Par EK DK CT Sym ×
      SendRand leak.KeygenRand leak.EncRand)) := do
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let mut (I, b, ch) : Option (ℕ × K) × Option Bit × Option (ℕ × Sym) := (none, none, none)
  -- The coins of key generation and encapsulation, `⊥` for an algorithm that does not run.
  let mut (r_K, r_E) : Option leak.KeygenRand × Option leak.EncRand := (none, none)
  -- Advance once Q has acknowledged both payloads.
  if ek_P = none ∧ ACK[tRes].ctRec ∧ ACK[tRes + 1].ekRec then
    tRes := tRes + 2
    i_ch := 0
    -- `((ek_P, dk_P), r_K) ←$ RKeyGen-P-rleak(par)`
    let ((ek, dk_P), r) ← role.keygenRleak leak par
    (ek_P, r_K) := (some ek, some r)
    DK_P[tRes + 1] := some dk_P
    UP[tRes + 1] := false
  -- Send one chunk of the first unacknowledged payload.
  if ¬ACK[tRes + 1].ekRec then                    -- awaiting Q's acknowledgement of ek_P
    let some ek := ek_P | return none             -- `if ek_P = ⊥ then return ⊥`
    i_ch := i_ch + 1
    b := some 0
    ch := some (ecEk.encode ek i_ch)              -- `ch ← Encode(ek_P, i_ch)`
  else if ¬ACK[tRes].ctRec then                   -- awaiting Q's acknowledgement of ct_P
    -- Encapsulate once and update the decapsulation key.
    if ct_P = none ∧ ACK[tRes].ekRec ∧ ACK[tRes - 1].ctRec then
      i_ch := 0
      let t_I := tRes.toNat                       -- `t_I ← max(0, tRes)`
      let (some ek, some dk) := (EK_Q[tRes], DK_P[tRes + 1])
        | return none                             -- `if ek = ⊥ ∨ dk = ⊥ then return ⊥`
      -- `((ct_P, K, dk̂), r_E) ←$ REnc-P-rleak(ek, dk)`
      let ((ct, k, dkHat), r) ← role.encapsRleak leak par ek dk
      (ct_P, r_E) := (some ct, some r)
      I := some (t_I, k)
      DK_P[tRes + 1] := some dkHat
      UP[tRes + 1] := true
    -- Advance the counter and select the ciphertext even while waiting to encapsulate.
    i_ch := i_ch + 1
    b := some 1
    if let some ct := ct_P then                   -- `if ct_P ≠ ⊥ then ch ← Encode(ct_P, i_ch)`
      ch := some (ecCt.encode ct i_ch)
  -- `t_snd ← max({0} ∪ {t | ACK[t].ct-rec ∧ ACK[t - 1].ct-rec})`
  let t_snd := ACK.sendingHorizon
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st', ⟨r_K, r_E⟩)
```

::::leanCompare "Key generation and encapsulation with randomness leakage"
```anchor role_keygenRleak (project := ".") (module := SecureMessaging.RKEM.Role)
/-- Fresh key generation for the selected party, also returning its coins. -/
def Role.keygenRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → m ((EK × DK) × leak.KeygenRand) :=
  match role with
  | .A => leak.rkeygenAFreshRleak
  | .B => leak.rkeygenBFreshRleak
```

```anchor role_encapsRleak (project := ".") (module := SecureMessaging.RKEM.Role)
/-- Encapsulation for the selected party, also returning its coins. -/
def Role.encapsRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → EK → DK → m ((CT × K × DK) × leak.EncRand) :=
  match role with
  | .A => leak.rencARleak
  | .B => leak.rencBRleak
```
::::

:::leanPillCaption "Discarding the coins gives the ordinary send"
:::

```anchor send_eq_map_sendRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
theorem send_eq_map_sendRleak [LawfulMonad m] (role : Role)
    (rkem : RKEMScheme m Par EK DK CT K) (leak : rkem.RandLeak)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :
    send role rkem ecEk ecCt st =
      Option.map (fun (I, ρ, t_snd, st', _) => (I, ρ, t_snd, st')) <$>
        sendRleak role rkem leak ecEk ecCt st
```

:::::gameCell "\\mathsf{Rec}\\text{-}\\A(\\stA,\\rho)" (kind := "compact") (tag := "opp-rkem-receive-a")
:::cellAnchor "opp-rkem-receive"
:::

```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\A},\streq{\A},\ACK,\mathsf{par})\gets\stA \\
\plineno{2}  & \textbf{parse}\;(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich)\gets\stres{\A} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP})\gets\streq{\A} \pcomment{\text{requester state}} \\
\plineno{4}  & \textbf{parse}\;(\chunk,\tres{\B},\treq{\B},t_\B^{\mathrm{snd}},\ack,b)\gets\rho \\
\plineno{5}  & I\gets\bot \\[.65em]
             & \pcommentline{\text{Incorporate }\B\text{’s acknowledgements}} \\
\plineno{6}  & \pif\ \ack.\ctxtrec\ \pthen \\
\plineno{7}  & \quad \ACK[\treq{\B}].\ctxtrec\gets 1 \\
\plineno{8}  & \pif\ \ack.\ekrec\ \pthen \\
\plineno{9}  & \quad \ACK[\treq{\B}+1].\ekrec\gets 1 \\[.45em]
\plineno{10} & \pif\ \tres{\B}<\treq{\A}\ \pthen \pcomment{\text{outdated message}} \\
\plineno{11} & \quad \mathsf{st}'\gets(\stres{\A},\streq{\A},\ACK,\mathsf{par}) \\
\plineno{12} & \quad \Return(\bot,\boxed{t_\B^{\mathrm{snd}}},\mathsf{st}') \\
\plineno{13} & \pelse\ \pif\ \tres{\B}>\treq{\A}\ \pthen \pcomment{\text{first message of new epoch}} \\
\plineno{14} & \quad \treq{\A}\gets\treq{\A}+2 \\[.65em]
             & \pcommentline{\ek_\B\text{ not yet recovered}} \\
\plineno{15} & \pif\ \mathsf{EK}_\B[\treq{\A}+1]=\bot\land b=0\land\chunk\ne\bot\ \pthen \\
\plineno{16} & \quad \Lch\gets\Lch\cup\{\chunk\} \\
\plineno{17} & \quad \ek_\B\gets\Decode(\Lch) \\
\plineno{18} & \quad \pif\ \ek_\B\ne\bot\ \pthen \\
\plineno{19} & \qquad \Lch\gets\emptyset \\
\plineno{20} & \qquad \mathsf{EK}_\B[\treq{\A}+1]\gets\ek_\B \\
\plineno{21} & \qquad \ACK[\treq{\A}+1].\ekrec\gets 1 \\[.45em]
             & \pcommentline{\ct_\B\text{ not yet recovered}} \\
\plineno{22} & \pelse\ \pif\ \neg\ACK[\treq{\A}].\ctxtrec\land b=1\land\chunk\ne\bot\ \pthen \\
\plineno{23} & \quad \Lch\gets\Lch\cup\{\chunk\} \\
\plineno{24} & \quad \ct_\B\gets\Decode(\Lch) \\
\plineno{25} & \quad \pif\ \ct_\B\ne\bot\ \pthen \\
\plineno{26} & \qquad \Lch\gets\emptyset \\
\plineno{27} & \qquad \ACK[\treq{\A}].\ctxtrec\gets 1 \\
\plineno{28} & \qquad t_I\gets\max(0,\treq{\A}) \\
\plineno{29} & \qquad \dk\gets\mathsf{DK}_\A[\treq{\A}] \\
\plineno{30} & \qquad \ek\gets\mathsf{EK}_\B[\treq{\A}+1] \\
\plineno{31} & \qquad \pif\ \dk=\bot\lor\ek=\bot\ \pthen\ \Return\bot \\[.35em]
             & \qquad \pcommentline{\text{Update }\B\text{’s encapsulation key and erase }\A\text{’s decapsulation key}} \\
\plineno{32} & \qquad (K,\widehat{\ek})\gets\cellref{rkem-algorithms}{\RDec\text{-}\A}(\dk,\ct_\B,\ek) \\
\plineno{33} & \qquad I\gets(t_I,K) \\
\plineno{34} & \qquad \mathsf{EK}_\B[\treq{\A}+1]\gets\widehat{\ek} \\
\plineno{35} & \qquad \mathsf{DK}_\A[\treq{\A}]\gets\bot \\[.65em]
             & \pcommentline{\text{Delete fully delivered payloads}} \\
\plineno{36} & \pif\ \ACK[\tres{\A}].\ctxtrec\ \pthen \\
\plineno{37} & \quad \ct_\A\gets\bot \\
\plineno{38} & \pif\ \ACK[\tres{\A}+1].\ekrec\ \pthen \\
\plineno{39} & \quad \ek_\A\gets\bot \\[.65em]
\plineno{40} & \stres{\A}\gets(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich) \\
\plineno{41} & \streq{\A}\gets(\treq{\A},\mathsf{DK}_\A,\ek_\A,\Lch,\mathsf{UP}) \\
\plineno{42} & \mathsf{st}'\gets(\stres{\A},\streq{\A},\ACK,\mathsf{par}) \\
             & \pcommentline{\text{Return }\B\text{’s sending epoch }\cellref{opp-rkem-receiving-epoch}{\text{(Fig. 19 correction)}}} \\
\plineno{43} & \Return(I,\boxed{t_\B^{\mathrm{snd}}},\mathsf{st}')
\end{array}
```

:::leanPillCaption "Receive at A"
:::

```anchor recvA (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Process B's message at A. -/
def recvA (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StA Par EK DK CT Sym) (ρ : Message Sym) := recv .A rkem hDet ecEk ecCt st ρ
```
:::::

:::::gameCell "\\mathsf{Rec}\\text{-}\\B(\\stB,\\rho)" (kind := "compact") (tag := "opp-rkem-receive-b")
```linkedMath
\def\arraystretch{1.13}
\begin{array}{rl}
\plineno{1}  & \textbf{parse}\;(\stres{\B},\streq{\B},\ACK,\mathsf{par})\gets\stB \\
\plineno{2}  & \textbf{parse}\;(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich)\gets\stres{\B} \pcomment{\text{responder state}} \\
\plineno{3}  & \textbf{parse}\;(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP})\gets\streq{\B} \pcomment{\text{requester state}} \\
\plineno{4}  & \textbf{parse}\;(\chunk,\tres{\A},\treq{\A},t_\A^{\mathrm{snd}},\ack,b)\gets\rho \\
\plineno{5}  & I\gets\bot \\[.65em]
             & \pcommentline{\text{Incorporate }\A\text{’s acknowledgements}} \\
\plineno{6}  & \pif\ \ack.\ctxtrec\ \pthen \\
\plineno{7}  & \quad \ACK[\treq{\A}].\ctxtrec\gets 1 \\
\plineno{8}  & \pif\ \ack.\ekrec\ \pthen \\
\plineno{9}  & \quad \ACK[\treq{\A}+1].\ekrec\gets 1 \\[.45em]
\plineno{10} & \pif\ \tres{\A}<\treq{\B}\ \pthen \pcomment{\text{outdated message}} \\
\plineno{11} & \quad \mathsf{st}'\gets(\stres{\B},\streq{\B},\ACK,\mathsf{par}) \\
\plineno{12} & \quad \Return(\bot,\boxed{t_\A^{\mathrm{snd}}},\mathsf{st}') \\
\plineno{13} & \pelse\ \pif\ \tres{\A}>\treq{\B}\ \pthen \pcomment{\text{first message of new epoch}} \\
\plineno{14} & \quad \treq{\B}\gets\treq{\B}+2 \\[.65em]
             & \pcommentline{\ek_\A\text{ not yet recovered}} \\
\plineno{15} & \pif\ \mathsf{EK}_\A[\treq{\B}+1]=\bot\land b=0\land\chunk\ne\bot\ \pthen \\
\plineno{16} & \quad \Lch\gets\Lch\cup\{\chunk\} \\
\plineno{17} & \quad \ek_\A\gets\Decode(\Lch) \\
\plineno{18} & \quad \pif\ \ek_\A\ne\bot\ \pthen \\
\plineno{19} & \qquad \Lch\gets\emptyset \\
\plineno{20} & \qquad \mathsf{EK}_\A[\treq{\B}+1]\gets\ek_\A \\
\plineno{21} & \qquad \ACK[\treq{\B}+1].\ekrec\gets 1 \\[.45em]
             & \pcommentline{\ct_\A\text{ not yet recovered}} \\
\plineno{22} & \pelse\ \pif\ \neg\ACK[\treq{\B}].\ctxtrec\land b=1\land\chunk\ne\bot\ \pthen \\
\plineno{23} & \quad \Lch\gets\Lch\cup\{\chunk\} \\
\plineno{24} & \quad \ct_\A\gets\Decode(\Lch) \\
\plineno{25} & \quad \pif\ \ct_\A\ne\bot\ \pthen \\
\plineno{26} & \qquad \Lch\gets\emptyset \\
\plineno{27} & \qquad \ACK[\treq{\B}].\ctxtrec\gets 1 \\
\plineno{28} & \qquad t_I\gets\max(0,\treq{\B}) \\
\plineno{29} & \qquad \dk\gets\mathsf{DK}_\B[\treq{\B}] \\
\plineno{30} & \qquad \ek\gets\mathsf{EK}_\A[\treq{\B}+1] \\
\plineno{31} & \qquad \pif\ \dk=\bot\lor\ek=\bot\ \pthen\ \Return\bot \\[.35em]
             & \qquad \pcommentline{\text{Update }\A\text{’s encapsulation key and erase }\B\text{’s decapsulation key}} \\
\plineno{32} & \qquad (K,\widehat{\ek})\gets\cellref{rkem-algorithms}{\RDec\text{-}\B}(\dk,\ct_\A,\ek) \\
\plineno{33} & \qquad I\gets(t_I,K) \\
\plineno{34} & \qquad \mathsf{EK}_\A[\treq{\B}+1]\gets\widehat{\ek} \\
\plineno{35} & \qquad \mathsf{DK}_\B[\treq{\B}]\gets\bot \\[.65em]
             & \pcommentline{\text{Delete fully delivered payloads}} \\
\plineno{36} & \pif\ \ACK[\tres{\B}].\ctxtrec\ \pthen \\
\plineno{37} & \quad \ct_\B\gets\bot \\
\plineno{38} & \pif\ \ACK[\tres{\B}+1].\ekrec\ \pthen \\
\plineno{39} & \quad \ek_\B\gets\bot \\[.65em]
\plineno{40} & \stres{\B}\gets(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich) \\
\plineno{41} & \streq{\B}\gets(\treq{\B},\mathsf{DK}_\B,\ek_\B,\Lch,\mathsf{UP}) \\
\plineno{42} & \mathsf{st}'\gets(\stres{\B},\streq{\B},\ACK,\mathsf{par}) \\
             & \pcommentline{\text{Return }\A\text{’s sending epoch }\cellref{opp-rkem-receiving-epoch}{\text{(Fig. 19 correction)}}} \\
\plineno{43} & \Return(I,\boxed{t_\A^{\mathrm{snd}}},\mathsf{st}')
\end{array}
```

:::leanPillCaption "Receive at B"
:::

```anchor recvB (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Process A's message at B. -/
def recvB (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : StB Par EK DK CT Sym) (ρ : Message Sym) := recv .B rkem hDet ecEk ecCt st ρ
```
:::::

:::::gameCell "\\textsf{Receiving epoch}" (kind := "game") (tag := "opp-rkem-receiving-epoch")
The sender and receiver must {bpref "scka_correctness"}[report the same epoch] for each message.
The receiver therefore reads the epoch directly from the message
(see {Informal.citet SCKA25}[], §4.3 and Appendix B.1).

Suppose both parties send their first message before either receives one.
$`\A`’s message carries epoch $`0`. Using its own counters as in Figure 19 (Rec-B, line 34),
$`\B` would report epoch $`\max(2,1)-1=1`.
:::::

:::leanPillCaption "Shared receive procedure"
:::

```anchor recv (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def recv (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st_P : State Par EK DK CT Sym) (ρ : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) := do
  -- Parse the state and the message. `tRes_Q` and `tReq_Q` are Q's epoch counters.
  let mut ⟨st_res, st_req, ACK, par⟩ := st_P
  let mut ⟨tRes, EK_Q, ct_P, i_ch⟩ := st_res
  let mut ⟨tReq, DK_P, ek_P, L_ch, UP⟩ := st_req
  let ⟨ch, tRes_Q, tReq_Q, t_snd, ack, b⟩ := ρ
  let mut I : Option (ℕ × K) := none
  -- Incorporate Q's acknowledgements: of P's ciphertext of epoch `tReq_Q` and of P's
  -- encapsulation key for epoch `tReq_Q + 1`.
  if ack.ctRec then ACK[tReq_Q].ctRec := true
  if ack.ekRec then ACK[tReq_Q + 1].ekRec := true
  -- Compare Q's responder epoch with P's requester epoch. An outdated message leaves both role
  -- states unchanged.
  if tRes_Q < tReq then
    return (none, t_snd, ⟨st_res, st_req, ACK, par⟩)
  else if tRes_Q > tReq then                      -- first message of a new epoch
    tReq := tReq + 2
  -- Add the chunk to `L_ch` and try to decode. A message without a chunk skips decoding.
  -- `b = 0`: a chunk of Q's encapsulation key for epoch `tReq + 1`.
  if EK_Q[tReq + 1] = none ∧ b = some 0 then                  -- ek_Q not yet recovered
    let (chunks, ek?) := insertChunkAndDecode ecEk L_ch ch
    L_ch := chunks
    if let some ek_Q := ek? then
      -- The encapsulation key is complete: store and acknowledge it.
      L_ch := ∅
      EK_Q[tReq + 1] := some ek_Q
      ACK[tReq + 1].ekRec := true
  -- `b = 1`: a chunk of Q's ciphertext of epoch `tReq`.
  else if ¬ACK[tReq].ctRec ∧ b = some 1 then                  -- ct_Q not yet recovered
    let (chunks, ct?) := insertChunkAndDecode ecCt L_ch ch
    L_ch := chunks
    if let some ct_Q := ct? then
      -- The ciphertext is complete: acknowledge it and decapsulate. The key is that of `tReq`.
      L_ch := ∅
      ACK[tReq].ctRec := true
      let t_I := tReq.toNat                       -- `t_I ← max(0, tReq)`
      -- A missing key rejects the whole step, including the acknowledgement.
      let (some dk, some ek) := (DK_P[tReq], EK_Q[tReq + 1])
        | none                                    -- `if dk = ⊥ ∨ ek = ⊥ then return ⊥`
      -- Update Q's encapsulation key and erase P's decapsulation key, preserving UP.
      let (k, ekHat) := role.decaps rkem hDet par dk ct_Q ek  -- `(K, ek̂) ← RDec-P(dk, ct_Q, ek)`
      I := some (t_I, k)
      EK_Q[tReq + 1] := some ekHat
      DK_P[tReq] := none
  -- Delete fully delivered payloads.
  if ACK[tRes].ctRec then ct_P := none
  if ACK[tRes + 1].ekRec then ek_P := none
  -- Return the output, Q's sending epoch from `ρ` and the new state.
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return (I, t_snd, st')
```

::::leanCompare "Deterministic decapsulation by party"
```anchor DeterministicDecaps (project := ".") (module := SecureMessaging.RKEM.Defs)
structure DeterministicDecaps {m : Type → Type u} [Monad m] {Par EK DK CT K : Type}
    (rkem : RKEMScheme m Par EK DK CT K) where
  /-- Party A's deterministic decapsulation. -/
  rdecADet : Par → DK → CT → EK → K × EK
  /-- Party B's deterministic decapsulation. -/
  rdecBDet : Par → DK → CT → EK → K × EK
  /-- A's monadic decapsulation returns the deterministic result. -/
  rdecA_eq : ∀ par dk ct ek, rkem.rdecA par dk ct ek = pure (rdecADet par dk ct ek)
  /-- B's monadic decapsulation returns the deterministic result. -/
  rdecB_eq : ∀ par dk ct ek, rkem.rdecB par dk ct ek = pure (rdecBDet par dk ct ek)
```

```anchor role_decaps (project := ".") (module := SecureMessaging.RKEM.Role)
/-- Deterministic decapsulation for the selected receiving party. -/
def Role.decaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) :=
  match role with
  | .A => hDet.rdecADet
  | .B => hDet.rdecBDet
```
::::
::::::

:::leanPillCaption "Opp-RKEM-CKA as an SCKA scheme"
:::

```anchor scheme (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Opp-RKEM-CKA from an RKEM with deterministic decapsulation and two payload erasure codes. -/
def scheme (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) :
    SCKAScheme m (InitKey Par EK DK) (StA Par EK DK CT Sym) (StB Par EK DK CT Sym) K
      (Message Sym) (SendRand leak.KeygenRand leak.EncRand) where
  initKeyGen := initKeyGen rkem
  initA := fun ik => pure (initA ik)
  initB := fun ik => pure (initB ik)
  sendA := sendA rkem ecEk ecCt
  sendB := sendB rkem ecEk ecCt
  sendArleak := sendArleak rkem ecEk ecCt leak
  sendBrleak := sendBrleak rkem ecEk ecCt leak
  recvA := recvA rkem hDet ecEk ecCt
  recvB := recvB rkem hDet ecEk ecCt
```
:::::::

:::::::definition "opp_rkem_cka_vulnerable_epochs" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.vuln, oppRkemCKA.vulnA, oppRkemCKA.vulnB, oppRkemCKA.vulnRleak, oppRkemCKA.exposure") (uses := "opp_rkem_cka_spec, scka_oracles, rkem_scheme")
:::defTitle "opp_rkem_cka_vulnerable_epochs" "Opp-RKEM-CKA vulnerable epochs"
{Informal.citet SCKA25 (index := "Fig. 19")}[]
:::

Let $`\mathsf{St}` be the space of {cellref "opp-rkem-state-message"}[local states] $`\mathsf{st}_P` in
{bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] and $`R` the space of coin pairs $`(r_K,r_E)` returned by
{cellref "opp-rkem-send-a-rleak"}[Send-A-rleak] or {cellref "opp-rkem-send-b-rleak"}[Send-B-rleak].

The {bpref "scka_oracles"}[SCKA security game] uses two functions to identify the epochs
exposed by a state corruption or a leaking send.
It rejects any query that would make an epoch both exposed and challenged.

- *State corruption.* $`\mathsf{O}\text{-}\mathsf{Corr}\text{-}P` reveals $`P`’s local state $`\mathsf{st}_P` and adds
  $`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}_P)` to $`\mathsf{Exposed}`.
- *Leaking send.* $`\mathsf{O}\text{-}\mathsf{Send}\text{-}P\text{-}\mathsf{rleak}`
  reveals the coins $`(r_K,r_E)` of the send from $`\mathsf{st}_P` and adds
  $`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}_P,(r_K,r_E))` to $`\mathsf{Exposed}`.
- *Challenge.* $`\OChall(t)` adds $`t` to $`\mathsf{Challenged}`.

*State corruption.* Recall that $`\mathsf{st}_P=(\stres{P},\streq{P},\ACK,\mathsf{par})`.
For each epoch $`t`, the requester state $`\streq{P}` contains a decapsulation-key slot
$`\mathsf{DK}_P[t]` and an update bit $`\mathsf{UP}[t]`.

Each nonempty slot $`\mathsf{DK}_P[t]` exposes epoch $`t`.
For $`t>1`, $`P` uses the fresh decapsulation key $`\dk_P` in this slot as an input to the
encapsulation that generates $`K_{t-1}`, then replaces $`\dk_P` with $`\widehat{\dk}_P`.
The slot also exposes epoch $`t-1` exactly when it still holds $`\dk_P` ($`\mathsf{UP}[t]=0`).

We therefore define
$`\mathsf{vuln}^{\mathsf{corr}}\colon\mathsf{St}\to\mathcal P_{\mathrm{fin}}(\mathbb N)` as:

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}_P)\coloneqq
\left(\{t\mid\mathsf{DK}_P[t]\ne\bot\}\cup
\{t-1\mid\mathsf{DK}_P[t]\ne\bot\land\mathsf{UP}[t]=0\}\right)\cap\mathbb Z_{>0}.`

:::leanPillCaption "Epochs exposed by state corruption"
:::

```anchor vuln (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- The positive epochs in `S`, as natural numbers. -/
def positiveEpochs (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun t => 0 < t).image Int.toNat

/-- Each stored decapsulation key exposes its epoch `t`. For `t > 1`, it also exposes
the previous epoch `t - 1` until encapsulation updates the key. Only positive epochs count. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset           -- `{t | DK_P[t] ≠ ⊥}`
  let fresh := stored.filter fun t => t ∉ st.req.updated    -- `{t | DK_P[t] ≠ ⊥ ∧ UP[t] = 0}`
  positiveEpochs (stored ∪ fresh.image (fun t => t - 1))
```

:::::cellAnchor "opp-rkem-leaking-send"
*Leaking send.* $`\mathsf{Send}\text{-}P\text{-}\mathsf{rleak}(\mathsf{st}_P)`
also returns the coins $`(r_K,r_E)\in R`, where $`r_K=\bot` if the send skips key generation
and $`r_E=\bot` if it skips encapsulation.
Let $`t` be $`P`’s {cellref "opp-rkem-round"}[responder epoch] $`\tres{P}` after the send.

:::table +header (align := left)
*
  * Operation
  * Coins revealed
  * Use of the coins
  * Exposed epochs
*
  * {cellref "rkem-randomness-leakage"}[*Key generation*]
  * $`r_K`
  * $`P` uses $`r_K` to generate $`\dk_P` for $`t+1`, an input to encapsulation in epoch $`t`.
  * $`\{t,t+1\}`
*
  * {cellref "rkem-randomness-leakage"}[*Encapsulation*]
  * $`r_E`
  * In the {ref "kemRKEM.rencRleak" (domain := Verso.Genre.Manual.example)}[KEM construction],
    $`r_E` includes coins for encapsulating $`K_t` and generating $`\widehat{\dk}_P` for $`t+1`.
  * $`\{t,t+1\}`
*
  * *Neither*
  * None
  * No key update.
  * $`\emptyset`
:::

This {ref "SCKAScheme.VulnerableEpochs.rleak" (domain := Verso.Genre.Manual.example)}[leakage rule]
may overestimate exposure for some RKEM constructions.
Neither {bpref "rkem_security"}[FS-IND-CPA] security of RKEM nor
{bpref "rkem_ratchet_sim"}[ratchet simulatability] guarantees that $`K_t` is indistinguishable
from uniform given $`r_K` or $`r_E`. The {cellref "rkem-updated-key-sim"}[simulated view]
can preserve correlations between $`K_t` and either set of coins.

We therefore define
$`\mathsf{vuln}^{\mathsf{rleak}}\colon\mathsf{St}\times R\to\mathcal P_{\mathrm{fin}}(\mathbb N)` as:

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}_P,(r_K,r_E))\coloneqq
\begin{cases}
  \emptyset & \text{if } (r_K,r_E)=(\bot,\bot),\\
  \{t,t+1\}\cap\mathbb Z_{>0} & \text{otherwise.}
\end{cases}`

The rule in Figure 1 of {Informal.citet SCKA25}[] counts only
[epochs newly vulnerable to state corruption](https://github.com/Beneficial-AI-Foundation/secure-messaging/blob/51bb1a3b098ad8d65e1a6e3ac2d592b98b7412c6/SecureMessaging/SCKA/Defs.lean#L173-L176).
Both rules count $`t` and $`t+1` when $`r_K` leaks.
They differ only when $`r_E` leaks, in which case our rule counts both epochs and theirs counts neither.
:::::

:::leanPillCaption "Epochs exposed by send randomness"
:::

```anchor vulnRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Let `t` be the responder epoch after the send. A leaking send exposes the positive epochs
in `{t, t + 1}` if it generates a key pair or encapsulates, and none otherwise. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then positiveEpochs {t, t + 1} else ∅
```

::::::gameGrid
:::::gameCell "\\textsf{Exposure in epochs }t\\textsf{ and }t+1" (kind := "game") (tag := "opp-rkem-exposure-illustration")
For $`t\ge1`, red cells show the epochs exposed by slot $`\mathsf{DK}_P[t+1]` in $`\mathsf{st}_P` or by a leaking send in epoch $`t`.

:::oppRkemVulnerableEpochs
:::
:::::
::::::
:::::::

:::defTitle "opp_rkem_cka_correctness" "Opp-RKEM-CKA correctness"
:::

::::theorem "opp_rkem_cka_correctness" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.correctness_failure_le, oppRkemCKA.correctness_true_ge") (tags := "gh-113") (uses := "opp_rkem_cka_spec, rkem_scheme, scka_correctness, erasure_code_correctness, rkem_correctness")
Let $`\Pi` be {bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] instantiated with an
{bpref "rkem_scheme"}[RKEM] $`\Gamma` and {bpref "erasure_code_correctness"}[correct erasure codes]
for encapsulation keys and ciphertexts.

Assume $`\Gamma` has
{ref "RKEMScheme.DeterministicDecaps" (domain := Verso.Genre.Manual.example)}[deterministic decapsulation]
and is {bpref "rkem_correctness"}[$`(\delta_{\rm agree},\delta_{\rm dist})`-correct].
For each party, $`\delta_{\rm agree}` bounds the probability of key disagreement in one round
and $`\delta_{\rm dist}` bounds the {cellref "rkem-updated-pair-distribution"}[statistical distance]
between generated and updated key pairs, each taken together with $`\mathsf{par}`.

Let $`\adv` be an {bpref "scka_correctness"}[SCKA correctness adversary] making at most
$`q` send queries in total.

Then we have the following bound on the probability of the correctness error for the protocol $`\Pi`:

$$`\Pr\bigl[\Exp{\mathsf{cor}}{\Pi}(\adv)=0\bigr]
\le q\cdot\delta_{\rm agree}+\max\{q-1,0\}\cdot\delta_{\rm dist}.`

:::leanPillCaption "Upper bound on the failure probability"
:::

```anchor correctnessFailureLe (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Correctness)
theorem correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = false] ≤
      (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
```

:::leanPillCaption "Lower bound on the success probability"
:::

```anchor correctnessTrueGe (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Correctness)
theorem correctness_true_ge
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    Pr{let x ← SCKAScheme.correctnessExp (scheme rkem hDet ecEk ecCt leak) adv}[x = true] ≥
      1 - ((q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist)
```
::::

:::defTitle "opp_rkem_cka_security" "Opp-RKEM-CKA security"
:::

:::::::theorem "opp_rkem_cka_security" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.securityReduction, oppRkemCKA.partyReduction, oppRkemCKA.Security.selectedMaskedExp_interior_fs_le, oppRkemCKA.sum_interior_simulation_errors, oppRkemCKA.indistinguishability, oppRkemCKA.security, oppRkemCKA.security_correctness_failure_le") (tags := "gh-114") (uses := "opp_rkem_cka_spec, opp_rkem_cka_vulnerable_epochs, opp_rkem_cka_correctness, rkem_scheme, erasure_code_correctness, rkem_correctness, rkem_ratchet_sim, scka_oracles, rkem_security, scka_security")
Let $`\Pi` be {bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] instantiated with an
{bpref "rkem_scheme"}[RKEM] $`\Gamma`. Let $`\adv` be an
{bpref "scka_security"}[SCKA security adversary].

*Assumptions.*

- The erasure codes for encapsulation keys and ciphertexts are {bpref "erasure_code_correctness"}[correct].
- $`\Gamma` has {ref "RKEMScheme.DeterministicDecaps" (domain := Verso.Genre.Manual.example)}[deterministic decapsulation]
  and is {bpref "rkem_correctness"}[$`(\delta_{\rm agree},\delta_{\rm dist})`-correct].
- The {cellref "rkem-randomness-leakage"}[randomness leakage] used by $`\Pi` admits
  {cellref "rkem-keygen-reconstruction"}[fresh-key reconstruction].
- For this leakage, $`\Gamma` is {cellref "rkem-joint-ratchet-sim"}[jointly ratchet-simulatable].
  For each party, the guessing advantage is at most
  - $`\varepsilon_{\rm base}` for base-key simulatability,
  - $`\varepsilon_{\rm upd}` for updated-key simulatability,
  - $`\varepsilon_{\rm ctxt}` for joint ciphertext simulatability.
- $`\adv` makes at most $`q` {bpref "scka_oracles"}[send queries] in total, counting ordinary
  and leaking sends to both parties.

Let $`m=\max\{q-1,0\}`. Then there exist
{bpref "rkem_security"}[FS-IND-CPA] adversaries {cellref "opp-rkem-security-proof"}[$`\mathcal B_\A` and $`\mathcal B_\B`]
against $`\Gamma` such that

$$`\begin{aligned}
\mathsf{Adv}^{\mathsf{ind}}_{\Pi}(\adv) &\le F_q + L_q + E_q,\\[4pt]
\mathsf{Adv}^{\mathsf{sec}}_{\Pi}(\adv) &\le F_q + L_q + 2E_q,
\end{aligned}`

where $`F_q`, $`L_q`, and $`E_q` are defined as follows.

- {bpref "rkem_security"}[*Forward security*].
  $`F_q = \lceil q/2\rceil\,\mathsf{Adv}^{\textsf{FS-IND-CPA}}_{\Gamma,\A}(\mathcal B_\A) + \lfloor q/2\rfloor\,\mathsf{Adv}^{\textsf{FS-IND-CPA}}_{\Gamma,\B}(\mathcal B_\B)`.
- {cellref "rkem-joint-ratchet-sim"}[*Ratchet simulation*].
  $`L_q = 2m(\varepsilon_{\rm base}+\varepsilon_{\rm ctxt}) + m(m-1)\varepsilon_{\rm upd}`.
- {bpref "opp_rkem_cka_correctness"}[*Correctness*].
  $`E_q = q\delta_{\rm agree} + m\delta_{\rm dist}`.

:::leanPillCaption "Indistinguishability bound"
:::

```anchor indistinguishability (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security)
theorem indistinguishability
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := partyReduction sim hDet ecEk ecCt fill adv q
    let nA : ℝ := ((q + 1) / 2 : ℕ)
    let nB : ℝ := (q / 2 : ℕ)
    let m : ℝ := (q - 1 : ℕ)
    sckaIndAdvantage scka adv exposure exposure ≤
      nA * rkem.fsIndCpaAdvantageA (𝓑 .A) + nB * rkem.fsIndCpaAdvantageB (𝓑 .B) +
        (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) +
        ((q : ℝ) * δagree + m * δdist)
```

:::leanPillCaption "Security bound"
:::

```anchor security (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security)
theorem security
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (sim : rkem.RatchetSimulator leak) (rec : leak.KeygenReconstruction)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q)
    (δagree δdist : ℝ≥0) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (εbase εupd εctxt : ℝ) (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    let scka := scheme rkem hDet ecEk ecCt leak
    let 𝓑 := partyReduction sim hDet ecEk ecCt fill adv q
    let nA : ℝ := ((q + 1) / 2 : ℕ)
    let nB : ℝ := (q / 2 : ℕ)
    let m : ℝ := (q - 1 : ℕ)
    sckaSecAdvantage scka adv exposure exposure ≤
      nA * rkem.fsIndCpaAdvantageA (𝓑 .A) + nB * rkem.fsIndCpaAdvantageB (𝓑 .B) +
        (2 * m * (εbase + εctxt) + m * (m - 1) * εupd) +
        2 * ((q : ℝ) * δagree + m * δdist)
```

::::::gameGrid
:::::gameCell "\\textsf{Proof sketch}" (kind := "game") (tag := "opp-rkem-security-proof")
For $`i=1,\ldots,q`, replace the real challenge key at epoch $`i` with a uniform key.

*1. Forward security $`F_q`.* Average the reductions separately for $`\A` (odd epochs) and $`\B` (even epochs).

:::leanPillCaption "FS-IND-CPA reduction for epoch $`i`"
:::

```anchor securityReduction (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security)
def securityReduction (sim : rkem.RatchetSimulator leak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q i : ℕ) : FSINDCPAAdversary Par EK DK CT K :=
  if i = 0 then
    forwardSuffixReduction leak .A (q - 1) (fun par view =>
      Security.recordedStoppedTapeRun leak hDet ecEk ecCt
        (Function.update (Security.epochMode 0) 1 false) 1 adv
        (Security.bootstrapViewTape fill par view))
  else
    Security.interiorSecurityReduction sim hDet ecEk ecCt (Security.epochMode i)
      (i - 1) (q - (i + 1)) fill adv
```

:::leanPillCaption "FS-IND-CPA reductions against $`\\A` and $`\\B` ($`\\mathcal B_\\A` and $`\\mathcal B_\\B`)"
:::

```anchor partyReduction (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security)
def partyReduction (sim : rkem.RatchetSimulator leak) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (fill : Security.MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (q : ℕ) : Role → FSINDCPAAdversary Par EK DK CT K
  | .A => mixedAdversary ((q + 1) / 2) fun j =>
      securityReduction sim hDet ecEk ecCt fill adv q (2 * (j - 1))
  | .B => mixedAdversary (q / 2) fun j =>
      securityReduction sim hDet ecEk ecCt fill adv q (2 * (j - 1) + 1)
```

*2. Ratchet simulation $`L_q`.* Epoch $`1` needs no simulation. For $`i\ge 2`, the reduction
simulates the initial key pair, $`i-2` key updates, and the ciphertext from epoch $`i-1`.
Each simulation's acceptance gap is twice its guessing advantage. Thus

$$`L_q = 2\sum_{i=2}^{q}(\varepsilon_{\rm base}+(i-2)\varepsilon_{\rm upd}+\varepsilon_{\rm ctxt})
    = 2m(\varepsilon_{\rm base}+\varepsilon_{\rm ctxt})+m(m-1)\varepsilon_{\rm upd}.`

:::leanPillCaption "Ratchet simulation bound for epoch $`i \\ge 2`"
:::

```anchor selectedMaskedExp_interior_fs_le (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security.Reduction.Interior)
theorem selectedMaskedExp_interior_fs_le (rec : leak.KeygenReconstruction)
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (mode : ℕ → Bool) (n q : ℕ) (fill : MaskFillers DK leak.KeygenRand leak.EncRand)
    (adv : SecurityAdversary leak Sym) (b : Bool) (εbase εupd εctxt : ℝ)
    (hSim : rkem.SimulationBounds sim εbase εupd εctxt) :
    (selectedMaskedExp leak hDet ecEk ecCt mode (n + 2) fill adv (n + (q + 2)) b).boolDistAdvantage
      (fsFixedBit rkem (Role.A.advance n).peer
        (interiorSecurityReduction sim hDet ecEk ecCt mode n q fill adv) b) ≤
        2 * εbase + 2 * (n : ℝ) * εupd + 2 * εctxt
```

:::leanPillCaption "Sum of the simulation bounds ($`L_q`)"
:::

```anchor sum_interior_simulation_errors (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security)
theorem sum_interior_simulation_errors (m : ℕ) (εbase εupd εctxt : ℝ) :
    ∑ n ∈ Finset.range m, (2 * εbase + 2 * (n : ℝ) * εupd + 2 * εctxt) =
      2 * (m : ℝ) * (εbase + εctxt) + (m : ℝ) * ((m : ℝ) - 1) * εupd
```

*3. Correctness $`E_q`.* Both bounds cover key disagreement. Security adds another $`E_q` for failed checks.

:::leanPillCaption "Probability of an assertion failure"
:::

```anchor security_correctness_failure_le (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Security.QuantitativeCorrectness)
theorem security_correctness_failure_le
    (rkem : RKEMScheme ProbComp Par EK DK CT K) (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (hEk : ecEk.ec.Correct) (hCt : ecCt.ec.Correct) (leak : rkem.RandLeak)
    (δagree δdist : ℝ≥0∞) (hcorr : rkem.deltaCorrect ProbCompRuntime.probComp δagree δdist)
    (b : Bool) (adv : SecurityAdversary leak Sym) (q : ℕ) (hq : SecuritySendQueryBound adv q) :
    Pr{let z ← (do
      let ik ← initKeyGen rkem
      (simulateQ (sckaSecurityImpl b exposure exposure (scheme rkem hDet ecEk ecCt leak))
        adv).run (initGameState (initA ik) (initB ik)))}[z.2.correct = false] ≤
      (q : ℝ≥0∞) * δagree + ((q - 1 : ℕ) : ℝ≥0∞) * δdist
```
:::::
::::::
:::::::
