import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.LinkedMath
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.OppRKEMVulnerableEpochs
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.OppRKEM.Construction
import SecureMessaging.SCKA.OppRKEM.Lemmas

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

:::::::definition "opp_rkem_cka_spec" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.State.Fresh, oppRkemCKA.State.Updated, oppRkemCKA.initKeyGen, oppRkemCKA.initA, oppRkemCKA.initB, oppRkemCKA.sendA, oppRkemCKA.sendB, oppRkemCKA.sendArleak, oppRkemCKA.sendBrleak, oppRkemCKA.recvA, oppRkemCKA.recvB, oppRkemCKA.scheme") (tags := "gh-112") (uses := "scka_scheme, erasure_code_payload, rkem_scheme")
:::defTitle "opp_rkem_cka_spec" "Opp-RKEM-CKA protocol"
{Informal.citet SCKA25 (index := "Fig. 19")}[]
:::

*Opp-RKEM-CKA* is a {bpref "scka_scheme"}[sparse continuous key agreement scheme].
The parties use a {bpref "rkem_scheme"}[ratcheting key encapsulation mechanism] $`\Gamma` with
{ref "RKEMScheme.DeterministicDecaps" (domain := Verso.Genre.Manual.example)}[deterministic decapsulation] and a
{cellref "rkem-algorithms"}[randomness leakage interface] for fresh key generation and encapsulation.
Two {bpref "erasure_code_payload"}[erasure codes] $`\mathsf{EC}_{\ek}` and $`\mathsf{EC}_{\ct}` encode encapsulation keys and ciphertexts over a common alphabet $`\Sigma`.

::::cellAnchor "opp-rkem-state-message"
*Party states.* $`\A` and $`\B` share the public parameter $`\mathsf{par}`.
The *responder* encapsulates and the *requester* decapsulates.
Since the roles can overlap across consecutive epochs, each party keeps one epoch counter per role. Each advances by two as the roles alternate.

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
  * Encapsulation-key and ciphertext flags set on decoding or acknowledgement.
*
  * $`\stres{\A}=(\tres{\A},\mathsf{EK}_\B,\ct_\A,\ich)`
  * $`\stres{\B}=(\tres{\B},\mathsf{EK}_\A,\ct_\B,\ich)`
  * *Responder state*
*
  * $`\tres{\A}\in\mathbb Z`
  * $`\tres{\B}\in\mathbb Z`
  * Outgoing ciphertext epoch counter. Advances at key generation.
*
  * $`\mathsf{EK}_\B[t]`
  * $`\mathsf{EK}_\A[t]`
  * The peer’s encapsulation key for epoch $`t`, or $`\bot` if the slot is empty.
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
  * Incoming ciphertext epoch counter. Tracks the peer’s responder epoch.
*
  * $`\mathsf{DK}_\A[t]`
  * $`\mathsf{DK}_\B[t]`
  * The party’s own decapsulation key for epoch $`t`, or $`\bot` if the slot is empty.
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
::::

:::::cellAnchor "opp-rkem-round"
*Decapsulation-key slots and key updates.* When party $`P\in\{\A,\B\}` generates a pair for epoch $`t>1`, it stores the fresh key $`\dk_P` in $`\mathsf{DK}_P[t]` and sets $`\mathsf{UP}[t]` to $`0`.
During {bpref "rkem_scheme"}[RKEM] encapsulation in epoch $`t-1`, $`P` replaces $`\dk_P` with the updated key $`\widehat{\dk}_P` and changes $`\mathsf{UP}[t]` from $`0` to $`1`.
Its peer derives the matching encapsulation key $`\widehat{\ek}_P` during decapsulation.
In epoch $`t`, $`P` decapsulates with $`\widehat{\dk}_P`, then erases it ($`\mathsf{DK}_P[t]\gets\bot`) and leaves $`\mathsf{UP}[t]` at $`1`.

For each epoch $`t\ge1`, we define two predicates on $`P`’s local state. Neither holds for an empty slot.

```linkedMath
\begin{aligned}
\lean{oppRkemCKA.State.Fresh}{\mathsf{Fresh}}_P(t) &\iff \mathsf{DK}_P[t]\ne\bot \land \mathsf{UP}[t]=0,\\
\lean{oppRkemCKA.State.Updated}{\mathsf{Updated}}_P(t) &\iff \mathsf{DK}_P[t]\ne\bot \land \mathsf{UP}[t]=1.
\end{aligned}
```

:::leanPillCaption "Fresh and updated decapsulation keys"
:::

```anchor slot_predicates (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Slot `t` holds the fresh decapsulation key from key generation. -/
def State.Fresh (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∉ st.req.updated

/-- Slot `t` holds the updated decapsulation key, used to decapsulate in epoch `t`. -/
def State.Updated (st : State Par EK DK CT Sym) (t : ℤ) : Prop :=
  (st.req.dk.lookup t).isSome ∧ t ∈ st.req.updated
```

*Odd epoch $`t\ge1`.* $`\A` is the responder and $`\B` the requester. They exchange roles in even epochs.
For $`t>1`, $`\A` can send chunks of its encapsulation key $`\ek_\A` for epoch $`t+1` while still receiving $`\B`’s ciphertext $`\ct_\B` from epoch $`t-1`.
Decapsulating $`\ct_\B` gives $`\A` the updated encapsulation key $`\ekh{B}` it needs to encapsulate in epoch $`t`.

```linkedMath
\def\keypred#1{\fcolorbox{699a91}{e6f7f2}{$\displaystyle #1$}}
\def\keyout#1{
  \fcolorbox{8197c0}{eaf0ff}{$\displaystyle\textsf{\textbf{output}}\quad(t, K_{#1})$}
}

\begin{array}{lcl}
  \A\ \textsf{encapsulates with }\mathsf{EK}_\B[t] = \ekh{B}
    & \textsf{Epoch } t
    & \B\ \textsf{decapsulates with }\mathsf{DK}_\B[t] = \dkh{B} \\[.35em]
  \hline

  % A generates the key pair for epoch t + 1
  \rule{0pt}{1.7em}\pcommentline{\text{Prepare the encapsulation key for epoch } t+1}
    && \keypred{\mathsf{Updated}_\B(t)} \\
  \tres{\A} \gets t, \quad \ich \gets 0 && \\
  (\ek_\A, \dk_\A)
    \sample \cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}\A}(\mathsf{par}) && \\
  \mathsf{DK}_\A[t+1] \gets \dk_\A, \quad \mathsf{UP}[t+1] \gets 0 && \\[.3em]

  % Encapsulation-key chunks and acknowledgement
  \keypred{\mathsf{Fresh}_\A(t+1)}
    && \pcommentline{\text{Collect chunks for }\treq{\B} = t\text{ in }\Lch} \\[.35em]
  \ich \gets \ich + 1 \pcomment{\text{One encapsulation-key chunk per message}}
    & \xrightarrow{\Encode(\ek_\A, \ich)}
    & \ek_\A \gets \Decode(\Lch) \\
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
  \keypred{\mathsf{Updated}_\A(t+1)} \quad \keyout{\A}
    && \pcommentline{\text{Collect ciphertext chunks in }\Lch} \\[.4em]
  \ich \gets \ich + 1 \pcomment{\text{One ciphertext chunk per message}}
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

::::::gameGrid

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

*Outputs.* Send and receive update a copy $`\mathsf{st}'` of the local state.
A successful step returns $`I=(t,K)` when it produces an epoch key and $`I=\bot` otherwise.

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

::::leanCompare "Shared send procedure and RKEM calls"
```anchor role_keygen (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Fresh key generation for the selected party. -/
def Role.keygen (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rkeygenAFresh
  | .B => rkem.rkeygenBFresh
```

```anchor role_encaps (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Encapsulation for the selected party. -/
def Role.encaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K) :=
  match role with
  | .A => rkem.rencA
  | .B => rkem.rencB
```

```anchor sendingHorizon (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Greatest nonnegative `t` with ciphertexts `t - 1` and `t` acknowledged, or zero by default. -/
def Acknowledgements.sendingHorizon (ack : Acknowledgements) : ℕ :=
  (ack.ctRec.filter fun t => t - 1 ∈ ack.ctRec).sup Int.toNat
```

```anchor table (project := ".") (module := SecureMessaging.SCKA.EpochTable)
/-- A table `T` with one slot `T[t] : V` per epoch `t ∈ ℤ`. `T[t]` reads slot `t` and, in a
`do` block, `T[t] := v` writes it. -/
class EpochTable (T : Type) (V : outParam Type) where
  /-- `T[t]`. -/
  get : T → ℤ → V
  /-- `T[t] ← v`. -/
  set : T → ℤ → V → T
```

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
  -- Every message carries the sending epoch and both acknowledgements.
  let t_snd := ACK.sendingHorizon  -- `max({0} ∪ {t ≥ 0 | ACK[t - 1].ct-rec ∧ ACK[t].ct-rec})`
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st')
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

::::leanCompare "Shared leaking send procedure and RKEM calls"
```anchor role_keygenRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Fresh key generation for the selected party, also returning its coins. -/
def Role.keygenRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → m ((EK × DK) × leak.KeygenRand) :=
  match role with
  | .A => leak.rkeygenAFreshRleak
  | .B => leak.rkeygenBFreshRleak
```

```anchor role_encapsRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Encapsulation for the selected party, also returning its coins. -/
def Role.encapsRleak (role : Role) {rkem : RKEMScheme m Par EK DK CT K} (leak : rkem.RandLeak) :
    Par → EK → DK → m ((CT × K × DK) × leak.EncRand) :=
  match role with
  | .A => leak.rencARleak
  | .B => leak.rencBRleak
```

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
  -- Every message carries the sending epoch and both acknowledgements.
  let t_snd := ACK.sendingHorizon  -- `max({0} ∪ {t ≥ 0 | ACK[t - 1].ct-rec ∧ ACK[t].ct-rec})`
  let ack : Ack := ⟨ACK[tReq + 1].ekRec, ACK[tReq].ctRec⟩
  let ρ : Message Sym := ⟨ch, tRes, tReq, t_snd, ack, b⟩
  st_res := ⟨tRes, EK_Q, ct_P, i_ch⟩
  st_req := ⟨tReq, DK_P, ek_P, L_ch, UP⟩
  let st' : State Par EK DK CT Sym := ⟨st_res, st_req, ACK, par⟩
  return some (I, ρ, t_snd, st', ⟨r_K, r_E⟩)
```
::::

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
             & \pcommentline{\text{Return }\B\text{’s sending epoch (Fig. 19 correction)}} \\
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
             & \pcommentline{\text{Return }\A\text{’s sending epoch (Fig. 19 correction)}} \\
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

::::leanCompare "Shared receive procedure and deterministic decapsulation"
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

```anchor role_decaps (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Deterministic decapsulation for the selected receiving party. -/
def Role.decaps (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (hDet : rkem.DeterministicDecaps) :=
  match role with
  | .A => hDet.rdecADet
  | .B => hDet.rdecBDet
```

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
  if EK_Q[tReq + 1] = none ∧ b = some 0 ∧ ch ≠ none then      -- ek_Q not yet recovered
    L_ch := L_ch ∪ ch.toFinset                    -- `L_ch ← L_ch ∪ {ch}`
    if let some ek_Q := ecEk.decode L_ch then     -- `ek_Q ← Decode(L_ch); if ek_Q ≠ ⊥ then`
      -- The encapsulation key is complete: store and acknowledge it.
      L_ch := ∅
      EK_Q[tReq + 1] := some ek_Q
      ACK[tReq + 1].ekRec := true
  -- `b = 1`: a chunk of Q's ciphertext of epoch `tReq`.
  else if ¬ACK[tReq].ctRec ∧ b = some 1 ∧ ch ≠ none then      -- ct_Q not yet recovered
    L_ch := L_ch ∪ ch.toFinset                    -- `L_ch ← L_ch ∪ {ch}`
    if let some ct_Q := ecCt.decode L_ch then     -- `ct_Q ← Decode(L_ch); if ct_Q ≠ ⊥ then`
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

:::defTitle "opp_rkem_cka_vulnerable_epochs" "Opp-RKEM-CKA vulnerable epochs"
:::

:::::::definition "opp_rkem_cka_vulnerable_epochs" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.vuln, oppRkemCKA.mem_vuln_iff, oppRkemCKA.vulnA, oppRkemCKA.vulnB, oppRkemCKA.vulnRleak, oppRkemCKA.exposure") (uses := "opp_rkem_cka_spec, scka_oracles, rkem_scheme")
Let $`\mathsf{St}` be the space of {cellref "opp-rkem-state-message"}[local states] in
{bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] and $`R` the space of coin pairs returned by
{cellref "opp-rkem-send-a-rleak"}[Send-A-rleak] or {cellref "opp-rkem-send-b-rleak"}[Send-B-rleak].
For either party $`P\in\{\A,\B\}`, let $`\mathsf{st}_P\in\mathsf{St}` be its state immediately before a corruption or a leaking send.
The {bpref "scka_oracles"}[SCKA security game] uses the following functions to keep the sets of exposed and challenged epochs disjoint.

*State corruption.* The function
$`\mathsf{vuln}^{\mathsf{corr}}:\mathsf{St}\to\mathcal P_{\mathrm{fin}}(\mathbb N)`
gives the epochs exposed by revealing $`\mathsf{st}_P`.
Each stored decapsulation key $`\mathsf{DK}_P[t]` exposes $`t`. A fresh key also exposes $`t-1`
because $`P` uses it to encapsulate in that epoch. Only positive epochs count.

:::table -header
*
  * $`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}_P)`
  * $`= \{t\mid\mathsf{Fresh}_P(t)\lor\mathsf{Updated}_P(t)\}
      \cup \{t-1\mid\mathsf{Fresh}_P(t)\}`
  * {cellref "opp-rkem-round"}[Decapsulation-key predicates]
*
  *
  * $`= \{t\mid\mathsf{DK}_P[t]\ne\bot\}
      \cup \{t-1\mid\mathsf{DK}_P[t]\ne\bot\land\neg\mathsf{UP}[t]\}`
  * {Informal.citet SCKA25 (index := "Fig. 19")}[]
:::

::::leanCompare "Epochs exposed by state corruption" (left := "Definition") (right := "Characterization by decapsulation-key predicates")
```anchor vuln (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- The positive epochs in `S`, as natural numbers. -/
def positiveEpochs (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun t => 0 < t).image Int.toNat

/-- Corruption exposes the epoch `t` of each stored decapsulation key and, for a fresh key,
also the encapsulation epoch `t - 1`. Only positive epochs count. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset
  let fresh := stored.filter fun t => t ∉ st.req.updated
  positiveEpochs (stored ∪ fresh.image (fun t => t - 1))
```

```anchor mem_vuln_iff (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Lemmas)
/-- Corruption exposes a positive epoch `t` iff the party holds either form of the decapsulation key
for `t` or the fresh decapsulation key for `t + 1`. -/
theorem mem_vuln_iff (st : State Par EK DK CT Sym) (t : ℕ) (ht : 0 < t) :
    t ∈ vuln st ↔ st.Fresh t ∨ st.Updated t ∨ st.Fresh ((t : ℤ) + 1)
```
::::

*Leaking send.* The function
$`\mathsf{vuln}^{\mathsf{rleak}}:\mathsf{St}\times R\to\mathcal P_{\mathrm{fin}}(\mathbb N)`
gives the epochs exposed by the coins $`(r_K,r_E)\in R` of a send from $`\mathsf{st}_P`.
The send returns $`r_K` for key generation and $`r_E` for encapsulation, with $`\bot` for each skipped operation.

Let $`t` be $`P`’s responder epoch counter after the send.
If the send generates a key pair, the counter advances from $`\tres{P}` to $`t=\tres{P}+2`. Otherwise $`t=\tres{P}`.
To encapsulate in epoch $`t`, $`P` uses the fresh decapsulation key for $`t+1`, which it may have generated in an earlier send.

```linkedMath
\underbrace{\cellref{rkem-algorithms}{\mathsf{RKeyGen}\text{-}P}}_{\text{coins }r_K}
\;\longrightarrow\;
\underbrace{\dk_P}_{\text{fresh key for }t+1}
\;\longrightarrow\;
\underbrace{\cellref{rkem-algorithms}{\REnc\text{-}P}}_{\text{coins }r_E}
\;\longrightarrow\;
\underbrace{K_P}_{\text{epoch key for }t}
\quad\text{and}\quad
\underbrace{\widehat{\dk}_P}_{\text{updated key for }t+1}
```

Revealing either operation’s coins exposes both $`t` and $`t+1` in the security game.

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}_P,(r_K,r_E)) =
\begin{cases}
 \emptyset & \text{if } (r_K,r_E)=(\bot,\bot),\\
 \{t,t+1\}\cap\mathbb Z_{>0} & \text{otherwise.}
\end{cases}`

:::leanPillCaption "Epochs exposed by send randomness"
:::

```anchor vulnRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- A leaking send exposes the positive epochs in `{t, t + 1}` if it generates a key pair
or encapsulates, and none otherwise. Here `t` is the responder epoch counter after the send. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  let t := if coins.keygenRand.isSome then st.res.resEpoch + 2 else st.res.resEpoch
  if coins.keygenRand.isSome || coins.encapsRand.isSome then positiveEpochs {t, t + 1} else ∅
```

::::::gameGrid
:::::gameCell "\\textsf{Exposure in epochs }t\\textsf{ and }t+1" (kind := "game") (tag := "opp-rkem-exposure-illustration")
For $`t\ge1`, red cells show the epochs exposed by a single decapsulation-key slot or a single leaking send.

:::oppRkemVulnerableEpochs
:::
:::::
::::::
:::::::

:::defTitle "opp_rkem_cka_correctness" "Opp-RKEM-CKA correctness"
:::

::::theorem "opp_rkem_cka_correctness" (parent := "cka_protocols_opp_rkem_cka") (tags := "gh-113") (uses := "opp_rkem_cka_spec, scka_correctness, erasure_code_correctness, rkem_correctness")
*Proof goal.* Bound the probability that {bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] fails the
{bpref "scka_correctness"}[SCKA correctness experiment] in terms of the {bpref "rkem_correctness"}[RKEM correctness errors]
and the number of sends, assuming {bpref "erasure_code_correctness"}[correct erasure codes].

:::leanPill "missing"
:::
::::

:::defTitle "opp_rkem_cka_security" "Opp-RKEM-CKA security"
:::

::::theorem "opp_rkem_cka_security" (parent := "cka_protocols_opp_rkem_cka") (tags := "gh-114") (uses := "opp_rkem_cka_spec, opp_rkem_cka_vulnerable_epochs, scka_security, erasure_code_scheme, rkem_security, rkem_ratchet_sim")
*Proof goal.* Bound the adversary’s {bpref "scka_security"}[SCKA security advantage] against
{bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA] under the {bpref "opp_rkem_cka_vulnerable_epochs"}[exposure rules above]
using {bpref "rkem_security"}[RKEM security] and {bpref "rkem_ratchet_sim"}[ratchet simulatability].

:::leanPill "missing"
:::
::::
