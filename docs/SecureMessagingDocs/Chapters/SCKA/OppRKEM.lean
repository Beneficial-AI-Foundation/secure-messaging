import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Visuals.OppRKEMVulnerableEpochs
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.OppRKEM.Construction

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

#doc (Manual) "Opp-RKEM-CKA" =>

:::group "cka_protocols_opp_rkem_cka"
Opp-RKEM-CKA.
:::

:::defTitle "opp_rkem_cka_spec" "Opp-RKEM-CKA protocol"
:::

:::::::definition "opp_rkem_cka_spec" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.initKeyGen, oppRkemCKA.initA, oppRkemCKA.initB, oppRkemCKA.sendA, oppRkemCKA.sendB, oppRkemCKA.sendArleak, oppRkemCKA.sendBrleak, oppRkemCKA.recvA, oppRkemCKA.recvB, oppRkemCKA.scheme") (tags := "gh-112") (uses := "scka_scheme, erasure_code_payload, rkem_scheme")
Opp-RKEM-CKA builds a {bpref "scka_scheme"}[sparse continuous key agreement scheme] from a
{bpref "rkem_scheme"}[ratcheting key encapsulation mechanism] and two
{bpref "erasure_code_payload"}[payload erasure codes]. The RKEM has deterministic decapsulation
and variants of fresh key generation and encapsulation that also return their coins.
In a round, let $`X` be the sender
and $`Y` its peer. Write $`\ek` for a public encapsulation key and $`\dk` for a secret
decapsulation key.

:::table +header (align := left)
*
  * RKEM operation
  * Output
*
  * $`\mathsf{RSetup}(1^\lambda)`
  * A shared public parameter $`\mathsf{par}`, an implicit input of encapsulation and
    decapsulation.
*
  * $`\mathsf{RKeyGen}\text{-}X(\mathsf{par},\mathsf{mode})`
  * A key pair $`(\ek_X,\dk_X)`, drawn from the fresh distribution for $`\mathsf{mode}=\bot` and
    the updated distribution for $`\mathsf{mode}=\mathsf{updated}`.
*
  * $`\REnc\text{-}X(\ek_Y,\dk_X)`
  * A ciphertext $`\ct` for $`Y`, the sender's epoch key $`K_X`, and its updated secret key
    $`\widehat{\dk}_X`.
*
  * $`\RDec\text{-}Y(\dk_Y,\ct,\ek_X)`
  * The receiver's epoch key $`K_Y` and the sender's updated public key $`\widehat{\ek}_X`,
    both computed deterministically.
:::

A leaking send returns the coins $`r_K` of fresh key generation and $`r_E` of encapsulation,
with $`\bot` for each operation it omits.
For each payload type $`z\in\{\ek,\ct\}`, $`\mathsf{Encode}_z(v,i)` encodes payload $`v`
at index $`i` as a chunk in $`\mathbb N\times\Sigma` over the common alphabet $`\Sigma`.
Given a set $`L` of such chunks, $`\mathsf{Decode}_z(L)` returns a payload or $`\bot`.

::::::gameGrid
:::::gameCell "\\textsf{Illustration}" (kind := "scheme-diagram") (tag := "opp-rkem-round")
In round $`t\ge1` of Opp-RKEM-CKA (Figure 19 of {Informal.citet SCKA25}[]), the sender $`X`
is $`\A` for odd $`t` and $`\B` for even $`t`. Its peer $`Y` decapsulates.
The pair $`(\widehat{\ek}_t,\widehat{\dk}_t)` is the peer's updated key pair for round
$`t`. Initialization samples this pair directly for $`t=1`.

$$`\begin{array}{rcl}
\text{Sender }X && \text{Receiver }Y\\
\text{generate }(\ek_{t+1},\dk_{t+1})
 &\xrightarrow{\text{chunks of }\ek_{t+1}} & \text{decode }\ek_{t+1}\\
 &\xleftarrow{\text{ack }\ek_{t+1}} &\\
\text{encapsulate with }(\widehat{\ek}_t,\dk_{t+1}) &&\\
\text{output }K_X,\ \text{retain }\widehat{\dk}_{t+1}
 &\xrightarrow{\text{chunks of }\ct_t} & \text{decapsulate with }(\widehat{\dk}_t,\ek_{t+1})\\
 &\xleftarrow{\text{ack }\ct_t} & \text{output }K_Y,\ \text{retain }\widehat{\ek}_{t+1}
\end{array}`

The boxed entries in Initialization and Receive correct Figure 19.
:::::

:::::gameCell "\\textsf{Initialization}" (kind := "game")
The initial key material $`I_{\mathsf{CKA}}` consists of the public parameter and
$`\B`'s epoch-$`1` key pair, sampled directly from the updated-key distribution.

$`\begin{array}{l}
\Init\text{-}\mathsf{KeyGen}():\\
\quad \mathsf{par}\sample\mathsf{RSetup}(1^\lambda)\\
\quad (\ek_\B,\dk_\B)\sample\mathsf{RKeyGen}\text{-}\B(\mathsf{par},\mathsf{updated})\\
\quad \Return(\mathsf{par},\ek_\B,\dk_\B)
\end{array}`

:::leanPillCaption "Sample the initial key material"
:::

```anchor initKeyGen (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Sample the public parameter and B's updated key pair. -/
def initKeyGen (rkem : RKEMScheme m Par EK DK CT K) : m (InitKey Par EK DK) := do
  let par ← rkem.rsetup
  let (ekB, dkB) ← rkem.rkeygenBUpdated par
  pure (par, ekB, dkB)
```

$`\InitA(I_{\mathsf{CKA}})` and $`\InitB(I_{\mathsf{CKA}})` both retain $`\mathsf{par}`.
At epoch $`j`, $`\mathsf{EK}[j]` stores the peer's public key and $`\mathsf{DK}[j]`
the party's own secret key. An empty slot is $`\bot`.

$$`\begin{array}{c|cc|ccc}
 & \text{responder} & \text{requester} & \text{peer key} & \text{local key} & \text{updated secret-key epochs}\\
 \text{party} & s & u & \mathsf{EK}[1] & \mathsf{DK}[1] & U\\ \hline
 \A & -1 & 0 & \ek_\B & \bot & \emptyset\\
 \B & 0 & -1 & \bot & \dk_\B & \boxed{\{1\}}
\end{array}`

The responder and requester epochs $`s,u` start at $`-1` or $`0` before the first round.
Both parties initialize the acknowledged public-key epochs to $`E=\{0,1\}` and the
acknowledged ciphertext epochs to $`C=\{-1,0\}`. The outgoing chunk counter is $`i=0`
and the incoming chunk set is $`L=\emptyset`. All other key slots and pending payloads are empty.

:::leanPillCaption "Initial local states of A and B"
:::

```anchor initialState (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Initial state for a party, with bootstrap epochs `-1` and `0` acknowledged. -/
def initialState (role : Role) (ik : InitKey Par EK DK) : State Par EK DK CT Sym :=
  { par := ik.1
    req := { reqEpoch := if role = .A then 0 else -1
             dk := if role = .A then [] else [(1, ik.2.2)]
             ek := none, receivedChunks := ∅
             updated := if role = .A then ∅ else {1} }
    res := { resEpoch := if role = .A then -1 else 0
             ekPeer := if role = .A then Function.update (fun _ => none) 1 (some ik.2.1)
               else fun _ => none
             ct := none, ich := 0 }
    ack := { ekRec := {0, 1}, ctRec := {-1, 0} } }
```
:::::

:::::gameCell "\\textsf{Send and Send-rleak}" (kind := "game")
All state assignments update the local copy $`\mathsf{st}'`, whose pending public key and
ciphertext are $`\ek` and $`\ct`.
Dropping $`(r_K,r_E)` from the Send-rleak output gives the distribution of Send.

$`\begin{array}{l}
\mathsf{Send}\text{-}X(\mathsf{st}),\quad\mathsf{Send}\text{-}X\text{-}\mathsf{rleak}(\mathsf{st}):\\
\quad\mathsf{st}'\gets\mathsf{st},\quad(I,r_K,r_E)\gets(\bot,\bot,\bot)\\[0.6em]
\quad\pcommentline{\text{Start the next responder epoch}}\\
\quad\pif\ \ek=\bot\ \land\ s\in C\ \land\ s+1\in E\ \pthen\\
\qquad s\gets s+2,\quad i\gets0\\
\qquad ((\ek,\mathsf{DK}[s+1]),r_K)\sample\mathsf{RKeyGen}\text{-}X\text{-}\mathsf{rleak}(\mathsf{par},\bot)\\
\qquad U\gets U\setminus\{s+1\}\\[0.6em]
\quad\pcommentline{\text{Encapsulate at the current responder epoch}}\\
\quad\pif\ \ct=\bot\ \land\ \{s,s+1\}\subseteq E\ \land\ s\notin C\ \land\ s-1\in C\ \pthen\\
\qquad\pif\ \mathsf{EK}[s]=\bot\ \lor\ \mathsf{DK}[s+1]=\bot\ \pthen\ \Return\bot\\
\qquad ((\ct,K,\widehat{\dk}),r_E)\sample\REnc\text{-}X\text{-}\mathsf{rleak}(\mathsf{EK}[s],\mathsf{DK}[s+1])\\
\qquad \mathsf{DK}[s+1]\gets \widehat{\dk},\quad U\gets U\cup\{s+1\}\\
\qquad I\gets(\max(0,s),K),\quad i\gets0\\[0.6em]
\quad\pcommentline{\text{Choose the outgoing chunk}}\\
\quad\pif\ s+1\notin E\ \pthen\\
\qquad\pif\ \ek=\bot\ \pthen\ \Return\bot\\
\qquad i\gets i+1\\
\qquad (b,ch)\gets(0,\mathsf{Encode}_{\ek}(\ek,i))\\
\quad\pelse\ \pif\ s\notin C\ \pthen\\
\qquad i\gets i+1,\quad b\gets1\\
\qquad ch\gets\begin{cases}\mathsf{Encode}_{\ct}(\ct,i)&\ct\ne\bot\\ \bot&\ct=\bot\end{cases}\\
\quad\pelse\ (b,ch)\gets(\bot,\bot)\\[0.6em]
\quad a\gets(\mathbf{1}_{u+1\in E},\mathbf{1}_{u\in C})\\
\quad h\gets\max(\{0\}\cup\{j\ge0\mid\{j-1,j\}\subseteq C\})\\
\quad \rho\gets(ch,s,u,h,a,b)\\
\quad\Return\begin{cases}
 (I,\rho,h,\mathsf{st}') & \mathsf{Send}\text{-}X\\
 (I,\rho,h,\mathsf{st}',(r_K,r_E)) & \mathsf{Send}\text{-}X\text{-}\mathsf{rleak}
\end{cases}
\end{array}`

:::leanPillCaption "Send for either party"
:::

```anchor send (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Send for the selected role, discarding the internally sampled coins. -/
def send (role : Role) (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) :=
  eraseSendRand <$> sendWith
    (fun par => do let keys ← role.keygen rkem par; pure (keys, ()))
    (fun par ek dk => do let out ← role.encaps rkem par ek dk; pure (out, ())) ecEk ecCt st
```

:::leanPillCaption "Send-rleak for A"
:::

```anchor sendArleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendArleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StA Par EK DK CT Sym) :=
  sendWith leak.rkeygenAFreshRleak leak.rencARleak ecEk ecCt st
```

:::leanPillCaption "Send-rleak for B"
:::

```anchor sendBrleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
def sendBrleak (rkem : RKEMScheme m Par EK DK CT K)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (leak : rkem.RandLeak) (st : StB Par EK DK CT Sym) :=
  sendWith leak.rkeygenBFreshRleak leak.rencBRleak ecEk ecCt st
```
:::::

:::::gameCell "\\textsf{Receive}" (kind := "game")
In the local copy $`\mathsf{st}'`, $`L` is the set of incoming indexed chunks
and $`\ek,\ct` are the pending outgoing public key and ciphertext.

$`\begin{array}{l}
\mathsf{Rec}\text{-}Y(\mathsf{st},\rho):\\
\quad\mathsf{st}'\gets\mathsf{st},\quad I\gets\bot\\
\quad(ch,s',u',h,(a_{\ek},a_{\ct}),b)\gets\rho\\[0.6em]
\quad\pcommentline{\text{Record acknowledgements before checking the epoch}}\\
\quad\pif\ a_{\ek}=1\ \pthen\ E\gets E\cup\{u'+1\}\\
\quad\pif\ a_{\ct}=1\ \pthen\ C\gets C\cup\{u'\}\\
\quad\pif\ s'<u\ \pthen\ \Return(\bot,\boxed{h},\mathsf{st}')\pcomment{\text{stale message}}\\
\quad\pif\ u<s'\ \pthen\ u\gets u+2\\[0.6em]
\quad\pcommentline{\text{Public-key chunk}}\\
\quad\pif\ b=0\ \land\ \mathsf{EK}[u+1]=\bot\ \land\ ch\ne\bot\ \pthen\\
\qquad L\gets L\cup\{ch\},\quad \ek_{\rho}\gets\mathsf{Decode}_{\ek}(L)\\
\qquad\pif\ \ek_{\rho}\ne\bot\ \pthen\\
\qquad\quad\mathsf{EK}[u+1]\gets \ek_{\rho},\quad E\gets E\cup\{u+1\},\quad L\gets\emptyset\\[0.6em]
\quad\pcommentline{\text{Ciphertext chunk}}\\
\quad\pelse\ \pif\ b=1\ \land\ u\notin C\ \land\ ch\ne\bot\ \pthen\\
\qquad L\gets L\cup\{ch\},\quad \ct_{\rho}\gets\mathsf{Decode}_{\ct}(L)\\
\qquad\pif\ \ct_{\rho}\ne\bot\ \pthen\\
\qquad\quad(\dk_u,\ek_{u+1})\gets(\mathsf{DK}[u],\mathsf{EK}[u+1])\\
\qquad\quad\pif\ \dk_u=\bot\ \lor\ \ek_{u+1}=\bot\ \pthen\ \Return\bot\\
\qquad\quad(K,\mathsf{EK}[u+1])\gets\RDec\text{-}Y(\dk_u,\ct_{\rho},\ek_{u+1})\\
\qquad\quad I\gets(\max(0,u),K),\quad\mathsf{DK}[u]\gets\bot\\
\qquad\quad C\gets C\cup\{u\},\quad L\gets\emptyset\\[0.6em]
\quad\pcommentline{\text{Erase acknowledged outgoing material}}\\
\quad\pif\ s+1\in E\ \pthen\ \ek\gets\bot\\
\quad\pif\ s\in C\ \pthen\ \ct\gets\bot\\
\quad\Return(I,\boxed{h},\mathsf{st}')
\end{array}`

:::leanPillCaption "Receive for either party"
:::

```anchor recv (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Receive a message, preserving its reported sending epoch. Stale messages contribute only
their acknowledgements; absent required keys reject the complete receive. -/
def recv (role : Role) (rkem : RKEMScheme m Par EK DK CT K) [DecidableEq Sym]
    (hDet : rkem.DeterministicDecaps)
    (ecEk : ErasureCodePayload EK Sym) (ecCt : ErasureCodePayload CT Sym)
    (st : State Par EK DK CT Sym) (msg : Message Sym) :
    Option (Option (ℕ × K) × ℕ × State Par EK DK CT Sym) := do
  let st := { st with ack := incorporateAck st.ack msg }
  if msg.tRes < st.req.reqEpoch then
    return (none, msg.sendingEpoch, st)
  let st := if st.req.reqEpoch < msg.tRes then
      { st with req := { st.req with reqEpoch := st.req.reqEpoch + 2 } }
    else st
  let (key?, st) ← recvPayload (role.decaps rkem hDet) ecEk ecCt st msg
  pure (key?, msg.sendingEpoch, cleanup st)
```
:::::
::::::

:::leanPillCaption "scheme"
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
  initA := initA
  initB := initB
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

:::::::definition "opp_rkem_cka_vulnerable_epochs" (parent := "cka_protocols_opp_rkem_cka") (lean := "oppRkemCKA.vuln, oppRkemCKA.vulnA, oppRkemCKA.vulnB, oppRkemCKA.vulnRleak, oppRkemCKA.exposure") (uses := "opp_rkem_cka_spec, scka_oracles, rkem_from_kem_spec")
Let $`\mathsf{St}` be the local state space of either {bpref "opp_rkem_cka_spec"}[Opp-RKEM-CKA
party] and $`\mathsf{st}\in\mathsf{St}` its state immediately before a query. The two
exposure functions specify which positive epochs the {bpref "scka_oracles"}[SCKA security game]
excludes from key challenges when the adversary learns a party's state or its send randomness.

*State corruption.* A retained secret key exposes its own epoch. While fresh, it also
exposes the preceding epoch, whose encapsulation uses that key. Let
$`D=\{j\in\mathbb Z\mid\mathsf{DK}[j]\ne\bot\}` index the secret keys held in $`\mathsf{st}`
and $`U` the epochs marked updated. The function
$`\mathsf{vuln}^{\mathsf{corr}}:\mathsf{St}\to\mathcal P_{\mathrm{fin}}(\mathbb N)` is

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})=
\bigl(D\cup\{j-1\mid j\in D\setminus U\}\bigr)\cap\mathbb Z_{>0}.`

*Leaking send.* Revealing coins exposes the round that drew them and the following epoch,
whose secret key that round generates or updates. A send that draws neither kind of coins
exposes no epoch. If $`s\in\mathbb Z` is the responder epoch before the send, fresh key
generation starts round $`s+2` and encapsulation alone takes place in round $`s`.

Let $`\mathsf{Rand}` be the space of pairs $`(r_K,r_E)` of key-generation and encapsulation
coins, with $`\bot` for each absent component, and let $`R(e)=\{e,e+1\}\cap\mathbb Z_{>0}`
for $`e\in\mathbb Z`. The function
$`\mathsf{vuln}^{\mathsf{rleak}}:\mathsf{St}\times\mathsf{Rand}\to\mathcal P_{\mathrm{fin}}(\mathbb N)`
is

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st},(r_K,r_E))=
\begin{cases}
 R(s+2) & r_K\ne\bot,\\
 R(s) & r_K=\bot,\ r_E\ne\bot,\\
 \emptyset & r_K=r_E=\bot.
\end{cases}`

The game rejects a corruption or leaking send if its exposure set contains a previously
challenged epoch. On success it adds the set to $`\mathsf{Exposed}`. The challenge oracle
rejects key challenges at every epoch in $`\mathsf{Exposed}`.

::::::gameGrid
:::::gameCell "\\textsf{Illustration: one secret key across two rounds}" (kind := "game")
Fix an honest {cellref "opp-rkem-round"}[round] $`e\ge 1` and put $`j=e+1`. Party $`X`
sends in round $`e` and receives in round $`j`. Its two uses of slot $`j` are

$$`\begin{aligned}
 (\ct_e,K_e^X,\widehat{\dk}_j)&\sample\REnc\text{-}X(\widehat{\ek}_e,\dk_j),\\
 (K_j^X,\widehat{\ek}_{j+1})&\gets\RDec\text{-}X(\widehat{\dk}_j,\ct_j,\ek_{j+1}).
\end{aligned}`

:::oppRkemVulnerableEpochs
:::

*Testing an epoch for exposure.* For any epoch $`t>0`, taking the union over all slots gives

$$`t\in\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})
\quad\Longleftrightarrow\quad t\in D\;\lor\;t+1\in D\setminus U.`

In the initial states this gives

$$`\begin{array}{c|cc|c}
 X & D & U & \mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}_X)\\ \hline
 \A & \emptyset & \emptyset & \emptyset\\
 \B & \{1\} & \{1\} & \{1\}
\end{array}`

*Encapsulation coins in {bpref "rkem_from_kem_spec"}[RKEM from KEM].* The two underlying
KEM calls in round $`e` give

$$`\begin{aligned}
 ((c,K_e^X),\rho_{\mathrm{enc}})&\sample\mathsf{Encaps}\text{-}\mathsf{rleak}(\widehat{\ek}_e),\\
 ((\widehat{\ek}_j,\widehat{\dk}_j),\rho_{\mathrm{gen}})&\sample\mathsf{KeyGen}\text{-}\mathsf{rleak}(),\\
 \ct_e&=(\widehat{\ek}_j,c),\qquad r_E=(\rho_{\mathrm{enc}},\rho_{\mathrm{gen}}).
\end{aligned}`

If the KEM key pair is determined by its generation coins, the second component of
$`r_E` determines the updated secret key $`\widehat{\dk}_j`.
:::::
::::::

:::leanPillCaption "Epochs exposed by state corruption"
:::

```anchor vuln (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- Positive retained secret-key epochs, together with their predecessors for fresh keys. -/
def vuln (st : State Par EK DK CT Sym) : Finset ℕ :=
  let stored := (st.req.dk.map Prod.fst).toFinset
  let fresh := stored.filter fun t => t ∉ st.req.updated
  ((stored ∪ fresh.image (fun t => t - 1)).filter fun t => 0 < t).image Int.toNat
```

:::leanPillCaption "Epochs exposed by send randomness"
:::

```anchor vulnRleak (project := ".") (module := SecureMessaging.SCKA.OppRKEM.Construction)
/-- The positive epochs associated with encapsulation at integer epoch `e`. -/
def roundExposure (e : ℤ) : Finset ℕ :=
  (({e, e + 1} : Finset ℤ).filter fun t => 0 < t).image Int.toNat

/-- Epochs exposed by the returned coins of a send from `st`. Fresh key generation advances
the responder by two; otherwise encapsulation uses its existing responder epoch. -/
def vulnRleak (st : State Par EK DK CT Sym) (coins : SendRand RKey REnc) : Finset ℕ :=
  if coins.keygenRand.isSome then roundExposure (st.res.resEpoch + 2)
  else if coins.encapsRand.isSome then roundExposure st.res.resEpoch else ∅
```
:::::::

:::defTitle "opp_rkem_cka_correctness" "Opp-RKEM-CKA correctness"
:::

::::theorem "opp_rkem_cka_correctness" (parent := "cka_protocols_opp_rkem_cka") (tags := "gh-113") (uses := "opp_rkem_cka_spec, scka_correctness, erasure_code_correctness, rkem_correctness")
$`\todo`

:::leanPill "missing"
:::
::::

:::defTitle "opp_rkem_cka_security" "Opp-RKEM-CKA security"
:::

::::theorem "opp_rkem_cka_security" (parent := "cka_protocols_opp_rkem_cka") (tags := "gh-114") (uses := "opp_rkem_cka_spec, scka_security, erasure_code_scheme, rkem_security, rkem_ratchet_sim")
$`\todo`

:::leanPill "missing"
:::
::::
