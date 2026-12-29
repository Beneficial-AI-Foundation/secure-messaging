import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.SPQRStates
import SecureMessagingDocs.Visuals.SPQRVulnerableEpochs
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessaging.SCKA.SPQR.Params
import SecureMessaging.SCKA.SPQR.Unchunked
import SecureMessaging.SCKA.SPQR.Chunked
import SecureMessaging.SCKA.SPQR.Construction
import SecureMessaging.SCKA.SPQR.Instances
import SecureMessaging.SCKA.SPQR.Correctness
import SecureMessaging.SCKA.SPQR.Correctness.Transfer
import SecureMessaging.SCKA.SPQR.CorrectnessFips203
import SecureMessaging.SCKA.SPQR.Security

/-! # Blueprint chapter: SPQR -/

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

-- The protocol block nests the algorithms and their complete Lean implementations.
set_option maxRecDepth 50000
-- Checking the two concrete SPQR v1 excerpts exceeds the default chapter budget.
set_option maxHeartbeats 800000

#doc (Manual) "SPQR" =>

:::group "cka_protocols_spqr"
Sparse Post-Quantum Ratchet (SPQR).
:::

:::defTitle "spqr_parameters" "SPQR parameters"
:::

:::::::definition "spqr_parameters" (parent := "cka_protocols_spqr") (lean := "SPQR.Parameters, SPQR.Parameters.generate, SPQR.Parameters.generateRleak, SPQR.Parameters.encaps1, SPQR.Parameters.encaps1Rleak, SPQR.Parameters.encaps2, SPQR.Parameters.decaps, SPQR.Parameters.ekMatchesHeader") (tags := "gh-268") (uses := "incremental_kem_det, erasure_code_payload, erasure_code_streaming")
Adapted from {Informal.citet MLKEM_Braid}[], Section 2.2.

An *SPQR parameter set* $`P` consists of

- an {bpref "incremental_kem_det"}[incremental KEM with explicit coins] $`\Gamma`:
  - a shared-key space $`K`;
  - public keys $`\mathsf{pk}=(\mathsf{hdr},\mathsf{ek})` with header $`\mathsf{hdr}\in H` and
    vector $`\mathsf{ek}\in V` such that $`\mathsf{Valid}(\mathsf{hdr},\mathsf{ek})`;
  - ciphertexts $`(\mathsf{ct}_1,\mathsf{ct}_2)\in C_1\times C_2`;
  - algorithms $`\mathsf{KeyGen}`, $`\mathsf{Encaps}_1`, $`\mathsf{Encaps}_2`, $`\mathsf{Decaps}`,
    and the variants $`\mathsf{KeyGen}\text{-}\mathsf{rleak}` and
    $`\mathsf{Encaps}_1\text{-}\mathsf{rleak}` that also return their coins $`r_K` and $`r_1`;
- an epoch-key space $`E` and an epoch-key derivation
  $`\mathsf{KDF}_{\mathsf{OK}}:K\times\mathbb N\to E`;
- a tag space $`T`; and
- four {bpref "erasure_code_payload"}[erasure codes] over a common alphabet $`\Sigma`, indexed by
  $`X\in\{\mathsf{hdr},\mathsf{ek},\mathsf{ct}_1,\mathsf{ct}_2\}`, with respective payload spaces
  $`H\times T`, $`V`, $`C_1` and $`C_2\times T`.
  Each code $`X` has an encoder $`(\mathsf{Enc}_X,\mathsf{Next})` and a
  {bpref "erasure_code_streaming"}[stream decoder]
  $`(\mathsf{Empty}_X,\mathsf{Add},\mathsf{Decode})`.

$`\mathsf{Encaps}_1` needs only the header to produce $`\mathsf{ct}_1` and the shared key.
$`\mathsf{Encaps}_2` also needs the vector to produce $`\mathsf{ct}_2`.

:::leanPillCaption "Parameters"
:::

```anchor SPQR_Parameters (project := ".") (module := SecureMessaging.SCKA.SPQR.Params)
structure Parameters (m : Type → Type u) [Monad m] where
  /-- KEM shared secret. -/
  K : Type
  /-- Encapsulation key. -/
  PK : Type
  /-- Decapsulation key. -/
  SK : Type
  /-- Ciphertext. -/
  C : Type
  /-- Incremental KEM with explicit coins. -/
  det : KEMScheme.IncrementalKEMDet m K PK SK C
  /-- Epoch key output by `KDF_OK`. -/
  EpochKey : Type
  /-- MAC tag. -/
  Mac : Type
  /-- Erasure-code symbol alphabet, shared by the four streams. -/
  Sym : Type
  /-- `KDF_OK(shared_secret, epoch)`. -/
  kdfOK : K → ℕ → EpochKey
  /-- Header stream, recovering `header ‖ mac`. -/
  ecpHdr : ErasureCodePayload (det.PKheader × Mac) Sym
  /-- Encapsulation-key-vector stream. -/
  ecpEk : ErasureCodePayload det.PKvector Sym
  /-- `ct₁` stream. -/
  ecpCt1 : ErasureCodePayload det.C₁ Sym
  /-- `ct₂` stream, recovering `ct₂ ‖ mac`. -/
  ecpCt2 : ErasureCodePayload (det.C₂ × Mac) Sym
  /-- Header-stream decoder. -/
  decHdr : ErasureCodePayload.Streaming.StreamDecoder (det.PKheader × Mac) Sym
  /-- Encapsulation-key-vector-stream decoder. -/
  decEk : ErasureCodePayload.Streaming.StreamDecoder det.PKvector Sym
  /-- `ct₁`-stream decoder. -/
  decCt1 : ErasureCodePayload.Streaming.StreamDecoder det.C₁ Sym
  /-- `ct₂`-stream decoder. -/
  decCt2 : ErasureCodePayload.Streaming.StreamDecoder (det.C₂ × Mac) Sym
```

:::leanPillCaption "KEM operations"
:::

```anchor SPQR_kemOperations (project := ".") (module := SecureMessaging.SCKA.SPQR.Params)
/-- Draws key-generation coins and generates a key pair from them. -/
def generate : m (P.PK × P.SK) := do
  let r ← P.det.sampleKeygen
  pure (P.det.keygenDet r)

/-- `generate`, also returning the drawn coins. -/
def generateRleak : m ((P.PK × P.SK) × P.det.KeygenRand) := do
  let r ← P.det.sampleKeygen
  pure (P.det.keygenDet r, r)

/-- Draws first-stage coins and runs the first encapsulation stage on a header. -/
def encaps1 (hdr : P.det.PKheader) : m (P.det.St × P.det.C₁ × P.K) := do
  let r ← P.det.sampleEncaps1
  pure (P.det.encaps1Det hdr r)

/-- `encaps1`, also returning the drawn coins. -/
def encaps1Rleak (hdr : P.det.PKheader) :
    m ((P.det.St × P.det.C₁ × P.K) × P.det.Encaps1Rand) := do
  let r ← P.det.sampleEncaps1
  pure (P.det.encaps1Det hdr r, r)

/-- The second encapsulation stage on the vector `ek` and the first-stage state `es`; the header
is an argument of the generic second stage. -/
def encaps2 (ek : P.det.PKvector) (es : P.det.St) (hdr : P.det.PKheader) : P.det.C₂ :=
  P.det.encaps2Det es hdr ek

/-- Decapsulates the ciphertext with components `ct1` and `ct2`. -/
def decaps (dk : P.SK) (ct1 : P.det.C₁) (ct2 : P.det.C₂) : Option P.K :=
  P.det.decapsDet dk (P.det.splitC.symm (ct1, ct2))

/-- Whether the vector `ek` and the header form a public key. -/
def ekMatchesHeader (ek : P.det.PKvector) (hdr : P.det.PKheader) : Bool :=
  P.det.validPK hdr ek
```
:::::::

:::defTitle "spqr_chunked_scheme" "SPQR protocol"
:::

::::::::definition "spqr_chunked_scheme" (parent := "cka_protocols_spqr") (lean := "SPQR.scheme, SPQR.Chunked.PartyState.holdsSecret, SPQR.Chunked.PartyState.authUpdated, SPQR.Chunked.PartyState.samplesRand, SPQR.Chunked.PartyState, SPQR.Chunked.PartyState.epoch, SPQR.Chunked.Payload, SPQR.Chunked.Message, SPQR.Chunked.initA, SPQR.Chunked.initB, SPQR.Chunked.SendResult, SPQR.Chunked.send, SPQR.send, SPQR.EkSender.sendHeader, SPQR.CtSender.sendCt1, SPQR.sendRleak, SPQR.EkSender.sendHeaderRleak, SPQR.CtSender.sendCt1Rleak, SPQR.send_eq_map_sendRleak, SPQR.map_snd_sendRleak, SPQR.Chunked.Error, SPQR.Chunked.RecvResult, SPQR.Chunked.recv, SPQR.recvSCKA, SPQR.Chunked.completeCt2, SPQR.CtSender.recvNextEpoch, SPQR.EkSender.sendEk, SPQR.EkSender.recvCt1, SPQR.EkSender.recvCt2, SPQR.CtSender.recvHeader, SPQR.CtSender.recvEk, SPQR.CtSender.sendCt2") (tags := "gh-268") (uses := "spqr_parameters, ratcheted_authenticator, scka_scheme, erasure_code_streaming")
Adapted from [Signal’s Rust v1 implementation](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/chunked/states.rs#L16-L64).

Assume given:

- An {bpref "spqr_parameters"}[SPQR parameter set] $`P`.
- A {bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}` with
  message spaces $`H` and $`C_1\times C_2`, epoch-key space $`E`, tag space $`T`,
  initial-key space $`\mathcal I_{\mathsf{CKA}}`, and state space $`\mathcal S_{\mathsf{Auth}}`.
- :::cellAnchor "spqr-init-keygen"
  An initial-key sampler $`\Init\text{-}\KeyGen` that returns a shared initial key
  $`I_{\mathsf{CKA}}\in\mathcal I_{\mathsf{CKA}}`.
  :::

The *SPQR protocol* $`\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] defined by the party states, messages, and algorithms below.

:::::::cellAnchor "spqr-states"
*Party states.*
Let $`\mathsf{st}` denote a party state. Of the fields below, the first two occur in every state.
The diagram shows which additional fields each state stores.

- $`\mathsf{ep}\in\mathbb{N}` — current epoch number
- $`\mathsf{auth}\in\mathcal S_{\mathsf{Auth}}` —
  {bpref "ratcheted_authenticator"}[authenticator] state
  (written $`\mathsf{auth}'` after the update with the epoch key)
- $`\mathsf{pk}` — public encapsulation key
- $`\mathsf{sk}` — decapsulation key for $`\mathsf{pk}`
- $`\mathsf{hdr}\in H` — header of $`\mathsf{pk}`
- $`\mathsf{ek}\in V` — vector of $`\mathsf{pk}`
- $`\mathsf{ct}_1\in C_1` — first component of the KEM ciphertext $`(\mathsf{ct}_1,\mathsf{ct}_2)`
- $`\mathsf{encapsSt}` — state passed from $`\mathsf{Encaps}_1` to $`\mathsf{Encaps}_2`
- $`\mathsf{enc}_X`, $`\mathsf{dec}_X` — encoder and decoder states for erasure code $`X`

::::::gameGrid
:::::gameCell "\\textsf{Party states, message diagram and security predicates for one epoch}" (kind := "game") (tag := "spqr-state-predicates") (state := "\\protocolDiff{\\textsf{Differs from Braid}}")
*Message diagram.*
The parties A and B alternate two roles: in each epoch one is the _encapsulation-key sender_ and
the other the _ciphertext sender_.
Messages are shown above the arrows and their chunks below. The ciphertext sender obtains a KEM
key $`k` from $`\mathsf{Encaps}_1(\mathsf{hdr})`, and the encapsulation-key sender from
$`\mathsf{Decaps}(\mathsf{sk},(\mathsf{ct}_1,\mathsf{ct}_2))`. Each party outputs
$`\mathsf{epochKey} = \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep})` and updates $`\mathsf{auth}` to
$`\mathsf{auth}' = \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey})`.

::::cellAnchor "spqr-key-agreement"
:::spqrKeyAgreement
:::
::::

:::leanPillCaption "PartyState"
:::

```anchor Chunked_PartyState (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
inductive PartyState (P : Parameters m) (AuthState : Type) where
  /-- Before sampling an encapsulation key (`states.rs:17`). -/
  | keysUnsampled (core : EkSender.KeysUnsampled AuthState)
  /-- Sending the authenticated header stream (`states.rs:18`). -/
  | keysSampled (core : EkSender.HeaderSent P AuthState)
      (sendingHdr : EncoderState (P.det.PKheader × P.Mac) P.Sym)
  /-- Sending the vector and receiving the first ciphertext component (`states.rs:19`). -/
  | headerSent (core : EkSender.EkSent P AuthState)
      (sendingEk : EncoderState P.det.PKvector P.Sym)
      (receivingCt1 : P.decCt1.D)
  /-- Sending vector chunks that acknowledge complete first-ciphertext receipt
  (`states.rs:20`). -/
  | ct1Received (core : EkSender.EkSentCt1Received P AuthState)
      (sendingEk : EncoderState P.det.PKvector P.Sym)
  /-- Receiving the second ciphertext component (`states.rs:21`). -/
  | ekSentCt1Received (core : EkSender.EkSentCt1Received P AuthState)
      (receivingCt2 : P.decCt2.D)
  /-- Receiving the authenticated header stream (`states.rs:23`). -/
  | noHeaderReceived (core : CtSender.NoHeaderReceived AuthState)
      (receivingHdr : P.decHdr.D)
  /-- Receiving the encapsulation-key vector after authenticating the header
  (`states.rs:24`). -/
  | headerReceived (core : CtSender.HeaderReceived P AuthState)
      (receivingEk : P.decEk.D)
  /-- Sending the first ciphertext component while receiving the vector
  (`states.rs:25`). -/
  | ct1Sampled (core : CtSender.Ct1Sent P AuthState)
      (sendingCt1 : EncoderState P.det.C₁ P.Sym)
      (receivingEk : P.decEk.D)
  /-- Sending the first ciphertext after validating the vector (`states.rs:26`). -/
  | ekReceivedCt1Sampled (core : CtSender.Ct1SentEkReceived P AuthState)
      (sendingCt1 : EncoderState P.det.C₁ P.Sym)
  /-- Receiving the vector after the first ciphertext is acknowledged (`states.rs:27`). -/
  | ct1Acknowledged (core : CtSender.Ct1Sent P AuthState)
      (receivingEk : P.decEk.D)
  /-- Sending the second ciphertext component (`states.rs:28`). -/
  | ct2Sampled (core : CtSender.Ct2Sent AuthState)
      (sendingCt2 : EncoderState (P.det.C₂ × P.Mac) P.Sym)
```

:::leanPillCaption "PartyState.epoch"
:::

```anchor Chunked_PartyState_epoch (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def PartyState.epoch : PartyState P AuthState → ℕ
  | .keysUnsampled core => core.ep
  | .keysSampled core _ => core.ep
  | .headerSent core _ _ => core.ep
  | .ct1Received core _ => core.ep
  | .ekSentCt1Received core _ => core.ep
  | .noHeaderReceived core _ => core.ep
  | .headerReceived core _ => core.ep
  | .ct1Sampled core _ _ => core.ep
  | .ekReceivedCt1Sampled core _ => core.ep
  | .ct1Acknowledged core _ => core.ep
  | .ct2Sampled core _ => core.ep
```

*Security predicates.*
We define three predicates on a party state $`\mathsf{st}`. Beneath each state name, the
{cellref "spqr-key-agreement"}[diagram] lists the predicates that hold in that state.

:::leanPillCaption "holdsSecret"
:::

```anchor SPQR_holdsSecret (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def Chunked.PartyState.holdsSecret (st : PartyState P AuthState) : Bool :=
  st.sk?.isSome || st.encapsSt?.isSome
```

$`\textcolor{rebeccapurple}{\mathsf{holdsSecret}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
decapsulation key $`\textcolor{rebeccapurple}{\mathsf{sk}}` or the first-stage encapsulation state
$`\textcolor{rebeccapurple}{\mathsf{encapsSt}}` of its epoch.

:::leanPillCaption "authUpdated"
:::

```anchor SPQR_authUpdated (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def Chunked.PartyState.authUpdated : PartyState P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
```

$`\textcolor{rebeccapurple}{\mathsf{authUpdated}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
authenticator state $`\textcolor{rebeccapurple}{\mathsf{auth}'}`, already updated with the epoch key
of its epoch.

:::leanPillCaption "samplesRand"
:::

```anchor SPQR_samplesRand (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def Chunked.PartyState.samplesRand : PartyState P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
```

$`\textcolor{rebeccapurple}{\mathsf{samplesRand}}(\mathsf{st})` holds iff a send from state
$`\mathsf{st}` draws fresh coins for $`\textcolor{rebeccapurple}{\mathsf{KeyGen}}` or
$`\textcolor{rebeccapurple}{\mathsf{Encaps}_1}`.

:::leanCompare "Messages" (left := "Payload") (right := "Message")
```anchor Chunked_Payload (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
inductive Payload (Sym : Type) where
  /-- `None`: no payload (paper `type = None`, `data = none`). -/
  | none
  /-- `Hdr(chunk)`: indexed symbol of the header and tag stream. -/
  | hdr (chunk : ℕ × Sym)
  /-- `Ek(chunk)`: indexed symbol of the encapsulation-key vector. -/
  | ek (chunk : ℕ × Sym)
  /-- `EkCt1Ack(chunk)`: vector symbol, and the sender holds all of `ct₁`. -/
  | ekCt1Ack (chunk : ℕ × Sym)
  /-- `Ct1Ack(true)`: the sender holds all of `ct₁`; the false flag is unreachable
  (`states.rs:182`, `serialize.rs:268`). -/
  | ct1Ack
  /-- `Ct1(chunk)`: indexed symbol of the first ciphertext component. -/
  | ct1 (chunk : ℕ × Sym)
  /-- `Ct2(chunk)`: indexed symbol of the second ciphertext component and its tag. -/
  | ct2 (chunk : ℕ × Sym)
```

```anchor Chunked_Message (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
structure Message (Sym : Type) where
  /-- The epoch being negotiated. -/
  epoch : ℕ
  /-- The typed payload. -/
  payload : Payload Sym
```
:::
:::::
::::::
:::::::

::::::gameGrid
:::::gameCell "\\textsf{Transitions of one party}" (kind := "game") (tag := "spqr-transition-diagram") (state := "\\protocolDiff{\\textsf{Differs from Braid}}")
The diagram follows one party across two epochs. Orange arrows mark the sends from states
satisfying $`\mathsf{samplesRand}`. If $`\mathsf{ct}_1` is acknowledged and $`\mathsf{ek}` validated
at once, the ciphertext sender moves directly from state 8 to state 10.

:::spqrStates
:::

{cellref "braid-transition-diagram"}[Braid transitions]
:::::
::::::

::::::gameGrid
:::::gameCell "\\InitA(I_{\\mathsf{CKA}})" (kind := "compact") (tag := "spqr-init-a") (state := "\\textsf{A, encapsulation-key sender in epoch 1}")
$`\begin{array}{l}
\mathsf{auth} \gets \mathsf{Auth.Init}(I_{\mathsf{CKA}}, 1) \\
\Return \mathsf{KeysUnsampled}(1, \mathsf{auth})
\end{array}`

:::leanPillCaption "initA"
:::

```anchor Chunked_initA (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def initA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (ik : InitKey) : PartyState P AuthState :=
  .keysUnsampled ⟨1, auth.init ik 1⟩
```

:::::

:::::gameCell "\\InitB(I_{\\mathsf{CKA}})" (kind := "compact") (tag := "spqr-init-b") (state := "\\textsf{B, ciphertext sender in epoch 1}")
$`\begin{array}{l}
\mathsf{auth} \gets \mathsf{Auth.Init}(I_{\mathsf{CKA}}, 1) \\
\Return \mathsf{NoHeaderReceived}(1, \mathsf{auth}, \mathsf{Empty}_{\mathsf{hdr}})
\end{array}`

:::leanPillCaption "initB"
:::

```anchor Chunked_initB (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def initB (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (ik : InitKey) : PartyState P AuthState :=
  .noHeaderReceived ⟨1, auth.init ik 1⟩ P.decHdr.empty
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Send}(\\mathsf{st})" (kind := "game") (tag := "spqr-send") (state := "\\protocolDiff{\\textsf{Differs from Braid}}")
$`\begin{array}{l}
  \mathsf{ep} \gets \mathsf{st}.\mathsf{epoch} \\
  \mathsf{out} \gets (\bot, \bot) \qquad \mathsf{st}' \gets \mathsf{st} \\[0.6em]

  \pcommentline{\text{first send of the epoch as encapsulation-key sender:}} \\
  \pcommentline{\text{sample the key pair and start streaming the tagged header}} \\
  \pif\ \mathsf{st} = \mathsf{KeysUnsampled}(\mathsf{ep},\mathsf{auth})\ \pthen \\
    \quad (\mathsf{core},(\mathsf{hdr},\mathsf{tag}))
      \gets \mathsf{SendHeader}(\mathsf{ep},\mathsf{auth}) \\
    \quad (\chunk,\mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}_{\mathsf{hdr}}(\mathsf{hdr},\mathsf{tag})) \\
    \quad \mathsf{st}' \gets \mathsf{KeysSampled}(\mathsf{core},\mathsf{encoder}) \\
    \quad p \gets \mathsf{Hdr}(\chunk) \\[0.6em]

  \pcommentline{\text{first send after the header was verified:}} \\
  \pcommentline{\text{encapsulate, output the epoch key, and start streaming }\mathsf{ct}_1} \\
  \pelse\ \pif\ \mathsf{st} = \mathsf{HeaderReceived}(
    \mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{decoder})\ \pthen \\
    \quad (\mathsf{core},\mathsf{ct}_1,\mathsf{out})
      \gets \mathsf{SendCt1}(\mathsf{ep},\mathsf{auth},\mathsf{hdr}) \\
    \quad (\chunk,\mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}_{\mathsf{ct}_1}(\mathsf{ct}_1)) \\
    \quad \mathsf{st}' \gets \mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \quad p \gets \mathsf{Ct1}(\chunk) \\[0.6em]

  \pcommentline{\text{emit the next chunk of the current payload}} \\
  \pelse\ \pif\ \mathsf{st} \in
    \{\mathsf{KeysSampled},\mathsf{HeaderSent},\mathsf{Ct1Received}, \\
      \qquad \quad \mathsf{Ct1Sampled},\mathsf{EkReceivedCt1Sampled},
        \mathsf{Ct2Sampled}\}\ \pthen \\
    \quad (\chunk,\mathsf{encoder}') \gets \mathsf{Next}(\mathsf{st}.\mathsf{encoder}) \\
    \quad \mathsf{st}' \gets \mathsf{st}[\mathsf{encoder} \mapsto \mathsf{encoder}'] \\
    \quad p \gets \begin{cases}
      \mathsf{Hdr}(\chunk) & \text{if }\mathsf{st} \in \mathsf{KeysSampled}
        \pcomment{\text{header}} \\
      \mathsf{Ek}(\chunk) & \text{if }\mathsf{st} \in \mathsf{HeaderSent}
        \pcomment{\mathsf{ek}} \\
      \mathsf{EkCt1Ack}(\chunk) & \text{if }\mathsf{st} \in \mathsf{Ct1Received}
        \pcomment{\mathsf{ek}\text{; }\mathsf{ct}_1\text{ recovered}} \\
      \mathsf{Ct1}(\chunk)
        & \text{if }\mathsf{st} \in \{\mathsf{Ct1Sampled}, \mathsf{EkReceivedCt1Sampled}\} \\
      \mathsf{Ct2}(\chunk) & \text{if }\mathsf{st} \in \mathsf{Ct2Sampled}
        \pcomment{(\mathsf{ct}_2, \mathsf{tag})}
    \end{cases} \\[0.6em]

  \pcommentline{\mathsf{ek}\text{ got through: only acknowledge }\mathsf{ct}_1} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkSentCt1Received}(\ldots)\ \pthen\
    p\gets\protocolDiff{\mathsf{Ct1Ack}} \\[0.6em]

  \pcommentline{
    \text{waiting for the header, or for }
    \mathsf{ek}\text{ once }\mathsf{ct}_1\text{ is acknowledged}} \\
  \pelse\ p \gets \mathsf{None} \\[0.6em]

  \Return (\mathsf{out},(\mathsf{ep},p),\mathsf{ep}-1,\mathsf{st}')
\end{array}`

[Rust `States::send`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/chunked/states.rs#L115-L273) · {cellref "braid-send"}[Braid Send]

:::leanPillCaption "Chunked.send"
:::

```anchor Chunked_send (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) : m (SendResult P AuthState) :=
  match st with
  | .keysUnsampled core => do
      -- states.rs:120-136
      let (core', hdr, tag) ← EkSender.sendHeader P auth core
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure ⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core' enc⟩
  | .keysSampled core enc =>
      -- states.rs:138-148
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core enc'⟩
  | .headerSent core enc dec =>
      -- states.rs:150-160
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .ek chunk⟩, core.ep - 1, none, .headerSent core enc' dec⟩
  | .ct1Received core enc =>
      -- states.rs:162-173
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .ekCt1Ack chunk⟩, core.ep - 1, none, .ct1Received core enc'⟩
  | .ekSentCt1Received core dec =>
      -- states.rs:175-186
      pure ⟨⟨core.ep, .ct1Ack⟩, core.ep - 1, none, .ekSentCt1Received core dec⟩
  | .noHeaderReceived core dec =>
      -- states.rs:191-201
      pure ⟨⟨core.ep, .none⟩, core.ep - 1, none, .noHeaderReceived core dec⟩
  | .headerReceived core dec => do
      -- states.rs:203-219
      let (core', c1, key) ← CtSender.sendCt1 P auth core
      let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
      pure ⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, some key, .ct1Sampled core' enc dec⟩
  | .ct1Sampled core enc dec =>
      -- states.rs:221-232
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, none, .ct1Sampled core enc' dec⟩
  | .ekReceivedCt1Sampled core enc =>
      -- states.rs:234-245
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, none, .ekReceivedCt1Sampled core enc'⟩
  | .ct1Acknowledged core dec =>
      -- states.rs:247-257
      pure ⟨⟨core.ep, .none⟩, core.ep - 1, none, .ct1Acknowledged core dec⟩
  | .ct2Sampled core enc =>
      -- states.rs:259-271
      let (chunk, enc') := enc.nextChunk
      pure ⟨⟨core.ep, .ct2 chunk⟩, core.ep - 1, none, .ct2Sampled core enc'⟩
```

:::leanPillCaption "SendResult"
:::

```anchor Chunked_SendResult (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
structure SendResult (P : Parameters m) (AuthState : Type) where
  /-- The message sent. -/
  msg : Message P.Sym
  /-- The latest epoch the receiver is guaranteed to know on receipt of `msg`: the entry epoch
  minus one (`lib.rs:298`). -/
  sendingEpoch : ℕ
  /-- The epoch key derived by this send, if any. -/
  outputKey : Option (ℕ × P.EpochKey)
  /-- The state after the send. -/
  state : PartyState P AuthState
```

:::leanPillCaption "SPQR.send"
:::

```anchor SPQR_send (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) : m (SendResult P AuthState) :=
  Chunked.send P auth st
```
:::::

:::::gameCell "\\textsf{Send helpers}" (kind := "compact") (tag := "spqr-send-helpers")
$`\begin{array}{l}
\mathsf{SendHeader}(\mathsf{ep},\mathsf{auth}) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
(\mathsf{pk},\mathsf{sk}) \gets \mathsf{KeyGen}() \\
(\mathsf{hdr},\mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr}) \\
\Return ((\mathsf{ep},\mathsf{auth},\mathsf{pk},\mathsf{sk}), \\
    \qquad (\mathsf{hdr},\mathsf{tag}))
\end{array}`

:::leanPillCaption "sendHeader"
:::

```anchor EkSender_sendHeader (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Generate a key pair and return the successor state, the header, and its tag. -/
def sendHeader (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : KeysUnsampled AuthState) : m (HeaderSent P AuthState × P.det.PKheader × P.Mac) := do
  let (pk, sk) ← P.generate
  let hdr := P.det.toHeader pk
  pure (⟨st.ep, st.authSt, pk, sk⟩, hdr, auth.macHeader st.authSt st.ep hdr)
```

$`\begin{array}{l}
\mathsf{SendCt1}(\mathsf{ep},\mathsf{auth},\mathsf{hdr}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
(\mathsf{encapsSt},\mathsf{ct}_1,k) \gets \mathsf{Encaps}_1(\mathsf{hdr}) \\
\mathsf{epochKey} \gets \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep}) \\
\mathsf{auth}' \gets \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey}) \\
\Return ((\mathsf{ep},\mathsf{auth}',\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1), \\
    \qquad \mathsf{ct}_1,(\mathsf{ep},\mathsf{epochKey}))
\end{array}`

:::leanPillCaption "sendCt1"
:::

```anchor CtSender_sendCt1 (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Run the first encapsulation stage and return the successor state, the first ciphertext
component, and the epoch key. -/
def sendCt1 (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : HeaderReceived P AuthState) :
    m (Ct1Sent P AuthState × P.det.C₁ × (ℕ × P.EpochKey)) := do
  let (encapsSt, c1, k) ← P.encaps1 st.hdr
  let ik := P.kdfOK k st.ep
  pure (⟨st.ep, auth.update st.authSt st.ep ik, st.hdr, encapsSt, c1⟩, c1, (st.ep, ik))
```

[Rust `send_ek`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/unchunked/send_ek.rs#L75) · [Rust `send_ct`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/unchunked/send_ct.rs#L91)
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Rec}(\\mathsf{st}, (t, p))" (kind := "game") (tag := "spqr-receive") (state := "\\protocolDiff{\\textsf{Differs from Braid}}")
$`\begin{array}{l}
  \mathsf{ep} \gets \mathsf{st}.\mathsf{epoch} \\
  \mathsf{out} \gets (\bot,\bot) \qquad \mathsf{st}' \gets \mathsf{st} \\
  \mathsf{ignore} \gets (\mathsf{out},t-1,\mathsf{st}) \\
  \pif\ t<\mathsf{ep}\ \pthen\ \Return \mathsf{ignore}
    \pcomment{\text{earlier epoch: ignored}} \\[0.6em]

  \pcommentline{\text{later epoch: accepted only while }\mathsf{ct}_2\text{ is being streamed,}} \\
  \pcommentline{\text{otherwise rejected with }\mathsf{epochOutOfRange}} \\
  \pif\ t>\mathsf{ep}\ \pthen \\
    \quad \protocolDiff{\req \mathsf{st}=\mathsf{Ct2Sampled}(\mathsf{ep},\mathsf{auth},\_)} \\
    \quad \mathsf{core}\gets\mathsf{RecvNextEpoch}((\mathsf{ep},\mathsf{auth}),t) \\
    \quad \pcommentline{\text{enter epoch }t\text{ as encapsulation-key sender}} \\
    \quad \Return (\mathsf{out},t-1,\mathsf{KeysUnsampled}(\mathsf{core})) \\[0.6em]

  \pcommentline{\text{first }\mathsf{ct}_1\text{ chunk while streaming the header:}} \\
  \pcommentline{\text{the header got through, so release }\mathsf{ek}} \\
  \pif\ \mathsf{st}=\mathsf{KeysSampled}(\mathsf{ep},\mathsf{auth},\mathsf{pk},\mathsf{sk},\_) \\
    \qquad \wedge\ p=\mathsf{Ct1}(\chunk)\ \pthen \\
    \quad (\mathsf{core},\mathsf{ek})\gets
      \mathsf{SendEk}(\mathsf{ep},\mathsf{auth},\mathsf{pk},\mathsf{sk}) \\
    \quad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_1},\chunk) \\
    \quad \mathsf{encoder} \gets \mathsf{Enc}_{\mathsf{ek}}(\mathsf{ek}) \\
    \quad \mathsf{st}' \gets \mathsf{HeaderSent}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\[0.6em]

  \pcommentline{
    \mathsf{ct}_1\text{ chunk while streaming }\mathsf{ek}
    \text{: collect }\mathsf{ct}_1\text{; once decoded, store it}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{HeaderSent}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ct1}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ct}_1\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ct}_1=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{core}\gets
      \mathsf{RecvCt1}((\mathsf{ep},\mathsf{auth},\mathsf{sk}),\mathsf{ct}_1) \\
      \qquad \ \mathsf{st}'\gets\mathsf{Ct1Received}(\mathsf{core},\mathsf{encoder}) \\[0.6em]

  \pcommentline{
    \text{first }\mathsf{ct}_2\text{ chunk: }\mathsf{ek}
    \text{ got through, so start collecting }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\_) \\
    \qquad \wedge\ p=\mathsf{Ct2}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}\gets\mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_2},\chunk) \\
    \quad \mathsf{st}'\gets
      \mathsf{EkSentCt1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{decoder}) \\[0.6em]

  \pcommentline{
    \mathsf{ct}_2\text{ chunk: once decoded, decapsulate, output the epoch key,}} \\
  \pcommentline{\text{and enter the next epoch as ciphertext sender}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkSentCt1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ct2}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{data}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{data}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ (\mathsf{core},\mathsf{out})\gets
      \mathsf{RecvCt2}((\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1),\mathsf{data}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{NoHeaderReceived}(\mathsf{core},\mathsf{Empty}_{\mathsf{hdr}}) \\[0.6em]

  \pcommentline{\text{header chunk: once decoded, verify the header tag}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{NoHeaderReceived}(\mathsf{ep},\mathsf{auth},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Hdr}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{data}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{data}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{core}\gets\mathsf{RecvHeader}((\mathsf{ep},\mathsf{auth}),\mathsf{data}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{HeaderReceived}(\mathsf{core},\mathsf{Empty}_{\mathsf{ek}}) \\[0.6em]

  \pcommentline{\text{In the remaining cases, }
    \mathsf{core}=(\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1).} \\
  \pcommentline{
    \mathsf{ek}\text{ chunk while streaming }\mathsf{ct}_1
    \text{: once decoded, validate }\mathsf{ek}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ek}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{validated}\gets\mathsf{RecvEk}(\mathsf{core},\mathsf{ek}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{EkReceivedCt1Sampled}(\mathsf{validated},\mathsf{encoder}) \\[0.6em]

  \pcommentline{
    \mathsf{ek}\text{ chunk acknowledging }\mathsf{ct}_1
    \text{: stop streaming }\mathsf{ct}_1\text{;}} \\
  \pcommentline{
    \text{once }\mathsf{ek}\text{ is decoded, validate it and compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{EkCt1Ack}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{Ct1Acknowledged}(\mathsf{core},\mathsf{decoder}') \\
    \quad \pelse\ \mathsf{validated}\gets\mathsf{RecvEk}(\mathsf{core},\mathsf{ek}) \\
      \qquad \ (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets\mathsf{SendCt2}(\mathsf{validated}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
          \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \\[0.6em]

  \pcommentline{
    \mathsf{ct}_1\text{ acknowledged after }\mathsf{ek}
    \text{ was validated: compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkReceivedCt1Sampled}(\mathsf{validated},\_) \\
    \qquad \wedge\ \protocolDiff{p\in\{\mathsf{Ct1Ack},\mathsf{EkCt1Ack}(\_)\}}\ \pthen \\
    \quad (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets\mathsf{SendCt2}(\mathsf{validated}) \\
    \quad \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
        \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \\[0.6em]

  \pcommentline{\mathsf{ek}\text{ chunk after }\mathsf{ct}_1\text{ was acknowledged:}} \\
  \pcommentline{\text{once decoded, validate }\mathsf{ek}\text{ and compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Acknowledged}(\mathsf{core},\mathsf{decoder}) \\
    \qquad \wedge\ \protocolDiff{p\in\{\mathsf{Ek}(\chunk),\mathsf{EkCt1Ack}(\chunk)\}}\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{validated}\gets\mathsf{RecvEk}(\mathsf{core},\mathsf{ek}) \\
      \qquad \ (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets\mathsf{SendCt2}(\mathsf{validated}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
          \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \\[0.6em]

  \pelse\ \Return \mathsf{ignore} \\
  \Return (\mathsf{out},t-1,\mathsf{st}')
\end{array}`

[Rust `States::recv`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/chunked/states.rs#L275-L532) · {cellref "braid-receive"}[Braid Receive]

:::leanPillCaption "recv"
:::

```anchor Chunked_recv (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def recv (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    Except Error (RecvResult P AuthState) :=
  let ignore : Except Error (RecvResult P AuthState) :=
    .ok ⟨msg.epoch - 1, none, st⟩
  if msg.epoch < st.epoch then
    -- states.rs:282-529, stale rows
    ignore
  else if st.epoch < msg.epoch then
    match st with
    | .ct2Sampled core _ =>
        -- states.rs:513-526, successor epoch with any payload
        match CtSender.recvNextEpoch core msg.epoch with
        | some next => .ok ⟨msg.epoch - 1, none, .keysUnsampled next⟩
        | none => .error (.epochOutOfRange msg.epoch)
    | _ =>
        -- states.rs:284-481, future epoch
        .error (.epochOutOfRange msg.epoch)
  else
    match st, msg.payload with
    | .keysUnsampled _, _ =>
        -- states.rs:282-288, cell 1
        ignore
    | .keysSampled core _, .ct1 chunk =>
        -- states.rs:289-306, cell 2
        let (core', ek) := EkSender.sendEk P core
        .ok ⟨msg.epoch - 1, none,
          .headerSent core' (EncoderState.init P.ecpEk ek)
            (P.decCt1.addChunk P.decCt1.empty chunk)⟩
    | .headerSent core enc dec, .ct1 chunk =>
        -- states.rs:307-331, cell 3
        let dec' := P.decCt1.addChunk dec chunk
        match P.decCt1.decodedPayload dec' with
        | some c1 => .ok ⟨msg.epoch - 1, none, .ct1Received (EkSender.recvCt1 P core c1) enc⟩
        | none => .ok ⟨msg.epoch - 1, none, .headerSent core enc dec'⟩
    | .ct1Received core _, .ct2 chunk =>
        -- states.rs:332-349, cell 4
        .ok ⟨msg.epoch - 1, none,
          .ekSentCt1Received core (P.decCt2.addChunk P.decCt2.empty chunk)⟩
    | .ekSentCt1Received core dec, .ct2 chunk =>
        -- states.rs:350-375, cell 5
        let dec' := P.decCt2.addChunk dec chunk
        match P.decCt2.decodedPayload dec' with
        | some (c2, tag) =>
            match EkSender.recvCt2 P auth core c2 tag with
            | some (next, key) =>
                .ok ⟨msg.epoch - 1, some key,
                  .noHeaderReceived next P.decHdr.empty⟩
            | none => .error .macVerifyFailed
        | none => .ok ⟨msg.epoch - 1, none, .ekSentCt1Received core dec'⟩
    | .noHeaderReceived core dec, .hdr chunk =>
        -- states.rs:380-404, cell 6
        let dec' := P.decHdr.addChunk dec chunk
        match P.decHdr.decodedPayload dec' with
        | some (hdr, tag) =>
            match CtSender.recvHeader P auth core hdr tag with
            | some core' =>
                .ok ⟨msg.epoch - 1, none,
                  .headerReceived core' P.decEk.empty⟩
            | none => .error .macVerifyFailed
        | none => .ok ⟨msg.epoch - 1, none, .noHeaderReceived core dec'⟩
    | .headerReceived _ _, _ =>
        -- states.rs:405-411, cell 7
        ignore
    | .ct1Sampled core enc dec, .ek chunk =>
        -- states.rs:412-457, cell 8
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, .ekReceivedCt1Sampled core' enc⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Sampled core enc dec'⟩
    | .ct1Sampled core _ dec, .ekCt1Ack chunk =>
        -- states.rs:412-457, cell 9
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, completeCt2 P auth core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Acknowledged core dec'⟩
    | .ct1Sampled _ _ _, .ct1Ack =>
        -- states.rs:421, cell 10
        ignore
    | .ekReceivedCt1Sampled core _, .ct1Ack =>
        -- states.rs:464-473, cell 11
        .ok ⟨msg.epoch - 1, none, completeCt2 P auth core⟩
    | .ekReceivedCt1Sampled core _, .ekCt1Ack _ =>
        -- states.rs:464-473, cell 12
        .ok ⟨msg.epoch - 1, none, completeCt2 P auth core⟩
    | .ekReceivedCt1Sampled _ _, .ek _ =>
        -- states.rs:474-476, cell 13
        ignore
    | .ct1Acknowledged core dec, .ek chunk =>
        -- states.rs:485-507, cell 14
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, completeCt2 P auth core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Acknowledged core dec'⟩
    | .ct1Acknowledged core dec, .ekCt1Ack chunk =>
        -- states.rs:489-507, cell 15
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, completeCt2 P auth core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Acknowledged core dec'⟩
    | .ct2Sampled _ _, _ =>
        -- states.rs:528, cell 16
        ignore
    | _, _ =>
        -- states.rs:275-532, cell 17
        ignore
```

:::leanPillCaption "completeCt2"
:::

```anchor Chunked_completeCt2 (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
def completeCt2 (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (core : CtSender.Ct1SentEkReceived P AuthState) : PartyState P AuthState :=
  let c2 := P.encaps2 core.ek core.encapsSt core.hdr
  let tag := auth.macCiphertext core.authSt core.ep (core.c1, c2)
  .ct2Sampled ⟨core.ep, core.authSt⟩ (EncoderState.init P.ecpCt2 (c2, tag))
```

:::leanPillCaption "RecvResult"
:::

```anchor Chunked_RecvResult (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
structure RecvResult (P : Parameters m) (AuthState : Type) where
  /-- The incoming message epoch minus one. -/
  receivingEpoch : ℕ
  /-- The epoch key derived by this receive, if any. -/
  outputKey : Option (ℕ × P.EpochKey)
  /-- The state after the receive. -/
  state : PartyState P AuthState
```

:::leanPillCaption "recvSCKA"
:::

```anchor SPQR_recvSCKA (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def recvSCKA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × PartyState P AuthState) := match recv P auth st msg with
  | .error _ => none
  | .ok r => some (r.outputKey, r.receivingEpoch, r.state)
```
:::::

:::::gameCell "\\textsf{Receive helpers}" (kind := "compact") (tag := "spqr-receive-helpers")
$`\begin{array}{l}
\mathsf{RecvNextEpoch}((\mathsf{ep},\mathsf{auth}),t) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\pcommentline{\mathsf{epochOutOfRange}\text{ on failure}} \\
\req t=\mathsf{ep}+1 \\
\Return (\mathsf{ep}+1,\mathsf{auth})
\end{array}`

:::leanPillCaption "recvNextEpoch"
:::

```anchor CtSender_recvNextEpoch (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Return the encapsulation-key-sender state exactly when `t` is the successor epoch. -/
def recvNextEpoch (st : Ct2Sent AuthState) (t : ℕ) : Option (EkSender.KeysUnsampled AuthState) :=
  if t = st.ep + 1 then some ⟨st.ep + 1, st.authSt⟩ else none
```

$`\begin{array}{l}
\mathsf{SendEk}(\mathsf{ep},\mathsf{auth},\mathsf{pk},\mathsf{sk}) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
(\mathsf{hdr},\mathsf{ek})\gets \mathsf{pk} \\
\Return ((\mathsf{ep},\mathsf{auth},\mathsf{sk}),\mathsf{ek})
\end{array}`

:::leanPillCaption "sendEk"
:::

```anchor EkSender_sendEk (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Return the successor state and the vector `ek` of the stored public key. -/
def sendEk (P : Parameters m) (st : HeaderSent P AuthState) :
    EkSent P AuthState × P.det.PKvector :=
  (⟨st.ep, st.authSt, st.sk⟩, P.det.toVector st.pk)
```

$`\begin{array}{l}
\mathsf{RecvCt1}((\mathsf{ep},\mathsf{auth},\mathsf{sk}),\mathsf{ct}_1) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
\Return (\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1)
\end{array}`

:::leanPillCaption "recvCt1"
:::

```anchor EkSender_recvCt1 (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Store the first ciphertext component. -/
def recvCt1 (P : Parameters m) (st : EkSent P AuthState)
    (c1 : P.det.C₁) : EkSentCt1Received P AuthState :=
  ⟨st.ep, st.authSt, st.sk, c1⟩
```

$`\begin{array}{l}
\mathsf{RecvCt2}((\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1),(\mathsf{ct}_2,\mathsf{tag})) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
C \gets (\mathsf{ct}_1,\mathsf{ct}_2) \\
k \gets \mathsf{Decaps}(\mathsf{sk},C) \\
\req k\ne\bot \pcomment{\mathsf{macVerifyFailed}} \\
\mathsf{epochKey}\gets \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep}) \\
\mathsf{auth}'\gets \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey}) \\
\pcommentline{\mathsf{macVerifyFailed}\text{ on failure}} \\
\req \mathsf{Auth.Verify}_C(\mathsf{auth}',\mathsf{ep},C,\mathsf{tag}) \\
\Return ((\mathsf{ep}+1,\mathsf{auth}'),(\mathsf{ep},\mathsf{epochKey}))
\end{array}`

:::leanPillCaption "recvCt2"
:::

```anchor EkSender_recvCt2 (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Decapsulate and authenticate the ciphertext, returning the next role state and epoch key. -/
def recvCt2 (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : EkSentCt1Received P AuthState) (c2 : P.det.C₂) (tag : P.Mac) :
    Option (CtSender.NoHeaderReceived AuthState × (ℕ × P.EpochKey)) :=
  match P.decaps st.sk st.c1 c2 with
  | none => none
  | some k =>
    let ik := P.kdfOK k st.ep
    let authSt' := auth.update st.authSt st.ep ik
    if auth.verifyCiphertext authSt' st.ep (st.c1, c2) tag then
      some (⟨st.ep + 1, authSt'⟩, (st.ep, ik))
    else none
```

$`\begin{array}{l}
\mathsf{RecvHeader}((\mathsf{ep},\mathsf{auth}),(\mathsf{hdr},\mathsf{tag})) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\pcommentline{\mathsf{macVerifyFailed}\text{ on failure}} \\
\req \mathsf{Auth.Verify}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr},\mathsf{tag}) \\
\Return (\mathsf{ep},\mathsf{auth},\mathsf{hdr})
\end{array}`

:::leanPillCaption "recvHeader"
:::

```anchor CtSender_recvHeader (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Verify the header tag and return the successor state on success. -/
def recvHeader (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : NoHeaderReceived AuthState) (hdr : P.det.PKheader) (tag : P.Mac) :
    Option (HeaderReceived P AuthState) :=
  if auth.verifyHeader st.authSt st.ep hdr tag then some ⟨st.ep, st.authSt, hdr⟩ else none
```

$`\begin{array}{l}
\mathsf{RecvEk}((\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1),\mathsf{ek}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\pcommentline{\mathsf{erroneousDataReceived}\text{ on failure}} \\
\req \mathsf{Valid}(\mathsf{hdr},\mathsf{ek}) \\
\Return (\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1,\mathsf{ek})
\end{array}`

:::leanPillCaption "recvEk"
:::

```anchor CtSender_recvEk (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Accept the vector `ek` when it matches the stored header. -/
def recvEk (P : Parameters m) (st : Ct1Sent P AuthState)
    (ek : P.det.PKvector) : Option (Ct1SentEkReceived P AuthState) :=
  if P.ekMatchesHeader ek st.hdr then
    some ⟨st.ep, st.authSt, st.hdr, st.encapsSt, st.c1, ek⟩
  else none
```

$`\begin{array}{l}
\mathsf{SendCt2}(\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1,\mathsf{ek}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\mathsf{ct}_2\gets \mathsf{Encaps}_2(\mathsf{encapsSt},\mathsf{hdr},\mathsf{ek}) \\
\mathsf{tag}\gets \mathsf{Auth.Mac}_C(\mathsf{auth},\mathsf{ep},(\mathsf{ct}_1,\mathsf{ct}_2)) \\
\Return ((\mathsf{ep},\mathsf{auth}),(\mathsf{ct}_2,\mathsf{tag}))
\end{array}`

:::leanPillCaption "sendCt2"
:::

```anchor CtSender_sendCt2 (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Run the second encapsulation stage and return the successor state, the second ciphertext
component, and the ciphertext tag. -/
def sendCt2 (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : Ct1SentEkReceived P AuthState) : Ct2Sent AuthState × P.det.C₂ × P.Mac :=
  let c2 := P.encaps2 st.ek st.encapsSt st.hdr
  (⟨st.ep, st.authSt⟩, c2, auth.macCiphertext st.authSt st.ep (st.c1, c2))
```

:::leanPillCaption "Error"
:::

```anchor Chunked_Error (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
inductive Error where
  /-- The message epoch is ahead of the state. -/
  | epochOutOfRange (epoch : ℕ)
  /-- A header or ciphertext tag was rejected, or deterministic decapsulation refused the
  ciphertext; ML-KEM never refuses. -/
  | macVerifyFailed
  /-- The received vector failed validation. -/
  | erroneousDataReceived
```

[Rust `send_ek`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/unchunked/send_ek.rs#L75) · [Rust `send_ct`](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/v1/unchunked/send_ct.rs#L91)
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Send}\\text{-}\\mathsf{rleak}(\\mathsf{st})" (kind := "game") (tag := "spqr-send-rleak")
$`\begin{array}{l}
  \mathsf{ep} \gets \mathsf{st}.\mathsf{epoch} \\
  \mathsf{out} \gets (\bot, \bot) \\
  \pcommentline{
    \text{as }\mathsf{Send}\text{, also returning the coins }
    r\text{ it draws; boxed: the changes}} \\[0.6em]

  \pcommentline{
    \text{first send of the epoch as encapsulation-key sender; }
    r_K\text{: the coins of }\mathsf{KeyGen}} \\
  \pif\ \mathsf{st} = \mathsf{KeysUnsampled}(\mathsf{ep},\mathsf{auth})\ \pthen \\
    \quad ((\mathsf{core},(\mathsf{hdr},\mathsf{tag})),\boxed{r_K}) \\
    \qquad \gets \boxed{\mathsf{SendHeader}\text{-}\mathsf{rleak}}(\mathsf{ep},\mathsf{auth}) \\
    \quad (\chunk,\mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}_{\mathsf{hdr}}(\mathsf{hdr},\mathsf{tag})) \\
    \quad \mathsf{st}' \gets \mathsf{KeysSampled}(\mathsf{core},\mathsf{encoder}) \\
    \quad p \gets \mathsf{Hdr}(\chunk) \qquad \boxed{r \gets \mathsf{keygen}(r_K)} \\[0.6em]

  \pcommentline{
    \text{first send after the header was verified; }
    r_1\text{: the coins of }\mathsf{Encaps}_1} \\
  \pelse\ \pif\ \mathsf{st} = \mathsf{HeaderReceived}(
    \mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{decoder})\ \pthen \\
    \quad ((\mathsf{core},\mathsf{ct}_1,\mathsf{out}),\boxed{r_1}) \\
    \qquad \gets \boxed{\mathsf{SendCt1}\text{-}\mathsf{rleak}}(\mathsf{ep},\mathsf{auth},\mathsf{hdr}) \\
    \quad (\chunk,\mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}_{\mathsf{ct}_1}(\mathsf{ct}_1)) \\
    \quad \mathsf{st}' \gets \mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \quad p \gets \mathsf{Ct1}(\chunk) \qquad \boxed{r \gets \mathsf{encaps}_1(r_1)} \\[0.6em]

  \pcommentline{\text{every other send draws no coins}} \\
  \pelse\ (\mathsf{out},\rho,t,\mathsf{st}') \gets \mathsf{Send}(\mathsf{st}) \\
    \qquad \Return (\mathsf{out},\rho,t,\mathsf{st}',\boxed{\mathsf{none}}) \\[0.6em]

  \Return (\mathsf{out},(\mathsf{ep},p),\mathsf{ep}-1,\mathsf{st}',\boxed{r})
\end{array}`

:::leanPillCaption "sendRleak"
:::

```anchor SPQR_sendRleak (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def sendRleak (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    m (SendResult P AuthState × SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  match st with
  | .keysUnsampled core => do
      let ((core', hdr, tag), r) ← EkSender.sendHeaderRleak P auth core
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure (⟨⟨core.ep, .hdr chunk⟩, core.ep - 1, none, .keysSampled core' enc⟩, .keygen r)
  | .headerReceived core dec => do
      let ((core', c1, key), r) ← CtSender.sendCt1Rleak P auth core
      let (chunk, enc) := (EncoderState.init P.ecpCt1 c1).nextChunk
      pure (⟨⟨core.ep, .ct1 chunk⟩, core.ep - 1, some key, .ct1Sampled core' enc dec⟩, .encaps1 r)
  | st => (·, .none) <$> send P auth st
```

:::leanPillCaption "SendRand"
:::

```anchor Braid_SendRand (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
inductive SendRand (KeygenRand Encaps1Rand : Type) where
  /-- The send ran neither `KeyGen` nor `Encaps1`. -/
  | none
  /-- The send ran `KeyGen`. -/
  | keygen (r : KeygenRand)
  /-- The send ran `Encaps1`. -/
  | encaps1 (r : Encaps1Rand)
```

:::leanCompare "Send result and disclosed coins" (left := "send_eq_map_sendRleak") (right := "map_snd_sendRleak")
```anchor SPQR_send_eq_map_sendRleak (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
theorem send_eq_map_sendRleak [LawfulMonad m] (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    send P auth st = Prod.fst <$> sendRleak P auth st
```

```anchor SPQR_map_snd_sendRleak (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
theorem map_snd_sendRleak [LawfulMonad m] (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    Prod.snd <$> sendRleak P auth st =
      match st with
      | .keysUnsampled _ => SendRand.keygen <$> P.det.sampleKeygen
      | .headerReceived _ _ => SendRand.encaps1 <$> P.det.sampleEncaps1
      | _ => pure .none
```
:::
:::::

:::::gameCell "\\textsf{Send-rleak helpers}" (kind := "compact") (tag := "spqr-send-rleak-helpers")
$`\begin{array}{l}
\mathsf{SendHeader}\text{-}\mathsf{rleak}(\mathsf{ep},\mathsf{auth}) \\
\hline
\pcommentline{\text{as }\mathsf{SendHeader}\text{; boxed: the changes}} \\
\boxed{((\mathsf{pk},\mathsf{sk}),r_K)
  \gets \mathsf{KeyGen}\text{-}\mathsf{rleak}()} \\
(\mathsf{hdr},\mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr}) \\
\Return (((\mathsf{ep},\mathsf{auth},\mathsf{pk},\mathsf{sk}), \\
    \qquad (\mathsf{hdr},\mathsf{tag})),\boxed{r_K})
\end{array}`

:::leanPillCaption "sendHeaderRleak"
:::

```anchor EkSender_sendHeaderRleak (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- `sendHeader` with `generate` replaced by `generateRleak`, also returning the drawn coins. -/
def sendHeaderRleak (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : KeysUnsampled AuthState) :
    m ((HeaderSent P AuthState × P.det.PKheader × P.Mac) × P.det.KeygenRand) := do
  let ((pk, sk), r) ← P.generateRleak
  let hdr := P.det.toHeader pk
  pure ((⟨st.ep, st.authSt, pk, sk⟩, hdr, auth.macHeader st.authSt st.ep hdr), r)
```

$`\begin{array}{l}
\mathsf{SendCt1}\text{-}\mathsf{rleak}(\mathsf{ep},\mathsf{auth},\mathsf{hdr}) \\
\hline
\pcommentline{\text{as }\mathsf{SendCt1}\text{; boxed: the changes}} \\
\boxed{((\mathsf{encapsSt},\mathsf{ct}_1,k),r_1)
  \gets \mathsf{Encaps}_1\text{-}\mathsf{rleak}(\mathsf{hdr})} \\
\mathsf{epochKey} \gets \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep}) \\
\mathsf{auth}' \gets \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey}) \\
\Return (((\mathsf{ep},\mathsf{auth}',\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1), \\
    \qquad \mathsf{ct}_1,(\mathsf{ep},\mathsf{epochKey})),\boxed{r_1})
\end{array}`

:::leanPillCaption "sendCt1Rleak"
:::

```anchor CtSender_sendCt1Rleak (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- `sendCt1` with `encaps1` replaced by `encaps1Rleak`, also returning the drawn coins. -/
def sendCt1Rleak (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : HeaderReceived P AuthState) :
    m ((Ct1Sent P AuthState × P.det.C₁ × (ℕ × P.EpochKey)) × P.det.Encaps1Rand) := do
  let ((encapsSt, c1, k), r) ← P.encaps1Rleak st.hdr
  let ik := P.kdfOK k st.ep
  pure ((⟨st.ep, auth.update st.authSt st.ep ik, st.hdr, encapsSt, c1⟩, c1, (st.ep, ik)), r)
```
:::::
::::::

{cellref "spqr-init-a"}[$`\InitA`] ·
{cellref "spqr-init-b"}[$`\InitB`] ·
{cellref "spqr-send"}[Send] ·
{cellref "spqr-receive"}[Receive] ·
{cellref "spqr-send-rleak"}[Send-rleak]

*SCKA scheme.* $`\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] with $`\mathcal I_{\mathsf{CKA}}` as initial-key space and $`E`
as derived-key space. Its algorithms are $`\Init\text{-}\KeyGen,\ \InitA,\ \InitB` and

$$`\begin{aligned}
\SendA &= \SendB = \Send, \\
\SendARLeak &= \SendBRLeak = \Send\text{-}\mathsf{rleak}, \\
\RecA &= \RecB = \mathsf{Rec}.
\end{aligned}`

:::leanPillCaption "SCKA scheme"
:::

```anchor SPQR_scheme (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def scheme (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : m InitKey) :
    SCKAScheme m InitKey (PartyState P AuthState) (PartyState P AuthState)
      P.EpochKey (Message P.Sym) (SendRand P.det.KeygenRand P.det.Encaps1Rand) :=
  let sendSCKA (st : PartyState P AuthState) := do
    let r ← send P auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA (st : PartyState P AuthState) := do
    let (r, rand) ← sendRleak P auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state, rand))
  { initKeyGen := sampleInitKey
    initA := fun ik => pure (initA P auth ik)
    initB := fun ik => pure (initB P auth ik)
    sendA := sendSCKA
    sendArleak := sendRleakSCKA
    recvA := recvSCKA P auth
    sendB := sendSCKA
    sendBrleak := sendRleakSCKA
    recvB := recvSCKA P auth }
```
::::::::

:::defTitle "spqr_v1_instance" "SPQR v1 instance"
:::

::::definition "spqr_v1_instance" (parent := "cka_protocols_spqr") (lean := "SPQR.v1Parameters, SPQR.v1Scheme") (tags := "gh-268") (uses := "spqr_parameters, spqr_chunked_scheme, incremental_kem_from_ml_kem_spec, ml_kem_scheme, spqr_reed_solomon_code, set_decoder")
Let $`P_{\mathrm{v1}}` be any {bpref "spqr_parameters"}[SPQR parameter set] with

- {bpref "incremental_kem_from_ml_kem_spec"}[incremental] {bpref "ml_kem_scheme"}[ML-KEM-768]
  as the KEM $`\Gamma`;
- four {bpref "spqr_reed_solomon_code"}[Reed–Solomon codes] over
  $`\Sigma=(\mathbb F_{2^{16}})^{16}` with {bpref "set_decoder"}[set-based decoders] and
  reconstruction thresholds

$$`(k_{\mathsf{hdr}},k_{\mathsf{ek}},k_{\mathsf{ct}_1},k_{\mathsf{ct}_2})=(3,36,30,5).`

For $`\mathsf{Auth}` and $`\Init\text{-}\KeyGen` as in the
{bpref "spqr_chunked_scheme"}[SPQR protocol definition], the *v1 instance* is

$$`\Pi_{\mathrm{v1}}:=\mathsf{SPQR}(P_{\mathrm{v1}},\mathsf{Auth},\Init\text{-}\KeyGen).`

:::leanCompare "SPQR v1 instance" (left := "v1Parameters") (right := "v1Scheme")
```anchor SPQR_v1Parameters (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
noncomputable def v1Parameters {EpochKey Mac : Type}
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload) :
    Parameters ProbComp :=
  let ecpHdr := v1ErasureCodePayload 3 (by norm_num) (by norm_num) serializeHdr parseHdr
    parseHdr_serializeHdr
  let ecpEk := v1ErasureCodePayload 36 (by norm_num) (by norm_num) serializeEk parseEk
    parseEk_serializeEk
  let ecpCt1 := v1ErasureCodePayload 30 (by norm_num) (by norm_num) serializeCt1 parseCt1
    parseCt1_serializeCt1
  let ecpCt2 := v1ErasureCodePayload 5 (by norm_num) (by norm_num) serializeCt2 parseCt2
    parseCt2_serializeCt2
  { K := MLKEM.SharedSecret
    PK := MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    SK := MLKEM.DecapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    C := MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding
    det := v1Det
    EpochKey := EpochKey
    Mac := Mac
    Sym := Chunk GF16
    kdfOK := kdfOK
    ecpHdr, ecpEk, ecpCt1, ecpCt2
    decHdr := ErasureCodePayload.Streaming.setDecoder ecpHdr
    decEk := ErasureCodePayload.Streaming.setDecoder ecpEk
    decCt1 := ErasureCodePayload.Streaming.setDecoder ecpCt1
    decCt2 := ErasureCodePayload.Streaming.setDecoder ecpCt2 }
```

```anchor SPQR_v1Scheme (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
noncomputable def v1Scheme {InitKey AuthState EpochKey Mac : Type}
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac)
    (sampleInitKey : ProbComp InitKey) :
    SCKAScheme ProbComp InitKey
      (Chunked.PartyState (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
        serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
        serializeCt2 parseCt2 parseCt2_serializeCt2) AuthState)
      (Chunked.PartyState (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr
        serializeEk parseEk parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1
        serializeCt2 parseCt2 parseCt2_serializeCt2) AuthState)
      EpochKey (Chunked.Message (Chunk GF16))
      (SendRand (MLKEM.Bytes 64) MLKEM.Message) :=
  scheme
    (v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
      parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
      parseCt2_serializeCt2)
    auth
    sampleInitKey
```
:::
::::

:::defTitle "spqr_protocol_correctness" "SPQR protocol correctness"
:::

::::theorem "spqr_protocol_correctness" (parent := "cka_protocols_spqr") (lean := "SPQR.potentialBound, SPQR.correctness_error_le") (tags := "gh-269") (uses := "spqr_chunked_scheme, scka_correctness, scka_correctness_potential, erasure_code_streaming, incremental_kem_det")
Let $`\Pi=\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "spqr_chunked_scheme"}[SPQR protocol] with KEM $`\Gamma` of correctness error $`\varepsilon`.
Assume each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.
For every {bpref "scka_correctness"}[SCKA correctness] adversary $`\mathcal A` making at most
$`q` send oracle queries in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\mathcal A)=1\bigr]\le q\varepsilon.`

:::leanPillCaption "correctness_error_le"
:::

```anchor SPQR_correctness_error_le (project := ".") (module := SecureMessaging.SCKA.SPQR.Correctness)
theorem correctness_error_le
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Chunked.Message P.Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← SCKAScheme.correctnessExp (scheme P auth sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
```
::::

:::defTitle "spqr_v1_correctness_bounds" "SPQR v1 correctness with ML-KEM-768"
:::

::::corollary "spqr_v1_correctness_bounds" (parent := "cka_protocols_spqr") (lean := "SPQR.v1Scheme_correctness_error_le, SPQR.v1Scheme_correctness_error_le_fips203, SPQR.v1Scheme_correctness_error_le_easycrypt") (tags := "gh-446") (uses := "spqr_v1_instance, spqr_protocol_correctness, spqr_reed_solomon_correctness, set_decoder_soundness, ml_kem_correctness, ml_kem_correctness_easycrypt")
Let $`\varepsilon` be the correctness error of ML-KEM-768. For every SCKA correctness adversary
making at most $`q` send oracle queries in total, the
{bpref "spqr_protocol_correctness"}[correctness error] of the
{bpref "spqr_v1_instance"}[SPQR v1 instance] $`\Pi_{\mathrm{v1}}` is at most $`q\varepsilon`.
In particular:

- $`q\cdot 2^{-164.8}` assuming the
  {bpref "ml_kem_correctness"}[coefficient comparison for the FIPS 203 bound];
- $`q\,(\delta_{\mathsf{CB}}+\varepsilon_{\mathsf{hs}}+2\,\varepsilon_{\mathsf{prf}})`
  under the {bpref "ml_kem_correctness_easycrypt"}[EasyCrypt assumptions].

:::leanPillCaption "SPQR v1 correctness"
:::

```anchor SPQR_v1Scheme_correctness_error_le (project := ".") (module := SecureMessaging.SCKA.SPQR.Correctness)
theorem v1Scheme_correctness_error_le {InitKey AuthState EpochKey Mac : Type}
    [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (serializeHdr : v1Incremental.PKheader × Mac → Fin 3 → Chunk GF16)
    (parseHdr : (Fin 3 → Chunk GF16) → Option (v1Incremental.PKheader × Mac))
    (parseHdr_serializeHdr : ∀ payload, parseHdr (serializeHdr payload) = some payload)
    (serializeEk : v1Incremental.PKvector → Fin 36 → Chunk GF16)
    (parseEk : (Fin 36 → Chunk GF16) → Option v1Incremental.PKvector)
    (parseEk_serializeEk : ∀ payload, parseEk (serializeEk payload) = some payload)
    (serializeCt1 : v1Incremental.C₁ → Fin 30 → Chunk GF16)
    (parseCt1 : (Fin 30 → Chunk GF16) → Option v1Incremental.C₁)
    (parseCt1_serializeCt1 : ∀ payload, parseCt1 (serializeCt1 payload) = some payload)
    (serializeCt2 : v1Incremental.C₂ × Mac → Fin 5 → Chunk GF16)
    (parseCt2 : (Fin 5 → Chunk GF16) → Option (v1Incremental.C₂ × Mac))
    (parseCt2_serializeCt2 : ∀ payload, parseCt2 (serializeCt2 payload) = some payload)
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac)
    (sampleInitKey : ProbComp InitKey)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Chunked.Message (Chunk GF16)))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.mlkem768Scheme.correctnessError ProbCompRuntime.probComp
```

:::leanPillCaption "FIPS 203 bound"
:::

```anchor SPQR_v1Scheme_correctness_error_le_fips203 (project := ".") (module := SecureMessaging.SCKA.SPQR.CorrectnessFips203)
theorem v1Scheme_correctness_error_le_fips203
    (hModel : MLKEM.CoefficientFailureBound .MLKEM768 MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem768Primitives) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.fips203DecapsulationFailureBound .MLKEM768
```

:::leanPillCaption "EasyCrypt bound"
:::

```anchor SPQR_v1Scheme_correctness_error_le_easycrypt (project := ".") (module := SecureMessaging.SCKA.SPQR.CorrectnessFips203)
theorem v1Scheme_correctness_error_le_easycrypt {failprob hsadv prfadv : ℝ≥0∞}
    (hcb : MLKEM.EasyCryptMLKEM768.correctnessBoundError ≤ failprob)
    (hhs : MLKEM.EasyCryptMLKEM768.smoothingAdvantage ≤ hsadv)
    (hkg : MLKEM.EasyCryptMLKEM768.keygenPRFAdvantage ≤ prfadv)
    (henc : MLKEM.EasyCryptMLKEM768.encapsPRFAdvantage ≤ prfadv) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) * (failprob + hsadv + 2 * prfadv)
```
::::

:::defTitle "spqr_correctness_transfer" "Transfer of SPQR correctness"
:::

::::theorem "spqr_correctness_transfer" (parent := "cka_protocols_spqr") (lean := "SPQR.correctness_error_le_of_budgeted_transfer") (uses := "spqr_protocol_correctness, scka_correctness_transfer")
Let $`\Pi` and $`\varepsilon` be as in {bpref "spqr_protocol_correctness"}[], with sound stream
decoders. Let $`\Pi_1` be an SCKA scheme that meets the obligations of
{bpref "scka_correctness_transfer"}[] against $`\Pi` with the invariant
$`\mathsf{Inv}_{ik}=\mathsf{true}` of $`\Pi`, for an invariant $`\mathsf{Inv}_1` of $`\Pi_1` and a
send budget $`B`. Then for every SCKA correctness adversary $`\mathcal A` making at most $`q<B`
sends in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi_1}(\mathcal A)=1\bigr]\le q\varepsilon.`

The obligations do not mention the invariant and the potential of the proof of
{bpref "spqr_protocol_correctness"}[], because obligations for the invariant $`\mathsf{true}`
imply the obligations for every invariant.

:::leanPillCaption "correctness_error_le_of_budgeted_transfer"
:::

```anchor SPQR_correctness_error_le_of_budgeted_transfer (project := ".") (module := SecureMessaging.SCKA.SPQR.Correctness.Transfer)
theorem correctness_error_le_of_budgeted_transfer
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    {IK₁ StA₁ StB₁ Rho₁ Rand₁ : Type}
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ P.EpochKey Rho₁ Rand₁)
    (Inv₁ : SCKAScheme.GameState StA₁ StB₁ P.EpochKey Rho₁ → Prop)
    (RA : StA₁ → Chunked.PartyState P AuthState → Prop)
    (RB : StB₁ → Chunked.PartyState P AuthState → Prop)
    (RM : Rho₁ → Chunked.Message P.Sym → Prop) (budget : ℕ)
    (hob : SCKAScheme.BudgetedTransferObligations S₁ (scheme P auth sampleInitKey)
      (fun _ _ => True) Inv₁ RA RB RM budget)
    (adv : SCKAScheme.SCKACorrectnessAdversary Rho₁) (q : ℕ)
    (hq : SCKAScheme.SendQueryBound adv q) (hqB : q < budget) :
    1 - Pr{let x ← SCKAScheme.correctnessExp S₁ adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
```
::::

:::defTitle "spqr_vulnerable_epochs" "SPQR vulnerable epochs"
:::

:::::::definition "spqr_vulnerable_epochs" (parent := "cka_protocols_spqr") (lean := "SPQR.vuln") (uses := "spqr_chunked_scheme, scka_oracles")
In the {bpref "scka_oracles"}[SCKA security game], let $`e` be the epoch stored in the
{cellref "spqr-state-predicates"}[party state] $`\mathsf{st}` just before a corruption or a
leaking send.

*State corruption.* $`\textcolor{rebeccapurple}{\mathsf{holdsSecret}}` means the party holds
the decapsulation key or the first-stage encapsulation state of epoch $`e`.
$`\textcolor{rebeccapurple}{\mathsf{authUpdated}}` means it has updated the authenticator
with the key of epoch $`e`.

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{holdsSecret}(\mathsf{st}), \\
  \{e\}        & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \neg \mathsf{authUpdated}(\mathsf{st}), \\
  \{e + 1\}    & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \mathsf{authUpdated}(\mathsf{st}).
\end{cases}`

*Leaking send.* Let $`r` be the randomness output of the send.
$`\textcolor{rebeccapurple}{\mathsf{samplesRand}}` means the send draws fresh coins for key
generation or first-stage encapsulation.

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}, r) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{samplesRand}(\mathsf{st}), \\
  \emptyset    & \text{if } \neg \mathsf{samplesRand}(\mathsf{st}).
\end{cases}`

*Comparison with {Informal.citet SCKA25}[], Figure 1.* In Figure 1, a leaking send that takes
$`\mathsf{st}` to $`\mathsf{st}'` exposes
$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}')\setminus\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})`.
Our {bpref "scka_oracles"}[SCKA security game] takes $`\mathsf{vuln}^{\mathsf{rleak}}` as a separate
parameter instead. For a send that draws fresh coins:

- the rule of Figure 1 in {Informal.citet SCKA25}[] exposes $`\{e+1\}`, since
  $`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})=\{e\}` and
  $`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}')=\{e,e+1\}`;
- the policy above exposes $`\{e,e+1\}`, since the adversary can compute the epoch key of $`e`
  from the leaked coins.

The state $`\mathsf{st}` exposes $`e` through its authenticator state, so the set difference
removes an epoch that the coins expose independently.

::::::gameGrid
:::::gameCell "\\textsf{Illustration of the exposed epochs}" (kind := "game") (tag := "spqr-exposed-epochs")
Let $`a_t` be the authenticator state at the start of epoch $`t` and $`k_t` the epoch key of
$`t`, so that $`a_{e+1}=\mathsf{Auth.Update}(a_e,e,k_e)`. Red cells mark the exposed epochs.
A corruption reveals $`a_e` before the update and $`a_{e+1}` after it.

:::spqrVulnerableEpochs
:::

Knowing $`a_t` lets the adversary test a candidate $`x` for $`k_t` against the ciphertext tag
under $`\mathsf{Auth.Update}(a_t,t,x)`. A KEM secret or fresh coins can reveal $`k_e`.
Together with $`a_e` from another query, this also gives $`a_{e+1}`.
:::::
::::::

:::leanPillCaption "vuln"
:::

```anchor SPQR_vuln (project := ".") (module := SecureMessaging.SCKA.SPQR.Construction)
def vuln (P : Parameters m) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (PartyState P AuthState)
      (SendRand P.det.KeygenRand P.det.Encaps1Rand) where
  corrupt st :=
    if st.holdsSecret then {st.epoch, st.epoch + 1}
    else if st.authUpdated then {st.epoch + 1}
    else {st.epoch}
  rleak st _ := if st.samplesRand then {st.epoch, st.epoch + 1} else ∅
```
:::::::

:::defTitle "spqr_protocol_security" "SPQR protocol security"
:::

::::theorem "spqr_protocol_security" (parent := "cka_protocols_spqr") (lean := "SPQR.indistinguishability, SPQR.security, SPQR.correctness_failure_le_security, SPQR.kemReduction, SPQR.kdfReduction, SPQR.authReduction") (tags := "gh-270") (uses := "spqr_parameters, spqr_chunked_scheme, spqr_vulnerable_epochs, ratcheted_authenticator_key_hiding, scka_security, scka_oracles, incremental_kem_det, erasure_code_streaming, prf")
Let $`\Pi=\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "spqr_chunked_scheme"}[SPQR protocol] for an {bpref "spqr_parameters"}[SPQR parameter set]
$`P` with {bpref "incremental_kem_det"}[incremental KEM] $`\Gamma`, a
{bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}`, and an initial-key
sampler $`\Init\text{-}\KeyGen`. Let $`\mathcal A` be an adversary in the passive
{bpref "scka_security"}[SCKA security game] for $`\Pi` with the exposure policy defined in
{bpref "spqr_vulnerable_epochs"}[], and assume that:

* $`\Gamma` has correctness error $`\varepsilon`;
* $`\mathcal A` makes at most $`q\in\mathbb N` {bpref "scka_oracles"}[sends], counting the
  ordinary and leaking sends of both parties;
* each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.

Then the KEM, key-derivation, and authenticator adversaries
$`\mathcal B_{\mathsf{KEM}}`, $`\mathcal B_{\mathsf{KDF}}`, and $`\mathcal B_{\mathsf{Auth}}`
constructed from $`(\mathcal A,q)` satisfy

$$`\begin{gathered}
\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=2q\left(
        \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B_{\mathsf{KEM}})
      + \Adv{\textsf{prf}}{\mathsf{KDF}_{\mathsf{OK}}}(\mathcal B_{\mathsf{KDF}})
      \right)
    + \frac q2\Adv{\mathsf{hide}}{\mathsf{Auth}}(\mathcal B_{\mathsf{Auth}}).
\end{gathered}`

* $`\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}` and $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` are the
  {bpref "scka_security"}[SCKA indistinguishability and security advantages]; the extra
  $`q\varepsilon` in the bound on $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` bounds the probability
  that a correctness assertion fails.
* $`\Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}` is the IND-CPA distinguishing advantage
  against $`\Gamma`.
* $`\Adv{\textsf{prf}}{\mathsf{KDF}_{\mathsf{OK}}}` is the {bpref "prf"}[PRF advantage] of a
  one-query adversary: $`\mathcal B_{\mathsf{KDF}}` chooses an epoch $`e` and distinguishes
  $`\mathsf{KDF}_{\mathsf{OK}}(u,e)`, for a uniform $`u\in K`, from a uniform element of $`E`.
* $`\Adv{\mathsf{hide}}{\mathsf{Auth}}` is the
  {bpref "ratcheted_authenticator_key_hiding"}[authenticator key-hiding advantage] for initial keys
  drawn by $`\Init\text{-}\KeyGen`.

:::leanPillCaption "indistinguishability"
:::

```anchor indistinguishability (project := ".") (module := SecureMessaging.SCKA.SPQR.Security)
theorem indistinguishability (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
```

:::leanPillCaption "security"
:::

```anchor security (project := ".") (module := SecureMessaging.SCKA.SPQR.Security)
theorem security (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] [SampleableType P.K] [SampleableType P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac) (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := scheme P auth sampleInitKey
    let V := vuln P AuthState
    let 𝓑_KEM := kemReduction auth sampleInitKey adv q
    let 𝓑_KDF := kdfReduction auth sampleInitKey adv q
    let 𝓑_Auth := authReduction auth sampleInitKey adv q
    let ε := (P.det.toKEM.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
```

:::leanPillCaption "failed assertions bound"
:::

```anchor SPQR_correctness_failure_le_security (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Ideal)
theorem correctness_failure_le_security (b : Bool) (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) (ik : InitKey) :
    Pr{let res ← (simulateQ (SCKAScheme.sckaSecurityImpl b (vuln P AuthState)
        (vuln P AuthState) (scheme P auth sampleInitKey)) adv).run
        (initState auth ik)}[res.2.correct = false] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
```

:::leanPillCaption "kemReduction ($`\\mathcal B_{\\mathsf{KEM}}`)"
:::

```anchor kemReduction (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions)
def kemReduction : P.det.toKEM.IND_CPA_Adversary where
  State := Step P InitKey × P.PK
  preChallenge pk := do
    let s ← sampleStep sampleInitKey q
    pure (s, pk)
  postChallenge st c k := stepOutput auth sampleInitKey adv st.1 st.2 c (P.kdfOK k st.1.epoch)
```

:::leanPillCaption "kdfReduction ($`\\mathcal B_{\\mathsf{KDF}}`)"
:::

```anchor kdfReduction (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions)
def kdfReduction : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  PRFScheme.oneQuery
    (do
      let s ← sampleStep sampleInitKey q
      let (pk, _) ← P.det.toKEM.keygen
      let (c, _) ← P.det.toKEM.encaps pk
      pure (s.epoch, (s, pk, c)))
    fun st y => stepOutput auth sampleInitKey adv st.1 st.2.1 st.2.2 y
```

:::leanPillCaption "authReduction ($`\\mathcal B_{\\mathsf{Auth}}`)"
:::

```anchor authReduction (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions)
def authReduction : RatchetedAuthenticator.AuthHideAdversary P.EpochKey AuthState P.det.PKheader
    (P.det.C₁ × P.det.C₂) P.Mac where
  State := Context P InitKey × P.PK × P.C
  context := do
    let ctx ← sampleContext sampleInitKey q
    let (pk, _) ← P.det.toKEM.keygen
    let (c, _) ← P.det.toKEM.encaps pk
    pure (ctx.e - 1, (ctx, pk, c))
  guess st y :=
    simRunQ auth adv st.1.e st.1.d st.1.ik st.2.1 (P.det.splitC st.2.2).1 (P.det.splitC st.2.2).2 y
```
::::

*References:*

- {Informal.citet SPQR}[]
- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SCKA25}[]
