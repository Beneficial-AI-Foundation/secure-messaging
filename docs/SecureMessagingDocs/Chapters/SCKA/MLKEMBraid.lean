import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.SPQRStates
import SecureMessagingDocs.Visuals.SPQRVulnerableEpochs
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.MLKEMBraid.Basic
import SecureMessaging.SCKA.MLKEMBraid.Construction
import SecureMessaging.SCKA.MLKEMBraid.Correctness
import SecureMessaging.SCKA.MLKEMBraid.Instances
import SecureMessaging.SCKA.MLKEMBraid.Security
import SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth

/-! # Blueprint chapter: ML-KEM Braid -/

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

#doc (Manual) "ML-KEM Braid" =>

:::group "cka_protocols_mlkem_braid"
ML-KEM Braid ({Informal.citet MLKEM_Braid}[]).
:::

:::defTitle "mlkem_braid_protocol_parameters" "ML-KEM Braid parameters"
:::

::::definition "mlkem_braid_protocol_parameters" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.Parameters") (uses := "incremental_kem_scheme, erasure_code_payload, erasure_code_streaming")
Adapted from {Informal.citet MLKEM_Braid}[], Section 2.2.

An *ML-KEM Braid parameter set* $`P` consists of

- an {bpref "incremental_kem_scheme"}[incremental KEM] $`\Gamma`:
  - a shared-key space $`K`;
  - public keys $`\mathsf{pk}=(\mathsf{hdr},\mathsf{ek})` with header $`\mathsf{hdr}\in H` and
    vector $`\mathsf{ek}\in V` such that $`\mathsf{Valid}(\mathsf{hdr},\mathsf{ek})`;
  - ciphertexts $`(\mathsf{ct}_1,\mathsf{ct}_2)\in C_1\times C_2`;
  - algorithms $`\mathsf{KeyGen}`, $`\mathsf{Encaps}_1`, $`\mathsf{Encaps}_2`, $`\mathsf{Decaps}`,
    with $`\mathsf{Encaps}_2` and $`\mathsf{Decaps}` deterministic;
- an epoch-key space $`E` and an epoch-key derivation
  $`\mathsf{KDF}_{\mathsf{OK}}:K\times\mathbb N\to E`;
- a tag space $`T`; and
- a symbol alphabet $`\Sigma` and four {bpref "erasure_code_payload"}[erasure codes] over
  $`\Sigma`, one for each stream $`X\in\{\mathsf{hdr},\mathsf{ek},\mathsf{ct}_1,\mathsf{ct}_2\}`:
  - their payloads are $`H\times T`, $`V`, $`C_1` and $`C_2\times T` respectively;
  - each has the encoder algorithms $`\mathsf{Enc}_X` and $`\mathsf{Next}`, and a
    {bpref "erasure_code_streaming"}[stream decoder] with algorithms $`\mathsf{Empty}_X`,
    $`\mathsf{Add}` and $`\mathsf{Decode}`.

$`\mathsf{Encaps}_1` needs only the header to produce $`\mathsf{ct}_1` and the shared key.
$`\mathsf{Encaps}_2` also needs the vector to produce $`\mathsf{ct}_2`.

:::leanPillCaption "Parameters"
:::

```anchor Braid_Parameters (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
structure Parameters (m : Type → Type u) [Monad m] where
  /-- KEM shared secret. -/
  K : Type
  /-- Encapsulation key. -/
  PK : Type
  /-- Decapsulation key. -/
  SK : Type
  /-- Ciphertext. -/
  C : Type
  /-- The key-encapsulation mechanism. -/
  kem : KEMScheme m K PK SK C
  /-- The incremental KEM structure. -/
  inc : kem.IncrementalStructure
  /-- Pure decapsulation agreeing with `kem.decaps`. -/
  hDet : kem.DeterministicDecaps
  /-- Pure second-stage encapsulation agreeing with `inc.encaps2`. -/
  hEnc2 : inc.DeterministicEncaps2
  /-- Epoch key output by `KDF_OK`. -/
  EpochKey : Type
  /-- MAC tag. -/
  Mac : Type
  /-- Erasure-code symbol alphabet, shared by the four streams. -/
  Sym : Type
  /-- `KDF_OK(shared_secret, epoch)`. -/
  kdfOK : K → ℕ → EpochKey
  /-- Header stream, recovering `header ‖ mac`. -/
  ecpHdr : ErasureCodePayload (inc.PKheader × Mac) Sym
  /-- Encapsulation-key-vector stream. -/
  ecpEk : ErasureCodePayload inc.PKvector Sym
  /-- `ct₁` stream. -/
  ecpCt1 : ErasureCodePayload inc.C₁ Sym
  /-- `ct₂` stream, recovering `ct₂ ‖ mac`. -/
  ecpCt2 : ErasureCodePayload (inc.C₂ × Mac) Sym
  /-- Header-stream decoder. -/
  decHdr : StreamDecoder (inc.PKheader × Mac) Sym
  /-- Encapsulation-key-vector-stream decoder. -/
  decEk : StreamDecoder inc.PKvector Sym
  /-- `ct₁`-stream decoder. -/
  decCt1 : StreamDecoder inc.C₁ Sym
  /-- `ct₂`-stream decoder. -/
  decCt2 : StreamDecoder (inc.C₂ × Mac) Sym
```
::::

:::defTitle "mlkem_braid_spec" "ML-KEM Braid protocol"
:::

::::::::definition "mlkem_braid_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.scheme, Braid.State, Braid.State.epoch, Braid.State.holdsSecret, Braid.State.authUpdated, Braid.State.samplesRand, Braid.MessageType, Braid.Message, Braid.Message.wellFormed, Braid.initA, Braid.initB, Braid.SendResult, Braid.send, Braid.SendRand, Braid.sendRleak, Braid.send_eq_map_sendRleak, Braid.map_snd_sendRleak, Braid.Failure, Braid.RecvResult, Braid.receive, Braid.recvSCKA, MLKEMBraid.mlkemBraidParameters, MLKEMBraid.mlkemBraidScheme") (tags := "gh-271") (uses := "mlkem_braid_protocol_parameters, ratcheted_authenticator, scka_scheme, incremental_kem_rand_leak, erasure_code_streaming, incremental_kem_from_ml_kem_spec, ml_kem_scheme, set_decoder")
Assume given:

- An {bpref "mlkem_braid_protocol_parameters"}[ML-KEM Braid parameter set] $`P`.
- A {bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}` with
  initial keys in $`\mathcal I_{\mathsf{CKA}}`, state space $`\mathcal S_{\mathsf{Auth}}`, epoch
  keys in $`E`, and tags in $`T`.
- {bpref "incremental_kem_rand_leak"}[Randomness leakage] for $`\Gamma`: variants
  $`\mathsf{KeyGen}\text{-}\mathsf{rleak}` and $`\mathsf{Encaps}_1\text{-}\mathsf{rleak}` that
  also return their coins $`r_K` and $`r_1`.
- :::cellAnchor "braid-init-keygen"
  An initial-key sampler $`\Init\text{-}\KeyGen` that returns a shared initial key
  $`I_{\mathsf{CKA}}\in\mathcal I_{\mathsf{CKA}}`.
  :::

The *ML-KEM Braid protocol* $`\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] of {Informal.citet MLKEM_Braid}[], Sections 2.3–2.6,
defined by the party states, messages, and algorithms below.

:::::::cellAnchor "braid-states"
*Party states.*
Let $`\mathsf{st}` denote a party state. Of the fields below, the first two occur in every state.
The diagram shows which additional fields each state stores.

- $`\mathsf{ep}\in\mathbb{N}` — current epoch number
- $`\mathsf{auth}\in\mathcal S_{\mathsf{Auth}}` —
  {bpref "ratcheted_authenticator"}[authenticator] state
  (written $`\mathsf{auth}'` after the update with the epoch key)
- $`\mathsf{sk}` — decapsulation key for the public key $`\mathsf{pk}=(\mathsf{hdr},\mathsf{ek})`
- $`\mathsf{hdr}\in H` — header of $`\mathsf{pk}`
- $`\mathsf{ek}\in V` — vector of $`\mathsf{pk}`
- $`\mathsf{ct}_1\in C_1` — first component of the KEM ciphertext $`(\mathsf{ct}_1,\mathsf{ct}_2)`
- $`\mathsf{encapsSt}` — state passed from $`\mathsf{Encaps}_1` to $`\mathsf{Encaps}_2`
- $`\mathsf{enc}_X`, $`\mathsf{dec}_X` — encoder and decoder states of the stream
  $`X\in\{\mathsf{hdr},\mathsf{ek},\mathsf{ct}_1,\mathsf{ct}_2\}`

::::::gameGrid
:::::gameCell "\\textsf{Party states, message diagram and security predicates for one epoch}" (kind := "game") (tag := "braid-state-predicates") (state := "\\protocolDiff{\\textsf{Differs from SPQR}}")
*Message diagram.*
The parties A and B alternate two roles: in each epoch one is the _encapsulation-key sender_ and
the other the _ciphertext sender_.
Messages are shown above the arrows and their chunks below. The ciphertext sender obtains a KEM
key $`k` from $`\mathsf{Encaps}_1(\mathsf{hdr})`, and the encapsulation-key sender from
$`\mathsf{Decaps}(\mathsf{sk},(\mathsf{ct}_1,\mathsf{ct}_2))`. Each party outputs
$`\mathsf{epochKey} = \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep})` and updates $`\mathsf{auth}` to
$`\mathsf{auth}' = \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey})`.

::::cellAnchor "braid-key-agreement"
:::braidKeyAgreement
:::
::::

:::leanPillCaption "State"
:::

```anchor Braid_State (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
inductive State (P : Parameters m) (AuthState : Type) where
  /-- "KeysUnsampled": no additional state. -/
  | keysUnsampled (epoch : ℕ) (auth : AuthState)
  /-- "KeysSampled": `sk`, `ek_vector`, `header_encoder`. -/
  | keysSampled (epoch : ℕ) (auth : AuthState) (sk : P.SK) (ekVector : P.inc.PKvector)
      (headerEncoder : EncoderState (P.inc.PKheader × P.Mac) P.Sym)
  /-- "HeaderSent": `sk`, `ct1_decoder`, `ek_encoder`. -/
  | headerSent (epoch : ℕ) (auth : AuthState) (sk : P.SK)
      (ct1Decoder : P.decCt1.D)
      (ekEncoder : EncoderState P.inc.PKvector P.Sym)
  /-- "Ct1Received": `sk`, `ct1`, `ek_encoder`. -/
  | ct1Received (epoch : ℕ) (auth : AuthState) (sk : P.SK) (ct1 : P.inc.C₁)
      (ekEncoder : EncoderState P.inc.PKvector P.Sym)
  /-- "EkSentCt1Received": `sk`, `ct1`, `ct2_decoder`. -/
  | ekSentCt1Received (epoch : ℕ) (auth : AuthState) (sk : P.SK) (ct1 : P.inc.C₁)
      (ct2Decoder : P.decCt2.D)
  /-- "NoHeaderReceived": `header_decoder`. -/
  | noHeaderReceived (epoch : ℕ) (auth : AuthState)
      (headerDecoder : P.decHdr.D)
  /-- "HeaderReceived": `header`, `ek_decoder`. -/
  | headerReceived (epoch : ℕ) (auth : AuthState) (header : P.inc.PKheader)
      (ekDecoder : P.decEk.D)
  /-- "Ct1Sampled": `header`, `encaps_state`, `ct1`, `ct1_encoder`, `ek_decoder`. -/
  | ct1Sampled (epoch : ℕ) (auth : AuthState) (header : P.inc.PKheader)
      (encapsState : P.inc.St) (ct1 : P.inc.C₁)
      (ct1Encoder : EncoderState P.inc.C₁ P.Sym)
      (ekDecoder : P.decEk.D)
  /-- "EkReceivedCt1Sampled": `encaps_state`, `ct1`, `header`, `ek_vector`,
  `ct1_encoder`. -/
  | ekReceivedCt1Sampled (epoch : ℕ) (auth : AuthState)
      (encapsState : P.inc.St) (ct1 : P.inc.C₁) (header : P.inc.PKheader)
      (ekVector : P.inc.PKvector) (ct1Encoder : EncoderState P.inc.C₁ P.Sym)
  /-- "Ct1Acknowledged": `header`, `encaps_state`, `ct1`, `ek_decoder`. -/
  | ct1Acknowledged (epoch : ℕ) (auth : AuthState) (header : P.inc.PKheader)
      (encapsState : P.inc.St) (ct1 : P.inc.C₁)
      (ekDecoder : P.decEk.D)
  /-- "Ct2Sampled": `ct2_encoder`. -/
  | ct2Sampled (epoch : ℕ) (auth : AuthState)
      (ct2Encoder : EncoderState (P.inc.C₂ × P.Mac) P.Sym)
```

:::leanPillCaption "State.epoch"
:::

```anchor Braid_State_epoch (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def State.epoch : State P AuthState → ℕ
  | .keysUnsampled e .. => e
  | .keysSampled e .. => e
  | .headerSent e .. => e
  | .ct1Received e .. => e
  | .ekSentCt1Received e .. => e
  | .noHeaderReceived e .. => e
  | .headerReceived e .. => e
  | .ct1Sampled e .. => e
  | .ekReceivedCt1Sampled e .. => e
  | .ct1Acknowledged e .. => e
  | .ct2Sampled e .. => e
```

*Security predicates.*
We define three predicates on a party state $`\mathsf{st}`. Beneath each state name, the
{cellref "braid-key-agreement"}[diagram] lists the predicates that hold in that state.

:::leanPillCaption "holdsSecret"
:::

```anchor Braid_holdsSecret (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.holdsSecret : State P AuthState → Bool
  | .keysSampled .. | .headerSent .. | .ct1Received .. | .ekSentCt1Received ..
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. => true
  | _ => false
```

$`\textcolor{rebeccapurple}{\mathsf{holdsSecret}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
decapsulation key $`\textcolor{rebeccapurple}{\mathsf{sk}}` or the first-stage encapsulation state
$`\textcolor{rebeccapurple}{\mathsf{encapsSt}}` of its epoch.

:::leanPillCaption "authUpdated"
:::

```anchor Braid_authUpdated (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.authUpdated : State P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
```

$`\textcolor{rebeccapurple}{\mathsf{authUpdated}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
authenticator state $`\textcolor{rebeccapurple}{\mathsf{auth}'}`, already updated with the epoch key
of its epoch.

:::leanPillCaption "samplesRand"
:::

```anchor Braid_samplesRand (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.samplesRand : State P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
```

$`\textcolor{rebeccapurple}{\mathsf{samplesRand}}(\mathsf{st})` holds iff a send from state
$`\mathsf{st}` draws fresh coins for $`\textcolor{rebeccapurple}{\mathsf{KeyGen}}` or
$`\textcolor{rebeccapurple}{\mathsf{Encaps}_1}`.

:::leanCompare "Messages" (left := "MessageType") (right := "Message")
```anchor Braid_MessageType (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
inductive MessageType where
  /-- `None`: no payload. -/
  | none
  /-- `Hdr`: header-stream chunk. -/
  | hdr
  /-- `Ek`: encapsulation-key-vector chunk. -/
  | ek
  /-- `EkCt1Ack`: encapsulation-key chunk, and the sender has all of `ct₁`. -/
  | ekCt1Ack
  /-- `Ct1Ack`: the sender has all of `ct₁`, no payload. No transition sends or consumes
  it. -/
  | ct1Ack
  /-- `Ct1`: `ct₁`-stream chunk. -/
  | ct1
  /-- `Ct2`: `ct₂`-stream chunk. -/
  | ct2
```

```anchor Braid_Message (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
structure Message (Sym : Type) where
  /-- `epoch`: the epoch being negotiated. -/
  epoch : ℕ
  /-- `type`: which stream, acknowledgment, or empty message this is. -/
  type : MessageType
  /-- `data`: the indexed erasure-code chunk, if any. -/
  data : Option (ℕ × Sym)
```
:::
:::::
::::::
:::::::

::::::gameGrid
:::::gameCell "\\textsf{Transitions of one party}" (kind := "game") (tag := "braid-transition-diagram") (state := "\\protocolDiff{\\textsf{Differs from SPQR}}")
The diagram follows one party across two epochs. Orange arrows mark the sends from states
satisfying $`\mathsf{samplesRand}`. If $`\mathsf{ct}_1` is acknowledged and $`\mathsf{ek}` validated
at once, the ciphertext sender moves directly from state 8 to state 10.

:::braidStates
:::

{cellref "spqr-transition-diagram"}[SPQR transitions]
:::::
::::::

::::::gameGrid
:::::gameCell "\\InitA(I_{\\mathsf{CKA}})" (kind := "compact") (tag := "braid-init-a") (state := "\\textsf{A, encapsulation-key sender in epoch 1}")
$`\begin{array}{l}
\mathsf{auth} \gets \mathsf{Auth.Init}(I_{\mathsf{CKA}}, 1) \\
\Return \mathsf{KeysUnsampled}(1, \mathsf{auth})
\end{array}`

:::leanPillCaption "initA"
:::

```anchor Braid_initA (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState :=
  .keysUnsampled 1 (auth.init ik 1)
```
:::::

:::::gameCell "\\InitB(I_{\\mathsf{CKA}})" (kind := "compact") (tag := "braid-init-b") (state := "\\textsf{B, ciphertext sender in epoch 1}")
$`\begin{array}{l}
\mathsf{auth} \gets \mathsf{Auth.Init}(I_{\mathsf{CKA}}, 1) \\
\Return \mathsf{NoHeaderReceived}(1, \mathsf{auth}, \mathsf{Empty}_{\mathsf{hdr}})
\end{array}`

:::leanPillCaption "initB"
:::

```anchor Braid_initB (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initB (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState :=
  .noHeaderReceived 1 (auth.init ik 1) P.decHdr.empty
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Send}(\\mathsf{st})" (kind := "game") (tag := "braid-send") (state := "\\protocolDiff{\\textsf{Differs from SPQR}}")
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
    \quad \mathsf{st}' \gets \mathsf{KeysSampled}(\mathsf{core},\mathsf{encoder}) \pcomment{(1)} \\
    \quad p \gets \mathsf{Hdr}(\chunk) \\[0.6em]

  \pcommentline{\text{first send after the header was verified:}} \\
  \pcommentline{\text{encapsulate, output the epoch key, and start streaming }\mathsf{ct}_1} \\
  \pelse\ \pif\ \mathsf{st} = \mathsf{HeaderReceived}(
    \mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{decoder})\ \pthen \\
    \quad (\mathsf{core},\mathsf{ct}_1,\mathsf{out})
      \gets \mathsf{SendCt1}(\mathsf{ep},\mathsf{auth},\mathsf{hdr}) \\
    \quad (\chunk,\mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}_{\mathsf{ct}_1}(\mathsf{ct}_1)) \\
    \quad \mathsf{st}' \gets \mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \pcomment{(7)} \\
    \quad p \gets \mathsf{Ct1}(\chunk) \\[0.6em]

  \pcommentline{\text{a stream is in progress: emit its next chunk}} \\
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

  \pcommentline{\mathsf{ek}\text{ got through: nothing more to send}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkSentCt1Received}(\ldots)\ \pthen\
    p\gets\protocolDiff{\mathsf{None}} \\[0.6em]

  \pcommentline{
    \text{waiting for the header, or for }
    \mathsf{ek}\text{ once }\mathsf{ct}_1\text{ is acknowledged}} \\
  \pelse\ p \gets \mathsf{None} \\[0.6em]

  \Return (\mathsf{out},(\mathsf{ep},p),\mathsf{ep}-1,\mathsf{st}')
\end{array}`

[Transition numbers from Signal §2.5](https://signal.org/docs/specifications/mlkembraid/) · {cellref "spqr-send"}[SPQR Send]

:::leanPillCaption "send"
:::

```anchor Braid_send (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) : m (SendResult P AuthState) :=
  match st with
  | .keysUnsampled e a => do
      -- Figure 1, edge 1: sample the keys and start streaming the authenticated header.
      let (pk, sk) ← P.kem.keygen
      let hdr := P.inc.toHeader pk
      let vec := P.inc.toVector pk
      let tag := auth.macHeader a e hdr
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure { msg := { epoch := e, type := .hdr, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .keysSampled e a sk vec enc }
  | .keysSampled e a sk ekVector headerEncoder =>
      let (chunk, enc) := headerEncoder.nextChunk
      pure { msg := { epoch := e, type := .hdr, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .keysSampled e a sk ekVector enc }
  | .headerSent e a sk ct1Decoder ekEncoder =>
      let (chunk, enc) := ekEncoder.nextChunk
      pure { msg := { epoch := e, type := .ek, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .headerSent e a sk ct1Decoder enc }
  | .ct1Received e a sk ct1 ekEncoder =>
      let (chunk, enc) := ekEncoder.nextChunk
      pure { msg := { epoch := e, type := .ekCt1Ack, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .ct1Received e a sk ct1 enc }
  | .ekSentCt1Received e .. =>
      pure { msg := { epoch := e, type := .none, data := none },
             sendingEpoch := e - 1, outputKey := none, state := st }
  | .noHeaderReceived e .. =>
      pure { msg := { epoch := e, type := .none, data := none },
             sendingEpoch := e - 1, outputKey := none, state := st }
  | .headerReceived e a hdr ekDecoder => do
      -- Figure 1, edge 7: `Encaps1`, `KDF_OK`, `Update`, and the first chunk of `ct₁`.
      let (encapsState, ct1, k) ← P.inc.encaps1 hdr
      let ik := P.kdfOK k e
      let (chunk, enc) := (EncoderState.init P.ecpCt1 ct1).nextChunk
      pure { msg := { epoch := e, type := .ct1, data := some chunk },
             sendingEpoch := e - 1, outputKey := some (e, ik),
             state := .ct1Sampled e (auth.update a e ik) hdr encapsState ct1 enc ekDecoder }
  | .ct1Sampled e a hdr encapsState ct1 ct1Encoder ekDecoder =>
      let (chunk, enc) := ct1Encoder.nextChunk
      pure { msg := { epoch := e, type := .ct1, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .ct1Sampled e a hdr encapsState ct1 enc ekDecoder }
  | .ekReceivedCt1Sampled e a encapsState ct1 hdr ekVector ct1Encoder =>
      let (chunk, enc) := ct1Encoder.nextChunk
      pure { msg := { epoch := e, type := .ct1, data := some chunk },
             sendingEpoch := e - 1, outputKey := none,
             state := .ekReceivedCt1Sampled e a encapsState ct1 hdr ekVector enc }
  | .ct1Acknowledged e .. =>
      pure { msg := { epoch := e, type := .none, data := none },
             sendingEpoch := e - 1, outputKey := none, state := st }
  | .ct2Sampled e a ct2Encoder =>
      let (chunk, enc) := ct2Encoder.nextChunk
      pure { msg := { epoch := e, type := .ct2, data := some chunk },
             sendingEpoch := e - 1, outputKey := none, state := .ct2Sampled e a enc }
```

:::leanPillCaption "SendResult"
:::

```anchor Braid_SendResult (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
structure SendResult (P : Parameters m) (AuthState : Type) where
  /-- `msg`: the message sent. -/
  msg : Message P.Sym
  /-- `sending_epoch`: the latest epoch the other party is guaranteed to know on receipt
  of `msg`. -/
  sendingEpoch : ℕ
  /-- `output_key`: the epoch and epoch key derived by this send, if any. -/
  outputKey : Option (ℕ × P.EpochKey)
  /-- The state after the send. -/
  state : State P AuthState
```
:::::

:::::gameCell "\\textsf{Send helpers}" (kind := "compact") (tag := "braid-send-helpers")
$`\begin{array}{l}
\mathsf{SendHeader}(\mathsf{ep},\mathsf{auth}) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
(\mathsf{pk},\mathsf{sk}) \gets \mathsf{KeyGen}() \\
(\mathsf{hdr},\mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr}) \\
\Return ((\mathsf{ep},\mathsf{auth},\mathsf{ek},\mathsf{sk}), \\
    \qquad (\mathsf{hdr},\mathsf{tag}))
\end{array}`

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
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Rec}(\\mathsf{st}, (t, p))" (kind := "game") (tag := "braid-receive") (state := "\\protocolDiff{\\textsf{Differs from SPQR}}")
$`\begin{array}{l}
  \mathsf{ep} \gets \mathsf{st}.\mathsf{epoch} \\
  \mathsf{out} \gets (\bot,\bot) \qquad \mathsf{st}' \gets \mathsf{st} \\
  \pcommentline{\text{Section 2.5 reports }\mathsf{ep}-1\text{, equal to }t-1
    \text{ unless ignored.}} \\
  \mathsf{ignore} \gets (\mathsf{out},t-1,\mathsf{st}) \\
  \pif\ \neg\mathsf{WellFormed}(p)\ \pthen\ \Return \mathsf{ignore} \\
  \pif\ t<\mathsf{ep}\ \pthen\ \Return \mathsf{ignore}
    \pcomment{\text{earlier epoch: ignored}} \\[0.6em]

  \pcommentline{\text{later epoch: accepted only while }\mathsf{ct}_2\text{ is being streamed,}} \\
  \pcommentline{\text{otherwise ignored}} \\
  \pif\ t>\mathsf{ep}\ \pthen \\
    \quad \pif\ \mathsf{st}=\mathsf{Ct2Sampled}(\mathsf{ep},\mathsf{auth},\_)
      \ \wedge\ t=\mathsf{ep}+1\ \pthen \\
      \qquad \mathsf{core}\gets(t,\mathsf{auth}) \\
      \qquad \pcommentline{\text{enter epoch }t\text{ as encapsulation-key sender}} \\
      \qquad \Return (\mathsf{out},t-1,\mathsf{KeysUnsampled}(\mathsf{core})) \pcomment{(13)} \\
    \quad \pelse\ \protocolDiff{\Return \mathsf{ignore}} \\[0.6em]

  \pcommentline{\text{first }\mathsf{ct}_1\text{ chunk while streaming the header:}} \\
  \pcommentline{\text{the header got through, so release }\mathsf{ek}} \\
  \pif\ \mathsf{st}=\mathsf{KeysSampled}(\mathsf{ep},\mathsf{auth},\mathsf{ek},\mathsf{sk},\_) \\
    \qquad \wedge\ p=\mathsf{Ct1}(\chunk)\ \pthen \\
    \quad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_1},\chunk) \\
    \quad \mathsf{encoder} \gets \mathsf{Enc}_{\mathsf{ek}}(\mathsf{ek}) \\
    \quad \mathsf{st}' \gets \mathsf{HeaderSent}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{encoder},\mathsf{decoder}) \pcomment{(2)} \\[0.6em]

  \pcommentline{
    \mathsf{ct}_1\text{ chunk while streaming }\mathsf{ek}
    \text{: collect }\mathsf{ct}_1\text{; once decoded, store it}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{HeaderSent}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ct1}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ct}_1\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ct}_1=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{st}'\gets
      \mathsf{Ct1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{encoder}) \pcomment{(3)} \\[0.6em]

  \pcommentline{
    \text{first }\mathsf{ct}_2\text{ chunk: }\mathsf{ek}
    \text{ got through, so start collecting }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\_) \\
    \qquad \wedge\ p=\mathsf{Ct2}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}\gets\mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_2},\chunk) \\
    \quad \mathsf{st}'\gets
      \mathsf{EkSentCt1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{decoder}) \pcomment{(4)} \\[0.6em]

  \pcommentline{
    \mathsf{ct}_2\text{ chunk: once decoded, decapsulate, output the epoch key,}} \\
  \pcommentline{\text{and enter the next epoch as ciphertext sender}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkSentCt1Received}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ct2}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{data}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{data}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ (\mathsf{auth}',\mathsf{out})\gets
      \mathsf{RecvCt2}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,\mathsf{data}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{NoHeaderReceived}(
          \mathsf{ep}+1,\mathsf{auth}',\mathsf{Empty}_{\mathsf{hdr}}) \pcomment{(5)} \\[0.6em]

  \pcommentline{\text{header chunk: once decoded, verify the header tag}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{NoHeaderReceived}(\mathsf{ep},\mathsf{auth},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Hdr}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{data}\gets\mathsf{Decode}(\mathsf{decoder}') \\
    \quad \pif\ \mathsf{data}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{hdr}\gets\mathsf{RecvHeader}(\mathsf{ep},\mathsf{auth},\mathsf{data}) \\
      \qquad \ \mathsf{st}'\gets
        \mathsf{HeaderReceived}(\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{Empty}_{\mathsf{ek}}) \pcomment{(6)} \\[0.6em]

  \pcommentline{\text{In the remaining cases, }
    \mathsf{core}=(\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1).} \\
  \pcommentline{
    \mathsf{ek}\text{ chunk while streaming }\mathsf{ct}_1
    \text{: once decoded, validate }\mathsf{ek}} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{Ek}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{RecvEk}(\mathsf{hdr},\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ \mathsf{st}'\gets\mathsf{EkReceivedCt1Sampled}(\mathsf{core},\mathsf{ek},\mathsf{encoder}) \pcomment{(10)} \\[0.6em]

  \pcommentline{
    \mathsf{ek}\text{ chunk acknowledging }\mathsf{ct}_1
    \text{: stop streaming }\mathsf{ct}_1\text{;}} \\
  \pcommentline{
    \text{once }\mathsf{ek}\text{ is decoded, validate it and compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Sampled}(\mathsf{core},\mathsf{encoder},\mathsf{decoder}) \\
    \qquad \wedge\ p=\mathsf{EkCt1Ack}(\chunk)\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{RecvEk}(\mathsf{hdr},\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{Ct1Acknowledged}(\mathsf{core},\mathsf{decoder}') \pcomment{(8)} \\
    \quad \pelse\ (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets
        \mathsf{SendCt2}(\mathsf{core},\mathsf{ek}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
        \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \pcomment{(9)} \\[0.6em]

  \pcommentline{
    \mathsf{ct}_1\text{ acknowledged after }\mathsf{ek}
    \text{ was validated: compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{EkReceivedCt1Sampled}(\mathsf{core},\mathsf{ek},\_) \\
    \qquad \wedge\ \protocolDiff{p=\mathsf{EkCt1Ack}(\_)}\ \pthen \\
    \quad (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets
        \mathsf{SendCt2}(\mathsf{core},\mathsf{ek}) \\
    \quad \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
        \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \pcomment{(12)} \\[0.6em]

  \pcommentline{\mathsf{ek}\text{ chunk after }\mathsf{ct}_1\text{ was acknowledged:}} \\
  \pcommentline{\text{once decoded, validate }\mathsf{ek}\text{ and compute }\mathsf{ct}_2} \\
  \pelse\ \pif\ \mathsf{st}=\mathsf{Ct1Acknowledged}(\mathsf{core},\mathsf{decoder}) \\
    \qquad \wedge\ \protocolDiff{p=\mathsf{EkCt1Ack}(\chunk)}\ \pthen \\
    \quad \mathsf{decoder}'\gets\mathsf{Add}(\mathsf{decoder},\chunk) \\
    \quad \mathsf{ek}\gets\mathsf{RecvEk}(\mathsf{hdr},\mathsf{decoder}') \\
    \quad \pif\ \mathsf{ek}=\bot\ \pthen\
      \mathsf{st}'\gets\mathsf{st}[\mathsf{decoder}\mapsto\mathsf{decoder}'] \\
    \quad \pelse\ (\mathsf{core}',(\mathsf{ct}_2,\mathsf{tag}))\gets
        \mathsf{SendCt2}(\mathsf{core},\mathsf{ek}) \\
      \qquad \ \mathsf{st}'\gets\mathsf{Ct2Sampled}(\mathsf{core}',
        \mathsf{Enc}_{\mathsf{ct}_2}(\mathsf{ct}_2,\mathsf{tag})) \pcomment{(11)} \\[0.6em]

  \pelse\ \Return \mathsf{ignore} \\
  \Return (\mathsf{out},t-1,\mathsf{st}')
\end{array}`

[Transition numbers from Signal §2.5](https://signal.org/docs/specifications/mlkembraid/) · {cellref "spqr-receive"}[SPQR Receive]

:::leanPillCaption "receive"
:::

```anchor Braid_receive (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def receive (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Except Failure (RecvResult P AuthState) :=
  let ignore : Except Failure (RecvResult P AuthState) :=
    .ok { receivingEpoch := st.epoch - 1, outputKey := none, state := st }
  if !msg.wellFormed then
    ignore
  else
    match st with
    | .keysUnsampled .. => ignore
    | .keysSampled e a sk ekVector _ =>
        match msg.type, msg.data with
        | .ct1, some chunk =>
            if msg.epoch = e then
              -- Figure 1, edge 2: store the first `ct₁` chunk without checking
              -- completeness, then start streaming `ek_vector`.
              .ok { receivingEpoch := e - 1, outputKey := none,
                    state := .headerSent e a sk (P.decCt1.addChunk P.decCt1.empty chunk)
                      (EncoderState.init P.ecpEk ekVector) }
            else ignore
        | _, _ => ignore
    | .headerSent e a sk ct1Decoder ekEncoder =>
        match msg.type, msg.data with
        | .ct1, some chunk =>
            if msg.epoch = e then
              let dec := P.decCt1.addChunk ct1Decoder chunk
              match P.decCt1.decodedPayload dec with
              | some ct1 =>
                  -- Figure 1, edge 3: `ct₁` decoding completes.
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .ct1Received e a sk ct1 ekEncoder }
              | none =>
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .headerSent e a sk dec ekEncoder }
            else ignore
        | _, _ => ignore
    | .ct1Received e a sk ct1 _ =>
        match msg.type, msg.data with
        | .ct2, some chunk =>
            if msg.epoch = e then
              -- Figure 1, edge 4: store the first `ct₂` chunk without a completeness check.
              .ok { receivingEpoch := e - 1, outputKey := none,
                    state := .ekSentCt1Received e a sk ct1
                      (P.decCt2.addChunk P.decCt2.empty chunk) }
            else ignore
        | _, _ => ignore
    | .ekSentCt1Received e a sk ct1 ct2Decoder =>
        match msg.type, msg.data with
        | .ct2, some chunk =>
            if msg.epoch = e then
              let dec := P.decCt2.addChunk ct2Decoder chunk
              match P.decCt2.decodedPayload dec with
              | some (ct2, tag) =>
                  match P.hDet.decapsDet sk (P.inc.splitC.symm (ct1, ct2)) with
                  | none => .error .decapsReject
                  | some k =>
                      let ik := P.kdfOK k e
                      let auth' := auth.update a e ik
                      if auth.verifyCiphertext auth' e (ct1, ct2) tag then
                        -- Figure 1, edge 5: output the key for the entry epoch and advance.
                        .ok { receivingEpoch := e - 1, outputKey := some (e, ik),
                              state := .noHeaderReceived (e + 1) auth'
                                P.decHdr.empty }
                      else .error .ciphertextMac
              | none =>
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .ekSentCt1Received e a sk ct1 dec }
            else ignore
        | _, _ => ignore
    | .noHeaderReceived e a headerDecoder =>
        match msg.type, msg.data with
        | .hdr, some chunk =>
            if msg.epoch = e then
              let dec := P.decHdr.addChunk headerDecoder chunk
              match P.decHdr.decodedPayload dec with
              | some (hdr, tag) =>
                  if auth.verifyHeader a e hdr tag then
                    -- Figure 1, edge 6: authenticated header decoding completes.
                    .ok { receivingEpoch := e - 1, outputKey := none,
                          state := .headerReceived e a hdr P.decEk.empty }
                  else .error .headerMac
              | none =>
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .noHeaderReceived e a dec }
            else ignore
        | _, _ => ignore
    | .headerReceived .. => ignore
    | .ct1Sampled e a hdr encapsState ct1 ct1Encoder ekDecoder =>
        match msg.type, msg.data with
        | .ek, some chunk =>
            if msg.epoch = e then
              let dec := P.decEk.addChunk ekDecoder chunk
              match P.decEk.decodedPayload dec with
              | some ekVector =>
                  if P.inc.validPK hdr ekVector then
                    -- Figure 1, edge 10: vector decoding completes without acknowledgement.
                    .ok { receivingEpoch := e - 1, outputKey := none,
                          state := .ekReceivedCt1Sampled e a encapsState ct1 hdr
                            ekVector ct1Encoder }
                  else .error .ekIntegrity
              | none =>
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .ct1Sampled e a hdr encapsState ct1 ct1Encoder dec }
            else ignore
        | .ekCt1Ack, some chunk =>
            if msg.epoch = e then
              let dec := P.decEk.addChunk ekDecoder chunk
              match P.decEk.decodedPayload dec with
              | some ekVector =>
                  if P.inc.validPK hdr ekVector then
                    -- Figure 1, edge 9: run `Encaps2`, then stream the authenticated `ct₂`.
                    let ct2 := P.hEnc2.encaps2Det encapsState hdr ekVector
                    let tag := auth.macCiphertext a e (ct1, ct2)
                    .ok { receivingEpoch := e - 1, outputKey := none,
                          state := .ct2Sampled e a (EncoderState.init P.ecpCt2 (ct2, tag)) }
                  else .error .ekIntegrity
              | none =>
                  -- Figure 1, edge 8: acknowledgement precedes vector completion.
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .ct1Acknowledged e a hdr encapsState ct1 dec }
            else ignore
        | _, _ => ignore
    | .ekReceivedCt1Sampled e a encapsState ct1 hdr ekVector _ =>
        match msg.type, msg.data with
        | .ekCt1Ack, some _ =>
            if msg.epoch = e then
              -- Figure 1, edge 12: the guard reads no chunk, so the carried one is discarded.
              let ct2 := P.hEnc2.encaps2Det encapsState hdr ekVector
              let tag := auth.macCiphertext a e (ct1, ct2)
              .ok { receivingEpoch := e - 1, outputKey := none,
                    state := .ct2Sampled e a (EncoderState.init P.ecpCt2 (ct2, tag)) }
            else ignore
        | _, _ => ignore
    | .ct1Acknowledged e a hdr encapsState ct1 ekDecoder =>
        match msg.type, msg.data with
        | .ekCt1Ack, some chunk =>
            if msg.epoch = e then
              let dec := P.decEk.addChunk ekDecoder chunk
              match P.decEk.decodedPayload dec with
              | some ekVector =>
                  if P.inc.validPK hdr ekVector then
                    -- Figure 1, edge 11: vector decoding completes after acknowledgement.
                    let ct2 := P.hEnc2.encaps2Det encapsState hdr ekVector
                    let tag := auth.macCiphertext a e (ct1, ct2)
                    .ok { receivingEpoch := e - 1, outputKey := none,
                          state := .ct2Sampled e a (EncoderState.init P.ecpCt2 (ct2, tag)) }
                  else .error .ekIntegrity
              | none =>
                  .ok { receivingEpoch := e - 1, outputKey := none,
                        state := .ct1Acknowledged e a hdr encapsState ct1 dec }
            else ignore
        | _, _ => ignore
    | .ct2Sampled e a _ =>
        if msg.epoch = e + 1 then
          -- Figure 1, edge 13: read the report from the post-transition state.
          .ok { receivingEpoch := e, outputKey := none, state := .keysUnsampled (e + 1) a }
        else ignore
```

:::leanPillCaption "RecvResult"
:::

```anchor Braid_RecvResult (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
structure RecvResult (P : Parameters m) (AuthState : Type) where
  /-- `receiving_epoch`: the `sending_epoch` the other party output when it produced the
  message. -/
  receivingEpoch : ℕ
  /-- `output_key`: the epoch and epoch key derived by this receive, if any. -/
  outputKey : Option (ℕ × P.EpochKey)
  /-- The state after the receive. -/
  state : State P AuthState
```

:::leanPillCaption "recvSCKA"
:::

```anchor Braid_recvSCKA (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def recvSCKA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × State P AuthState) :=
  match receive P auth st msg with
  | .error _ =>
      -- N.B. The Braid spec starts a new session after MAC verification fails.
      -- SCKA has no termination result. Here `none` refuses delivery and makes the
      -- correctness oracle reject the trace; it does not model renegotiation.
      none
  | .ok r =>
      -- N.B. For ignored off-epoch messages, this differs from literal §2.5.
      -- SCKA requires the receive epoch to match the message's recorded send epoch.
      -- Accepted transitions already report `msg.epoch - 1` under §2.5.
      some (r.outputKey, msg.epoch - 1, r.state)
```
:::::

:::::gameCell "\\textsf{Receive helpers}" (kind := "compact") (tag := "braid-receive-helpers")
$`\begin{array}{l}
\mathsf{WellFormed}(\mathsf{type},\mathsf{data}) \\
\hline
\Return (\mathsf{data}=\bot) \iff \\
\qquad \mathsf{type}\in\{\mathsf{None},\mathsf{Ct1Ack}\}
\end{array}`

:::leanPillCaption "Message.wellFormed"
:::

```anchor Braid_Message_wellFormed (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def Message.wellFormed (msg : Message Sym) : Bool :=
  match msg.type with
  | .none | .ct1Ack => msg.data.isNone
  | .hdr | .ek | .ekCt1Ack | .ct1 | .ct2 => msg.data.isSome
```

$`\begin{array}{l}
\mathsf{RecvCt2}(\mathsf{ep},\mathsf{auth},\mathsf{sk},\mathsf{ct}_1,(\mathsf{ct}_2,\mathsf{tag})) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
C \gets (\mathsf{ct}_1,\mathsf{ct}_2) \\
k \gets \mathsf{Decaps}(\mathsf{sk},C) \\
\req k\ne\bot \pcomment{\mathsf{decapsReject}} \\
\mathsf{epochKey}\gets \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep}) \\
\mathsf{auth}'\gets \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey}) \\
\pcommentline{\mathsf{ciphertextMac}\text{ on failure}} \\
\req \mathsf{Auth.Verify}_C(\mathsf{auth}',\mathsf{ep},C,\mathsf{tag}) \\
\Return (\mathsf{auth}',(\mathsf{ep},\mathsf{epochKey}))
\end{array}`

$`\begin{array}{l}
\mathsf{RecvHeader}(\mathsf{ep},\mathsf{auth},(\mathsf{hdr},\mathsf{tag})) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\pcommentline{\mathsf{headerMac}\text{ on failure}} \\
\req \mathsf{Auth.Verify}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr},\mathsf{tag}) \\
\Return \mathsf{hdr}
\end{array}`

$`\begin{array}{l}
\mathsf{RecvEk}(\mathsf{hdr},\mathsf{decoder}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
\mathsf{ek}\gets\mathsf{Decode}(\mathsf{decoder}) \\
\pif\ \mathsf{ek}=\bot\ \pthen\ \Return \bot \\
\pcommentline{\mathsf{ekIntegrity}\text{ on failure}} \\
\req \mathsf{Valid}(\mathsf{hdr},\mathsf{ek}) \\
\Return \mathsf{ek}
\end{array}`

$`\begin{array}{l}
\mathsf{SendCt2}(\mathsf{core},\mathsf{ek}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
(\mathsf{ep},\mathsf{auth},\mathsf{hdr},\mathsf{encapsSt},\mathsf{ct}_1)\gets\mathsf{core} \\
\mathsf{ct}_2\gets \mathsf{Encaps}_2(\mathsf{encapsSt},\mathsf{hdr},\mathsf{ek}) \\
\mathsf{tag}\gets \mathsf{Auth.Mac}_C(\mathsf{auth},\mathsf{ep},(\mathsf{ct}_1,\mathsf{ct}_2)) \\
\Return ((\mathsf{ep},\mathsf{auth}),(\mathsf{ct}_2,\mathsf{tag}))
\end{array}`

:::leanPillCaption "Failure"
:::

```anchor Braid_Failure (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
inductive Failure where
  /-- The received encapsulation-key vector fails `validPK`. -/
  | ekIntegrity
  /-- `VfyHdr` rejected the header tag. -/
  | headerMac
  /-- `VfyCt` rejected the ciphertext tag. -/
  | ciphertextMac
  /-- Deterministic decapsulation rejected the ciphertext. This cannot occur for ML-KEM. -/
  | decapsReject
```
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Send}\\text{-}\\mathsf{rleak}(\\mathsf{st})" (kind := "game") (tag := "braid-send-rleak")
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

```anchor Braid_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def sendRleak (P : Parameters m) (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    m (SendResult P AuthState × SendRand irl.KeygenRand irl.Encaps1Rand) :=
  match st with
  | .keysUnsampled e a => do
      let ((pk, sk), r) ← irl.keygenRleak
      let hdr := P.inc.toHeader pk
      let vec := P.inc.toVector pk
      let tag := auth.macHeader a e hdr
      let (chunk, enc) := (EncoderState.init P.ecpHdr (hdr, tag)).nextChunk
      pure ({ msg := { epoch := e, type := .hdr, data := some chunk },
              sendingEpoch := e - 1, outputKey := none,
              state := .keysSampled e a sk vec enc }, .keygen r)
  | .headerReceived e a hdr ekDecoder => do
      let ((encapsState, ct1, k), r) ← irl.encaps1Rleak hdr
      let ik := P.kdfOK k e
      let (chunk, enc) := (EncoderState.init P.ecpCt1 ct1).nextChunk
      pure ({ msg := { epoch := e, type := .ct1, data := some chunk },
              sendingEpoch := e - 1, outputKey := some (e, ik),
              state := .ct1Sampled e (auth.update a e ik) hdr encapsState ct1 enc ekDecoder },
            .encaps1 r)
  | st => (fun r => (r, .none)) <$> send P auth st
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
```anchor Braid_send_eq_map_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
theorem send_eq_map_sendRleak [LawfulMonad m] (P : Parameters m)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    send P auth st = Prod.fst <$> sendRleak P irl auth st
```

```anchor Braid_map_snd_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
theorem map_snd_sendRleak [LawfulMonad m] (P : Parameters m)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    Prod.snd <$> sendRleak P irl auth st =
      match st with
      | .keysUnsampled .. =>
          (fun out => SendRand.keygen out.2) <$> irl.keygenRleak
      | .headerReceived _ _ hdr _ =>
          (fun out => SendRand.encaps1 out.2) <$> irl.encaps1Rleak hdr
      | _ => pure .none
```
:::
:::::

:::::gameCell "\\textsf{Send-rleak helpers}" (kind := "compact") (tag := "braid-send-rleak-helpers")
$`\begin{array}{l}
\mathsf{SendHeader}\text{-}\mathsf{rleak}(\mathsf{ep},\mathsf{auth}) \\
\hline
\pcommentline{\text{as }\mathsf{SendHeader}\text{; boxed: the changes}} \\
\boxed{((\mathsf{pk},\mathsf{sk}),r_K)
  \gets \mathsf{KeyGen}\text{-}\mathsf{rleak}()} \\
(\mathsf{hdr},\mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth},\mathsf{ep},\mathsf{hdr}) \\
\Return (((\mathsf{ep},\mathsf{auth},\mathsf{ek},\mathsf{sk}), \\
    \qquad (\mathsf{hdr},\mathsf{tag})),\boxed{r_K})
\end{array}`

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
:::::
::::::

{cellref "braid-init-a"}[$`\InitA`] ·
{cellref "braid-init-b"}[$`\InitB`] ·
{cellref "braid-send"}[Send] ·
{cellref "braid-receive"}[Receive] ·
{cellref "braid-send-rleak"}[Send-rleak]

*SCKA scheme.* $`\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] with $`\mathcal I_{\mathsf{CKA}}` as initial-key space and $`E`
as derived-key space. Its algorithms are $`\Init\text{-}\KeyGen,\ \InitA,\ \InitB` and

$$`\begin{aligned}
\SendA &= \SendB = \Send, \\
\SendARLeak &= \SendBRLeak = \Send\text{-}\mathsf{rleak}, \\
\RecA &= \RecB = \mathsf{Rec}.
\end{aligned}`

:::leanPillCaption "SCKA scheme"
:::

```anchor Braid_scheme (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def scheme (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc) (sampleInitKey : m InitKey) :
    SCKAScheme m InitKey (State P AuthState) (State P AuthState)
      P.EpochKey (Message P.Sym) (SendRand irl.KeygenRand irl.Encaps1Rand)
    :=
  let sendSCKA (st : State P AuthState) := do
    let r ← send P auth st
    pure (some (r.outputKey, r.msg, r.sendingEpoch, r.state))
  let sendRleakSCKA (st : State P AuthState) := do
    let (r, rand) ← sendRleak P irl auth st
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

The concrete instance uses {bpref "incremental_kem_from_ml_kem_spec"}[incremental]
{bpref "ml_kem_scheme"}[ML-KEM] and four {bpref "set_decoder"}[set-based decoders].
The KDF, authenticator, payload formats and initial-key sampler remain parameters.
The concrete ML-KEM hash takes the vector before the seed ({Informal.citet FIPS203}[], Algorithm 13).
{Informal.citet MLKEM_Braid}[], Section 1.2.1, lists the seed first.

:::leanCompare "ML-KEM instance" (left := "mlkemBraidParameters") (right := "mlkemBraidScheme")
```anchor mlkemBraidParameters (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Instances)
def mlkemBraidParameters (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey Mac Sym : Type} [DecidableEq Sym] (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (ecpHdr : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).PKheader × Mac) Sym)
    (ecpEk : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).PKvector Sym)
    (ecpCt1 : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).C₁ Sym)
    (ecpCt2 : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).C₂ × Mac) Sym) : Braid.Parameters ProbComp where
  K := MLKEM.SharedSecret
  PK := MLKEM.EncapsulationKey (MLKEM.ParameterSet.params p)
    (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p))
  SK := MLKEM.DecapsulationKey (MLKEM.ParameterSet.params p)
    (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p))
  C := MLKEM.Ciphertext (MLKEM.ParameterSet.params p)
    (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p))
  kem := MLKEM.mlkemScheme p ring prims
  inc := MLKEM.mlkemIncremental p ring prims
  hDet := MLKEM.mlkemDeterministicDecaps p ring prims
  hEnc2 := MLKEM.mlkemDeterministicEncaps2 p ring prims
  EpochKey := EpochKey
  Mac := Mac
  Sym := Sym
  kdfOK := kdfOK
  ecpHdr := ecpHdr
  ecpEk := ecpEk
  ecpCt1 := ecpCt1
  ecpCt2 := ecpCt2
  decHdr := ErasureCodePayload.Streaming.setDecoder ecpHdr
  decEk := ErasureCodePayload.Streaming.setDecoder ecpEk
  decCt1 := ErasureCodePayload.Streaming.setDecoder ecpCt1
  decCt2 := ErasureCodePayload.Streaming.setDecoder ecpCt2
```

```anchor mlkemBraidScheme (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Instances)
def mlkemBraidScheme (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {InitKey AuthState EpochKey Mac Sym : Type} [DecidableEq Sym]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (ecpHdr : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).PKheader × Mac) Sym)
    (ecpEk : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).PKvector Sym)
    (ecpCt1 : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).C₁ Sym)
    (ecpCt2 : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).C₂ × Mac) Sym)
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState
      (MLKEM.mlkemIncremental p ring prims).PKheader
      ((MLKEM.mlkemIncremental p ring prims).C₁ ×
        (MLKEM.mlkemIncremental p ring prims).C₂) Mac)
    (sampleInitKey : ProbComp InitKey) :
    SCKAScheme ProbComp InitKey
      (Braid.State (mlkemBraidParameters p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2) AuthState)
      (Braid.State (mlkemBraidParameters p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2) AuthState)
      EpochKey (Braid.Message Sym)
      (Braid.SendRand (MLKEM.mlkemIncrementalRandLeak p ring prims).KeygenRand
        (MLKEM.mlkemIncrementalRandLeak p ring prims).Encaps1Rand) :=
  Braid.scheme (mlkemBraidParameters p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2) auth
    (MLKEM.mlkemIncrementalRandLeak p ring prims) sampleInitKey
```
:::
::::::::

:::defTitle "mlkem_braid_potential_bound" "Potential bound for ML-KEM Braid"
:::

::::theorem "mlkem_braid_potential_bound" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.potentialBound") (uses := "mlkem_braid_spec, scka_potential_bound, erasure_code_streaming")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] with KEM $`\Gamma`, and let

$$`\varepsilon=1-\Pr\bigl[\mathsf{Decaps}(sk,c)=k : (pk,sk)\sample\mathsf{KeyGen}(),\ (c,k)\sample\mathsf{Encaps}(pk)\bigr]`

be the correctness error of $`\Gamma`.
Assume each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.
Then $`\Pi` has a {bpref "scka_potential_bound"}[potential bound] with error $`\varepsilon`.

:::leanPillCaption "potentialBound"
:::

```anchor Braid_potentialBound (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Correctness)
noncomputable def potentialBound
    (P : Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2) :
    SCKAScheme.PotentialBound (scheme P auth irl sampleInitKey)
      (P.kem.correctnessError ProbCompRuntime.probComp)
```
::::

:::defTitle "mlkem_braid_correctness" "ML-KEM Braid protocol correctness"
:::

::::corollary "mlkem_braid_correctness" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.correctness_error_le, MLKEMBraid.mlkemBraidScheme_correctness_error_le") (tags := "gh-243") (uses := "mlkem_braid_spec, erasure_code_streaming, mlkem_braid_potential_bound, scka_correctness_potential, scka_correctness, erasure_code_correctness, set_decoder_soundness")
Let $`\Pi`, $`P` and $`\varepsilon` be as in the {bpref "mlkem_braid_potential_bound"}[potential
bound for ML-KEM Braid], and assume each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is
sound for its erasure code. Then for every {bpref "scka_correctness"}[SCKA correctness] adversary $`\mathcal A` making at
most $`q` sends in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\mathcal A)=1\bigr]\le q\varepsilon.`

For ML-KEM, {bpref "erasure_code_correctness"}[correct payload codes] suffice for
{bpref "set_decoder_soundness"}[decoder soundness].

:::leanPillCaption "correctness_error_le"
:::

```anchor Braid_correctness_error_le (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Correctness)
theorem correctness_error_le
    (P : Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Message P.Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← SCKAScheme.correctnessExp (scheme P auth irl sampleInitKey) adv}[x = true] ≤
      (q : ℝ≥0∞) * P.kem.correctnessError ProbCompRuntime.probComp
```

:::leanPillCaption "ML-KEM correctness"
:::

```anchor MLKEMBraid_correctness_error_le (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Correctness)
theorem mlkemBraidScheme_correctness_error_le
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {InitKey AuthState EpochKey Mac Sym : Type}
    [DecidableEq EpochKey] [DecidableEq Sym]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey)
    (ecpHdr : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).PKheader × Mac) Sym)
    (ecpEk : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).PKvector Sym)
    (ecpCt1 : ErasureCodePayload (MLKEM.mlkemIncremental p ring prims).C₁ Sym)
    (ecpCt2 : ErasureCodePayload
      ((MLKEM.mlkemIncremental p ring prims).C₂ × Mac) Sym)
    (auth : RatchetedAuthenticator InitKey EpochKey AuthState
      (MLKEM.mlkemIncremental p ring prims).PKheader
      ((MLKEM.mlkemIncremental p ring prims).C₁ ×
        (MLKEM.mlkemIncremental p ring prims).C₂) Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrCorrect : ecpHdr.ec.Correct)
    (hEkCorrect : ecpEk.ec.Correct)
    (hCt1Correct : ecpCt1.ec.Correct)
    (hCt2Correct : ecpCt2.ec.Correct)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Braid.Message Sym))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (mlkemBraidScheme p ring prims kdfOK
          ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey) adv)}[x = true] ≤
      (q : ℝ≥0∞) *
        (MLKEM.mlkemScheme p ring prims).correctnessError
          ProbCompRuntime.probComp
```
::::

:::defTitle "mlkem_braid_vulnerable_epochs" "ML-KEM Braid vulnerable epochs"
:::

:::::::definition "mlkem_braid_vulnerable_epochs" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.vuln, Braid.State.holdsSecret_eq, Braid.LocalPayloadInv.authState_eq, Braid.samplesRand_iff_sendRleak") (uses := "mlkem_braid_spec, scka_oracles")
In the {bpref "scka_oracles"}[SCKA security game], let $`e` be the epoch stored in the
{cellref "braid-state-predicates"}[party state] $`\mathsf{st}` just before a corruption or a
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
Without authentication, $`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})=\emptyset` and the
{bpref "mlkem_braid_noauth_spec"}[policy] agrees with the rule of Figure 1.

::::::gameGrid
:::::gameCell "\\textsf{Illustration of the exposed epochs}" (kind := "game") (tag := "braid-exposed-epochs")
Let $`a_t` be the authenticator state at the start of epoch $`t` and $`k_t` the epoch key of
$`t`, so that $`a_{e+1}=\mathsf{Auth.Update}(a_e,e,k_e)`. Red cells mark the exposed epochs.
A corruption reveals $`a_e` before the update and $`a_{e+1}` after it.

:::braidVulnerableEpochs
:::

Knowing $`a_t` lets the adversary test a candidate $`x` for $`k_t` against the ciphertext tag
under $`\mathsf{Auth.Update}(a_t,t,x)`. A KEM secret or fresh coins can reveal $`k_e`.
Together with $`a_e` from another query, this also gives $`a_{e+1}`.
:::::
::::::

:::leanPillCaption "vuln"
:::

```anchor Braid_vuln (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def vuln (P : Parameters m) (irl : P.kem.IncrementalRandLeak P.inc) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (State P AuthState)
      (SendRand irl.KeygenRand irl.Encaps1Rand) where
  corrupt st :=
    if st.holdsSecret then {st.epoch, st.epoch + 1}
    else if st.authUpdated then {st.epoch + 1}
    else {st.epoch}
  rleak st _ := if st.samplesRand then {st.epoch, st.epoch + 1} else ∅
```

:::leanCompare "Corruption predicates" (left := "Stored KEM secrets") (right := "Stored authenticator state")
```anchor Braid_holdsSecret_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Exposure)
theorem State.holdsSecret_eq (st : State P AuthState) :
    st.holdsSecret = (st.sk?.isSome || st.encapsSt?.isSome)
```

```anchor Braid_authState_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Exposure)
theorem LocalPayloadInv.authState_eq {ik : InitKey} {T : ℕ → EpochTranscript P}
    {st : State P AuthState} (h : LocalPayloadInv auth ik T st) :
    st.authState = transcriptAuth auth ik T (st.authEpoch - 1)
```
:::

:::leanPillCaption "Disclosed send coins"
:::

```anchor Braid_samplesRand_iff_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Exposure)
theorem samplesRand_iff_sendRleak {st : State P AuthState}
    (irl : P.kem.IncrementalRandLeak P.inc) {coins : SendRand irl.KeygenRand irl.Encaps1Rand}
    (hc : coins ∈ support (Prod.snd <$> sendRleak P irl auth st)) :
    st.samplesRand = true ↔ coins ≠ .none
```
:::::::

:::defTitle "mlkem_braid_security" "ML-KEM Braid protocol security"
:::

::::theorem "mlkem_braid_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.indistinguishability, Braid.security, Braid.Security.correctness_failure_le_security, Braid.kemReduction, Braid.kdfReduction, Braid.authReduction, MLKEMBraid.indistinguishability, MLKEMBraid.security") (tags := "gh-244") (uses := "mlkem_braid_spec, mlkem_braid_vulnerable_epochs, ratcheted_authenticator_key_hiding, scka_security, scka_oracles, erasure_code_streaming, erasure_code_correctness, ml_kem_scheme, set_decoder_soundness, prf")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] for an
{bpref "mlkem_braid_protocol_parameters"}[ML-KEM Braid parameter set] $`P` with
{bpref "incremental_kem_scheme"}[incremental KEM] $`\Gamma`, a
{bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}`, and an initial-key
sampler $`\Init\text{-}\KeyGen`. Let $`\mathcal A` be an adversary in the passive
{bpref "scka_security"}[SCKA security game] for $`\Pi` with the exposure policy defined in
{bpref "mlkem_braid_vulnerable_epochs"}[], and assume that:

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

Both bounds specialize to {bpref "ml_kem_scheme"}[ML-KEM] with
{bpref "erasure_code_correctness"}[correct payload codes] and
{bpref "set_decoder_soundness"}[set-based decoders].

:::leanPillCaption "indistinguishability"
:::

```anchor Braid_indistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
theorem indistinguishability (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
```

:::leanPillCaption "security"
:::

```anchor Braid_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
theorem security (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : SecurityAdversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * (P.kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
```

:::leanPillCaption "failed assertions bound"
:::

```anchor Braid_correctness_failure_le_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Ideal)
theorem correctness_failure_le_security (b : Bool) (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) (ik : InitKey) :
    Pr{let res ← (simulateQ (SCKAScheme.sckaSecurityImpl b (vuln P AuthState)
        (vuln P AuthState) (scheme P auth sampleInitKey)) adv).run
        (initState auth ik)}[res.2.correct = false] ≤
      (q : ℝ≥0∞) * P.kem.correctnessError ProbCompRuntime.probComp
```

:::leanPillCaption "kemReduction ($`\\mathcal B_{\\mathsf{KEM}}`)"
:::

```anchor Braid_kemReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Reductions)
def kemReduction : P.kem.IND_CPA_Adversary where
  State := Step P InitKey × P.PK
  preChallenge pk := do
    let s ← sampleStep sampleInitKey q
    pure (s, pk)
  postChallenge st c k := stepOutput auth sampleInitKey adv st.1 st.2 c (P.kdfOK k st.1.epoch)
```

:::leanPillCaption "kdfReduction ($`\\mathcal B_{\\mathsf{KDF}}`)"
:::

```anchor Braid_kdfReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Reductions)
def kdfReduction : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  PRFScheme.oneQuery
    (do
      let s ← sampleStep sampleInitKey q
      let (pk, _) ← P.kem.keygen
      let (c, _) ← P.kem.encaps pk
      pure (s.epoch, (s, pk, c)))
    fun st y => stepOutput auth sampleInitKey adv st.1 st.2.1 st.2.2 y
```

:::leanPillCaption "authReduction ($`\\mathcal B_{\\mathsf{Auth}}`)"
:::

```anchor Braid_authReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Reductions)
def authReduction : RatchetedAuthenticator.AuthHideAdversary P.EpochKey AuthState P.inc.PKheader
    (P.inc.C₁ × P.inc.C₂) P.Mac where
  State := Context P InitKey × P.PK × P.C
  context := do
    let ctx ← sampleContext sampleInitKey q
    let (pk, _) ← P.kem.keygen
    let (c, _) ← P.kem.encaps pk
    pure (ctx.e - 1, (ctx, pk, c))
  guess st y :=
    simRunQ auth adv st.1.e st.1.d st.1.ik st.2.1 (P.inc.splitC st.2.2).1 (P.inc.splitC st.2.2).2 y
```

:::leanCompare "ML-KEM bounds" (left := "indistinguishability") (right := "security")
```anchor MLKEMBraid_indistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
theorem indistinguishability (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.SecurityAdversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * ((params).kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
```

```anchor MLKEMBraid_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
theorem security (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.SecurityAdversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * ((params).kdfPRF.prfAdvantage 𝓑_KDF).toReal +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
```
:::
::::

:::defTitle "mlkem_braid_noauth_spec" "ML-KEM Braid without authentication"
:::

::::definition "mlkem_braid_noauth_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.auth, Braid.NoAuth.scheme, Braid.NoAuth.vuln, Braid.NoAuth.sendExposure, Braid.NoAuth.nativeExposure, Braid.NoAuth.sendExposure_eq_delta") (uses := "mlkem_braid_spec, mlkem_braid_vulnerable_epochs, scka_oracles")
In $`\mathsf{Braid}_{\mathsf{NoAuth}}(P)`, the {bpref "mlkem_braid_spec"}[Braid protocol]
uses a single value for the initial key, authenticator state and tags. Verification always succeeds.
Let $`e` be the epoch stored in the party state $`\mathsf{st}` just before a corruption or a
leaking send.

*State corruption.* A corruption exposes $`\{e\}` if $`\mathsf{holdsSecret}(\mathsf{st})` holds
and $`\emptyset` otherwise.

*Leaking send.* A send with randomness output $`r` exposes $`\{e\}` if it draws fresh coins and
$`\emptyset` otherwise.
Every send from $`\mathsf{st}` to $`\mathsf{st}'` satisfies the rule in Figure 1 of
{Informal.citet SCKA25}[],

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st},r)
=\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}')\setminus\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}).`

:::leanCompare "Trivial authenticator and scheme" (left := "auth") (right := "scheme")
```anchor noAuthAuthenticator (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def auth (P : Parameters ProbComp) (hMac : P.Mac = Unit) :
    RatchetedAuthenticator Unit P.EpochKey Unit
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac where
  init := fun _ _ => ()
  update := fun _ _ _ => ()
  macHeader := fun _ _ _ => hMac.symm ▸ ()
  macCiphertext := fun _ _ _ => hMac.symm ▸ ()
  verifyHeader := fun _ _ _ _ => true
  verifyCiphertext := fun _ _ _ _ => true
  verifyHeader_correct := fun _ _ _ => rfl
  verifyCiphertext_correct := fun _ _ _ => rfl
```

```anchor noAuthScheme (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def scheme (P : Parameters ProbComp)
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc) :=
  Braid.scheme P (auth P hMac) irl (pure ())
```
:::

:::leanCompare "Corruption and leaking send" (left := "vuln") (right := "sendExposure")
```anchor noAuthVuln (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def vuln {P : Parameters ProbComp} (st : State P Unit) : Finset ℕ :=
  match st with
  | .keysUnsampled .. | .noHeaderReceived .. | .headerReceived .. | .ct2Sampled .. => ∅
  | _ => {st.epoch}
```

```anchor noAuthSendExposure (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def sendExposure {P : Parameters ProbComp} {KeygenRand Encaps1Rand : Type}
    (st : State P Unit) (coins : SendRand KeygenRand Encaps1Rand) : Finset ℕ :=
  match coins with
  | .none => ∅
  | .keygen _ | .encaps1 _ => {st.epoch}
```
:::

:::leanCompare "Exposure policy and send rule" (left := "nativeExposure") (right := "sendExposure_eq_delta")
```anchor nativeExposure (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def nativeExposure (P : Parameters ProbComp)
    (irl : P.kem.IncrementalRandLeak P.inc) :
    SCKAScheme.VulnerableEpochs (State P Unit)
      (SendRand irl.KeygenRand irl.Encaps1Rand) where
  corrupt := vuln
  rleak := sendExposure
```

```anchor noAuthSendExposure_eq_delta (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
theorem sendExposure_eq_delta
    (P : Parameters ProbComp) (hMac : P.Mac = Unit)
    (irl : P.kem.IncrementalRandLeak P.inc)
    (st : State P Unit)
    (out : SendResult P Unit × SendRand irl.KeygenRand irl.Encaps1Rand)
    (hout : out ∈ support
      (Braid.sendRleak P irl (auth P hMac) st)) :
    (nativeExposure P irl).rleak st out.2 = vuln out.1.state \ vuln st
```
:::
::::

:::defTitle "mlkem_braid_noauth_security" "ML-KEM Braid security without authentication"
:::

::::theorem "mlkem_braid_noauth_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.indistinguishability, Braid.NoAuth.security, Braid.NoAuth.kemMixReduction, Braid.NoAuth.kdfMixReduction, Braid.Security.unkeyedKemReduction, Braid.Security.unkeyedKdfReduction, MLKEMBraid.NoAuth.indistinguishability, MLKEMBraid.NoAuth.security") (tags := "gh-244") (uses := "mlkem_braid_noauth_spec, scka_security, scka_oracles, erasure_code_streaming, prf")
Let $`\Pi=\mathsf{Braid}_{\mathsf{NoAuth}}(P)` with the
{bpref "mlkem_braid_noauth_spec"}[exposure policy above]. Under the same KEM, decoder and
send assumptions as in {bpref "mlkem_braid_security"}[], the adversary
$`\mathcal B_{\mathsf{KEM}}` for KEM IND-CPA and the one-query adversary
$`\mathcal B_{\mathsf{KDF}}` for the {bpref "prf"}[PRF security] of $`\mathsf{KDF}_{\mathsf{OK}}`,
both constructed from $`(\mathcal A,q)`, satisfy

$$`\begin{gathered}
\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=\frac q2\left(
  \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B_{\mathsf{KEM}})
  +\Adv{\textsf{prf}}{\mathsf{KDF}_{\mathsf{OK}}}(\mathcal B_{\mathsf{KDF}})\right).
\end{gathered}`

:::leanPillCaption "indistinguishability"
:::

```anchor genericIndistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
theorem Braid.NoAuth.indistinguishability (P : Parameters ProbComp)
    [SampleableType P.K] [SampleableType P.EpochKey]
    [DecidableEq P.K] [DecidableEq P.EpochKey]
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (A : Adversary P irl) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound A q) :
    let ℬ := kemMixReduction P hMac irl A q
    let 𝒞 := kdfMixReduction P hMac irl A q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage (scheme P hMac irl) A
        (nativeExposure P irl) (nativeExposure P irl) ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
        (P.kdfPRF.prfAdvantage 𝒞).toReal) + q * ε
```

:::leanPillCaption "security"
:::

```anchor genericSecurity (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
theorem Braid.NoAuth.security (P : Parameters ProbComp)
    [SampleableType P.K] [SampleableType P.EpochKey]
    [DecidableEq P.K] [DecidableEq P.EpochKey]
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (A : Adversary P irl) (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound A q) :
    let ℬ := kemMixReduction P hMac irl A q
    let 𝒞 := kdfMixReduction P hMac irl A q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage (scheme P hMac irl) A
        (nativeExposure P irl) (nativeExposure P irl) ≤
      (q / 2 : ℝ) * ((P.kem.IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
        (P.kdfPRF.prfAdvantage 𝒞).toReal) + 2 * q * ε
```

:::leanPillCaption "kemMixReduction ($`\\mathcal B_{\\mathsf{KEM}}`)"
:::

```anchor kemMixReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def kemMixReduction (A : Adversary P irl) (q : ℕ) : P.kem.IND_CPA_Adversary :=
  Braid.unkeyedKemReduction P (auth P hMac) (pure ()) irl A q
```

:::leanPillCaption "unkeyedKemReduction"
:::

```anchor Braid_unkeyedKemReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Unkeyed)
def unkeyedKemReduction : P.kem.IND_CPA_Adversary where
  State := Context P InitKey × P.PK
  preChallenge pk := do
    let ctx ← sampleContext sampleInitKey q
    pure (ctx, pk)
  postChallenge st c k :=
    unkeyedGame auth sampleInitKey adv st.1.e st.1.d st.1.ik st.2 c (P.kdfOK k st.1.e)
```

:::leanPillCaption "kdfMixReduction ($`\\mathcal B_{\\mathsf{KDF}}`)"
:::

```anchor kdfMixReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  Braid.unkeyedKdfReduction P (auth P hMac) (pure ()) irl A q
```

:::leanPillCaption "unkeyedKdfReduction"
:::

```anchor Braid_unkeyedKdfReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Unkeyed)
def unkeyedKdfReduction : PRFScheme.PRFAdversary ℕ P.EpochKey :=
  PRFScheme.oneQuery
    (do
      let e ← ToVCVio.epochChoice q
      let ik ← sampleInitKey
      let kemMat ← sampleMaterial
      pure (e, (e, ik, kemMat)))
    fun st y => pinnedKeyGame auth sampleInitKey adv st.1 st.2.1 st.2.2 y
```

:::leanCompare "ML-KEM bounds with Reed–Solomon codes" (left := "indistinguishability") (right := "security")
```anchor MLKEMBraidNoAuth_indistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
theorem MLKEMBraid.NoAuth.indistinguishability
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} [SampleableType EpochKey] [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey) :
    let P := MLKEMBraid.Bounded.parameters p ring prims kdfOK
    let irl := MLKEM.incrementalRandLeak ring
      (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
      (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
    ∀ (A : Braid.NoAuth.Adversary P irl) (q : ℕ),
      SCKAScheme.SecuritySendQueryBound A q →
      let ℬ := MLKEM.Bounded.liftAdversary p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q)
      let 𝒞 := Braid.NoAuth.kdfMixReduction P rfl irl A q
      let ε := ((MLKEM.mlkemScheme p ring prims).correctnessError
        ProbCompRuntime.probComp).toReal
      SCKAScheme.sckaIndAdvantage
        (Braid.NoAuth.scheme P rfl irl) A
        (Braid.NoAuth.nativeExposure P irl)
        (Braid.NoAuth.nativeExposure P irl) ≤
        (q / 2 : ℝ) *
          (((MLKEM.mlkemScheme p ring prims).IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
            (P.kdfPRF.prfAdvantage 𝒞).toReal) + q * ε
```

```anchor security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
theorem MLKEMBraid.NoAuth.security
    (p : MLKEM.ParameterSet) (ring : MLKEM.NTTRingOps)
    (prims : MLKEM.Primitives (MLKEM.ParameterSet.params p)
      (MLKEM.Concrete.concreteEncoding (MLKEM.ParameterSet.params p)))
    {EpochKey : Type} [SampleableType EpochKey] [DecidableEq EpochKey]
    (kdfOK : MLKEM.SharedSecret → ℕ → EpochKey) :
    let P := MLKEMBraid.Bounded.parameters p ring prims kdfOK
    let irl := MLKEM.incrementalRandLeak ring
      (MLKEM.Bounded.encoding (MLKEM.ParameterSet.params p))
      (MLKEM.Bounded.primitives (MLKEM.ParameterSet.params p) prims)
    ∀ (A : Braid.NoAuth.Adversary P irl) (q : ℕ),
      SCKAScheme.SecuritySendQueryBound A q →
      let ℬ := MLKEM.Bounded.liftAdversary p ring prims
        (Braid.NoAuth.kemMixReduction P rfl irl A q)
      let 𝒞 := Braid.NoAuth.kdfMixReduction P rfl irl A q
      let ε := ((MLKEM.mlkemScheme p ring prims).correctnessError
        ProbCompRuntime.probComp).toReal
      SCKAScheme.sckaSecAdvantage
        (Braid.NoAuth.scheme P rfl irl) A
        (Braid.NoAuth.nativeExposure P irl)
        (Braid.NoAuth.nativeExposure P irl) ≤
        (q / 2 : ℝ) *
          (((MLKEM.mlkemScheme p ring prims).IND_CPA_Advantage ProbCompRuntime.probComp ℬ).toReal +
            (P.kdfPRF.prfAdvantage 𝒞).toReal) + 2 * q * ε
```
:::
::::

*References:*

- {Informal.citet MLKEM_Braid}[]
- {Informal.citet FIPS203}[]
- {Informal.citet SCKA25}[]
