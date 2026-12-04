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
import SecureMessaging.SCKA.SPQR.Correctness
import SecureMessaging.SCKA.SPQR.Security
import SecureMessaging.SCKA.SPQR.Instances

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

-- The protocol atom nests its game cells, pills, and Lean excerpts in one block, whose compiled
-- code nests deeper than the code generator's default recursion limit.
set_option maxRecDepth 50000

#doc (Manual) "SPQR" =>

:::group "cka_protocols_spqr"
Sparse Post-Quantum Ratchet (SPQR).
:::

:::defTitle "spqr_parameters" "SPQR parameters"
:::

:::::::definition "spqr_parameters" (parent := "cka_protocols_spqr") (lean := "SPQR.Parameters, SPQR.Parameters.generate, SPQR.Parameters.generateRleak, SPQR.Parameters.encaps1, SPQR.Parameters.encaps1Rleak, SPQR.Parameters.encaps2, SPQR.Parameters.decaps, SPQR.Parameters.ekMatchesHeader") (tags := "gh-252") (uses := "incremental_kem_det, erasure_code_payload, erasure_code_streaming")
An *SPQR parameter set* $`P` consists of

- an {bpref "incremental_kem_det"}[incremental KEM with explicit coins]:
  - a shared-key space $`K`;
  - public keys $`\mathsf{pk}=(\mathsf{hdr},\mathsf{ek})` with header $`\mathsf{hdr}\in H` and
    vector $`\mathsf{ek}\in V` such that $`\mathsf{Valid}(\mathsf{hdr},\mathsf{ek})`;
  - ciphertexts $`(\mathsf{ct}_1,\mathsf{ct}_2)\in C_1\times C_2`;
  - algorithms $`\mathsf{KeyGen}`, $`\mathsf{Encaps}_1`, $`\mathsf{Encaps}_2`, $`\mathsf{Decaps}`,
    and the coin-returning variants $`\mathsf{KeyGen}\text{-}\mathsf{rleak}` and
    $`\mathsf{Encaps}_1\text{-}\mathsf{rleak}`;
  - coin distributions $`\mathcal D_K` and $`\mathcal D_1`;
- an epoch-key space $`E` and an epoch-key derivation
  $`\mathsf{KDF}_{\mathsf{OK}}:K\times\mathbb N\to E`;
- a tag space $`T`; and
- a symbol alphabet $`\Sigma` and four {bpref "erasure_code_payload"}[erasure codes] over
  $`\Sigma` with their {bpref "erasure_code_streaming"}[streaming] interface:
  - $`\mathsf{Code}_{\mathsf{hdr}}`, $`\mathsf{Code}_{\mathsf{ek}}`, $`\mathsf{Code}_{\mathsf{ct}_1}`,
    and $`\mathsf{Code}_{\mathsf{ct}_2}`, with payloads $`H\times T`, $`V`, $`C_1`, and
    $`C_2\times T` respectively;
  - for each $`X\in\{\mathsf{hdr},\mathsf{ek},\mathsf{ct}_1,\mathsf{ct}_2\}`, the encoder algorithms
    $`\mathsf{Enc}` and $`\mathsf{Next}` of $`\mathsf{Code}_X`, and a
    {bpref "erasure_code_streaming"}[stream decoder] for the payloads of $`\mathsf{Code}_X`, with
    algorithms $`\mathsf{Empty}_X`, $`\mathsf{Add}`, and $`\mathsf{Decode}`.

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
:::::::

:::defTitle "spqr_chunked_scheme" "SPQR protocol"
:::

::::::::definition "spqr_chunked_scheme" (parent := "cka_protocols_spqr") (lean := "SPQR.scheme, SPQR.Chunked.PartyState.holdsSecret, SPQR.Chunked.PartyState.authUpdated, SPQR.Chunked.PartyState.samplesRand, SPQR.Chunked.PartyState.authSt, SPQR.Chunked.PartyState.sk?, SPQR.Chunked.PartyState.encapsSt?, SPQR.holdsSecret_iff, SPQR.authUpdated_spec, SPQR.samplesRand_iff") (tags := "gh-252, gh-263") (uses := "spqr_parameters, mlkem_braid_ratcheted_authenticator, scka_scheme, erasure_code_streaming")
Assume given:

- An {bpref "spqr_parameters"}[SPQR parameter set] $`P` with public keys
  $`\mathsf{pk}=(\mathsf{hdr},\mathsf{ek})\in H\times V` (header and vector), ciphertexts
  $`(\mathsf{ct}_1,\mathsf{ct}_2)\in C_1\times C_2`, epoch keys in $`E`, and tags in $`T`.
- A {bpref "mlkem_braid_ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}` with
  state space $`\mathcal S_{\mathsf{Auth}}`, epoch keys in $`E` for state updates, and tags in
  $`T` for headers and ciphertexts (as in {cellref "spqr-v1-authenticator"}[Signal v1]).
- :::cellAnchor "spqr-init-keygen"
  An SCKA key initialisation function $`\Init\text{-}\KeyGen` that returns a shared initial key
  $`I_{\mathsf{CKA}}\in\mathcal I_{\mathsf{init}}` for $`\InitA` and $`\InitB`, where
  $`\mathcal I_{\mathsf{init}}` is the initial-key space of $`\mathsf{Auth}`.
  :::

The *SPQR protocol* $`\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is an
{bpref "scka_scheme"}[SCKA scheme], defined by the party states, messages, and algorithms below.

:::::::cellAnchor "spqr-states"
*Party states.* The parties alternate between the roles of encapsulation-key sender and ciphertext
sender. Party A is the encapsulation-key sender in odd epochs and party B in even epochs. The
{cellref "spqr-key-agreement"}[diagram below] shows one epoch, with the encapsulation-key sender on
the left and the ciphertext sender on the right. Each arrow between the columns represents a stream
of chunks. The vector $`\mathsf{ek}` and the first ciphertext component $`\mathsf{ct}_1` can stream
concurrently.

Let $`\mathsf{st}` denote a party state. Of the fields below, the first two occur in every state.
The diagram shows which additional fields each state stores.

- $`\mathsf{ep}\in\mathbb{N}` — current epoch number
- $`\mathsf{auth}\in\mathcal S_{\mathsf{Auth}}` —
  {bpref "mlkem_braid_ratcheted_authenticator"}[authenticator] state
  (written $`\mathsf{auth}'` after the update with the epoch key)
- $`\mathsf{pk}` — public encapsulation key
- $`\mathsf{sk}` — decapsulation key for $`\mathsf{pk}`
- $`\mathsf{hdr}\in H` — header of $`\mathsf{pk}`
- $`\mathsf{ek}\in V` — vector of $`\mathsf{pk}`
- $`\mathsf{ct}_1\in C_1` — first component of the KEM ciphertext $`(\mathsf{ct}_1,\mathsf{ct}_2)`
- $`\mathsf{encapsSt}` — intermediate state passed from $`\mathsf{Encaps}_1` to $`\mathsf{Encaps}_2`
  in the incremental KEM
- $`\mathsf{enc}_X` — encoder state for outgoing stream
  $`X\in\{\mathsf{hdr},\mathsf{ek},\mathsf{ct}_1,\mathsf{ct}_2\}`
- $`\mathsf{dec}_X` — decoder state for incoming stream $`X`

:::leanPillCaption "PartyState"
:::

```anchor Chunked_PartyState (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
inductive PartyState (P : Parameters m) (AuthState : Type) where
  /-- Before sampling an encapsulation key (`states.rs:17`). -/
  | keysUnsampled (core : EkSender.KeysUnsampled AuthState)
  /-- Sending the authenticated header stream (`states.rs:18`). -/
  | keysSampled (core : EkSender.HeaderSent P AuthState)
      (sendingHdr : EncoderState (P.det.PKheader × P.Mac) P.Sym)
  /-- Sending the vector and receiving the first ciphertext component (`states.rs:19-20`). -/
  | headerSent (core : EkSender.EkSent P AuthState)
      (sendingEk : EncoderState P.det.PKvector P.Sym)
      (receivingCt1 : P.decCt1.D)
  /-- Sending vector chunks that acknowledge complete first-ciphertext receipt
  (`states.rs:21`). -/
  | ct1Received (core : EkSender.EkSentCt1Received P AuthState)
      (sendingEk : EncoderState P.det.PKvector P.Sym)
  /-- Receiving the second ciphertext component (`states.rs:22`). -/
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

The ciphertext sender obtains a shared KEM key $`k` from $`\mathsf{Encaps}_1(\mathsf{hdr})`.
If decapsulation is correct, $`\mathsf{Decaps}(\mathsf{sk},(\mathsf{ct}_1,\mathsf{ct}_2))` gives the
encapsulation-key sender the same $`k`. Each party outputs the epoch key
$`\mathsf{epochKey} = \mathsf{KDF}_{\mathsf{OK}}(k,\mathsf{ep})` and updates its authenticator
state to $`\mathsf{auth}' = \mathsf{Auth.Update}(\mathsf{auth},\mathsf{ep},\mathsf{epochKey})`.

::::::gameGrid
:::::gameCell "\\textsf{Party states and security predicates in one epoch}" (kind := "game") (tag := "spqr-state-predicates")
We define three predicates on a party state $`\mathsf{st}`. Beneath each state name, the
{cellref "spqr-key-agreement"}[diagram] lists the predicates that hold in that state.
The fields and operations that a predicate refers to appear in the same color as the predicate.
A Lean theorem after each definition proves its reading in every reachable state of the
security game until the game records a failed correctness check.

$`\textcolor{#6b3596}{\mathsf{holdsSecret}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
decapsulation key $`\textcolor{#6b3596}{\mathsf{sk}}` or the first-stage encapsulation state
$`\textcolor{#6b3596}{\mathsf{encapsSt}}` of its epoch.

:::leanPillCaption "holdsSecret"
:::

```anchor SPQR_holdsSecret (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
def Chunked.PartyState.holdsSecret : PartyState P AuthState → Bool
  | .keysSampled .. | .headerSent .. | .ct1Received .. | .ekSentCt1Received .. => true
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. => true
  | _ => false
```

:::leanPillCaption "holdsSecret_iff"
:::

```anchor SPQR_holdsSecret_iff (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Invariant)
theorem holdsSecret_iff
    {D : ℕ → P.toBraid.PK → P.toBraid.SK → P.toBraid.inc.St → P.toBraid.inc.C₁ → P.toBraid.K →
      Prop}
    {ik : InitKey} {T : ℕ → Braid.EpochTranscript P.toBraid} {s : GameState P AuthState}
    (hT : Braid.TranscriptInv (P := P.toBraid) auth D ik T s.toBraid) (party : Bool) :
    let st := s.stateAt party
    st.holdsSecret = true ↔
      (∃ pk sk, st.sk? = some sk ∧ (T st.epoch).keypair = some (pk, sk)) ∨
        ∃ es ct1 key, st.encapsSt? = some es ∧ (T st.epoch).encaps1 = some (es, ct1, key)
```

$`\textcolor{#6b3596}{\mathsf{authUpdated}}(\mathsf{st})` holds iff the authenticator state stored
in $`\mathsf{st}` has already been updated with the epoch key of its epoch. It is then written
$`\textcolor{#6b3596}{\mathsf{auth}'}`.

:::leanPillCaption "authUpdated"
:::

```anchor SPQR_authUpdated (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
def Chunked.PartyState.authUpdated : PartyState P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
```

:::leanPillCaption "authUpdated_spec"
:::

```anchor SPQR_authUpdated_spec (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Invariant)
theorem authUpdated_spec
    {D : ℕ → P.toBraid.PK → P.toBraid.SK → P.toBraid.inc.St → P.toBraid.inc.C₁ → P.toBraid.K →
      Prop}
    {ik : InitKey} {T : ℕ → Braid.EpochTranscript P.toBraid} {s : GameState P AuthState}
    (hT : Braid.TranscriptInv (P := P.toBraid) auth D ik T s.toBraid) (party : Bool) :
    let st := s.stateAt party
    st.authSt = Braid.transcriptAuth (P := P.toBraid) auth ik T
      (if st.authUpdated then st.epoch else st.epoch - 1)
```

$`\textcolor{#6b3596}{\mathsf{samplesRand}}(\mathsf{st})` holds iff a send from state
$`\mathsf{st}` draws fresh coins for $`\textcolor{#6b3596}{\mathsf{KeyGen}}` or
$`\textcolor{#6b3596}{\mathsf{Encaps}_1}`.

:::leanPillCaption "samplesRand"
:::

```anchor SPQR_samplesRand (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
def Chunked.PartyState.samplesRand : PartyState P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
```

:::leanPillCaption "samplesRand_iff"
:::

```anchor SPQR_samplesRand_iff (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
theorem samplesRand_iff (st : PartyState P AuthState)
    (out : SendResult P AuthState × Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand)
    (hout : out ∈ support (sendRleak P auth st)) :
    st.samplesRand = true ↔ out.2 ≠ .none
```

::::cellAnchor "spqr-key-agreement"
:::spqrKeyAgreement
:::
::::
:::::
::::::
:::::::

::::::gameGrid
:::::gameCell "\\textsf{Transitions of one party}" (kind := "game") (tag := "spqr-transition-diagram")
The arrows follow one party across two epochs. Orange arrows mark the sends from states satisfying
$`\mathsf{samplesRand}`. Each receive arrow is labelled with the payload, or the message epoch,
that triggers the transition. If an $`\mathsf{EkCt1Ack}` chunk also completes a valid vector
$`\mathsf{ek}`, the ciphertext sender moves directly from state 8 to state 10.

:::spqrStates
:::
:::::

:::::gameCell "\\textsf{Message format}" (kind := "game") (tag := "spqr-messages")
A message $`\rho=(t,p)` carries the sender's epoch $`t` and a payload $`p`.

:::table +header (align := left)
*
  * Payload $`p`
  * Meaning
*
  * $`\mathsf{Hdr}(\chunk)`
  * a chunk of the $`(\mathsf{hdr},\mathsf{tag})` stream
*
  * $`\mathsf{Ek}(\chunk)`
  * a chunk of the $`\mathsf{ek}` stream
*
  * $`\mathsf{EkCt1Ack}(\chunk)`
  * a chunk of the $`\mathsf{ek}` stream, and $`\mathsf{ct}_1` has been recovered
*
  * $`\mathsf{Ct1Ack}`
  * $`\mathsf{ct}_1` has been recovered, no chunk
*
  * $`\mathsf{Ct1}(\chunk)`
  * a chunk of the $`\mathsf{ct}_1` stream
*
  * $`\mathsf{Ct2}(\chunk)`
  * a chunk of the $`(\mathsf{ct}_2,\mathsf{tag})` stream
*
  * $`\mathsf{None}`
  * nothing to send
:::

:::leanPillCaption "Payload"
:::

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

:::leanPillCaption "Message"
:::

```anchor Chunked_Message (project := ".") (module := SecureMessaging.SCKA.SPQR.Chunked)
structure Message (Sym : Type) where
  /-- The epoch being negotiated. -/
  epoch : ℕ
  /-- The typed payload. -/
  payload : Payload Sym
```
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
    (ik : InitKey) : PartyState P AuthState := .keysUnsampled ⟨1, auth.init ik 1⟩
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
:::::gameCell "\\textsf{Send}" (kind := "game") (tag := "spqr-send")
$`\begin{array}{l}
\mathsf{Send}(\mathsf{st}): \pcomment{\mathsf{ep}\text{: the epoch of }\mathsf{st}} \\
  \quad \mathsf{out} \gets (\bot, \bot);
  \quad \mathsf{st}' \gets \mathsf{st} \\[0.6em]

  \quad \pcommentline{\text{first send of the epoch as encapsulation-key sender:}} \\
  \quad \pcommentline{\text{sample the key pair and start streaming the tagged header}} \\
  \quad \pif\ \mathsf{st} = \mathsf{KeysUnsampled}(\mathsf{ep}, \mathsf{auth})\ \pthen \\
    \qquad (\mathsf{core}, (\mathsf{hdr}, \mathsf{tag}))
      \gets \mathsf{SendHeader}(\mathsf{ep}, \mathsf{auth}) \\
    \qquad (\chunk, \mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}(\mathsf{hdr}, \mathsf{tag})) \\
    \qquad \mathsf{st}' \gets \mathsf{KeysSampled}(\mathsf{core}, \mathsf{encoder}) \\
    \qquad p \gets \mathsf{Hdr}(\chunk) \\[0.6em]

  \quad \pcommentline{\text{first send after the header was verified:}} \\
  \quad \pcommentline{\text{encapsulate, output the epoch key, and start streaming }\mathsf{ct}_1} \\
  \quad \pelse\ \pif\ \mathsf{st} = \mathsf{HeaderReceived}(
    \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{decoder})\ \pthen \\
    \qquad (\mathsf{core}, \mathsf{ct}_1, \mathsf{out})
      \gets \mathsf{SendCt1}(\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}) \\
    \qquad (\chunk, \mathsf{encoder}) \gets \mathsf{Next}(\mathsf{Enc}(\mathsf{ct}_1)) \\
    \qquad \mathsf{st}' \gets \mathsf{Ct1Sampled}(
      \mathsf{core}, \mathsf{encoder}, \mathsf{decoder}) \\
    \qquad p \gets \mathsf{Ct1}(\chunk) \\[0.6em]

  \quad \pcommentline{\text{a stream is in progress: emit its next chunk}} \\
  \quad \pelse\ \pif\ \mathsf{st} \in
    \{\mathsf{KeysSampled}, \mathsf{HeaderSent}, \mathsf{Ct1Received}, \\
      \qquad \qquad \mathsf{Ct1Sampled}, \mathsf{EkReceivedCt1Sampled},
        \mathsf{Ct2Sampled}\}\ \pthen \\
    \qquad \pcommentline{\mathsf{encoder}\text{: the encoder of }\mathsf{st}} \\
    \qquad (\chunk, \mathsf{encoder}') \gets \mathsf{Next}(\mathsf{encoder});
    \quad \mathsf{st}' \gets \mathsf{st}[\mathsf{encoder} \mapsto \mathsf{encoder}'] \\
    \qquad p \gets \begin{cases}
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

  \quad \pcommentline{\mathsf{ek}\text{ got through: only acknowledge }\mathsf{ct}_1} \\
  \quad \pelse\ \pif\ \mathsf{st} \in \mathsf{EkSentCt1Received}
    \ \pthen\ p \gets \mathsf{Ct1Ack} \\[0.6em]

  \quad \pcommentline{
    \text{waiting for the header, or for }
    \mathsf{ek}\text{ once }\mathsf{ct}_1\text{ is acknowledged}} \\
  \quad \pelse\ p \gets \mathsf{None} \\[0.6em]

  \quad \Return (\mathsf{out}, (\mathsf{ep}, p), \mathsf{ep} - 1, \mathsf{st}')
\end{array}`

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
      -- states.rs:175-189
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

:::::gameCell "\\textsf{Send helpers}" (kind := "compact")
$`\begin{array}{l}
\mathsf{SendHeader}(\mathsf{ep}, \mathsf{auth}) \\
\hline
\pcommentline{\text{encapsulation-key sender}} \\
(\mathsf{pk}, \mathsf{sk}) \gets \mathsf{KeyGen}() \\
(\mathsf{hdr}, \mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth}, \mathsf{ep}, \mathsf{hdr}) \\

\Return ((\mathsf{ep}, \mathsf{auth}, \mathsf{pk}, \mathsf{sk}),
  (\mathsf{hdr}, \mathsf{tag}))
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
\mathsf{SendCt1}(\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}) \\
\hline
\pcommentline{\text{ciphertext sender}} \\
(\mathsf{encapsSt}, \mathsf{ct}_1, k) \gets \mathsf{Encaps}_1(\mathsf{hdr}) \\
\mathsf{epochKey} \gets \mathsf{KDF}_{\mathsf{OK}}(k, \mathsf{ep}) \\
\mathsf{auth}' \gets \mathsf{Auth.Update}(\mathsf{auth}, \mathsf{ep}, \mathsf{epochKey}) \\

\Return ((\mathsf{ep}, \mathsf{auth}', \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1), \\
    \qquad \mathsf{ct}_1, (\mathsf{ep}, \mathsf{epochKey}))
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

:::::
::::::

::::::gameGrid
:::::gameCell "\\textsf{Send-rleak}" (kind := "game") (tag := "spqr-send-rleak")
$`\begin{array}{l}
\mathsf{Send}\text{-}\mathsf{rleak}(\mathsf{st}):
  \pcomment{\mathsf{ep}\text{: the epoch of }\mathsf{st}} \\
  \quad \pcommentline{
    \text{as }\mathsf{Send}\text{, also returning the coins }
    r\text{ it draws; boxed: the changes}} \\
  \quad \mathsf{out} \gets (\bot, \bot) \\[0.6em]

  \quad \pcommentline{
    \text{first send of the epoch as encapsulation-key sender; }
    r\text{: the coins of }\mathsf{KeyGen}} \\
  \quad \pif\ \mathsf{st} = \mathsf{KeysUnsampled}(\mathsf{ep}, \mathsf{auth})\ \pthen \\
    \qquad (\mathsf{core}, (\mathsf{hdr}, \mathsf{tag}), \boxed{r})
      \gets \boxed{\mathsf{SendHeader}\text{-}\mathsf{rleak}}(\mathsf{ep}, \mathsf{auth}) \\
    \qquad (\chunk, \mathsf{encoder})
      \gets \mathsf{Next}(\mathsf{Enc}(\mathsf{hdr}, \mathsf{tag})) \\
    \qquad \mathsf{st}' \gets \mathsf{KeysSampled}(\mathsf{core}, \mathsf{encoder}) \\
    \qquad p \gets \mathsf{Hdr}(\chunk) \\[0.6em]

  \quad \pcommentline{
    \text{first send after the header was verified; }r\text{: the coins of }\mathsf{Encaps}_1} \\
  \quad \pelse\ \pif\ \mathsf{st} = \mathsf{HeaderReceived}(
    \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{decoder})\ \pthen \\
    \qquad (\mathsf{core}, \mathsf{ct}_1, \mathsf{out}, \boxed{r})
      \gets \boxed{\mathsf{SendCt1}\text{-}\mathsf{rleak}}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}) \\
    \qquad (\chunk, \mathsf{encoder}) \gets \mathsf{Next}(\mathsf{Enc}(\mathsf{ct}_1)) \\
    \qquad \mathsf{st}' \gets \mathsf{Ct1Sampled}(
      \mathsf{core}, \mathsf{encoder}, \mathsf{decoder}) \\
    \qquad p \gets \mathsf{Ct1}(\chunk) \\[0.6em]

  \quad \pcommentline{\text{every other send draws no coins}} \\
  \quad \pelse\ (\mathsf{out}, \rho, t, \mathsf{st}') \gets \mathsf{Send}(\mathsf{st});
    \quad \Return (\mathsf{out}, \rho, t, \mathsf{st}', \boxed{\bot}) \\[0.6em]

  \quad \Return (\mathsf{out}, (\mathsf{ep}, p), \mathsf{ep} - 1, \mathsf{st}', \boxed{r})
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
:::::

:::::gameCell "\\textsf{Send-rleak helpers}" (kind := "compact")
$`\begin{array}{l}
\mathsf{SendHeader}\text{-}\mathsf{rleak}(\mathsf{ep}, \mathsf{auth}) \\
\hline
\pcommentline{\text{as }\mathsf{SendHeader}\text{; boxed: the changes}} \\
\boxed{((\mathsf{pk}, \mathsf{sk}), r_K)
  \gets \mathsf{KeyGen}\text{-}\mathsf{rleak}()} \\
(\mathsf{hdr}, \mathsf{ek}) \gets \mathsf{pk} \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_H(\mathsf{auth}, \mathsf{ep}, \mathsf{hdr}) \\

\Return ((\mathsf{ep}, \mathsf{auth}, \mathsf{pk}, \mathsf{sk}),
  (\mathsf{hdr}, \mathsf{tag}), \boxed{r_K})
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
\mathsf{SendCt1}\text{-}\mathsf{rleak}(\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}) \\
\hline
\pcommentline{\text{as }\mathsf{SendCt1}\text{; boxed: the changes}} \\
\boxed{((\mathsf{encapsSt}, \mathsf{ct}_1, k), r_1)
  \gets \mathsf{Encaps}_1\text{-}\mathsf{rleak}(\mathsf{hdr})} \\
\mathsf{epochKey} \gets \mathsf{KDF}_{\mathsf{OK}}(k, \mathsf{ep}) \\
\mathsf{auth}' \gets \mathsf{Auth.Update}(\mathsf{auth}, \mathsf{ep}, \mathsf{epochKey}) \\

\Return ((\mathsf{ep}, \mathsf{auth}', \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1), \\
    \qquad \mathsf{ct}_1, (\mathsf{ep}, \mathsf{epochKey}), \boxed{r_1})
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

::::::gameGrid
:::::gameCell "\\textsf{Receive}" (kind := "game") (tag := "spqr-receive")
$`\begin{array}{l}
\mathsf{Rec}(\mathsf{st}, (t, p)):
  \pcomment{\mathsf{ep}\text{: the epoch of }\mathsf{st}} \\
  \quad \pif\ t < \mathsf{ep} \ \pthen\ \Return((\bot, \bot), t - 1, \mathsf{st})
    \pcomment{\text{earlier epoch: ignored}} \\[0.6em]

  \quad \pcommentline{
    \text{later epoch: accepted only while }\mathsf{ct}_2\text{ is being streamed,}} \\
  \quad \pcommentline{\text{otherwise rejected with }\mathsf{epochOutOfRange}} \\
  \quad \pif\ t > \mathsf{ep} \ \pthen \\
    \qquad \req \mathsf{st} = \mathsf{Ct2Sampled}(\mathsf{ep}, \mathsf{auth}, \mathsf{encoder}) \\
    \qquad \mathsf{core} \gets \mathsf{RecvNextEpoch}((\mathsf{ep}, \mathsf{auth}), t) \\
    \qquad \pcommentline{\text{enter epoch }t\text{ as encapsulation-key sender}} \\
    \qquad \Return((\bot, \bot), t - 1, \mathsf{KeysUnsampled}(\mathsf{core})) \\[0.6em]

  \quad \mathsf{out} \gets (\bot, \bot);
  \quad \mathsf{st}' \gets \mathsf{st}
    \pcomment{\text{pairs not listed below are ignored}} \\[0.6em]

  \quad \pcommentline{\text{first }\mathsf{ct}_1\text{ chunk while streaming the header:}} \\
  \quad \pcommentline{\text{the header got through, so release }\mathsf{ek}} \\
  \quad \pif\ \mathsf{st} =
      \mathsf{KeysSampled}(\mathsf{ep}, \mathsf{auth}, \mathsf{pk}, \mathsf{sk}, \mathsf{encoder})
    \wedge p = \mathsf{Ct1}(\chunk) \ \pthen \\
    \qquad (\mathsf{core}, \mathsf{ek}) \gets
      \mathsf{SendEk}(\mathsf{ep}, \mathsf{auth}, \mathsf{pk}, \mathsf{sk}) \\
    \qquad \mathsf{st}' \gets
      \mathsf{HeaderSent}(
        \mathsf{core}, \mathsf{Enc}(\mathsf{ek}),
        \mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_1}, \chunk)) \\[0.6em]

  \quad \pcommentline{
    \mathsf{ct}_1\text{ chunk while streaming }\mathsf{ek}
    \text{: collect }\mathsf{ct}_1\text{; once decoded, store it}} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{HeaderSent}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{encoder}, \mathsf{decoder})
    \wedge p = \mathsf{Ct1}(\chunk) \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{ct}_1 \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{ct}_1 = \bot \ \pthen\ \mathsf{st}' \gets
      \mathsf{HeaderSent}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{encoder}, \mathsf{decoder}) \\
    \qquad \pelse\ \mathsf{st}' \gets
      \mathsf{Ct1Received}(
        \mathsf{RecvCt1}((\mathsf{ep}, \mathsf{auth}, \mathsf{sk}), \mathsf{ct}_1),
        \mathsf{encoder}) \\[0.6em]

  \quad \pcommentline{
    \text{first }\mathsf{ct}_2\text{ chunk: }\mathsf{ek}
    \text{ got through, so start collecting }\mathsf{ct}_2} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{Ct1Received}(\mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1, \mathsf{encoder})
    \wedge p = \mathsf{Ct2}(\chunk) \ \pthen \\
    \qquad \mathsf{st}' \gets
      \mathsf{EkSentCt1Received}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1,
        \mathsf{Add}(\mathsf{Empty}_{\mathsf{ct}_2}, \chunk)) \\[0.6em]

  \quad \pcommentline{
    \mathsf{ct}_2\text{ chunk: once decoded, decapsulate, output the epoch key,}} \\
  \quad \pcommentline{\text{and enter the next epoch as ciphertext sender}} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{EkSentCt1Received}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1, \mathsf{decoder})
    \wedge p = \mathsf{Ct2}(\chunk) \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{data} \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{data} = \bot \ \pthen\ \mathsf{st}' \gets
      \mathsf{EkSentCt1Received}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1, \mathsf{decoder}) \\
    \qquad \pelse\ (\mathsf{core}, \mathsf{out}) \gets
      \mathsf{RecvCt2}((\mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1), \mathsf{data}) \\
      \qquad \quad \ \ \mathsf{st}' \gets
        \mathsf{NoHeaderReceived}(\mathsf{core}, \mathsf{Empty}_{\mathsf{hdr}}) \\
      \qquad \quad \pcommentline{\bot\text{ on a bad tag: }\mathsf{macVerifyFailed}} \\[0.6em]

  \quad \pcommentline{\text{header chunk: once decoded, verify the header tag}} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{NoHeaderReceived}(\mathsf{ep}, \mathsf{auth}, \mathsf{decoder})
    \wedge p = \mathsf{Hdr}(\chunk) \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{data} \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{data} = \bot \ \pthen\ \mathsf{st}' \gets
      \mathsf{NoHeaderReceived}(\mathsf{ep}, \mathsf{auth}, \mathsf{decoder}) \\
    \qquad \pelse\ \mathsf{st}' \gets
      \mathsf{HeaderReceived}(
        \mathsf{RecvHeader}((\mathsf{ep}, \mathsf{auth}), \mathsf{data}),
        \mathsf{Empty}_{\mathsf{ek}}) \\
      \qquad \quad \pcommentline{\bot\text{ on a bad tag: }\mathsf{macVerifyFailed}} \\[0.6em]

  \quad \pcommentline{
    \mathsf{ek}\text{ chunk while streaming }\mathsf{ct}_1
    \text{: once decoded, validate }\mathsf{ek}} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{Ct1Sampled}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1, \mathsf{encoder},
        \mathsf{decoder}) \\
      \qquad \qquad \wedge p = \mathsf{Ek}(\chunk) \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{ek} \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{ek} = \bot \ \pthen \\
      \qquad \quad \mathsf{st}' \gets
        \mathsf{Ct1Sampled}(
          \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1,
          \mathsf{encoder}, \mathsf{decoder}) \\
    \qquad \pelse\ \mathsf{core} \gets
      \mathsf{RecvEk}(
        (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1), \mathsf{ek}) \\
      \qquad \quad \ \ \mathsf{st}' \gets
        \mathsf{EkReceivedCt1Sampled}(\mathsf{core}, \mathsf{encoder}) \\
      \qquad \quad \pcommentline{
        \bot\text{ when }\mathsf{ek}\text{ does not match }\mathsf{hdr}\text{: }
        \mathsf{erroneousDataReceived}} \\[0.6em]

  \quad \pcommentline{
    \mathsf{ek}\text{ chunk acknowledging }\mathsf{ct}_1
    \text{: stop streaming }\mathsf{ct}_1\text{;}} \\
  \quad \pcommentline{
    \text{once }\mathsf{ek}\text{ is decoded, validate it and compute }\mathsf{ct}_2} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{Ct1Sampled}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1, \mathsf{encoder},
        \mathsf{decoder}) \\
      \qquad \qquad \wedge p = \mathsf{EkCt1Ack}(\chunk) \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{ek} \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{ek} = \bot \ \pthen \\
      \qquad \quad \mathsf{st}' \gets
        \mathsf{Ct1Acknowledged}(
          \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1,
          \mathsf{decoder}) \\
    \qquad \pelse\ \mathsf{core} \gets
      \mathsf{RecvEk}(
        (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1), \mathsf{ek}) \\
      \qquad \quad \pcommentline{
        \bot\text{ when }\mathsf{ek}\text{ does not match }\mathsf{hdr}\text{: }
        \mathsf{erroneousDataReceived}} \\
      \qquad \quad \ \ (\mathsf{core}', (\mathsf{ct}_2, \mathsf{tag})) \gets
        \mathsf{SendCt2}(\mathsf{core}) \\
      \qquad \quad \ \ \mathsf{st}' \gets
        \mathsf{Ct2Sampled}(\mathsf{core}', \mathsf{Enc}(\mathsf{ct}_2, \mathsf{tag})) \\[0.6em]

  \quad \pcommentline{
    \mathsf{ct}_1\text{ acknowledged after }\mathsf{ek}
    \text{ was validated: compute }\mathsf{ct}_2} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{EkReceivedCt1Sampled}(\mathsf{core}, \mathsf{encoder}) \\
      \qquad \qquad \wedge (p = \mathsf{Ct1Ack} \vee p = \mathsf{EkCt1Ack}(\chunk)) \ \pthen \\
    \qquad (\mathsf{core}', (\mathsf{ct}_2, \mathsf{tag})) \gets \mathsf{SendCt2}(\mathsf{core}) \\
    \qquad \mathsf{st}' \gets
      \mathsf{Ct2Sampled}(\mathsf{core}', \mathsf{Enc}(\mathsf{ct}_2, \mathsf{tag})) \\[0.6em]

  \quad \pcommentline{\mathsf{ek}\text{ chunk after }\mathsf{ct}_1\text{ was acknowledged:}} \\
  \quad \pcommentline{\text{once decoded, validate }\mathsf{ek}\text{ and compute }\mathsf{ct}_2} \\
  \quad \pelse\ \pif\ \mathsf{st} =
      \mathsf{Ct1Acknowledged}(
        \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1,
        \mathsf{decoder}) \\
      \qquad \qquad \wedge p \in \{\mathsf{Ek}(\chunk), \mathsf{EkCt1Ack}(\chunk)\} \ \pthen \\
    \qquad \mathsf{decoder} \gets \mathsf{Add}(\mathsf{decoder}, \chunk);
    \quad \mathsf{ek} \gets \mathsf{Decode}(\mathsf{decoder}) \\
    \qquad \pif\ \mathsf{ek} = \bot \ \pthen \\
      \qquad \quad \mathsf{st}' \gets
        \mathsf{Ct1Acknowledged}(
          \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1,
          \mathsf{decoder}) \\
    \qquad \pelse\ \mathsf{core} \gets
      \mathsf{RecvEk}(
        (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1), \mathsf{ek}) \\
      \qquad \quad \pcommentline{
        \bot\text{ when }\mathsf{ek}\text{ does not match }\mathsf{hdr}\text{: }
        \mathsf{erroneousDataReceived}} \\
      \qquad \quad \ \ (\mathsf{core}', (\mathsf{ct}_2, \mathsf{tag})) \gets
        \mathsf{SendCt2}(\mathsf{core}) \\
      \qquad \quad \ \ \mathsf{st}' \gets
        \mathsf{Ct2Sampled}(\mathsf{core}', \mathsf{Enc}(\mathsf{ct}_2, \mathsf{tag})) \\[0.6em]

  \quad \Return(\mathsf{out}, t - 1, \mathsf{st}')
\end{array}`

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
    -- states.rs:282-531, stale rows
    ignore
  else if st.epoch < msg.epoch then
    match st with
    | .ct2Sampled core _ =>
        -- states.rs:522-531, successor epoch with any payload
        match CtSender.recvNextEpoch core msg.epoch with
        | some next => .ok ⟨msg.epoch - 1, none, .keysUnsampled next⟩
        | none => .error (.epochOutOfRange msg.epoch)
    | _ =>
        -- states.rs:284-481, future epoch
        .error (.epochOutOfRange msg.epoch)
  else
    match st, msg.payload with
    | .keysUnsampled _, _ =>
        -- states.rs:282-287, cell 1
        ignore
    | .keysSampled core _, .ct1 chunk =>
        -- states.rs:289-305, cell 2
        let (core', ek) := EkSender.sendEk P core
        .ok ⟨msg.epoch - 1, none,
          .headerSent core' (EncoderState.init P.ecpEk ek)
            (P.decCt1.addChunk P.decCt1.empty chunk)⟩
    | .headerSent core enc dec, .ct1 chunk =>
        -- states.rs:307-330, cell 3
        let dec' := P.decCt1.addChunk dec chunk
        match P.decCt1.decodedPayload dec' with
        | some c1 => .ok ⟨msg.epoch - 1, none, .ct1Received (EkSender.recvCt1 P core c1) enc⟩
        | none => .ok ⟨msg.epoch - 1, none, .headerSent core enc dec'⟩
    | .ct1Received core _, .ct2 chunk =>
        -- states.rs:332-348, cell 4
        .ok ⟨msg.epoch - 1, none,
          .ekSentCt1Received core (P.decCt2.addChunk P.decCt2.empty chunk)⟩
    | .ekSentCt1Received core dec, .ct2 chunk =>
        -- states.rs:350-380, cell 5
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
        -- states.rs:380-405, cell 6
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
        -- states.rs:405-412, cell 7
        ignore
    | .ct1Sampled core enc dec, .ek chunk =>
        -- states.rs:412-458, cell 8
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, .ekReceivedCt1Sampled core' enc⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Sampled core enc dec'⟩
    | .ct1Sampled core _ dec, .ekCt1Ack chunk =>
        -- states.rs:412-458, cell 9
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
        -- states.rs:460-478 and states.rs:466-473, cell 11
        .ok ⟨msg.epoch - 1, none, completeCt2 P auth core⟩
    | .ekReceivedCt1Sampled core _, .ekCt1Ack _ =>
        -- states.rs:460-478, cell 12
        .ok ⟨msg.epoch - 1, none, completeCt2 P auth core⟩
    | .ekReceivedCt1Sampled _ _, .ek _ =>
        -- states.rs:460-478, cell 13
        ignore
    | .ct1Acknowledged core dec, .ek chunk =>
        -- states.rs:479-520 and states.rs:487, cell 14
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, completeCt2 P auth core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Acknowledged core dec'⟩
    | .ct1Acknowledged core dec, .ekCt1Ack chunk =>
        -- states.rs:479-520, cell 15
        let dec' := P.decEk.addChunk dec chunk
        match P.decEk.decodedPayload dec' with
        | some ek =>
            match CtSender.recvEk P core ek with
            | some core' => .ok ⟨msg.epoch - 1, none, completeCt2 P auth core'⟩
            | none => .error .erroneousDataReceived
        | none => .ok ⟨msg.epoch - 1, none, .ct1Acknowledged core dec'⟩
    | .ct2Sampled _ _, _ =>
        -- states.rs:522-531, cell 16
        ignore
    | _, _ =>
        -- states.rs:275-533, cell 17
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

:::::gameCell "\\textsf{Receive helpers}" (kind := "compact")
$`\begin{array}{l}
\mathsf{RecvNextEpoch}((\mathsf{ep}, \mathsf{auth}), t) \\
\hline

\pcommentline{\text{ciphertext sender}} \\
\req t = \mathsf{ep} + 1 \\

\Return (\mathsf{ep} + 1, \mathsf{auth})
\end{array}`

:::leanPillCaption "recvNextEpoch"
:::

```anchor CtSender_recvNextEpoch (project := ".") (module := SecureMessaging.SCKA.SPQR.Unchunked)
/-- Return the encapsulation-key-sender state exactly when `t` is the successor epoch. -/
def recvNextEpoch (st : Ct2Sent AuthState) (t : ℕ) : Option (EkSender.KeysUnsampled AuthState) :=
  if t = st.ep + 1 then some ⟨st.ep + 1, st.authSt⟩ else none
```

$`\begin{array}{l}
\mathsf{SendEk}(\mathsf{ep}, \mathsf{auth}, \mathsf{pk}, \mathsf{sk}) \\
\hline

\pcommentline{\text{encapsulation-key sender}} \\
(\mathsf{hdr}, \mathsf{ek}) \gets \mathsf{pk} \\

\Return ((\mathsf{ep}, \mathsf{auth}, \mathsf{sk}), \mathsf{ek})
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
\mathsf{RecvCt1}((\mathsf{ep}, \mathsf{auth}, \mathsf{sk}), \mathsf{ct}_1) \\
\hline

\pcommentline{\text{encapsulation-key sender}} \\

\Return (\mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1)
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
\mathsf{RecvCt2}(
    (\mathsf{ep}, \mathsf{auth}, \mathsf{sk}, \mathsf{ct}_1),
    (\mathsf{ct}_2, \mathsf{tag})) \\
\hline

\pcommentline{\text{encapsulation-key sender}} \\
k \gets \mathsf{Decaps}(\mathsf{sk}, (\mathsf{ct}_1, \mathsf{ct}_2)) \\
\req k \ne \bot \\

\mathsf{epochKey} \gets \mathsf{KDF}_{\mathsf{OK}}(k, \mathsf{ep}) \\
\mathsf{auth}' \gets \mathsf{Auth.Update}(\mathsf{auth}, \mathsf{ep}, \mathsf{epochKey}) \\
\req \mathsf{Auth.Verify}_C(\mathsf{auth}', \mathsf{ep}, (\mathsf{ct}_1, \mathsf{ct}_2), \mathsf{tag}) \\

\Return ((\mathsf{ep} + 1, \mathsf{auth}'), (\mathsf{ep}, \mathsf{epochKey}))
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
\mathsf{RecvHeader}((\mathsf{ep}, \mathsf{auth}), (\mathsf{hdr}, \mathsf{tag})) \\
\hline

\pcommentline{\text{ciphertext sender}} \\
\req \mathsf{Auth.Verify}_H(\mathsf{auth}, \mathsf{ep}, \mathsf{hdr}, \mathsf{tag}) \\

\Return (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr})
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
\mathsf{RecvEk}(
    (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1),
    \mathsf{ek}) \\
\hline

\pcommentline{\text{ciphertext sender}} \\
\req \mathsf{Valid}(\mathsf{hdr}, \mathsf{ek}) \\

\Return (\mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1, \mathsf{ek})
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
\mathsf{SendCt2}(
    \mathsf{ep}, \mathsf{auth}, \mathsf{hdr}, \mathsf{encapsSt}, \mathsf{ct}_1, \mathsf{ek}) \\
\hline

\pcommentline{\text{ciphertext sender}} \\
\mathsf{ct}_2 \gets \mathsf{Encaps}_2(\mathsf{encapsSt}, \mathsf{hdr}, \mathsf{ek}) \\
\mathsf{tag} \gets \mathsf{Auth.Mac}_C(\mathsf{auth}, \mathsf{ep}, (\mathsf{ct}_1, \mathsf{ct}_2)) \\

\Return ((\mathsf{ep}, \mathsf{auth}), (\mathsf{ct}_2, \mathsf{tag}))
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
:::::
::::::

*SCKA scheme.* $`\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the SCKA scheme with
$`\mathcal I_{\mathsf{init}}` as initial-key space and $`E` as derived-key space. Its algorithms
are $`\Init\text{-}\KeyGen,\ \InitA,\ \InitB` and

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

:::defTitle "spqr_protocol_correctness" "SPQR protocol correctness"
:::

::::theorem "spqr_protocol_correctness" (parent := "cka_protocols_spqr") (lean := "SPQR.correctness_error_le, SPQR.v1Scheme_correctness_error_le") (tags := "gh-269") (uses := "spqr_chunked_scheme, spqr_protocol_spec, scka_correctness, erasure_code_correctness, erasure_code_streaming, incremental_kem_det")
Let $`\Pi=\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the SPQR protocol
({bpref "spqr_chunked_scheme"}[]) for a parameter set $`P`, a ratcheted authenticator
$`\mathsf{Auth}`, and an initial-key generator $`\Init\text{-}\KeyGen`. Let $`\varepsilon` be the
correctness error of the KEM of $`P`. Assume that the decoders of the four
streams of $`P` are sound for their erasure codes ({bpref "erasure_code_streaming"}[]). Then for
every SCKA correctness adversary $`\adv` making at most $`q` send queries in total,

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\adv)=1\bigr]\le q\varepsilon.`

For {bpref "spqr_protocol_spec"}[SPQR v1], the decoders are sound because the SPQR
Reed–Solomon codes are correct, and $`\varepsilon` is the correctness error of ML-KEM-768.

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

:::leanPillCaption "v1Scheme_correctness_error_le"
:::

```anchor SPQR_v1Scheme_correctness_error_le (project := ".") (module := SecureMessaging.SCKA.SPQR.Correctness)
theorem v1Scheme_correctness_error_le {AuthState EpochKey Mac : Type}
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
    (auth : RatchetedAuthenticator (MLKEM.Bytes 32) EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac)
    (adv : SCKAScheme.SCKACorrectnessAdversary (Chunked.Message (Chunk GF16)))
    (q : ℕ) (hq : SCKAScheme.SendQueryBound adv q) :
    1 - Pr{let x ← (SCKAScheme.correctnessExp
        (v1Scheme kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
          parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
          parseCt2_serializeCt2 auth) adv)}[x = true] ≤
      (q : ℝ≥0∞) * MLKEM.mlkem768Scheme.correctnessError ProbCompRuntime.probComp
```
::::

:::defTitle "spqr_vulnerable_epochs" "SPQR vulnerable epochs"
:::

:::::::definition "spqr_vulnerable_epochs" (parent := "cka_protocols_spqr") (lean := "SPQR.vuln, SPQR.Chunked.PartyState.authEpoch, SPQR.leakEpochs, SPQR.scheme_sendArleak_exposure") (uses := "spqr_chunked_scheme, scka_oracles")
Let $`\mathsf{St}` be the space of {bpref "spqr_chunked_scheme"}[SPQR party states] and
$`R` the space of randomness outputs of a leaking send. Let $`\mathsf{st}\in\mathsf{St}` be a
party's state immediately before a corruption or a leaking send, and let $`e` be the epoch stored
in $`\mathsf{st}`. Both parties use the following exposure functions in the
{bpref "scka_oracles"}[SCKA security game].

*State corruption.* We recall two predicates from the
{cellref "spqr-state-predicates"}[definition of the SPQR party state].

- $`\textcolor{#6b3596}{\mathsf{holdsSecret}}(\mathsf{st})` holds iff $`\mathsf{st}` stores the
  decapsulation key or the first-stage encapsulation state of epoch $`e`.
- $`\textcolor{#6b3596}{\mathsf{authUpdated}}(\mathsf{st})` holds iff the authenticator state
  stored in $`\mathsf{st}` has already been updated with the epoch key of $`e`.

The function $`\mathsf{vuln}^{\mathsf{corr}}:\mathsf{St}\to\mathcal P_{\mathrm{fin}}(\mathbb N)`
gives the epochs exposed by revealing $`\mathsf{st}`.

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{holdsSecret}(\mathsf{st}), \\
  \{e\}        & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \neg \mathsf{authUpdated}(\mathsf{st}), \\
  \{e + 1\}    & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \mathsf{authUpdated}(\mathsf{st}).
\end{cases}`

*Leaking send.* The function
$`\mathsf{vuln}^{\mathsf{rleak}}:\mathsf{St}\times R\to\mathcal P_{\mathrm{fin}}(\mathbb N)`
gives the epochs exposed by revealing the randomness output $`r\in R` of a leaking send from
$`\mathsf{st}`: $`\emptyset` if $`r=\bot` (no coins) and $`\{e,e+1\}` otherwise.
For every randomness output $`r` of
{cellref "spqr-send-rleak"}[$`\mathsf{Send}\text{-}\mathsf{rleak}(\mathsf{st})`],
$`r\ne\bot` iff {cellref "spqr-state-predicates"}[$`\mathsf{samplesRand}(\mathsf{st})`] holds, so

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}, r) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{samplesRand}(\mathsf{st}), \\
  \emptyset    & \text{if } \neg \mathsf{samplesRand}(\mathsf{st}).
\end{cases}`

The corruption and leaking-send oracles reject a query whose exposure set contains a previously
challenged epoch. Otherwise they add the set to $`\mathsf{Exposed}`. The challenge oracle
rejects $`\OChall(t)` for every $`t\in\mathsf{Exposed}`.

::::::gameGrid
:::::gameCell "\\textsf{Illustration: what corruptions and leaking sends expose}" (kind := "game")
Let $`a_e` be the authenticator state at the start of epoch $`e` and $`k_e` the epoch key of $`e`.
Red cells mark exposed epochs.

:::spqrVulnerableEpochs
:::

Given $`a_e`, the adversary can rule out a candidate $`x` for $`k_e` if the honest ciphertext tag
for $`e` fails verification under $`\mathsf{Auth.Update}(a_e,e,x)`.
The {cellref "spqr-key-agreement"}[encapsulation-key sender]'s decapsulation key, the
{cellref "spqr-key-agreement"}[ciphertext sender]'s $`\mathsf{encapsSt}`, and
{cellref "spqr-transition-diagram"}[fresh send coins] can each reveal $`k_e`. Together, $`a_e`
and $`k_e` determine $`a_{e+1}`. The policy exposes $`e+1` in each of these cases, whether or not
$`a_e` is also revealed. The ciphertext sender already stores $`a_{e+1}` while it retains
$`\mathsf{encapsSt}`.
:::::
::::::

:::leanCompare "Exposure policy"
```anchor SPQR_vuln (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
def vuln (P : SPQR.Parameters ProbComp) (AuthState : Type) :
    SCKAScheme.VulnerableEpochs (PartyState P AuthState)
      (Braid.SendRand P.det.KeygenRand P.det.Encaps1Rand) where
  corrupt st := if st.holdsSecret then {st.epoch, st.epoch + 1} else {st.authEpoch}
  rleak st coins := match coins with
    | .none => ∅
    | .keygen _ | .encaps1 _ => {st.epoch, st.epoch + 1}
```

```anchor SPQR_authEpoch (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Basic)
def Chunked.PartyState.authEpoch (st : PartyState P AuthState) : ℕ :=
  if st.authUpdated then st.epoch + 1 else st.epoch
```
:::
:::::::

:::defTitle "spqr_protocol_security" "SPQR protocol security"
:::

::::theorem "spqr_protocol_security" (parent := "cka_protocols_spqr") (lean := "SPQR.indistinguishability, SPQR.security, SPQR.correctness_failure_le_security, SPQR.kemReduction, SPQR.kdfReduction, SPQR.authReduction, SPQR.v1Scheme_security") (tags := "gh-270") (uses := "spqr_parameters, spqr_chunked_scheme, spqr_vulnerable_epochs, mlkem_braid_auth_key_hiding, scka_security, scka_oracles, incremental_kem_det, erasure_code_streaming, kdf_context_game, spqr_protocol_spec, erasure_code_correctness")
Let $`\Pi=\mathsf{SPQR}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "spqr_chunked_scheme"}[SPQR protocol] for an {bpref "spqr_parameters"}[SPQR parameter set]
$`P` with {bpref "incremental_kem_det"}[incremental KEM] $`\Gamma`, a ratcheted authenticator
$`\mathsf{Auth}`, and an initial-key generator $`\Init\text{-}\KeyGen`. Let $`\varepsilon` be the
correctness error of $`\Gamma`, and assume that each
{bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.

Let $`\mathcal A` be an adversary in the SCKA security game for $`\Pi` with the exposure policy
defined in {bpref "spqr_vulnerable_epochs"}[], and let $`q\in\mathbb N` be such that $`\mathcal A`
makes at most $`q` {bpref "scka_oracles"}[sends], counting the ordinary and leaking sends of both
parties. Then the KEM, key-derivation, and authenticator adversaries
$`\mathcal B_{\mathsf{KEM}}`, $`\mathcal B_{\mathsf{KDF}}`, and $`\mathcal B_{\mathsf{Auth}}`
constructed from $`(\mathcal A,q)` satisfy

$$`\begin{gathered}
\Adv{\mathsf{guess}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=2q\left(
        \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B_{\mathsf{KEM}})
      + \Adv{\mathsf{KDF}}{\mathsf{KDF}_{\mathsf{OK}}}(\mathcal B_{\mathsf{KDF}})
      \right)
    + \frac q2\Adv{\mathsf{hide}}{\mathsf{Auth}}(\mathcal B_{\mathsf{Auth}}).
\end{gathered}`

* $`\Adv{\mathsf{guess}}{\mathsf{SCKA},\Pi}` is the {bpref "scka_security"}[SCKA guessing advantage].
* $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` is the {bpref "scka_security"}[SCKA security advantage],
  whose game also counts a failed correctness assertion as a win. An assertion fails with
  probability at most $`q\varepsilon` for either challenge bit, hence the extra $`q\varepsilon`.
* $`\Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}` is the absolute difference in acceptance
  probability when the KEM adversary receives the public key, the challenge ciphertext, and either
  its encapsulated key or an independent uniform key.
* $`\Adv{\mathsf{KDF}}{\mathsf{KDF}_{\mathsf{OK}}}` is the advantage in the
  {bpref "kdf_context_game"}[key-derivation game with an adversarially chosen label].
* $`\Adv{\mathsf{hide}}{\mathsf{Auth}}` is the
  {bpref "mlkem_braid_auth_key_hiding"}[authenticator key-hiding advantage] for initial keys
  drawn by $`\Init\text{-}\KeyGen`, as in the SCKA game.

For {bpref "spqr_protocol_spec"}[SPQR v1], the decoders are sound because the SPQR Reed–Solomon
codes are correct, and both bounds hold with the IND-CPA advantage and the correctness error of
ML-KEM-768 in place of those of $`\Gamma`.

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
    SCKAScheme.sckaGuessAdvantage scka adv V V ≤
      2 * q * (P.det.toKEM.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * Braid.authHideAdvantage auth sampleInitKey 𝓑_Auth + q * ε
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
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * Braid.authHideAdvantage auth sampleInitKey 𝓑_Auth + 2 * q * ε
```

:::leanPillCaption "correctness_failure_le_security ($`\\Pr[\\text{assertion fails}]\\le q\\varepsilon`)"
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
def kdfReduction : Braid.KDFContextAdversary P.EpochKey where
  State := Step P InitKey × P.PK × P.C
  context := do
    let s ← sampleStep sampleInitKey q
    let (pk, _) ← P.det.toKEM.keygen
    let (c, _) ← P.det.toKEM.encaps pk
    pure (s.epoch, (s, pk, c))
  guess st y := stepOutput auth sampleInitKey adv st.1 st.2.1 st.2.2 y
```

:::leanPillCaption "authReduction ($`\\mathcal B_{\\mathsf{Auth}}`)"
:::

```anchor authReduction (project := ".") (module := SecureMessaging.SCKA.SPQR.Security.Reduction.Reductions)
def authReduction : Braid.AuthHideAdversary P.EpochKey AuthState P.det.PKheader
    (P.det.C₁ × P.det.C₂) P.Mac where
  State := Context P InitKey × P.PK × P.C
  context := do
    let ctx ← sampleContext sampleInitKey q
    let (pk, _) ← P.det.toKEM.keygen
    let (c, _) ← P.det.toKEM.encaps pk
    pure (ctx.e, (ctx, pk, c))
  guess st y h :=
    simRun (withHidden auth h st.1.e) sampleInitKey adv st.1.e st.1.d st.1.ik st.2.1
      (P.det.splitC st.2.2).1 (P.det.splitC st.2.2).2 y y
```

:::leanPillCaption "v1Scheme_security"
:::

```anchor SPQR_v1Scheme_security (project := ".") (module := SecureMessaging.SCKA.SPQR.Security)
theorem v1Scheme_security {AuthState EpochKey Mac : Type}
    [SampleableType EpochKey] [DecidableEq EpochKey]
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
    (auth : RatchetedAuthenticator (MLKEM.Bytes 32) EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac) :
    let P := v1Parameters kdfOK serializeHdr parseHdr parseHdr_serializeHdr serializeEk parseEk
      parseEk_serializeEk serializeCt1 parseCt1 parseCt1_serializeCt1 serializeCt2 parseCt2
      parseCt2_serializeCt2
    ∀ (adv : SecurityAdversary P AuthState) (q : ℕ), SCKAScheme.SecuritySendQueryBound adv q →
      let scka := scheme P auth v1InitKeyGen
      let V := vuln P AuthState
      let 𝓑_KEM := kemReduction auth v1InitKeyGen adv q
      let 𝓑_KDF := kdfReduction auth v1InitKeyGen adv q
      let 𝓑_Auth := authReduction auth v1InitKeyGen adv q
      let ε := (MLKEM.mlkem768Scheme.correctnessError ProbCompRuntime.probComp).toReal
      let β := 2 * q * (MLKEM.mlkem768Scheme.IND_CPA_Advantage ProbCompRuntime.probComp
            ⟨𝓑_KEM.State, 𝓑_KEM.preChallenge, 𝓑_KEM.postChallenge⟩).toReal +
          2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
          (q / 2 : ℝ) * Braid.authHideAdvantage auth v1InitKeyGen 𝓑_Auth
      SCKAScheme.sckaGuessAdvantage scka adv V V ≤ β + q * ε ∧
        SCKAScheme.sckaSecAdvantage scka adv V V ≤ β + 2 * q * ε
```
::::

:::defTitle "spqr_protocol_spec" "SPQR v1 instance"
:::

:::::::definition "spqr_protocol_spec" (parent := "cka_protocols_spqr") (lean := "SPQR.v1Incremental, SPQR.v1ErasureCodePayload, SPQR.v1Parameters, SPQR.v1InitKeyGen, SPQR.v1Scheme") (tags := "gh-268") (uses := "spqr_parameters, spqr_chunked_scheme, spqr_reed_solomon_code, incremental_kem_from_ml_kem_spec")
The *v1 parameter set* $`P_{\mathsf{v1}}` uses
{bpref "incremental_kem_from_ml_kem_spec"}[ML-KEM-768 with explicit coins] and the
{bpref "spqr_reed_solomon_code"}[SPQR Reed–Solomon codes] over 32-byte symbols.
The v1 {cellref "spqr-init-keygen"}[initial-key generator] samples uniformly from
$`\mathcal I_{\mathsf{init}}=\{0,1\}^{256}` to model the 32-byte key supplied by
[Signal's PQXDH integration](https://signal.org/docs/specifications/doubleratchet/#integration-with-pqxdh).
The Lean v1 scheme takes as parameters the authenticator $`\mathsf{Auth}`, the epoch-key space
$`E`, the tag space $`T`, the function $`\mathsf{KDF}_{\mathsf{OK}}`, and the serialization and
parsing maps of the four payloads. The first panel below describes the authenticator of Signal's
implementation, which is not instantiated in Lean.

:::leanPillCaption "Init-KeyGen"
:::

```anchor SPQR_v1InitKeyGen (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
def v1InitKeyGen : ProbComp (MLKEM.Bytes 32) := $ᵗ (MLKEM.Bytes 32)
```

::::::gameGrid
:::::gameCell "\\textsf{Authenticator in Signal v1}" (kind := "game") (tag := "spqr-v1-authenticator")
In [Signal's implementation](https://github.com/signalapp/SparsePostQuantumRatchet/blob/f2589fef855c10f39d72634dab3d14654dd410bf/src/authenticator.rs#L26-L104),
the authenticator state $`s=(r,m)` consists of a 32-byte root key $`r` and a 32-byte MAC key $`m`.
Let $`Z` be 32 zero bytes and $`b_e` the eight-byte big-endian encoding of epoch $`e`.
Each label $`L_U,L_H,L_C` begins with `Signal_PQCKA_V1_MLKEM768:` and ends with
`Authenticator Update`, `ekheader`, or `ciphertext`, respectively.

$`\begin{aligned}
  \mathsf{Auth.Init}(I_{\mathsf{CKA}},e)
    &= \mathsf{Auth.Update}((Z,Z),e,I_{\mathsf{CKA}}) \\[0.4em]
  \mathsf{Auth.Update}((r,m),e,k)
    &= (r',m') \\
  r' \mathbin\Vert m'
    &= \mathsf{HKDF\text{-}SHA256}(Z,\,r \mathbin\Vert k,\,L_U \mathbin\Vert b_e,\,64) \\[0.4em]
  \mathsf{Auth.Mac}_H(s,e,h)
    &= \mathsf{HMAC\text{-}SHA256}(m,\,L_H \mathbin\Vert b_e \mathbin\Vert h) \\
  \mathsf{Auth.Mac}_C(s,e,(c_1,c_2))
    &= \mathsf{HMAC\text{-}SHA256}(m,\,L_C \mathbin\Vert b_e \mathbin\Vert c_1 \mathbin\Vert c_2).
\end{aligned}`

HKDF takes the salt, input key material, info, and output length in bytes, in that order.
The header $`h` and ciphertext components $`c_1,c_2` are byte strings.
$`\mathsf{Auth.Verify}_H` and $`\mathsf{Auth.Verify}_C` accept iff the supplied tag equals the
corresponding recomputed tag.
:::::
::::::

::::::gameGrid
:::::gameCell "\\textsf{Coin samplers}" (kind := "game")
$`\begin{array}{l}
\mathcal D_K = U(B_{64});
  \quad r_K = d \mathbin\Vert z  \pcomment{d, z \in B_{32}} \\
\mathcal D_1 = U(B_{32})
  \pcomment{U(B_n)\text{: uniform on the byte strings }B_n\text{ of length }n}
\end{array}`

:::leanPillCaption "mlkemIncrementalDet"
:::

```anchor mlkemIncrementalDet (project := ".") (module := SecureMessaging.KEM.IncrementalKEM.FromMLKEM)
def mlkemIncrementalDet (p : ParameterSet) (ring : NTTRingOps)
    (prims : Primitives (ParameterSet.params p)
      (Concrete.concreteEncoding (ParameterSet.params p))) :
    IncrementalKEMDet ProbComp SharedSecret
      (EncapsulationKey (ParameterSet.params p)
        (Concrete.concreteEncoding (ParameterSet.params p)))
      (DecapsulationKey (ParameterSet.params p)
        (Concrete.concreteEncoding (ParameterSet.params p)))
      (Ciphertext (ParameterSet.params p)
        (Concrete.concreteEncoding (ParameterSet.params p))) :=
  let inc := mlkemIncremental p ring prims
  { PKheader := inc.PKheader
    PKvector := inc.PKvector
    C₁ := inc.C₁
    C₂ := inc.C₂
    St := inc.St
    KeygenRand := Bytes 64
    Encaps1Rand := Message
    validPK := inc.validPK
    splitPK := inc.splitPK
    splitC := inc.splitC
    keygenDet := fun r => keygenInternal ring
      (Concrete.concreteEncoding (ParameterSet.params p)) prims (r.take 32) (r.drop 32)
    encaps1Det := incrementalEncaps1 ring prims
    encaps2Det := fun st _hdr vec => incrementalEncaps2 ring st vec
    decapsDet := fun sk c => some (decapsInternal ring
      (Concrete.concreteEncoding (ParameterSet.params p)) prims sk c)
    sampleKeygen := $ᵗ Bytes 64
    sampleEncaps1 := $ᵗ Message }
```
:::::
::::::

The four streams have the following payloads, senders, and message lengths $`k` of their codes.
A payload is decoded from $`k` chunks with distinct indices.

:::table +header (align := left)
*
  * Stream $`X`
  * Payload
  * Sender
  * Message length $`k`
*
  * $`\mathsf{hdr}`
  * $`(\mathsf{hdr},\mathsf{tag})`
  * Encapsulation-key sender
  * 3
*
  * $`\mathsf{ek}`
  * $`\mathsf{ek}`
  * Encapsulation-key sender
  * 36
*
  * $`\mathsf{ct}_1`
  * $`\mathsf{ct}_1`
  * Ciphertext sender
  * 30
*
  * $`\mathsf{ct}_2`
  * $`(\mathsf{ct}_2,\mathsf{tag})`
  * Ciphertext sender
  * 5
:::

:::leanPillCaption "v1Parameters"
:::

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

:::leanPillCaption "v1Incremental"
:::

```anchor SPQR_v1Incremental (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
abbrev v1Incremental : v1Det.toKEM.IncrementalStructure := v1Det.toIncremental
```

:::leanPillCaption "v1ErasureCodePayload"
:::

```anchor SPQR_v1ErasureCodePayload (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
noncomputable def v1ErasureCodePayload {M : Type} (k : ℕ) (hk : k ≤ 2 ^ 16) (hk_pos : 0 < k)
    (serialize : M → Fin k → Chunk GF16) (parse : (Fin k → Chunk GF16) → Option M)
    (parse_serialize : ∀ payload, parse (serialize payload) = some payload) :
    ErasureCodePayload M (Chunk GF16) :=
  { ec := erasureCode k hk hk_pos, serialize, parse, parse_serialize }
```

:::leanPillCaption "v1Scheme"
:::

```anchor SPQR_v1Scheme (project := ".") (module := SecureMessaging.SCKA.SPQR.Instances)
noncomputable def v1Scheme {AuthState EpochKey Mac : Type}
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
    (auth : RatchetedAuthenticator (MLKEM.Bytes 32) EpochKey AuthState
      v1Incremental.PKheader (v1Incremental.C₁ × v1Incremental.C₂) Mac) :
    SCKAScheme ProbComp (MLKEM.Bytes 32)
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
    auth v1InitKeyGen
```
:::::::

*References:*

- {Informal.citet SPQR}[]
- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SCKA25}[]
