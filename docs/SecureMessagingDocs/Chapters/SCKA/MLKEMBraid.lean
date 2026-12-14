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
import SecureMessaging.SCKA.MLKEMBraid.Security.Auth
import SecureMessaging.SCKA.SPQR.Correspondence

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

#doc (Manual) "ML-KEM Braid" =>

:::group "cka_protocols_mlkem_braid"
ML-KEM Braid ({Informal.citet MLKEM_Braid}[]).
:::

{bpref "mlkem_braid_spqr_correspondence"}[Compare ML-KEM Braid and SPQR]

:::defTitle "mlkem_braid_protocol_parameters" "ML-KEM Braid parameters"
:::

::::definition "mlkem_braid_protocol_parameters" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.Parameters") (uses := "incremental_kem_scheme, erasure_code_payload, erasure_code_streaming")
An *ML-KEM Braid parameter set* $`P` consists of

- an {bpref "incremental_kem_scheme"}[incremental KEM] $`\Gamma` with deterministic
  $`\mathsf{Encaps}_2` and $`\mathsf{Decaps}`,
- an epoch-key derivation $`\mathsf{KDF}_{\mathsf{OK}}:K\times\mathbb N\to E` and a tag space $`T`,
- four {bpref "erasure_code_payload"}[erasure codes] over a common alphabet $`\Sigma` with
  {bpref "erasure_code_streaming"}[stream decoders] for the tagged header, the public-key vector,
  $`\mathsf{ct}_1` and the tagged $`\mathsf{ct}_2`.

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

:::::::definition "mlkem_braid_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.scheme, Braid.State, Braid.State.holdsSecret, Braid.State.authUpdated, Braid.State.samplesRand, Braid.MessageType, Braid.Message, Braid.initA, Braid.initB, Braid.send, Braid.sendRleak, Braid.receive, Braid.recvSCKA, MLKEMBraid.mlkemBraidParameters, MLKEMBraid.mlkemBraidScheme") (tags := "gh-271") (uses := "mlkem_braid_protocol_parameters, ratcheted_authenticator, scka_scheme, incremental_kem_rand_leak, erasure_code_streaming, incremental_kem_from_ml_kem_spec, ml_kem_scheme, set_decoder")
The *ML-KEM Braid protocol* $`\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] of {Informal.citet MLKEM_Braid}[], Sections 2.3–2.6, with
{bpref "mlkem_braid_protocol_parameters"}[parameters] $`P`, a
{bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}` and
{bpref "incremental_kem_rand_leak"}[randomness leakage] for $`\Gamma`.

The parties start with a shared key sampled by $`\Init\text{-}\KeyGen` and swap roles each epoch. The encapsulation-key sender streams the header and
vector. The ciphertext sender can start streaming $`\mathsf{ct}_1` as soon as it verifies the
header. It sends $`\mathsf{ct}_2` once it has the vector and the acknowledgment of $`\mathsf{ct}_1`.

::::::gameGrid
:::::gameCell "\\textsf{Party states, message diagram and security predicates for one epoch}" (kind := "game") (tag := "braid-state-predicates")
Each party derives $`\mathsf{epochKey}=\mathsf{KDF}_{\mathsf{OK}}(k,e)` from its KEM key $`k`.
The header tag uses $`a_e` and the ciphertext tag uses
$`a_{e+1}=\mathsf{Auth.Update}(a_e,e,\mathsf{epochKey})`.

:::braidKeyAgreement
:::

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

:::leanPillCaption "holdsSecret"
:::

```anchor Braid_holdsSecret (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.holdsSecret : State P AuthState → Bool
  | .keysSampled .. | .headerSent .. | .ct1Received .. | .ekSentCt1Received ..
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. => true
  | _ => false
```

:::leanPillCaption "authUpdated"
:::

```anchor Braid_authUpdated (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.authUpdated : State P AuthState → Bool
  | .ct1Sampled .. | .ekReceivedCt1Sampled .. | .ct1Acknowledged .. | .ct2Sampled .. => true
  | _ => false
```

:::leanPillCaption "samplesRand"
:::

```anchor Braid_samplesRand (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def State.samplesRand : State P AuthState → Bool
  | .keysUnsampled .. | .headerReceived .. => true
  | _ => false
```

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

::::::gameGrid
:::::gameCell "\\textsf{Transitions of one party}" (kind := "game") (tag := "braid-transition-diagram")
Orange arrows mark sends that draw fresh coins. If the acknowledgment completes the vector,
the ciphertext sender moves directly from state 8 to state 10.

:::braidStates
:::
:::::
::::::

::::::gameGrid
:::::gameCell "\\InitA(I_{\\mathsf{CKA}}),\\quad\\InitB(I_{\\mathsf{CKA}})" (kind := "game")
Both parties start at epoch 1 with $`a_1=\mathsf{Auth.Init}(I_{\mathsf{CKA}},1)` for a shared
$`I_{\mathsf{CKA}}\leftarrow\Init\text{-}\KeyGen`. A starts in $`\mathsf{KeysUnsampled}` and
B in $`\mathsf{NoHeaderReceived}`.

:::leanCompare "Initialization" (left := "initA") (right := "initB")
```anchor Braid_initA (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState
```

```anchor Braid_initB (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initB (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState
```
:::
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Send}(\\mathsf{st}),\\quad\\mathsf{Send}\\text{-}\\mathsf{rleak}(\\mathsf{st})" (kind := "game")
A message carries an epoch, a type and an optional indexed chunk. A leaking send also returns
the coins of $`\mathsf{KeyGen}` or $`\mathsf{Encaps}_1` when it runs either algorithm.

:::leanCompare "Send and leaking send" (left := "send") (right := "sendRleak")
```anchor Braid_send (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) : m (SendResult P AuthState)
```

```anchor Braid_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def sendRleak (P : Parameters m) (irl : P.kem.IncrementalRandLeak P.inc)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) :
    m (SendResult P AuthState × SendRand irl.KeygenRand irl.Encaps1Rand)
```
:::
:::::
::::::

::::::gameGrid
:::::gameCell "\\mathsf{Rec}(\\mathsf{st},(t,\\mathsf{type},\\mathsf{data}))" (kind := "game")
A party ignores messages that match no transition. A failed check refuses delivery.
On success the SCKA interface reports $`t-1`.

:::leanCompare "Receive and SCKA adapter" (left := "receive") (right := "recvSCKA")
```anchor Braid_receive (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def receive (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Except Failure (RecvResult P AuthState)
```

```anchor Braid_recvSCKA (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Construction)
def recvSCKA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Option (Option (ℕ × P.EpochKey) × ℕ × State P AuthState)
```
:::
:::::
::::::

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

:::leanPillCaption "ML-KEM instance"
:::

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
        (MLKEM.mlkemIncrementalRandLeak p ring prims).Encaps1Rand)
```
:::::::

:::defTitle "mlkem_braid_correctness" "ML-KEM Braid protocol correctness"
:::

::::theorem "mlkem_braid_correctness" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.correctness_error_le, MLKEMBraid.mlkemBraidScheme_correctness_error_le") (tags := "gh-243") (uses := "mlkem_braid_spec, scka_correctness, erasure_code_streaming, erasure_code_correctness, set_decoder_soundness")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] with KEM $`\Gamma` of correctness error $`\varepsilon`.
Assume each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.
For every {bpref "scka_correctness"}[SCKA correctness] adversary $`\mathcal A` making at most
$`q` sends in total,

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
{cellref "braid-state-predicates"}[party state] $`\mathsf{st}` just before the query.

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

*Leaking send.* $`\textcolor{rebeccapurple}{\mathsf{samplesRand}}` means the send draws
fresh coins $`r` for key generation or first-stage encapsulation.

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}, r) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{samplesRand}(\mathsf{st}), \\
  \emptyset    & \text{if } \neg \mathsf{samplesRand}(\mathsf{st}).
\end{cases}`

::::::gameGrid
:::::gameCell "\\textsf{Illustration of the exposed epochs}" (kind := "game")
Red cells mark the exposed epochs. A corruption reveals $`a_e` before the update and
$`a_{e+1}` after it.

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
```anchor Braid_holdsSecret_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem State.holdsSecret_eq (st : State P AuthState) :
    st.holdsSecret = (st.sk?.isSome || st.encapsSt?.isSome)
```

```anchor Braid_authState_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem LocalPayloadInv.authState_eq {ik : InitKey} {T : ℕ → EpochTranscript P}
    {st : State P AuthState} (h : LocalPayloadInv auth ik T st) :
    st.authState = transcriptAuth auth ik T (st.authEpoch - 1)
```
:::

:::leanPillCaption "Disclosed send coins"
:::

```anchor Braid_samplesRand_iff_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem samplesRand_iff_sendRleak {st : State P AuthState}
    (irl : P.kem.IncrementalRandLeak P.inc) {coins : SendRand irl.KeygenRand irl.Encaps1Rand}
    (hc : coins ∈ support (Prod.snd <$> sendRleak P irl auth st)) :
    st.samplesRand = true ↔ coins ≠ .none
```
:::::::

:::defTitle "mlkem_braid_security" "ML-KEM Braid protocol security"
:::

::::theorem "mlkem_braid_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.Auth.indistinguishability, Braid.Auth.security, Braid.Auth.Proof.correctness_failure_le_security, Braid.Auth.kemReduction, Braid.Auth.kdfReduction, Braid.Auth.authReduction, MLKEMBraid.Auth.indistinguishability, MLKEMBraid.Auth.security") (tags := "gh-244") (uses := "mlkem_braid_spec, mlkem_braid_vulnerable_epochs, ratcheted_authenticator_key_hiding, scka_security, scka_oracles, erasure_code_streaming, erasure_code_correctness, ml_kem_scheme, set_decoder_soundness, kdf_context_game")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] with KEM $`\Gamma` of correctness error $`\varepsilon`.
Assume each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.
Let $`\mathcal A` play the passive {bpref "scka_security"}[SCKA security game] with the
{bpref "mlkem_braid_vulnerable_epochs"}[exposure policy] above and make at most $`q`
{bpref "scka_oracles"}[sends] across both parties, including leaking sends.

From $`(\mathcal A,q)` construct adversaries $`\mathcal B_{\mathsf{KEM}}` for KEM IND-CPA,
$`\mathcal B_{\mathsf{KDF}}` for {bpref "kdf_context_game"}[key derivation with a chosen label]
and $`\mathcal B_{\mathsf{Auth}}` for {bpref "ratcheted_authenticator_key_hiding"}[key hiding]
with initial keys drawn by $`\Init\text{-}\KeyGen`. Then

$$`\begin{gathered}
\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=2q\left(
        \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B_{\mathsf{KEM}})
      + \Adv{\mathsf{KDF}}{\mathsf{KDF}_{\mathsf{OK}}}(\mathcal B_{\mathsf{KDF}})
      \right)
    + \frac q2\Adv{\mathsf{hide}}{\mathsf{Auth}}(\mathcal B_{\mathsf{Auth}}).
\end{gathered}`

The extra $`q\varepsilon` in the security bound accounts for failed correctness assertions.

Both bounds specialize to {bpref "ml_kem_scheme"}[ML-KEM] with
{bpref "erasure_code_correctness"}[correct payload codes] and
{bpref "set_decoder_soundness"}[set-based decoders].

:::leanPillCaption "indistinguishability"
:::

```anchor BraidAuth_indistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth)
theorem indistinguishability (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : Adversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
```

:::leanPillCaption "security"
:::

```anchor BraidAuth_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth)
theorem security (P : Parameters ProbComp) [SampleableType P.K]
    [SampleableType P.EpochKey] [DecidableEq P.K] [DecidableEq P.EpochKey]
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState P.inc.PKheader
      (P.inc.C₁ × P.inc.C₂) P.Mac) (irl : P.kem.IncrementalRandLeak P.inc)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr) (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1) (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    (adv : Adversary P AuthState irl) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := Braid.scheme P auth irl sampleInitKey
    let V := Braid.vuln P irl AuthState
    let 𝓑_KEM := kemReduction P auth sampleInitKey irl adv q
    let 𝓑_KDF := kdfReduction P auth sampleInitKey irl adv q
    let 𝓑_Auth := authReduction P auth sampleInitKey irl adv q
    let ε := (P.kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (P.kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage P.kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
```

:::leanPillCaption "failed assertions bound"
:::

```anchor BraidAuth_correctness_failure_le_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Ideal)
theorem correctness_failure_le_security (b : Bool) (adv : SecurityAdversary P AuthState)
    (q : ℕ) (hq : SCKAScheme.SecuritySendQueryBound adv q) (ik : InitKey) :
    Pr{let res ← (simulateQ (SCKAScheme.sckaSecurityImpl b (vuln P AuthState)
        (vuln P AuthState) (scheme P auth sampleInitKey)) adv).run
        (initState auth ik)}[res.2.correct = false] ≤
      (q : ℝ≥0∞) * P.kem.correctnessError ProbCompRuntime.probComp
```

:::leanPillCaption "kemReduction ($`\\mathcal B_{\\mathsf{KEM}}`)"
:::

```anchor BraidAuth_kemReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Reductions)
def kemReduction : P.kem.IND_CPA_Adversary where
  State := Step P InitKey × P.PK
  preChallenge pk := do
    let s ← sampleStep sampleInitKey q
    pure (s, pk)
  postChallenge st c k := stepOutput auth sampleInitKey adv st.1 st.2 c (P.kdfOK k st.1.epoch)
```

:::leanPillCaption "kdfReduction ($`\\mathcal B_{\\mathsf{KDF}}`)"
:::

```anchor BraidAuth_kdfReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Reductions)
def kdfReduction : Braid.KDFContextAdversary P.EpochKey where
  State := Step P InitKey × P.PK × P.C
  context := do
    let s ← sampleStep sampleInitKey q
    let (pk, _) ← P.kem.keygen
    let (c, _) ← P.kem.encaps pk
    pure (s.epoch, (s, pk, c))
  guess st y := stepOutput auth sampleInitKey adv st.1 st.2.1 st.2.2 y
```

:::leanPillCaption "authReduction ($`\\mathcal B_{\\mathsf{Auth}}`)"
:::

```anchor BraidAuth_authReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Reduction.Reductions)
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
```anchor MLKEMBraidAuth_indistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth)
theorem indistinguishability (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.Auth.Adversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.Auth.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.Auth.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.Auth.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaIndAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + q * ε
```

```anchor MLKEMBraidAuth_security (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth)
theorem security (hHdr : ecpHdr.ec.Correct) (hEk : ecpEk.ec.Correct)
    (hCt1 : ecpCt1.ec.Correct) (hCt2 : ecpCt2.ec.Correct)
    (adv : Braid.Auth.Adversary params AuthState leak) (q : ℕ)
    (hq : SCKAScheme.SecuritySendQueryBound adv q) :
    let scka := mlkemBraidScheme p ring prims kdfOK ecpHdr ecpEk ecpCt1 ecpCt2 auth sampleInitKey
    let V := Braid.vuln params leak AuthState
    let 𝓑_KEM := Braid.Auth.kemReduction params auth sampleInitKey leak adv q
    let 𝓑_KDF := Braid.Auth.kdfReduction params auth sampleInitKey leak adv q
    let 𝓑_Auth := Braid.Auth.authReduction params auth sampleInitKey leak adv q
    let kem := MLKEM.mlkemScheme p ring prims
    let ε := (kem.correctnessError ProbCompRuntime.probComp).toReal
    SCKAScheme.sckaSecAdvantage scka adv V V ≤
      2 * q * (kem.IND_CPA_Advantage ProbCompRuntime.probComp 𝓑_KEM).toReal +
        2 * q * Braid.kdfAdvantage kdfOK 𝓑_KDF +
        (q / 2 : ℝ) * auth.authHideAdvantage sampleInitKey 𝓑_Auth + 2 * q * ε
```
:::
::::

:::defTitle "mlkem_braid_spqr_correspondence" "ML-KEM Braid and SPQR"
:::

::::theorem "mlkem_braid_spqr_correspondence" (parent := "cka_protocols_mlkem_braid") (lean := "SPQR.Chunked.Message.toBraid, SPQR.Chunked.send_toBraid, SPQR.RecvDivergence, SPQR.recvSCKA_toBraid") (uses := "mlkem_braid_spec, spqr_chunked_scheme, mlkem_braid_vulnerable_epochs, spqr_vulnerable_epochs, mlkem_braid_correctness, spqr_protocol_correctness, mlkem_braid_security, spqr_protocol_security")
{bpref "mlkem_braid_spec"}[Braid] models the specification and
{bpref "spqr_chunked_scheme"}[SPQR] models the implementation. Both use the same eleven
states and four streams. SPQR uses an incremental KEM with explicit coins and typed
message payloads. Braid takes a separate leakage interface and pairs each message type
with an optional chunk.

While decoding $`\mathsf{ct}_2`, SPQR sends `ct1Ack` and Braid sends an empty message.
Mapping `ct1Ack` to that empty message makes all sends agree. The SCKA receive algorithms
agree except in the three cases below.

:::table +header (align := left)
*
  * Incoming message
  * ML-KEM Braid
  * SPQR
*
  * `ct1Ack` after the vector is complete
  * Ignores it
  * Computes $`\mathsf{ct}_2`
*
  * Plain `ek` after $`\mathsf{ct}_1` is acknowledged
  * Ignores it
  * Adds the chunk to the vector decoder
*
  * Unexpected future epoch
  * Ignores it
  * Rejects delivery
:::

Both accept epoch $`e+1` in `ct2Sampled`. The authenticated protocols have the same
exposure rules and bound coefficients. The reductions are specific to
{bpref "mlkem_braid_security"}[Braid] and {bpref "spqr_protocol_security"}[SPQR].

:::leanCompare "Message translation and sends" (left := "Message.toBraid") (right := "send_toBraid")
```anchor Correspondence_Message_toMLKEMBraid (project := ".") (module := SecureMessaging.SCKA.SPQR.Correspondence)
def Message.toBraid {Sym : Type} (msg : Message Sym) : Braid.Message Sym :=
  match msg.payload with
  | .none => ⟨msg.epoch, .none, none⟩
  | .hdr chunk => ⟨msg.epoch, .hdr, some chunk⟩
  | .ek chunk => ⟨msg.epoch, .ek, some chunk⟩
  | .ekCt1Ack chunk => ⟨msg.epoch, .ekCt1Ack, some chunk⟩
  | .ct1Ack => ⟨msg.epoch, .none, none⟩
  | .ct1 chunk => ⟨msg.epoch, .ct1, some chunk⟩
  | .ct2 chunk => ⟨msg.epoch, .ct2, some chunk⟩
```

```anchor Correspondence_send_toMLKEMBraid (project := ".") (module := SecureMessaging.SCKA.SPQR.Correspondence)
theorem send_toBraid [LawfulMonad m] (P : SPQR.Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) :
    SendResult.toBraid <$> SPQR.send P auth st =
      Braid.send P.toBraid auth st.toBraid
```
:::

:::leanCompare "Receive exceptions and agreement" (left := "RecvDivergence") (right := "recvSCKA_toBraid")
```anchor Correspondence_RecvDivergence (project := ".") (module := SecureMessaging.SCKA.SPQR.Correspondence)
def RecvDivergence (st : PartyState P AuthState) (msg : Message P.Sym) : Prop :=
  (st.epoch < msg.epoch ∧ ¬ ((∃ core enc, st = .ct2Sampled core enc) ∧ msg.epoch = st.epoch + 1)) ∨
    (msg.epoch = st.epoch ∧ (∃ core enc, st = .ekReceivedCt1Sampled core enc) ∧
      msg.payload = .ct1Ack) ∨
    (msg.epoch = st.epoch ∧ (∃ core dec, st = .ct1Acknowledged core dec) ∧
      ∃ chunk, msg.payload = .ek chunk)
```

```anchor Correspondence_recvSCKA_toMLKEMBraid (project := ".") (module := SecureMessaging.SCKA.SPQR.Correspondence)
theorem recvSCKA_toBraid (P : SPQR.Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (st : PartyState P AuthState) (msg : Message P.Sym) (h : ¬ RecvDivergence st msg) :
    (recvSCKA P auth st msg).map (fun (keyOpt, trcv, st') => (keyOpt, trcv, st'.toBraid)) =
      Braid.recvSCKA P.toBraid auth st.toBraid msg.toBraid
```
:::
::::

:::defTitle "mlkem_braid_noauth_spec" "ML-KEM Braid without authentication"
:::

::::definition "mlkem_braid_noauth_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.auth, Braid.NoAuth.scheme, Braid.NoAuth.vuln, Braid.NoAuth.sendExposure, Braid.NoAuth.nativeExposure, Braid.NoAuth.sendExposure_eq_delta") (uses := "mlkem_braid_spec, mlkem_braid_vulnerable_epochs, scka_oracles")
In $`\mathsf{Braid}_{\mathsf{NoAuth}}(P)`, the {bpref "mlkem_braid_spec"}[Braid protocol]
uses a single value for the initial key, authenticator state and tags. Verification always succeeds.

*State corruption.* A corruption exposes $`\{e\}` if $`\mathsf{holdsSecret}(\mathsf{st})` holds
and $`\emptyset` otherwise.

*Leaking send.* A send exposes $`\{e\}` if it draws fresh coins and $`\emptyset` otherwise.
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

:::leanPillCaption "nativeExposure"
:::

```anchor nativeExposure (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def nativeExposure (P : Parameters ProbComp)
    (irl : P.kem.IncrementalRandLeak P.inc) :
    SCKAScheme.VulnerableEpochs (State P Unit)
      (SendRand irl.KeygenRand irl.Encaps1Rand) where
  corrupt := vuln
  rleak := sendExposure
```
::::

:::defTitle "mlkem_braid_noauth_security" "ML-KEM Braid security without authentication"
:::

::::theorem "mlkem_braid_noauth_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.indistinguishability, Braid.NoAuth.security, Braid.NoAuth.kemMixReduction, Braid.NoAuth.kdfMixReduction") (tags := "gh-244") (uses := "mlkem_braid_noauth_spec, mlkem_braid_security, scka_security, scka_oracles, erasure_code_streaming, kdf_context_game")
Let $`\Pi=\mathsf{Braid}_{\mathsf{NoAuth}}(P)` with the
{bpref "mlkem_braid_noauth_spec"}[exposure policy above]. Under the same KEM, decoder and
send assumptions as in {bpref "mlkem_braid_security"}[], the reductions from
$`(\mathcal A,q)` to KEM IND-CPA and {bpref "kdf_context_game"}[key derivation] satisfy

$$`\begin{gathered}
\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=\frac q2\left(
  \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B_{\mathsf{KEM}})
  +\Adv{\mathsf{KDF}}{\mathsf{KDF}_{\mathsf{OK}}}(\mathcal B_{\mathsf{KDF}})\right).
\end{gathered}`

:::leanPillCaption "indistinguishability"
:::

```anchor genericIndistinguishability (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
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
        kdfAdvantage P.kdfOK 𝒞) + q * ε
```

:::leanPillCaption "security"
:::

```anchor genericSecurity (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security)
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
        kdfAdvantage P.kdfOK 𝒞) + 2 * q * ε
```

:::leanPillCaption "kemMixReduction ($`\\mathcal B_{\\mathsf{KEM}}`)"
:::

```anchor kemMixReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Average)
def kemMixReduction (A : Adversary P irl) (q : ℕ) : P.kem.IND_CPA_Adversary where
  State := P.PK × ℕ
  preChallenge pk := do pure (pk, ← epochChoice q)
  postChallenge
    | (_, 0), _, _ => pure false
    | (pk, e + 1), c, k => stoppedRun
        (simImpl P hMac irl (e + 1)
          { pk, ct1 := (P.inc.splitC c).1, ct2 := (P.inc.splitC c).2, key := k })
        (simStop (e + 1)) A (simInit P hMac)
```

:::leanPillCaption "kdfMixReduction ($`\\mathcal B_{\\mathsf{KDF}}`)"
:::

```anchor kdfMixReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Average)
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : KDFContextAdversary P.EpochKey where
  State := ℕ
  context := do let e ← epochChoice q; pure (e, e)
  guess e x := kdfReduction P hMac irl A e x
```
::::

*References:*

- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SCKA25}[]
