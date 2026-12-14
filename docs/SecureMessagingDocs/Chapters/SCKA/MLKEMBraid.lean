import Verso
import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.AnchorPill
import SecureMessagingDocs.Bibliography
import SecureMessaging.SCKA.MLKEMBraid.Basic
import SecureMessaging.SCKA.MLKEMBraid.Construction
import SecureMessaging.SCKA.MLKEMBraid.Correctness
import SecureMessaging.SCKA.MLKEMBraid.Instances
import SecureMessaging.SCKA.MLKEMBraid.Security
import SecureMessaging.SCKA.MLKEMBraid.Security.Auth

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

*References:*

- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SCKA25}[]

:::group "cka_protocols_mlkem_braid"
ML-KEM Braid ({Informal.citet MLKEM_Braid}[]).
:::

:::group "mlkem_braid_protocol"
ML-KEM Braid.
:::

:::defTitle "mlkem_braid_protocol_parameters" "Protocol parameters"
:::

::::definition "mlkem_braid_protocol_parameters" (parent := "mlkem_braid_protocol") (lean := "Braid.Parameters") (uses := "incremental_kem_scheme, erasure_code_payload")

:::leanPillCaption "incremental KEM, pure receive operations, epoch-key derivation, and streams"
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

:::defTitle "mlkem_braid_protocol_messages" "Messages"
:::

::::definition "mlkem_braid_protocol_messages" (parent := "mlkem_braid_protocol") (lean := "Braid.MessageType, Braid.Message")

:::leanPillCaption "message types"
:::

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

:::leanPillCaption "protocol message"
:::

```anchor Braid_Message (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
structure Message (Sym : Type) where
  /-- `epoch`: the epoch being negotiated. -/
  epoch : ℕ
  /-- `type`: which stream, acknowledgment, or empty message this is. -/
  type : MessageType
  /-- `data`: the indexed erasure-code chunk, if any. -/
  data : Option (ℕ × Sym)
```

::::

:::defTitle "mlkem_braid_protocol_states" "Protocol states"
:::

::::definition "mlkem_braid_protocol_states" (parent := "mlkem_braid_protocol") (lean := "Braid.State") (uses := "erasure_code_streaming")

:::leanPillCaption "the eleven protocol states"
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
::::

:::defTitle "mlkem_braid_protocol_transitions" "Send and receive"
:::

::::definition "mlkem_braid_protocol_transitions" (parent := "mlkem_braid_protocol") (lean := "Braid.send, Braid.receive") (uses := "mlkem_braid_protocol_parameters, ratcheted_authenticator, erasure_code_streaming")

:::leanPillCaption "send transition"
:::

```anchor Braid_send (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def send (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) : m (SendResult P AuthState)
```

:::leanPillCaption "receive transition"
:::

```anchor Braid_receive (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def receive (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (st : State P AuthState) (msg : Message P.Sym) :
    Except Failure (RecvResult P AuthState)
```
::::

:::defTitle "mlkem_braid_protocol_init" "Initialization"
:::

::::definition "mlkem_braid_protocol_init" (parent := "mlkem_braid_protocol") (lean := "Braid.initA, Braid.initB") (uses := "ratcheted_authenticator, erasure_code_streaming")

$`\InitA` and $`\InitB` take the same initial key $`I_{\mathsf{CKA}}`, and both parties start at
epoch 1 with authenticator state $`\mathsf{Init}(I_{\mathsf{CKA}},1)`.

:::leanPillCaption "Alice's initial state"
:::

```anchor Braid_initA (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initA (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState
```

:::leanPillCaption "Bob's initial state"
:::

```anchor Braid_initB (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Basic)
def initB (P : Parameters m)
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.inc.PKheader (P.inc.C₁ × P.inc.C₂) P.Mac)
    (ik : InitKey) : State P AuthState
```
::::

:::defTitle "mlkem_braid_spec" "ML-KEM Braid protocol"
:::

::::definition "mlkem_braid_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.scheme, MLKEMBraid.mlkemBraidParameters, MLKEMBraid.mlkemBraidScheme") (tags := "gh-271") (uses := "scka_scheme, mlkem_braid_protocol_parameters, ratcheted_authenticator, mlkem_braid_protocol_transitions, mlkem_braid_protocol_init, incremental_kem_from_ml_kem_spec, ml_kem_scheme, set_decoder")
Let

- $`P` be a set of {bpref "mlkem_braid_protocol_parameters"}[protocol parameters],
- $`\mathsf{Auth}` be a {bpref "ratcheted_authenticator"}[ratcheted authenticator]
  for the epoch keys, headers, ciphertexts in $`C_1\times C_2`, and tags of $`P`, with initial-key
  space $`\mathcal I_{\mathsf{CKA}}` and state space $`\mathcal S_{\mathsf{Auth}}`, and
- $`\Init\text{-}\KeyGen` be an algorithm that samples a shared initial key in
  $`\mathcal I_{\mathsf{CKA}}`.

ML-KEM Braid $`\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` is the
{bpref "scka_scheme"}[SCKA scheme] whose parties {bpref "mlkem_braid_protocol_init"}[initialize]
with $`a_1=\mathsf{Init}(I_{\mathsf{CKA}},1)` and run the
{bpref "mlkem_braid_protocol_transitions"}[send and receive algorithms]. In epoch $`e`, let
$`a_e\in\mathcal S_{\mathsf{Auth}}` be the authenticator state before the update of $`e`:

- the encapsulation-key sender tags its header with $`\mathsf{Mac}_H(a_e,e,h)`, and the ciphertext
  sender checks that tag with $`\mathsf{Verify}_H(a_e,e,h,\tau)`;
- on first-stage encapsulation, the ciphertext sender derives the epoch key
  $`k_e=\mathsf{kdfOK}(K,e)`, updates its authenticator state to
  $`a_{e+1}=\mathsf{Update}(a_e,e,k_e)`, and, once the vector and acknowledgment arrive, tags the
  ciphertext with $`\mathsf{Mac}_C(a_{e+1},e,(c_1,c_2))`;
- on completing the `ct₂` stream, the encapsulation-key sender decapsulates, derives $`k_e`,
  updates its authenticator state to $`a_{e+1}=\mathsf{Update}(a_e,e,k_e)`, and checks the
  ciphertext tag with $`\mathsf{Verify}_C(a_{e+1},e,(c_1,c_2),\tau)`.

The concrete instantiation `MLKEMBraid.mlkemBraidScheme` fixes the KEM of $`P` to
{bpref "ml_kem_scheme"}[ML-KEM] with its {bpref "incremental_kem_from_ml_kem_spec"}[incremental
structure] and instantiates all four stream decoders with {bpref "set_decoder"}[set-based decoders].

:::leanPillCaption "ML-KEM Braid as an SCKA scheme"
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

:::leanPillCaption "concrete ML-KEM Braid instance"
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
::::

:::defTitle "mlkem_braid_correctness" "ML-KEM Braid correctness"
:::

::::theorem "mlkem_braid_correctness" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.correctness_error_le, MLKEMBraid.mlkemBraidScheme_correctness_error_le") (tags := "gh-243") (uses := "mlkem_braid_spec, scka_correctness, incremental_kem_scheme, incremental_kem_rand_leak, incremental_kem_from_ml_kem_spec, ml_kem_scheme, erasure_code_correctness, erasure_code_streaming, set_decoder, set_decoder_soundness")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] for
{bpref "mlkem_braid_protocol_parameters"}[parameters] $`P` whose
{bpref "incremental_kem_scheme"}[incremental KEM] $`\Gamma` has
{bpref "incremental_kem_rand_leak"}[randomness leakage], a
{bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}`, and an initial-key
generator $`\Init\text{-}\KeyGen`, and let $`\mathcal A` be an
{bpref "scka_correctness"}[SCKA correctness] adversary against $`\Pi`. Assume that:

* $`\Gamma` has correctness error $`\varepsilon`;
* $`\mathcal A` makes at most $`q\in\mathbb N` send queries in total;
* each {bpref "erasure_code_streaming"}[stream decoder] of $`P` is sound for its erasure code.

Then

$$`1-\Pr\bigl[\Exp{\textsf{cor}}{\Pi}(\mathcal A)=1\bigr]\le q\varepsilon.`

For the concrete ML-KEM instance `MLKEMBraid.mlkemBraidScheme`,
{bpref "set_decoder_soundness"}[decoder soundness] holds whenever the four
{bpref "erasure_code_correctness"}[payload erasure codes are correct], and $`\varepsilon` is the
correctness error of {bpref "ml_kem_scheme"}[ML-KEM].

:::leanPillCaption "correctness error bound"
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

:::leanPillCaption "concrete ML-KEM correctness corollary"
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

:::defTitle "mlkem_braid_noauth_spec" "Parameterized Braid without authentication"
:::

::::definition "mlkem_braid_noauth_spec" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.auth, Braid.NoAuth.scheme") (uses := "mlkem_braid_spec, ratcheted_authenticator")
Let $`P` contain an incremental KEM, key derivation and payload streams as in
{bpref "mlkem_braid_protocol_parameters"}[]. Assume its tag space $`P.\mathsf{Mac}` is the unit type. The
*trivial authenticator* $`\mathsf{Auth}_\top` has the unit type as its state space, gives the unit
tag to every header and ciphertext, and accepts every tag:
$`\mathsf{Verify}_H=\mathsf{Verify}_C=\mathsf{true}`.
*Braid without authentication* is the protocol
$`\mathsf{Braid}_{\mathsf{NoAuth}}(P)=\mathsf{Braid}(P,\mathsf{Auth}_\top,\Init\text{-}\KeyGen_\top)`
of {bpref "mlkem_braid_spec"}[], where $`\Init\text{-}\KeyGen_\top` returns the unit initial key.

:::leanPillCaption "trivial authenticator"
:::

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

:::leanPillCaption "ML-KEM Braid without authentication"
:::

```anchor noAuthScheme (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def scheme (P : Parameters ProbComp)
    (hMac : P.Mac = Unit) (irl : P.kem.IncrementalRandLeak P.inc) :=
  Braid.scheme P (auth P hMac) irl (pure ())
```
::::

:::defTitle "mlkem_braid_noauth_vulnerable_epochs" "Vulnerable epochs of ML-KEM Braid without authentication"
:::

::::definition "mlkem_braid_noauth_vulnerable_epochs" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.vuln, Braid.NoAuth.sendExposure, Braid.NoAuth.nativeExposure, Braid.NoAuth.sendExposure_eq_delta") (uses := "mlkem_braid_noauth_spec, mlkem_braid_protocol_states, scka_oracles")
The security game of {bpref "scka_oracles"}[] for $`\mathsf{Braid}_{\mathsf{NoAuth}}(P)` uses the
following exposure functions for both parties. Let $`\mathsf{st}` be a local state
({bpref "mlkem_braid_protocol_states"}[]) with epoch $`\mathsf{ep}(\mathsf{st})`, and let $`r` be
the randomness of a send. Then

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})=\begin{cases}
\emptyset & \mathsf{st}\text{ is }\mathsf{KeysUnsampled},\ \mathsf{NoHeaderReceived},\ \mathsf{HeaderReceived}\text{ or }\mathsf{Ct2Sampled},\\
\{\mathsf{ep}(\mathsf{st})\} & \text{otherwise},\end{cases}`

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st},r)=\begin{cases}
\{\mathsf{ep}(\mathsf{st})\} & r=\mathsf{keygen}(\cdot)\text{ or }r=\mathsf{encaps}_1(\cdot),\\
\emptyset & r=\mathsf{none}.\end{cases}`

That is, a corruption exposes the current epoch of the party, except before key generation, while
the party waits for a header, between receiving a header and the first stage of encapsulation, and
after the second stage of encapsulation, when the party keeps only the encoder of the second
ciphertext component.
A send that reveals its randomness exposes its epoch if it generates a key pair or runs the first
stage of encapsulation.

If a send of the protocol with randomness $`r` takes a party from $`\mathsf{st}` to
$`\mathsf{st}'`, then
$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st},r)=\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}')\setminus\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st})`.
This is the exposure rule of {Informal.citet SCKA25}[], Figure 1.

:::leanPillCaption "epochs exposed by a corruption"
:::

```anchor noAuthVuln (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def vuln {P : Parameters ProbComp} (st : State P Unit) : Finset ℕ :=
  match st with
  | .keysUnsampled .. | .noHeaderReceived .. | .headerReceived .. | .ct2Sampled .. => ∅
  | _ => {st.epoch}
```

:::leanPillCaption "epochs exposed by the randomness of a send"
:::

```anchor noAuthSendExposure (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.NoAuth)
def sendExposure {P : Parameters ProbComp} {KeygenRand Encaps1Rand : Type}
    (st : State P Unit) (coins : SendRand KeygenRand Encaps1Rand) : Finset ℕ :=
  match coins with
  | .none => ∅
  | .keygen _ | .encaps1 _ => {st.epoch}
```

:::leanPillCaption "exposure functions of the game"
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

:::defTitle "mlkem_braid_noauth_security" "Security of parameterized Braid without authentication"
:::

::::theorem "mlkem_braid_noauth_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.NoAuth.indistinguishability, Braid.NoAuth.security, Braid.NoAuth.kemMixReduction, Braid.NoAuth.kdfMixReduction") (tags := "gh-244") (uses := "mlkem_braid_noauth_spec, mlkem_braid_noauth_vulnerable_epochs, scka_security, scka_oracles, incremental_kem_scheme, incremental_kem_rand_leak, erasure_code_correctness, erasure_code_streaming, kdf_context_game")
Let $`\Pi=\mathsf{Braid}_{\mathsf{NoAuth}}(P)` ({bpref "mlkem_braid_noauth_spec"}[]), and assume
that:

* the KEM $`\Gamma` of $`P` has an {bpref "incremental_kem_scheme"}[incremental structure] with
  {bpref "incremental_kem_rand_leak"}[randomness leakage], deterministic decapsulation and a
  deterministic second stage;
* the decoders of the four streams are sound for their erasure codes
  ({bpref "erasure_code_streaming"}[]).

Then for every SCKA adversary $`\mathcal A` against $`\Pi` making at most $`q` sends
({bpref "scka_oracles"}[]), the IND-CPA adversary $`\mathcal B` against $`\Gamma` and the
key-derivation adversary $`\mathcal C`, both constructed from $`\mathcal A`, satisfy

$$`\begin{gathered}
\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+q\varepsilon,\qquad
\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}(\mathcal A)\le\beta+2q\varepsilon,\\[4pt]
\text{where}\quad\beta=\frac q2\left(
  \Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B)
  +\Adv{\mathsf{KDF}}{\mathsf{kdfOK}}(\mathcal C)\right).
\end{gathered}`

* $`\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}` and $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` are the
  {bpref "scka_security"}[SCKA indistinguishability and security advantages] with the exposure
  functions of {bpref "mlkem_braid_noauth_vulnerable_epochs"}[]; the extra $`q\varepsilon` in the
  bound on $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` bounds the probability that a correctness
  assertion fails;
* $`\Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}(\mathcal B)` is the advantage of
  $`\mathcal B` against $`\Gamma` in the KEM IND-CPA security game, and $`\varepsilon` is the
  correctness error of $`\Gamma`;
* $`\Adv{\mathsf{KDF}}{\mathsf{kdfOK}}(\mathcal C)` is the advantage in the
  {bpref "kdf_context_game"}[key-derivation game with an adversarially chosen label];
* $`\mathcal B` and $`\mathcal C` draw an epoch $`e\leftarrow\mathsf{epochChoice}(q)`, which is
  uniform on $`\{1,\dots,q\}` for $`q>0` and is $`1` for $`q=0`. They then run $`\mathcal A`
  against a simulation of the security game. $`\mathcal B` embeds its challenge public key,
  ciphertext and key in epoch $`e`, and $`\mathcal C` answers the challenge of epoch $`e` with the
  key that it receives. Both answer the challenges of earlier epochs with uniform keys and those of
  later epochs with their real keys. They output the bit that $`\mathcal A` outputs, or $`0` if
  epoch $`e` becomes exposed.

:::leanPillCaption "indistinguishability bound"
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

:::leanPillCaption "security bound"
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

:::leanPillCaption "IND-CPA adversary B"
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

:::leanPillCaption "key-derivation adversary C"
:::

```anchor kdfMixReduction (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Reduction.Average)
def kdfMixReduction (A : Adversary P irl) (q : ℕ) : KDFContextAdversary P.EpochKey where
  State := ℕ
  context := do let e ← epochChoice q; pure (e, e)
  guess e x := kdfReduction P hMac irl A e x
```
::::

:::defTitle "mlkem_braid_vulnerable_epochs" "Vulnerable epochs of ML-KEM Braid"
:::

::::definition "mlkem_braid_vulnerable_epochs" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.vuln, Braid.State.holdsSecret, Braid.State.authUpdated, Braid.State.samplesRand, Braid.State.holdsSecret_eq, Braid.LocalPayloadInv.authState_eq, Braid.samplesRand_iff_sendRleak") (uses := "mlkem_braid_spec, mlkem_braid_protocol_states, scka_oracles, ratcheted_authenticator")
Let $`\mathsf{St}` be the space of {bpref "mlkem_braid_protocol_states"}[ML-KEM Braid party states]
for a {bpref "ratcheted_authenticator"}[ratcheted authenticator] state space
$`\mathcal S_{\mathsf{Auth}}`, and let $`R` be the space of randomness outputs of a leaking send.
Let $`\mathsf{st}\in\mathsf{St}` be a party's state immediately before a corruption or a leaking
send, with stored epoch $`e=\mathsf{ep}(\mathsf{st})`. Both parties use the following exposure
functions in the {bpref "scka_oracles"}[SCKA security game], defined through three predicates on
the party state $`\mathsf{st}`:

- $`\mathsf{holdsSecret}(\mathsf{st})` holds iff $`\mathsf{st}` stores the decapsulation key
  (`KeysSampled`, `HeaderSent`, `Ct1Received`, `EkSentCt1Received`) or the first-stage
  encapsulation state (`Ct1Sampled`, `EkReceivedCt1Sampled`, `Ct1Acknowledged`) of epoch $`e`;
- $`\mathsf{authUpdated}(\mathsf{st})` holds iff the authenticator state stored in $`\mathsf{st}`
  has already been updated with the epoch key of $`e` (`Ct1Sampled`, `EkReceivedCt1Sampled`,
  `Ct1Acknowledged`, `Ct2Sampled`);
- $`\mathsf{samplesRand}(\mathsf{st})` holds iff a send from $`\mathsf{st}` draws fresh
  key-generation or first-stage encapsulation coins (`KeysUnsampled`, `HeaderReceived`).

*State corruption.* The function
$`\mathsf{vuln}^{\mathsf{corr}}:\mathsf{St}\to\mathcal P_{\mathrm{fin}}(\mathbb N)` gives the
epochs exposed by revealing $`\mathsf{st}`:

$$`\mathsf{vuln}^{\mathsf{corr}}(\mathsf{st}) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{holdsSecret}(\mathsf{st}), \\
  \{e\}        & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \neg \mathsf{authUpdated}(\mathsf{st}), \\
  \{e + 1\}    & \text{if } \neg \mathsf{holdsSecret}(\mathsf{st})
                            \land \mathsf{authUpdated}(\mathsf{st}).
\end{cases}`

*Leaking send.* The function
$`\mathsf{vuln}^{\mathsf{rleak}}:\mathsf{St}\times R\to\mathcal P_{\mathrm{fin}}(\mathbb N)` gives
the epochs exposed by revealing the randomness output $`r\in R` of a leaking send from
$`\mathsf{st}`:

$$`\mathsf{vuln}^{\mathsf{rleak}}(\mathsf{st}, r) =
\begin{cases}
  \{e, e + 1\} & \text{if } \mathsf{samplesRand}(\mathsf{st}), \\
  \emptyset    & \text{if } \neg \mathsf{samplesRand}(\mathsf{st}).
\end{cases}`

Unlike the policy of {bpref "mlkem_braid_noauth_vulnerable_epochs"}[] for the trivial
authenticator, every state stores an authenticator state $`a_e` (before the update of $`e`) or
$`a_{e+1}=\mathsf{Update}(a_e,e,k_e)` (after it). Revealing $`a_t` exposes $`t`, since an adversary
can test a candidate $`x` for $`k_t` by checking the honest ciphertext tag of epoch $`t` under
$`\mathsf{Update}(a_t,t,x)`. Revealing a KEM secret or fresh send coins of epoch $`e` can determine
$`k_e` and, together with $`a_e` from another query, $`a_{e+1}`, so both $`e` and $`e+1` are
exposed.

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

:::leanPillCaption "stored KEM secrets"
:::

```anchor Braid_holdsSecret_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem State.holdsSecret_eq (st : State P AuthState) :
    st.holdsSecret = (st.sk?.isSome || st.encapsSt?.isSome)
```

:::leanPillCaption "stored authenticator state"
:::

```anchor Braid_authState_eq (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem LocalPayloadInv.authState_eq {ik : InitKey} {T : ℕ → EpochTranscript P}
    {st : State P AuthState} (h : LocalPayloadInv auth ik T st) :
    st.authState = transcriptAuth auth ik T (st.authEpoch - 1)
```

:::leanPillCaption "disclosed send coins"
:::

```anchor Braid_samplesRand_iff_sendRleak (project := ".") (module := SecureMessaging.SCKA.MLKEMBraid.Security.Auth.Exposure)
theorem samplesRand_iff_sendRleak {st : State P AuthState}
    (irl : P.kem.IncrementalRandLeak P.inc) {coins : SendRand irl.KeygenRand irl.Encaps1Rand}
    (hc : coins ∈ support (Prod.snd <$> sendRleak P irl auth st)) :
    st.samplesRand = true ↔ coins ≠ .none
```
::::

:::defTitle "mlkem_braid_security" "ML-KEM Braid security"
:::

::::theorem "mlkem_braid_security" (parent := "cka_protocols_mlkem_braid") (lean := "Braid.Auth.indistinguishability, Braid.Auth.security, Braid.Auth.Proof.correctness_failure_le_security, Braid.Auth.kemReduction, Braid.Auth.kdfReduction, Braid.Auth.authReduction, MLKEMBraid.Auth.indistinguishability, MLKEMBraid.Auth.security") (tags := "gh-244") (uses := "mlkem_braid_spec, mlkem_braid_vulnerable_epochs, ratcheted_authenticator_key_hiding, scka_security, scka_oracles, incremental_kem_scheme, incremental_kem_rand_leak, incremental_kem_from_ml_kem_spec, ml_kem_scheme, erasure_code_correctness, erasure_code_streaming, set_decoder, set_decoder_soundness, kdf_context_game")
Let $`\Pi=\mathsf{Braid}(P,\mathsf{Auth},\Init\text{-}\KeyGen)` be the
{bpref "mlkem_braid_spec"}[ML-KEM Braid protocol] for
{bpref "mlkem_braid_protocol_parameters"}[parameters] $`P` whose
{bpref "incremental_kem_scheme"}[incremental KEM] $`\Gamma` has
{bpref "incremental_kem_rand_leak"}[randomness leakage], a
{bpref "ratcheted_authenticator"}[ratcheted authenticator] $`\mathsf{Auth}`, and an initial-key
generator $`\Init\text{-}\KeyGen`. Let $`\mathcal A` be an adversary in the passive
{bpref "scka_security"}[SCKA security game] for $`\Pi` under the exposure policy of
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
      + \Adv{\mathsf{KDF}}{\mathsf{kdfOK}}(\mathcal B_{\mathsf{KDF}})
      \right)
    + \frac q2\Adv{\mathsf{hide}}{\mathsf{Auth}}(\mathcal B_{\mathsf{Auth}}).
\end{gathered}`

* $`\Adv{\mathsf{ind}}{\mathsf{SCKA},\Pi}` and $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` are the
  {bpref "scka_security"}[SCKA indistinguishability and security advantages]; the extra
  $`q\varepsilon` in the bound on $`\Adv{\mathsf{sec}}{\mathsf{SCKA},\Pi}` bounds the probability
  that a correctness assertion fails.
* $`\Adv{\mathsf{IND\text{-}CPA}}{\mathsf{KEM},\Gamma}` is the IND-CPA distinguishing advantage
  against $`\Gamma`.
* $`\Adv{\mathsf{KDF}}{\mathsf{kdfOK}}` is the advantage in the
  {bpref "kdf_context_game"}[key-derivation game with an adversarially chosen label].
* $`\Adv{\mathsf{hide}}{\mathsf{Auth}}` is the
  {bpref "ratcheted_authenticator_key_hiding"}[authenticator key-hiding advantage] for initial keys
  drawn by $`\Init\text{-}\KeyGen`. In epoch $`e`, $`\mathsf{Auth}` updates a hidden state $`a_e`
  with the epoch key $`k_e` while header tags of epoch $`e`, ciphertext tags of epoch $`e-1`, and
  later states derived from $`a_{e+1}=\mathsf{Update}(a_e,e,k_e)` are observable; key hiding at
  epoch $`e-1` bounds the distinguishing advantage from this coupling (unlike
  {bpref "mlkem_braid_noauth_security"}[], where $`\mathsf{Auth}_\top` ignores $`k_e`).

*Concrete ML-KEM corollary.* For `MLKEMBraid.mlkemBraidScheme` with an arbitrary tag type and four
{bpref "erasure_code_correctness"}[correct payload erasure codes],
{bpref "set_decoder_soundness"}[soundness] holds for all four
{bpref "set_decoder"}[set-based decoders], so both bounds hold with $`\Gamma` equal to
{bpref "ml_kem_scheme"}[ML-KEM] and $`\varepsilon` its correctness error.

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

:::leanPillCaption "concrete ML-KEM indistinguishability"
:::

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

:::leanPillCaption "concrete ML-KEM security"
:::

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
::::
