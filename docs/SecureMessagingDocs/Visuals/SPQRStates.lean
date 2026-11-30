/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VersoManual
import VersoManual.Diagrams

/-! # SPQR states and key agreement

The state-transition diagram follows one party across two epochs. The key-agreement diagram
follows the two parties exchanging four streams in one epoch. -/
open Verso Genre Manual Doc Elab
open Lean

/-- The transitions of either party. Each box gives the state number, name, and activity.
Each arrow gives the send or receive that changes the state. -/private def spqrStatesSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="spqr-states" viewBox="0 0 1080 478"
     width="1080" height="478" style="display:block;width:100%;height:auto"
     role="img" aria-labelledby="spqr-states-title spqr-states-desc">
  <title id="spqr-states-title">SPQR party states and transitions</title>
  <desc id="spqr-states-desc">
    A ring of eleven numbered states. As the encapsulation-key sender of an epoch, a party moves
    from 1 KeysUnsampled through 2 KeysSampled, 3 HeaderSent, and 4 Ct1Received to
    5 EkSentCt1Received; decapsulating ct2 makes it the ciphertext sender of the next epoch at
    6 NoHeaderReceived, from which it moves through 7 HeaderReceived and 8 Ct1Sampled to
    10 Ct2Sampled, directly when an EkCt1Ack chunk completes ek, or else through 9a
    Ct1Acknowledged or 9b EkReceivedCt1Sampled; a message of the
    next epoch returns it to 1. Two transitions are sends that draw coins; the others are
    receives, labelled Rec(payload) by the payload that triggers them.
  </desc>
  <defs>
    <marker id="spqr-states-arrow" viewBox="0 0 10 10" refX="9" refY="5"
            markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M1 1 L9 5 L1 9" fill="none" stroke="#5b6b7b" stroke-width="1.5"/>
    </marker>
    <marker id="spqr-states-send-arrow" viewBox="0 0 10 10" refX="9" refY="5"
            markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M1 1 L9 5 L1 9" fill="none" stroke="#b7791f" stroke-width="1.5"/>
    </marker>
    <style>
      .spqr-states text { font-family: ui-sans-serif, system-ui, sans-serif; font-size: 13px;
        fill: #1f2937; }
      .spqr-states .ss-state { font-size: 13px; font-weight: 700; }
      .spqr-states .ss-meaning { font-size: 11.5px; font-style: italic; fill: #4b5563; }
      .spqr-states .ss-num { font-size: 10.5px; font-weight: 700; fill: #1f2937; }
      .spqr-states .ss-ek { fill: #eef2ff; stroke: #6b7cc4; stroke-width: 1.2; }
      .spqr-states .ss-ct { fill: #ecfdf3; stroke: #4f9d69; stroke-width: 1.2; }
      .spqr-states .ss-badge-ek { fill: #fff; stroke: #6b7cc4; stroke-width: 1.2; }
      .spqr-states .ss-badge-ct { fill: #fff; stroke: #4f9d69; stroke-width: 1.2; }
      .spqr-states .ss-recv { fill: none; stroke: #5b6b7b; stroke-width: 1.4; }
      .spqr-states .ss-send { fill: none; stroke: #b7791f; stroke-width: 1.8; }
      .spqr-states .ss-label { font-size: 11.5px; fill: #374151; }
      .spqr-states .ss-send-label { font-size: 11.5px; fill: #935f10; font-weight: 600; }
      .spqr-states .ss-rec { fill: #1f5f8b; font-weight: 600; }
    </style>
  </defs>

  <!-- States: number, constructor with the values shown, and what the party is doing. -->
  <rect class="ss-ek" x="34" y="24" width="290" height="62" rx="6"/>
  <text x="179" y="50" text-anchor="middle"><tspan class="ss-state">KeysUnsampled</tspan></text>
  <text class="ss-meaning" x="179" y="70" text-anchor="middle">epoch opened, no key pair yet</text>
  <circle class="ss-badge-ek" cx="34" cy="24" r="12"/>
  <text class="ss-num" x="34" y="27.5" text-anchor="middle">1</text>
  <rect class="ss-ek" x="396" y="24" width="290" height="62" rx="6"/>
  <text x="541" y="50" text-anchor="middle"><tspan class="ss-state">KeysSampled</tspan></text>
  <text class="ss-meaning" x="541" y="70" text-anchor="middle">streaming the tagged header of pk</text>
  <circle class="ss-badge-ek" cx="396" cy="24" r="12"/>
  <text class="ss-num" x="396" y="27.5" text-anchor="middle">2</text>
  <rect class="ss-ek" x="758" y="24" width="290" height="62" rx="6"/>
  <text x="903" y="50" text-anchor="middle"><tspan class="ss-state">HeaderSent</tspan></text>
  <text class="ss-meaning" x="903" y="70" text-anchor="middle">streaming ek, receiving ct1</text>
  <circle class="ss-badge-ek" cx="758" cy="24" r="12"/>
  <text class="ss-num" x="758" y="27.5" text-anchor="middle">3</text>
  <rect class="ss-ek" x="758" y="150" width="290" height="62" rx="6"/>
  <text x="903" y="176" text-anchor="middle"><tspan class="ss-state">Ct1Received</tspan></text>
  <text class="ss-meaning" x="903" y="196" text-anchor="middle">streaming ek, acknowledging ct1</text>
  <circle class="ss-badge-ek" cx="758" cy="150" r="12"/>
  <text class="ss-num" x="758" y="153.5" text-anchor="middle">4</text>
  <rect class="ss-ek" x="758" y="276" width="290" height="62" rx="6"/>
  <text x="903" y="302" text-anchor="middle"><tspan class="ss-state">EkSentCt1Received</tspan></text>
  <text class="ss-meaning" x="903" y="322" text-anchor="middle">receiving ct2, acknowledging ct1</text>
  <circle class="ss-badge-ek" cx="758" cy="276" r="12"/>
  <text class="ss-num" x="758" y="279.5" text-anchor="middle">5</text>
  <rect class="ss-ct" x="758" y="402" width="290" height="62" rx="6"/>
  <text x="903" y="428" text-anchor="middle"><tspan class="ss-state">NoHeaderReceived</tspan></text>
  <text class="ss-meaning" x="903" y="448" text-anchor="middle">receiving the tagged header of pk</text>
  <circle class="ss-badge-ct" cx="758" cy="402" r="12"/>
  <text class="ss-num" x="758" y="405.5" text-anchor="middle">6</text>
  <rect class="ss-ct" x="396" y="402" width="290" height="62" rx="6"/>
  <text x="541" y="428" text-anchor="middle"><tspan class="ss-state">HeaderReceived</tspan></text>
  <text class="ss-meaning" x="541" y="448" text-anchor="middle">header verified, next send encapsulates</text>
  <circle class="ss-badge-ct" cx="396" cy="402" r="12"/>
  <text class="ss-num" x="396" y="405.5" text-anchor="middle">7</text>
  <rect class="ss-ct" x="34" y="402" width="290" height="62" rx="6"/>
  <text x="179" y="428" text-anchor="middle"><tspan class="ss-state">Ct1Sampled</tspan></text>
  <text class="ss-meaning" x="179" y="448" text-anchor="middle">streaming ct1, receiving ek</text>
  <circle class="ss-badge-ct" cx="34" cy="402" r="12"/>
  <text class="ss-num" x="34" y="405.5" text-anchor="middle">8</text>
  <rect class="ss-ct" x="34" y="276" width="290" height="62" rx="6"/>
  <text x="179" y="302" text-anchor="middle"><tspan class="ss-state">EkReceivedCt1Sampled</tspan></text>
  <text class="ss-meaning" x="179" y="322" text-anchor="middle">ek validated, ct1 not yet acknowledged</text>
  <circle class="ss-badge-ct" cx="34" cy="276" r="12"/>
  <text class="ss-num" x="34" y="279.5" text-anchor="middle">9b</text>
  <rect class="ss-ct" x="396" y="276" width="290" height="62" rx="6"/>
  <text x="541" y="302" text-anchor="middle"><tspan class="ss-state">Ct1Acknowledged</tspan></text>
  <text class="ss-meaning" x="541" y="322" text-anchor="middle">ct1 acknowledged, receiving ek</text>
  <circle class="ss-badge-ct" cx="396" cy="276" r="12"/>
  <text class="ss-num" x="396" y="279.5" text-anchor="middle">9a</text>
  <rect class="ss-ct" x="396" y="150" width="290" height="62" rx="6"/>
  <text x="541" y="176" text-anchor="middle"><tspan class="ss-state">Ct2Sampled</tspan></text>
  <text class="ss-meaning" x="541" y="196" text-anchor="middle">streaming ct2 and the ciphertext tag</text>
  <circle class="ss-badge-ct" cx="396" cy="150" r="12"/>
  <text class="ss-num" x="396" y="153.5" text-anchor="middle">10</text>

  <!-- Transitions: Send in orange, Rec in grey, labelled by the payload that triggers them. -->
  <path class="ss-send" d="M324 55.0 H396" marker-end="url(#spqr-states-send-arrow)"/>
  <text class="ss-send-label" x="360" y="49" text-anchor="middle">Send</text>
  <path class="ss-recv" d="M686 55.0 H758" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="722" y="49" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(Ct1)</text>
  <path class="ss-recv" d="M903.0 86 V150" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="909" y="122" text-anchor="start"><tspan class="ss-rec">Rec</tspan>(Ct1)</text>
  <path class="ss-recv" d="M903.0 212 V276" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="909" y="248" text-anchor="start"><tspan class="ss-rec">Rec</tspan>(Ct2)</text>
  <path class="ss-recv" d="M903.0 338 V402" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="909" y="374" text-anchor="start"><tspan class="ss-rec">Rec</tspan>(Ct2) · next epoch</text>
  <path class="ss-recv" d="M758 433.0 H686" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="722" y="427" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(Hdr)</text>
  <path class="ss-send" d="M396 433.0 H324" marker-end="url(#spqr-states-send-arrow)"/>
  <text class="ss-send-label" x="360" y="427" text-anchor="middle">Send</text>
  <path class="ss-recv" d="M179.0 402 V338" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="185" y="374" text-anchor="start"><tspan class="ss-rec">Rec</tspan>(Ek)</text>
  <path class="ss-recv" d="M277.6 402 V370 H686 V338" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="409.3" y="365" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(EkCt1Ack)</text>
  <path class="ss-recv" d="M179.0 276 V193 H396" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="287.5" y="188" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(Ct1Ack / EkCt1Ack)</text>
  <path class="ss-recv" d="M541.0 276 V212" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="547" y="248" text-anchor="start"><tspan class="ss-rec">Rec</tspan>(Ek / EkCt1Ack)</text>
  <path class="ss-recv" d="M34 445 H12 V169 H396" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="218" y="164" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(EkCt1Ack)</text>
  <path class="ss-recv" d="M541.0 150 V118 H179.0 V86" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="304" y="132" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(t = ep+1)</text>
</svg>
"##

/-- Embed the SPQR state diagram. -/
@[directive]
def spqrStates : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote spqrStatesSvg) "100%" "\\textwidth" false) #[])

/-- The four streams of a successful exchange in epoch ep. The labels give the local state
transitions as each party produces or recovers the components of the key and ciphertext. -/
private def spqrKeyAgreementSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="spqr-exchange" viewBox="0 0 860 482"
     width="860" height="482" style="display:block;width:100%;max-width:860px;min-width:690px;height:auto"
     role="img" aria-labelledby="spqr-exchange-title spqr-exchange-desc">
  <title id="spqr-exchange-title">Key agreement in one epoch</title>
  <desc id="spqr-exchange-desc">
    The encapsulation-key sender generates a key pair in state 1 and sends the tagged header
    in state 2. The ciphertext sender collects the header in state 6 and verifies it to reach
    state 7. Its next send runs the first encapsulation stage, outputs the epoch key and starts
    the ct1 stream in state 8. On receiving ct1 chunks, the encapsulation-key sender begins
    sending the vector in state 3. Once it decodes ct1 it acknowledges ct1 in state 4.
    The other party can receive the acknowledgement first (9a), validate the vector first (9b),
    or receive both together. Once it has both, it runs the second encapsulation stage and sends
    ct2 with the tag for (ct1, ct2) in state 10. The encapsulation-key sender collects ct2 in state 5,
    decapsulates and verifies the ciphertext, outputs the epoch key and enters state 6 of the
    next epoch. The ciphertext sender enters state 1 on receiving a message for the next epoch.
    Each arrow represents a stream of chunks. The ct1 and vector streams can overlap.
  </desc>
  <defs>
    <marker id="spqr-exchange-tip" viewBox="0 0 10 10" refX="9" refY="5"
            markerWidth="7" markerHeight="7" orient="auto">
      <path d="M1 1 L9 5 L1 9" fill="none" stroke="var(--spqr-arrow,#5b6b7b)" stroke-width="1.6"/>
    </marker>
    <style>
      .spqr-exchange text { font-family: inherit; font-size: 15px; fill: var(--spqr-ink,#1f2937); }
      .spqr-exchange .role-title { font-size: 17px; font-weight: 700; }
      .spqr-exchange .ss-ek, .spqr-exchange .ss-badge-ek {
        fill: var(--spqr-ek-fill,#eef2ff); stroke: var(--spqr-ek-stroke,#6b7cc4); }
      .spqr-exchange .ss-ct, .spqr-exchange .ss-badge-ct {
        fill: var(--spqr-ct-fill,#ecfdf3); stroke: var(--spqr-ct-stroke,#4f9d69); }
      .spqr-exchange .state-num { font-size: 14px; font-weight: 700; text-anchor: middle; }
      .spqr-exchange .operation { font-weight: 600; }
      .spqr-exchange .stream { text-anchor: middle; font-weight: 600; }
      .spqr-exchange .stream-arrow { fill: none; stroke: var(--spqr-arrow,#5b6b7b);
        stroke-width: 1.6; marker-end: url(#spqr-exchange-tip); }
    </style>
  </defs>

  <rect class="ss-ek" x="6" y="4" width="290" height="34" rx="5"/>
  <text class="role-title" x="151" y="27" text-anchor="middle">Encapsulation-key sender</text>
  <rect class="ss-ct" x="494" y="4" width="358" height="34" rx="5"/>
  <text class="role-title" x="673" y="27" text-anchor="middle">Ciphertext sender</text>

  <!-- Tagged header from the public key. -->
  <g transform="translate(10,54)">
    <rect class="ss-badge-ek" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">1 → 2</text>
    <text class="operation" x="65" y="17">Generate the key pair</text>
    <text x="0" y="45">(pk, sk) ← KeyGen()</text>
    <text x="0" y="65">pk = (hdr, ek)</text>
  </g>
  <text class="stream" x="395" y="79">(hdr, header tag)</text>
  <path class="stream-arrow" d="M300 87 H487"/>
  <g transform="translate(498,54)">
    <rect class="ss-badge-ct" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">6 → 7</text>
    <text class="operation" x="65" y="17">Decode and verify the header</text>
  </g>

  <!-- The first ciphertext component and the public-key vector may stream concurrently. -->
  <g transform="translate(498,125)">
    <rect class="ss-badge-ct" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">7 → 8</text>
    <text class="operation" x="65" y="17">Encapsulate on the next send</text>
    <text x="0" y="44">(encapsSt, ct1, k) ← Encaps₁(hdr)</text>
    <text x="0" y="64">epochKey ← KDF<tspan baseline-shift="sub" font-size="11">OK</tspan>(k, ep)</text>
  </g>
  <text class="stream" x="395" y="149">ct1</text>
  <path class="stream-arrow" d="M490 157 H301"/>
  <g transform="translate(10,145)">
    <rect class="ss-badge-ek" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">2 → 3</text>
    <text class="operation" x="65" y="17">Receive the first ct1 chunk</text>
    <text x="0" y="45">Start streaming the vector ek.</text>
  </g>
  <g transform="translate(10,213)">
    <rect class="ss-badge-ek" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">3 → 4</text>
    <text class="operation" x="65" y="17">Decode ct1</text>
    <text x="0" y="45">Acknowledge ct1 on each vector chunk.</text>
  </g>
  <text class="stream" x="395" y="218">ek</text>
  <path class="stream-arrow" d="M300 226 H487"/>
  <g transform="translate(498,206)">
    <rect class="ss-badge-ct" width="62" height="23" rx="11"/>
    <text class="state-num" x="31" y="16">8 → 9a</text>
    <text x="73" y="17">A vector chunk acknowledges ct1 first.</text>
    <rect class="ss-badge-ct" y="29" width="62" height="23" rx="11"/>
    <text class="state-num" x="31" y="45">8 → 9b</text>
    <text x="73" y="46">The sender validates ek first.</text>
    <rect class="ss-badge-ct" y="58" width="62" height="23" rx="11"/>
    <text class="state-num" x="31" y="74">8 → 10</text>
    <text x="73" y="75">One chunk completes both.</text>
  </g>

  <!-- Tagged second ciphertext component. -->
  <g transform="translate(498,310)">
    <rect class="ss-badge-ct" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">10</text>
    <text class="operation" x="65" y="17">Form ct2 and tag the ciphertext</text>
    <text x="0" y="45">ct2 ← Encaps₂(encapsSt, hdr, ek)</text>
  </g>
  <text class="stream" x="395" y="333">(ct2, ciphertext tag)</text>
  <path class="stream-arrow" d="M490 341 H301"/>
  <g transform="translate(10,310)">
    <rect class="ss-badge-ek" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">4 → 5</text>
    <text class="operation" x="65" y="17">Receive the first ct2 chunk</text>
    <text x="0" y="45">Recover ct2 and the ciphertext tag.</text>
  </g>

  <!-- The peers enter the next epoch on different local events. -->
  <g transform="translate(10,377)">
    <rect class="ss-badge-ct" width="54" height="23" rx="11"/>
    <text class="state-num" x="27" y="16">5 → 6</text>
    <text class="operation" x="65" y="17">Decapsulate and verify the tag</text>
    <text x="0" y="44">k ← Decaps(sk, (ct1, ct2))</text>
    <text x="0" y="64">epochKey ← KDF<tspan baseline-shift="sub" font-size="11">OK</tspan>(k, ep)</text>
    <text x="0" y="85">On success, output epochKey and enter epoch ep + 1.</text>
  </g>
  <g transform="translate(498,377)">
    <rect class="ss-badge-ek" width="60" height="23" rx="11"/>
    <text class="state-num" x="30" y="16">10 → 1</text>
    <text class="operation" x="71" y="17">Enter epoch ep + 1</text>
    <text x="0" y="44">On receipt of a message for that epoch.</text>
  </g>
</svg>
"##

/-- Embed the two parties' key agreement in one SPQR epoch. -/
@[directive]
def spqrKeyAgreement : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote spqrKeyAgreementSvg) "100%" "\\textwidth" false) #[])
