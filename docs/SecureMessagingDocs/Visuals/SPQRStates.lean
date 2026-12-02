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

/-- A successful SPQR epoch. Each party's states and stored fields appear beside the
operations that produce them. The four horizontal arrows carry streams of encoded chunks. -/
private def spqrKeyAgreementSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" id="spqr-key-agreement" class="spqr-exchange"
     viewBox="0 -88 1200 816" width="1200" height="816"
     style="display:block;width:100%;min-width:980px;height:auto"
     role="img" aria-labelledby="spqr-exchange-title" aria-describedby="spqr-exchange-desc spqr-exchange-steps">
  <title id="spqr-exchange-title">Party states and key agreement in one epoch</title>
  <desc id="spqr-exchange-desc">Read each party's column from top to bottom. Each numbered state
    constructor takes its stored fields as arguments. Arrows between columns show chunk streams.
    The arrow on the right goes directly from state 8 to state 10 when one chunk acknowledges ct1
    and completes a vector matching hdr. The other paths to state 10 pass through 9a or 9b.
    The highlighted assignments set output_key in Send after encapsulation and in Receive
    after decapsulation and the ciphertext tag check. For the epoch of each numbered state,
    holdsSecret holds in states 2–5, 8, 9a and 9b; authUpdated holds in states 8, 9a, 9b and 10.</desc>
  <defs>
    <marker id="spqr-exchange-tip" viewBox="0 0 10 10" refX="9" refY="5"
            markerWidth="6" markerHeight="6" orient="auto">
      <path d="M1 1 L9 5 L1 9" fill="none" stroke="var(--spqr-arrow,#5b6b7b)" stroke-width="1.6"/>
    </marker>
    <marker id="spqr-direct-tip" viewBox="0 0 10 10" refX="9" refY="5"
            markerWidth="6" markerHeight="6" orient="auto">
      <path d="M1 1 L9 5 L1 9" fill="none" stroke="var(--spqr-ct-stroke,#4f9d69)" stroke-width="1.6"/>
    </marker>
    <style>
      .spqr-exchange text { font-family: inherit; font-size: 16px; fill: var(--spqr-ink,#1f2937); }
      .spqr-exchange .ss-ek { fill: var(--spqr-ek-fill,#eef2ff); stroke: var(--spqr-ek-stroke,#6b7cc4); }
      .spqr-exchange .ss-ct { fill: var(--spqr-ct-fill,#ecfdf3); stroke: var(--spqr-ct-stroke,#4f9d69); }
      .spqr-exchange .role { font-size: 18px; font-weight: 700; text-anchor: middle; }
      /* Match the upright identifiers in the chapter's KaTeX pseudocode. */
      #spqr-key-agreement .notation { font-family: KaTeX_SansSerif, KaTeX_Main, sans-serif; font-size: 18px; }
      .spqr-exchange .math-italic { font-family: KaTeX_Math, serif; font-style: italic; }
      .spqr-exchange .state-name { font-weight: 700; }
      #spqr-key-agreement .kem-secret, #spqr-key-agreement .updated-auth {
        fill: var(--spqr-exposure-ink, #6b3596); text-decoration-line: underline;
        text-decoration-color: var(--spqr-exposure-ink, #6b3596); text-decoration-thickness: 1.5px;
      }
      #spqr-key-agreement .updated-auth { text-decoration-style: double; }
      #spqr-key-agreement .predicate { fill: var(--spqr-exposure-ink, #6b3596); font-weight: 700; }
      .spqr-exchange .number { font-size: 14px; font-weight: 700; text-anchor: middle; }
      .spqr-exchange .sub { font-size: 0.7em; baseline-shift: -0.24em; }
      .spqr-exchange .stream { font-weight: 600; text-anchor: middle; }
      .spqr-exchange .stream-arrow { fill: none; stroke: var(--spqr-arrow,#5b6b7b);
        stroke-width: 1.6; marker-end: url(#spqr-exchange-tip); }
      .spqr-exchange .key-return rect { fill: #fff3d4; }
      .spqr-exchange .key-return path { fill: none; stroke: #946200; stroke-width: 3; }
      .spqr-exchange .key-return text { fill: #553900; }
      .spqr-exchange .key-return .operation { font-weight: 700; }
    </style>
  </defs>

  <g aria-label="Exposure policy">
    <text class="role" x="11" y="-62" style="text-anchor:start">Exposure policy for the current epoch <tspan class="notation">ep</tspan></text>
    <text x="11" y="-36"><tspan class="predicate">holdsSecret</tspan><tspan x="130">The state holds a decapsulation key <tspan class="notation kem-secret">sk</tspan> or first-stage encapsulation state <tspan class="notation kem-secret">encapsSt</tspan> for this epoch.</tspan></text>
    <text x="11" y="-12"><tspan class="predicate">authUpdated</tspan><tspan x="130">The state holds <tspan class="notation updated-auth">auth′</tspan> after the update with this epoch’s key.</tspan></text>
  </g>

  <rect class="ss-ek" x="6" y="4" width="400" height="35" rx="5"/>
  <text class="role" x="206" y="28">Encapsulation-key sender</text>
  <rect class="ss-ct" x="556" y="4" width="638" height="35" rx="5"/>
  <text class="role" x="875" y="28">Ciphertext sender</text>

  <g id="spqr-exchange-steps">

    <!-- The encapsulation key and the authenticated header. -->
    <g transform="translate(11,54)">
      <rect class="ss-ek" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">1</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">KeysUnsampled</tspan>(ep, auth)</text>
    </g>
    <g transform="translate(561,54)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">6</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">NoHeaderReceived</tspan>(ep, auth, dec<tspan class="sub">hdr</tspan>)</text>
    </g>
    <text class="notation" x="50" y="96">(pk, sk) ← KeyGen()<tspan dx="16">(hdr, ek) ← pk</tspan></text>
    <text class="notation" x="50" y="117">tag<tspan class="sub">H</tspan> ← Mac<tspan class="sub">H</tspan>(auth, ep, hdr)</text>
    <g transform="translate(11,125)">
      <rect class="ss-ek" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">2</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">KeysSampled</tspan>(ep, auth, pk, <tspan class="kem-secret">sk</tspan>, enc<tspan class="sub">hdr</tspan>)</text>
    </g>
    <text class="stream notation" x="480" y="138">(hdr, tag<tspan class="sub">H</tspan>)</text>
    <path class="stream-arrow" d="M411 146 H549"/>
    <text x="600" y="134">require <tspan class="notation">Verify<tspan class="sub">H</tspan>(auth, ep, hdr, tag<tspan class="sub">H</tspan>)</tspan></text>
    <g transform="translate(561,148)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">7</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">HeaderReceived</tspan>(ep, auth, hdr, dec<tspan class="sub">ek</tspan>)</text>
    </g>

    <!-- The first ciphertext component and the public-key vector can stream concurrently. -->
    <text class="notation" x="600" y="191">(encapsSt, ct1, <tspan class="math-italic">k</tspan>) ← Encaps<tspan class="sub">1</tspan>(hdr)</text>
    <text class="notation" x="600" y="212">epochKey ← KDF<tspan class="sub">OK</tspan>(<tspan class="math-italic">k</tspan>, ep)</text>
    <text class="notation" x="600" y="233">auth′ ← Update(auth, ep, epochKey)</text>
    <g class="key-return" transform="translate(597,243)">
      <rect width="346" height="28" rx="3"/>
      <path d="M1 0 V28"/>
      <text x="10" y="20"><tspan class="operation">Send</tspan> <tspan class="notation" x="86">output_key ← (ep, epochKey)</tspan></text>
    </g>
    <g transform="translate(561,279)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">8</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">Ct1Sampled</tspan>(ep, <tspan class="updated-auth">auth′</tspan>, hdr, <tspan class="kem-secret">encapsSt</tspan>, ct1, enc<tspan class="sub">ct1</tspan>, dec<tspan class="sub">ek</tspan>)</text>
    </g>
    <text class="stream notation" x="480" y="275">ct1</text>
    <path class="stream-arrow" d="M549 283 H411"/>
    <text x="50" y="271">Receive the first <tspan class="notation">ct1</tspan> chunk.</text>
    <g transform="translate(11,278)">
      <rect class="ss-ek" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">3</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">HeaderSent</tspan>(ep, auth, <tspan class="kem-secret">sk</tspan>, enc<tspan class="sub">ek</tspan>, dec<tspan class="sub">ct1</tspan>)</text>
    </g>
    <text class="stream notation" x="480" y="301">ek</text>
    <path class="stream-arrow" d="M411 309 H549"/>
    <text x="50" y="323">Stream <tspan class="notation">ek</tspan> while decoding <tspan class="notation">ct1</tspan>.</text>
    <g transform="translate(11,350)">
      <rect class="ss-ek" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">4</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">Ct1Received</tspan>(ep, auth, <tspan class="kem-secret">sk</tspan>, ct1, enc<tspan class="sub">ek</tspan>)</text>
    </g>
    <text x="50" y="396">Acknowledge <tspan class="notation">ct1</tspan> with each <tspan class="notation">ek</tspan> chunk.</text>

    <!-- The order of vector validation and acknowledgement determines the branch at state 8. -->
    <path d="M568 310 H561 V415 H568" fill="none" stroke="var(--spqr-ct-stroke,#4f9d69)"/>
    <g transform="translate(573,310)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">9a</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">Ct1Acknowledged</tspan>(ep, <tspan class="updated-auth">auth′</tspan>, hdr, <tspan class="kem-secret">encapsSt</tspan>, ct1, dec<tspan class="sub">ek</tspan>)</text>
    </g>
    <text x="612" y="351"><tspan class="notation">ct1</tspan> acknowledged first.</text>
    <g transform="translate(573,374)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">9b</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">EkReceivedCt1Sampled</tspan>(ep, <tspan class="updated-auth">auth′</tspan>, hdr, <tspan class="kem-secret">encapsSt</tspan>, ct1, ek, enc<tspan class="sub">ct1</tspan>)</text>
    </g>
    <text x="612" y="415"><tspan class="notation">ek</tspan> validated first.</text>
    <path d="M1029 291 H1184 V502 H839" fill="none" stroke="var(--spqr-ct-stroke,#4f9d69)"
          stroke-width="1.6" marker-end="url(#spqr-direct-tip)"/>
    <text text-anchor="end">
      <tspan x="1168" y="429">One chunk acknowledges <tspan class="notation">ct1</tspan> and</tspan>
      <tspan x="1168" y="450">completes a vector matching <tspan class="notation">hdr</tspan>.</tspan>
    </text>
    <text class="notation" x="600" y="458">ct2 ← Encaps<tspan class="sub">2</tspan>(encapsSt, hdr, ek)</text>
    <text class="notation" x="600" y="479">tag<tspan class="sub">C</tspan> ← Mac<tspan class="sub">C</tspan>(auth′, ep, (ct1, ct2))</text>

    <!-- The second ciphertext component carries the tag for the full ciphertext. -->
    <g transform="translate(561,490)">
      <rect class="ss-ct" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">10</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">Ct2Sampled</tspan>(ep, <tspan class="updated-auth">auth′</tspan>, enc<tspan class="sub">ct2</tspan>)</text>
    </g>
    <text class="stream notation" x="480" y="494">(ct2, tag<tspan class="sub">C</tspan>)</text>
    <path class="stream-arrow" d="M549 502 H411"/>
    <text x="50" y="494">Receive the first <tspan class="notation">ct2</tspan> chunk.</text>
    <g transform="translate(11,507)">
      <rect class="ss-ek" width="30" height="24" rx="12"/>
      <text class="number" x="15" y="17">5</text>
      <text class="notation" x="39" y="17"><tspan class="state-name">EkSentCt1Received</tspan>(ep, auth, <tspan class="kem-secret">sk</tspan>, ct1, dec<tspan class="sub">ct2</tspan>)</text>
    </g>
    <text x="50" y="551">Acknowledge <tspan class="notation">ct1</tspan> while decoding <tspan class="notation">ct2</tspan>.</text>
    <text x="50" y="572"><tspan class="notation"><tspan class="math-italic">k</tspan> ← Decaps(sk, (ct1, ct2))</tspan><tspan dx="16">require </tspan><tspan class="notation"><tspan class="math-italic">k</tspan> ≠ ⊥</tspan></text>
    <text class="notation" x="50" y="593">epochKey ← KDF<tspan class="sub">OK</tspan>(<tspan class="math-italic">k</tspan>, ep)</text>
    <text class="notation" x="50" y="614">auth′ ← Update(auth, ep, epochKey)</text>
    <text x="50" y="636">require <tspan class="notation">Verify<tspan class="sub">C</tspan>(auth′, ep, (ct1, ct2), tag<tspan class="sub">C</tspan>)</tspan></text>
    <g class="key-return" transform="translate(47,646)">
      <rect width="346" height="28" rx="3"/>
      <path d="M1 0 V28"/>
      <text x="10" y="20"><tspan class="operation">Receive</tspan> <tspan class="notation" x="86">output_key ← (ep, epochKey)</tspan></text>
    </g>

    <!-- The parties switch roles at their own epoch boundaries. -->
    <path d="M6 684 H1194" fill="none" stroke="#dce1e7"/>
    <text class="notation" x="11" y="714">→ <tspan class="state-name">NoHeaderReceived</tspan>(ep + 1, auth′, Empty<tspan class="sub">hdr</tspan>)</text>
    <text x="561" y="714">First message for <tspan class="notation">ep + 1 → <tspan class="state-name">KeysUnsampled</tspan>(ep + 1, auth′)</tspan></text>
  </g>
</svg>
"##

/-- Embed the two parties' key agreement in one SPQR epoch. -/
@[directive]
def spqrKeyAgreement : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote spqrKeyAgreementSvg) "100%" "\\textwidth" false) #[])
