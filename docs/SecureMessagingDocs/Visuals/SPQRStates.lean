/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VersoManual
import VersoManual.Diagrams
import SecureMessagingDocs.Visuals.ExchangeChart

/-! # ML-KEM Braid and SPQR states and key agreement

The state-transition diagram follows one party across two epochs. The key-agreement diagram
follows the two parties exchanging four streams in one epoch. It is an `ExchangeChart`, laid
out from the rows of `BraidModel.keyAgreementChart`. -/
open Verso Genre Manual Doc Elab
open Lean

private inductive BraidModel where
  | braid
  | spqr
  deriving BEq

private def BraidModel.title : BraidModel → String
  | .braid => "ML-KEM Braid"
  | .spqr => "SPQR"

/-- Payload sent in state 5 while decoding the second ciphertext stream. -/
private def BraidModel.state5Payload : BraidModel → String
  | .braid => "None"
  | .spqr => "Ct1Ack"

/-- The transitions of either party. Each box gives the state number, name, and activity.
Each arrow gives the send or receive that changes the state. -/
private def BraidModel.statesSvg (model : BraidModel) : String :=
  let afterEk := if model == .spqr then "Ct1Ack / EkCt1Ack" else "EkCt1Ack"
  let afterAck := if model == .spqr then "Ek / EkCt1Ack" else "EkCt1Ack"
  let svg := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="spqr-states" viewBox="0 0 1080 478"
     width="1080" height="478" style="display:block;width:100%;height:auto"
     role="img" aria-labelledby="spqr-states-title spqr-states-desc">
  <title id="spqr-states-title">"## ++ model.title ++ r##" party states and transitions</title>
  <desc id="spqr-states-desc">
    A ring of eleven numbered states that a party traverses over two epochs: states 1 to 5 as
    encapsulation-key sender, then states 6 to 10 as ciphertext sender. States 9a and 9b are
    alternatives, and acknowledging ct₁ and validating ek at once leads directly from state 8 to
    state 10. State 5 sends "## ++ model.state5Payload ++ r##". State 9a accepts "## ++ afterAck ++ r##",
    and state 9b accepts "## ++ afterEk ++ r##".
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
      .spqr-states .ss-diff { fill: #fdedf3; }
      .spqr-states .ss-diff + text { fill: #98385f; font-weight: 600; }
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
  <text class="ss-meaning" x="903" y="70" text-anchor="middle">streaming ek, receiving ct₁</text>
  <circle class="ss-badge-ek" cx="758" cy="24" r="12"/>
  <text class="ss-num" x="758" y="27.5" text-anchor="middle">3</text>
  <rect class="ss-ek" x="758" y="150" width="290" height="62" rx="6"/>
  <text x="903" y="176" text-anchor="middle"><tspan class="ss-state">Ct1Received</tspan></text>
  <text class="ss-meaning" x="903" y="196" text-anchor="middle">streaming ek, acknowledging ct₁</text>
  <circle class="ss-badge-ek" cx="758" cy="150" r="12"/>
  <text class="ss-num" x="758" y="153.5" text-anchor="middle">4</text>
  <rect class="ss-ek" x="758" y="276" width="290" height="62" rx="6"/>
  <text x="903" y="302" text-anchor="middle"><tspan class="ss-state">EkSentCt1Received</tspan></text>
  <rect class="ss-diff" x="800" y="307" width="206" height="20" rx="3"/>
  <text class="ss-meaning" x="903" y="322" text-anchor="middle">receiving ct₂, sending "## ++ model.state5Payload ++ r##"</text>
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
  <text class="ss-meaning" x="179" y="448" text-anchor="middle">streaming ct₁, receiving ek</text>
  <circle class="ss-badge-ct" cx="34" cy="402" r="12"/>
  <text class="ss-num" x="34" y="405.5" text-anchor="middle">8</text>
  <rect class="ss-ct" x="34" y="276" width="290" height="62" rx="6"/>
  <text x="179" y="302" text-anchor="middle"><tspan class="ss-state">EkReceivedCt1Sampled</tspan></text>
  <text class="ss-meaning" x="179" y="322" text-anchor="middle">ek validated, ct₁ not yet acknowledged</text>
  <circle class="ss-badge-ct" cx="34" cy="276" r="12"/>
  <text class="ss-num" x="34" y="279.5" text-anchor="middle">9b</text>
  <rect class="ss-ct" x="396" y="276" width="290" height="62" rx="6"/>
  <text x="541" y="302" text-anchor="middle"><tspan class="ss-state">Ct1Acknowledged</tspan></text>
  <text class="ss-meaning" x="541" y="322" text-anchor="middle">ct₁ acknowledged, receiving ek</text>
  <circle class="ss-badge-ct" cx="396" cy="276" r="12"/>
  <text class="ss-num" x="396" y="279.5" text-anchor="middle">9a</text>
  <rect class="ss-ct" x="396" y="150" width="290" height="62" rx="6"/>
  <text x="541" y="176" text-anchor="middle"><tspan class="ss-state">Ct2Sampled</tspan></text>
  <text class="ss-meaning" x="541" y="196" text-anchor="middle">streaming ct₂ and the ciphertext tag</text>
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
  <rect class="ss-diff" x="204" y="172" width="167" height="20" rx="3"/>
  <text class="ss-label" x="287.5" y="187" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>("## ++ afterEk ++ r##")</text>
  <path class="ss-recv" d="M541.0 276 V212" marker-end="url(#spqr-states-arrow)"/>
  <rect class="ss-diff" x="545" y="233" width="136" height="20" rx="3"/>
  <text class="ss-label" x="613" y="248" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>("## ++ afterAck ++ r##")</text>
  <path class="ss-recv" d="M34 445 H12 V169 H396" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="218" y="164" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(EkCt1Ack)</text>
  <path class="ss-recv" d="M541.0 150 V118 H179.0 V86" marker-end="url(#spqr-states-arrow)"/>
  <text class="ss-label" x="304" y="132" text-anchor="middle"><tspan class="ss-rec">Rec</tspan>(t = ep+1)</text>
</svg>
"##
  -- Keep the SVG marker and accessibility IDs distinct in the single-page manual.
  if model == .spqr then svg else svg.replace "spqr-states-" "braid-states-"

private def protocolDiagram (svg : String) : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote svg) "100%" "\\textwidth" false) #[])

/-- Embed the SPQR state diagram. -/
@[directive]
def spqrStates : DirectiveExpanderOf Unit := protocolDiagram (BraidModel.statesSvg .spqr)

/-- Embed the ML-KEM Braid state diagram. -/
@[directive]
def braidStates : DirectiveExpanderOf Unit := protocolDiagram (BraidModel.statesSvg .braid)

private def BraidModel.chartId : BraidModel → String
  | .braid => "braid-exchange-chart"
  | .spqr => "spqr-exchange-chart"

/-- A successful epoch. Each party's states and stored fields appear beside the
operations that produce them. The four horizontal arrows carry streams of encoded chunks.
`SecureMessagingDocs.Visuals.ExchangeChart` describes the format of `source`: each line is a row
`left | stream | right | margin`, and `::` introduces the predicates that hold in a state.
Backquotes delimit notation. `~x~` marks a field or operation in the predicate color.
`~~x~~` marks a stored field or payload that differs between protocols. -/
private def BraidModel.keyAgreementChart (model : BraidModel) : ExchangeChart where
  id := model.chartId
  cssClass := "spqr-exchange"
  title := s!"Party states in one {model.title} epoch"
  description := "Each column lists a party's numbered states and operations from top to \
    bottom. The line beneath each state name lists the predicates it satisfies. Arrows \
    between the columns are chunk streams."
  partyClasses := ("ss-ek", "ss-ct")
  source :=
    let storedKey := if model == .spqr then "pk" else "ek"
    r##"
# Encapsulation-key sender                                            |                               | # Ciphertext sender
[1] KeysUnsampled(ep, auth) :: samplesRand                            |                               | [6] NoHeaderReceived(ep, auth, dec_hdr) :: No predicates hold
`(pk, sk) ← ~KeyGen~()  (hdr, ek) ← pk`                               |                               |
`tag_H ← Auth.Mac_H(auth, ep, hdr)`                                   |                               |
[2] KeysSampled(ep, auth, ~~"## ++ storedKey ++ r##"~~, ~sk~, enc_hdr) :: holdsSecret | --(hdr, tag_H)--> :: Hdr(ch)  | require `Auth.Verify_H(auth, ep, hdr, tag_H)`
                                                                      |                               | [7] HeaderReceived(ep, auth, hdr, dec_ek) :: samplesRand
                                                                      |                               | `(encapsSt, ct_1, *k*) ← ~Encaps_1~(hdr)`
                                                                      |                               | `epochKey ← KDF_OK(*k*, ep)`
                                                                      |                               | `auth′ ← Auth.Update(auth, ep, epochKey)`
Receive the first `ct_1` chunk.                                       |                               | ! Send :: `out ← (ep, epochKey)`
[3] HeaderSent(ep, auth, ~sk~, enc_ek, dec_{ct₁}) :: holdsSecret      | <--ct_1-- :: Ct1(ch)          | [8] Ct1Sampled(ep, ~auth′~, hdr, ~encapsSt~, ct_1, enc_{ct₁}, dec_ek) :: holdsSecret, authUpdated
Stream `ek` while decoding `ct_1`.                                    | --ek--> :: Ek(ch)             | : [9a] Ct1Acknowledged(ep, ~auth′~, hdr, ~encapsSt~, ct_1, dec_ek) :: holdsSecret, authUpdated
                                                                      |                               | : `ct_1` acknowledged first.
[4] Ct1Received(ep, auth, ~sk~, ct_1, enc_ek) :: holdsSecret          |                               | : [9b] EkReceivedCt1Sampled(ep, ~auth′~, hdr, ~encapsSt~, ct_1, ek, enc_{ct₁}) :: holdsSecret, authUpdated
Acknowledge `ct_1` with each `ek` chunk: `EkCt1Ack(ch)`.              |                               | : `ek` validated first.
                                                                      |                               |                                      | `ct_1` acknowledged and `ek` validated at once.
                                                                      |                               | `ct_2 ← Encaps_2(encapsSt, hdr, ek)` | <-- [8]
                                                                      |                               | `tag_C ← Auth.Mac_C(auth′, ep, (ct_1, ct_2))`
Receive the first `ct_2` chunk.                                       | <--(ct_2, tag_C)-- :: Ct2(ch) | [10] Ct2Sampled(ep, ~auth′~, enc_{ct₂}) :: authUpdated
[5] EkSentCt1Received(ep, auth, ~sk~, ct_1, dec_{ct₂}) :: holdsSecret |                               |
Send `~~"## ++ model.state5Payload ++ r##"~~` while decoding `ct_2`.   |                               |
`*k* ← Decaps(sk, (ct_1, ct_2))`  require `*k* ≠ ⊥`                   |                               |
`epochKey ← KDF_OK(*k*, ep)`                                          |                               |
`auth′ ← Auth.Update(auth, ep, epochKey)`                             |                               |
require `Auth.Verify_C(auth′, ep, (ct_1, ct_2), tag_C)`               |                               |
! Receive :: `out ← (ep, epochKey)`                                   |                               |
----------------------------------------------------------------------+-------------------------------+--------------------------------------------------------------------------------
`→ **NoHeaderReceived**(ep + 1, auth′, Empty_hdr)`                    |                               | First message for `ep + 1 → **KeysUnsampled**(ep + 1, auth′)`
"##
  style := (r##"
      .spqr-exchange text { font-family: inherit; font-size: 16px; fill: var(--spqr-ink,#1f2937); }
      .spqr-exchange .ss-ek { fill: var(--spqr-ek-fill,#eef2ff); stroke: var(--spqr-ek-stroke,#6b7cc4); }
      .spqr-exchange .ss-ct { fill: var(--spqr-ct-fill,#ecfdf3); stroke: var(--spqr-ct-stroke,#4f9d69); }
      .spqr-exchange .party, .spqr-exchange .heading { font-size: 18px; font-weight: 700; }
      .spqr-exchange .party { text-anchor: middle; }
      /* Match the upright identifiers in the chapter's KaTeX pseudocode. */
      #spqr-exchange-chart .notation { font-family: KaTeX_SansSerif, KaTeX_Main, sans-serif; font-size: 18px; }
      .spqr-exchange .math-italic { font-family: KaTeX_Math, serif; font-style: italic; }
      .spqr-exchange .state-name { font-weight: 700; }
      #spqr-exchange-chart .term,
      #spqr-exchange-chart .underlined { fill: var(--spqr-exposure-ink, rebeccapurple); }
      #spqr-exchange-chart .term { font-weight: 700; }
      #spqr-exchange-chart .double-underlined { fill: #98385f; font-weight: 700; }
      .spqr-exchange .number { font-size: 14px; font-weight: 700; text-anchor: middle; }
      .spqr-exchange .sub { font-size: 0.7em; baseline-shift: -0.24em; }
      .spqr-exchange .stream { font-weight: 600; text-anchor: middle; }
      .spqr-exchange .stream-note { text-anchor: middle; }
      .spqr-exchange .margin { text-anchor: end; }
      .spqr-exchange .stream-arrow, .spqr-exchange .stream-tip {
        fill: none; stroke: var(--spqr-arrow,#5b6b7b); stroke-width: 1.6;
      }
      .spqr-exchange .bypass, .spqr-exchange .bypass-tip {
        fill: none; stroke: var(--spqr-ct-stroke,#4f9d69); stroke-width: 1.6;
      }
      .spqr-exchange .alternatives { fill: none; stroke: var(--spqr-ct-stroke,#4f9d69); }
      .spqr-exchange .rule { fill: none; stroke: #dce1e7; }
      .spqr-exchange .highlight rect { fill: #fff3d4; }
      .spqr-exchange .highlight path { fill: none; stroke: #946200; stroke-width: 3; }
      .spqr-exchange .highlight text { fill: #553900; }
      .spqr-exchange .highlight .lead { font-weight: 700; }
    "##).replace "#spqr-exchange-chart" ("#" ++ model.chartId)

/-- Embed the two parties' key agreement in one SPQR epoch. -/
@[directive]
def spqrKeyAgreement : DirectiveExpanderOf Unit :=
  protocolDiagram (BraidModel.keyAgreementChart .spqr).toSvg

/-- Embed the two parties' key agreement in one ML-KEM Braid epoch. -/
@[directive]
def braidKeyAgreement : DirectiveExpanderOf Unit :=
  protocolDiagram (BraidModel.keyAgreementChart .braid).toSvg
