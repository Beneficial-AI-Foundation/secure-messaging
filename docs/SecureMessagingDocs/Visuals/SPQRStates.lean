/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VersoManual
import VersoManual.Diagrams
import SecureMessagingDocs.Visuals.ExchangeChart

/-! # SPQR states and key agreement

The state-transition diagram follows one party across two epochs. The key-agreement diagram
follows the two parties exchanging four streams in one epoch. It is an `ExchangeChart`, laid
out from the rows of `spqrKeyAgreementChart`. -/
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
    5 EkSentCt1Received; decapsulating the KEM ciphertext makes it the ciphertext sender of the next epoch at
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
  <text class="ss-meaning" x="903" y="322" text-anchor="middle">receiving ct₂, acknowledging ct₁</text>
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
operations that produce them. The four horizontal arrows carry streams of encoded chunks.
`SecureMessagingDocs.Visuals.ExchangeChart` describes the format of `source`: each line is a row
`left | stream | right | margin`, and `::` introduces the predicates that hold in a state.
Backquotes delimit notation. `~x~` marks a field or operation for display in the predicate color. -/
private def spqrKeyAgreementChart : ExchangeChart where
  id := "spqr-exchange-chart"
  cssClass := "spqr-exchange"
  title := "Party states in one SPQR epoch"
  description := "Each column lists a party's numbered states and operations from top to \
    bottom. The line beneath each state name lists the predicates it satisfies. Arrows \
    between the columns are chunk streams."
  partyClasses := ("ss-ek", "ss-ct")
  source := r##"
At epoch 1, both parties set `auth ← Auth.Init(*I*_CKA, 1)`.
# Encapsulation-key sender                                            |                    | # Ciphertext sender
[1] KeysUnsampled(ep, auth) :: samplesRand                            |                    | [6] NoHeaderReceived(ep, auth, dec_hdr) :: No predicates hold
`(pk, sk) ← ~KeyGen~()  (hdr, ek) ← pk`                               |                    |
`tag_H ← Auth.Mac_H(auth, ep, hdr)`                                   |                    |
[2] KeysSampled(ep, auth, pk, ~sk~, enc_hdr) :: holdsSecret           | --(hdr, tag_H)-->  | require `Auth.Verify_H(auth, ep, hdr, tag_H)`
                                                                      |                    | [7] HeaderReceived(ep, auth, hdr, dec_ek) :: samplesRand
                                                                      |                    | `(encapsSt, ct_1, *k*) ← ~Encaps_1~(hdr)`
                                                                      |                    | `epochKey ← KDF_OK(*k*, ep)`
                                                                      |                    | `auth′ ← Auth.Update(auth, ep, epochKey)`
Receive the first `ct_1` chunk.                                       |                    | ! Send :: `out ← (ep, epochKey)`
[3] HeaderSent(ep, auth, ~sk~, enc_ek, dec_{ct₁}) :: holdsSecret      | <--ct_1--          | [8] Ct1Sampled(ep, ~auth′~, hdr, ~encapsSt~, ct_1, enc_{ct₁}, dec_ek) :: holdsSecret, authUpdated | --> [10]
Stream `ek` while decoding `ct_1`.                                    | --ek-->            | : [9a] Ct1Acknowledged(ep, ~auth′~, hdr, ~encapsSt~, ct_1, dec_ek) :: holdsSecret, authUpdated
                                                                      |                    | : `ct_1` acknowledged first.
[4] Ct1Received(ep, auth, ~sk~, ct_1, enc_ek) :: holdsSecret          |                    | : [9b] EkReceivedCt1Sampled(ep, ~auth′~, hdr, ~encapsSt~, ct_1, ek, enc_{ct₁}) :: holdsSecret, authUpdated
Acknowledge `ct_1` with each `ek` chunk.                              |                    | : `ek` validated first.
                                                                      |                    |                                        | One chunk acknowledges `ct_1` and
                                                                      |                    | `ct_2 ← Encaps_2(encapsSt, hdr, ek)`   | completes a vector matching `hdr`.
                                                                      |                    | `tag_C ← Auth.Mac_C(auth′, ep, (ct_1, ct_2))`
Receive the first `ct_2` chunk.                                       | <--(ct_2, tag_C)-- | [10] Ct2Sampled(ep, ~auth′~, enc_{ct₂}) :: authUpdated
[5] EkSentCt1Received(ep, auth, ~sk~, ct_1, dec_{ct₂}) :: holdsSecret |                    |
Acknowledge `ct_1` while decoding `ct_2`.                             |                    |
`*k* ← Decaps(sk, (ct_1, ct_2))`  require `*k* ≠ ⊥`                   |                    |
`epochKey ← KDF_OK(*k*, ep)`                                          |                    |
`auth′ ← Auth.Update(auth, ep, epochKey)`                             |                    |
require `Auth.Verify_C(auth′, ep, (ct_1, ct_2), tag_C)`               |                    |
! Receive :: `out ← (ep, epochKey)`                                   |                    |
----------------------------------------------------------------------+--------------------+--------------------------------------------------------------------------------
`→ **NoHeaderReceived**(ep + 1, auth′, Empty_hdr)`                    |                    | First message for `ep + 1 → **KeysUnsampled**(ep + 1, auth′)`
"##
  style := r##"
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
      #spqr-exchange-chart .underlined { fill: var(--spqr-exposure-ink, #6b3596); }
      #spqr-exchange-chart .term { font-weight: 700; }
      .spqr-exchange .number { font-size: 14px; font-weight: 700; text-anchor: middle; }
      .spqr-exchange .sub { font-size: 0.7em; baseline-shift: -0.24em; }
      .spqr-exchange .stream { font-weight: 600; text-anchor: middle; }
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
    "##

/-- Embed the two parties' key agreement in one SPQR epoch. -/
@[directive]
def spqrKeyAgreement : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote spqrKeyAgreementChart.toSvg) "100%" "\\textwidth" false) #[])
