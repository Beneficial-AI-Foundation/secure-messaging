/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoManual.Diagrams

open Verso Genre Manual Doc Elab
open Lean

/-- One update `(s', R) ← P-Up(s, I) = G(Π_s(I))` of the PRF-PRNG from PRP and PRG. The state
`s` keys the PRP `Π`, which maps the input `I` to `Π_s(I)`. The PRG `G` expands `Π_s(I)` into
the next state `s'` and the output `R`. The next update uses `s'` as its PRP key. -/
private def prfPrngUpdateSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="pu-text" viewBox="0 0 620 172" width="620" height="172" style="display:block;width:100%;height:auto;max-width:620px;margin:auto" role="img" aria-label="One update of the PRF-PRNG from PRP and PRG. The state s is the key of the PRP Pi. The PRP maps the input I to Pi_s(I). The PRG G maps Pi_s(I) to the next state s' and the output R. A dashed arrow shows that s' is the PRP key of the next update.">
  <!--
    Units are viewBox pixels. The PRP box is at x = 160..220 and the PRG box at x = 330..390,
    both at y = 90..130. The state s enters the PRP box from above, the input I from the left.
    The two outputs of G leave to the right: s' at y = 70, R at y = 150. The dashed path at
    y = 16 carries s' back to the key position of the next update.
  -->
  <defs>
    <marker id="pu-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 1 1 L 9 5 L 1 9" fill="none" stroke="#252525" stroke-width="1.2"/></marker>
    <style>
      .pu-text   { font-family: Arial, Helvetica, sans-serif; font-size: 17px; fill: #171717; }
      .pu-small  { font-size: 14px; }
      .pu-math   { font-family: "Times New Roman", Times, serif; font-style: italic; font-size: 20px; }
      .pu-op     { font-family: "Times New Roman", Times, serif; font-size: 22px; }
      .pu-sub    { baseline-shift: -5px; font-size: 13px; }
      .pu-muted  { fill: #5f5f5f; }
      .pu-box    { fill: white; stroke: #252525; stroke-width: 1.2; }
      .pu-secret { fill: #fff6e0; stroke: #b7791f; stroke-width: 1.8; }
      .pu-flow   { fill: none; stroke: #252525; stroke-width: 1.3; }
      .pu-next   { fill: none; stroke: #8a8a8a; stroke-width: 1.3; stroke-dasharray: 5 4; }
    </style>
  </defs>

  <!-- State s: the PRP key, entering the PRP box from above. -->
  <rect class="pu-secret" x="170" y="34" width="40" height="30"/>
  <text class="pu-math" x="190" y="56" text-anchor="middle">s</text>
  <text class="pu-small pu-muted" x="218" y="54">state, PRP key</text>
  <path class="pu-flow" marker-end="url(#pu-arrow)" d="M190 64 V88"/>

  <!-- Input I, entering the PRP box from the left. -->
  <text class="pu-math" x="74" y="117" text-anchor="middle">I</text>
  <text class="pu-small pu-muted" x="74" y="140" text-anchor="middle">input</text>
  <path class="pu-flow" marker-end="url(#pu-arrow)" d="M88 110 H158"/>

  <!-- The PRP Pi. -->
  <rect class="pu-box" x="160" y="90" width="60" height="40"/>
  <text class="pu-op" x="190" y="118" text-anchor="middle">Π</text>

  <!-- Pi_s(I), from the PRP to the PRG. -->
  <path class="pu-flow" marker-end="url(#pu-arrow)" d="M220 110 H328"/>
  <text class="pu-math" x="274" y="100" text-anchor="middle" style="font-size:17px">Π<tspan class="pu-sub">s</tspan>(I)</text>

  <!-- The PRG G. -->
  <rect class="pu-box" x="330" y="90" width="60" height="40"/>
  <text class="pu-math" x="360" y="117" text-anchor="middle">G</text>

  <!-- Outputs of G: the next state s' and the output R. -->
  <path class="pu-flow" marker-end="url(#pu-arrow)" d="M390 100 H420 V70 H468"/>
  <rect class="pu-secret" x="470" y="55" width="40" height="30"/>
  <text class="pu-math" x="490" y="77" text-anchor="middle">s′</text>
  <text class="pu-small pu-muted" x="518" y="76">next state</text>
  <path class="pu-flow" marker-end="url(#pu-arrow)" d="M390 120 H420 V150 H468"/>
  <text class="pu-math" x="490" y="157" text-anchor="middle">R</text>
  <text class="pu-small pu-muted" x="518" y="156">output</text>

  <!-- s' is the PRP key of the next update. -->
  <path class="pu-next" marker-end="url(#pu-arrow)" d="M490 55 V16 H190 V32"/>
  <text class="pu-small pu-muted" x="340" y="12" text-anchor="middle">next update</text>
</svg>
"##

/-- Embed the illustration of one PRF-PRNG update using Verso's SVG renderer. -/
@[directive]
def prfPrngUpdateIllustration : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote prfPrngUpdateSvg) "100%" "\\textwidth" false) #[])
