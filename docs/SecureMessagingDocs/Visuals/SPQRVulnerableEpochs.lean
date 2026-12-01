/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VersoManual
import VersoManual.Diagrams

/-! # SPQR vulnerable epochs illustration
Revealing the authenticator state of an epoch marks that epoch as exposed. Revealing KEM material
of an epoch marks both that epoch and its successor as exposed. -/

open Verso Genre Manual Doc Elab
open Lean

/-- The authenticator states, KEM states, and send coins of SPQR and the epochs marked as exposed
when a corruption or a leaking send reveals them. -/
private def spqrVulnerableEpochsSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="ve-text" viewBox="0 0 1000 310" width="1000" height="310" style="display:block;width:100%;max-width:1000px;height:auto;margin:0 auto" role="img" aria-labelledby="spqr-vuln-title spqr-vuln-desc">
  <title id="spqr-vuln-title">Epochs exposed by a corruption or a leaking send in SPQR</title>
  <desc id="spqr-vuln-desc">In epoch e the authenticator updates from a_e to a_{e+1} using the epoch key k_e. If the party holds no KEM secret, corruption exposes e before the update (states 1, 6, 7), or e+1 afterward (state 10). Corruption exposes both epochs when it reveals sk (states 2–5) or encapsSt (states 8, 9a, 9b). A leaking send exposes both epochs if it reveals key-generation coins (state 1) or first-stage encapsulation coins (state 7), and no epochs if it reveals no coins.</desc>
  <defs>
    <marker id="spqr-vuln-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 1 1 L 9 5 L 1 9" fill="none" stroke="#252525" stroke-width="1.2"/></marker>
    <style>
      .ve-text   { font-family: Arial, Helvetica, sans-serif; font-size: 15px; fill: #171717; }
      .ve-math   { font-family: "Times New Roman", Times, serif; font-style: italic; font-size: 19px; }
      .ve-sub    { baseline-shift: -4px; font-size: 13px; }
      .ve-muted  { fill: #4b5563; }
      .ve-head   { font-size: 16px; font-weight: bold; }
      .ve-box    { fill: white; stroke: #252525; stroke-width: 1.2; }
      .ve-secret { fill: #fff6e0; stroke: #b7791f; stroke-width: 1.3; }
      .ve-flow   { fill: none; stroke: #252525; stroke-width: 1.3; }
      .ve-cell   { fill: white; stroke: #8a8a8a; stroke-width: 1; }
      .ve-exposed { fill: #b42318; stroke: #b42318; stroke-width: 1.4; }
      .ve-on-red { fill: white; }
    </style>
  </defs>

  <g text-anchor="middle">
    <!-- The authenticator before and after the update for e. -->
    <rect class="ve-box" x="100" y="12" width="120" height="40" rx="4"/>
    <text class="ve-math" x="160" y="37">a<tspan class="ve-sub">e</tspan></text>
    <rect class="ve-box" x="780" y="12" width="120" height="40" rx="4"/>
    <text class="ve-math" x="840" y="37">a<tspan class="ve-sub">e+1</tspan></text>
    <path class="ve-flow" marker-end="url(#spqr-vuln-arrow)" d="M220 33 H778"/>
    <text x="500" y="23">Update(<tspan class="ve-math">a</tspan><tspan class="ve-sub">e</tspan>, <tspan class="ve-math">e</tspan>, <tspan class="ve-math">k</tspan><tspan class="ve-sub">e</tspan>)</text>

    <!-- Each column gives a condition followed by the epochs it exposes. -->
    <text class="ve-head" x="160" y="90">Corruption before the update</text>
    <text x="160" y="118">States 1, 6, 7 store <tspan class="ve-math">a</tspan><tspan class="ve-sub">e</tspan></text>
    <text x="160" y="141">and no KEM secret.</text>

    <rect class="ve-secret" x="321" y="65" width="358" height="94" rx="4"/>
    <text class="ve-head" x="500" y="90">KEM secret or send randomness</text>
    <text x="500" y="118">Corruption reveals sk (2–5) or encapsSt (8, 9a, 9b)</text>
    <text x="500" y="141">A leaking send reveals <tspan class="ve-math">r</tspan><tspan class="ve-sub">K</tspan> (state 1) or <tspan class="ve-math">r</tspan><tspan class="ve-sub">1</tspan> (state 7)</text>

    <text class="ve-head" x="840" y="90">Corruption after the update</text>
    <text x="840" y="118">State 10 stores <tspan class="ve-math">a</tspan><tspan class="ve-sub">e+1</tspan></text>
    <text x="840" y="141">and no KEM secret.</text>

    <rect class="ve-exposed" x="104" y="174" width="56" height="30"/>
    <rect class="ve-cell" x="160" y="174" width="56" height="30"/>
    <text class="ve-on-red" x="132" y="194">e</text>
    <text x="188" y="194">e + 1</text>
    <rect class="ve-exposed" x="444" y="174" width="56" height="30"/>
    <rect class="ve-exposed" x="500" y="174" width="56" height="30"/>
    <text class="ve-on-red" x="472" y="194">e</text>
    <text class="ve-on-red" x="528" y="194">e + 1</text>
    <rect class="ve-cell" x="784" y="174" width="56" height="30"/>
    <rect class="ve-exposed" x="840" y="174" width="56" height="30"/>
    <text x="812" y="194">e</text>
    <text class="ve-on-red" x="868" y="194">e + 1</text>

    <g class="ve-muted">
      <text x="500" y="237">The decapsulation key or send coins can reveal <tspan class="ve-math">k</tspan><tspan class="ve-sub">e</tspan>. Knowing <tspan class="ve-math">a</tspan><tspan class="ve-sub">e</tspan> and <tspan class="ve-math">k</tspan><tspan class="ve-sub">e</tspan> determines <tspan class="ve-math">a</tspan><tspan class="ve-sub">e+1</tspan>.</text>
      <text x="500" y="262">A corruption revealing encapsSt for epoch <tspan class="ve-math">e</tspan> also reveals the stored state <tspan class="ve-math">a</tspan><tspan class="ve-sub">e+1</tspan>.</text>
      <text x="500" y="292">A leaking send that reveals no coins (<tspan class="ve-math">r</tspan> = ⊥) exposes no epochs.</text>
    </g>
  </g>
</svg>
"##

/-- Embed the illustration of the epochs a corruption or a leaking send exposes in SPQR. -/
@[directive]
def spqrVulnerableEpochs : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote spqrVulnerableEpochsSvg) "100%" "\\textwidth" false) #[])
