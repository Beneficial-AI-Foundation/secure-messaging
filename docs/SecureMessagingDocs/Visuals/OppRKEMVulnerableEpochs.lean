/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoManual.Diagrams

/-! # The lifetime of one Opp-RKEM-CKA secret key -/

open Verso Genre Manual Doc Elab
open Lean

/-- Corruption before and after each use of a secret key, and leakage from a send in its
generation round. The corruption column gives only this slot's contribution. -/
private def oppRkemVulnerableEpochsSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="opp-rkem-slot"
     viewBox="0 0 600 270" width="600" height="270"
     style="display:block;width:100%;max-width:42rem;height:auto;margin:auto"
     role="img" aria-labelledby="opp-rkem-epoch-title" aria-describedby="opp-rkem-epoch-desc">
  <title id="opp-rkem-epoch-title">The local secret key for epoch j = e + 1</title>
  <desc id="opp-rkem-epoch-desc">Fix an honest round e ≥ 1 and j = e + 1. After fresh key
    generation, j is retained and unmarked, so this slot contributes {e, j} to corruption.
    After encapsulation, j is retained and marked updated, so it contributes {j}. After
    decapsulation in j, the slot is empty and contributes nothing. A leaking send that
    generates a fresh key pair or encapsulates in round e exposes {e, j}.</desc>
  <defs>
    <marker id="opp-rkem-slot-arrow" viewBox="0 0 8 8" refX="7" refY="4"
            markerWidth="6" markerHeight="6" orient="auto">
      <path d="M1 1 L7 4 L1 7" fill="none" stroke="#525963" stroke-width="1.3"/>
    </marker>
    <style>
      .opp-rkem-slot text { font: 16px Arial, Helvetica, sans-serif; fill: #24292f; }
      .opp-rkem-slot .head { font-size: 15px; font-weight: bold; }
      .opp-rkem-slot .math { font: italic 19px "Times New Roman", Times, serif; }
      .opp-rkem-slot .sub { font-size: 13px; baseline-shift: -4px; }
      .opp-rkem-slot .sup { font-size: 13px; baseline-shift: 7px; }
      .opp-rkem-slot .set { font: 20px "Times New Roman", Times, serif; fill: #87251b; }
      .opp-rkem-slot .key { fill: #fff6e0; stroke: #ad791c; }
      .opp-rkem-slot .arrow { stroke: #525963; stroke-width: 1.4; marker-end: url(#opp-rkem-slot-arrow); }
    </style>
  </defs>
  <text class="head" x="9" y="21">After operation</text>
  <g class="head" text-anchor="middle">
    <text class="head" x="213" y="21">DK[<tspan class="math">j</tspan>]</text>
    <text class="head" x="352" y="21">Slot condition</text>
    <text class="head" x="513" y="21">Corruption from slot <tspan class="math">j</tspan></text>
  </g>
  <path d="M7 31 H593" stroke="#a9afb6"/>

  <g text-anchor="middle">
    <rect class="key" x="164" y="41" width="98" height="33" rx="3"/>
    <text x="213" y="63">dk<tspan class="math sub">j</tspan></text>
    <line class="arrow" x1="213" y1="75" x2="213" y2="93"/>
    <rect class="key" x="164" y="96" width="98" height="33" rx="3"/>
    <text x="213" y="118">dk<tspan class="math sub">j</tspan></text>
    <path d="M204 105 L211 100.5 L218 105" fill="none" stroke="#24292f" stroke-width="1.1"/>
    <line class="arrow" x1="213" y1="130" x2="213" y2="148"/>
    <rect x="164" y="151" width="98" height="33" rx="3" fill="#fff" stroke="#88919a" stroke-dasharray="4 3"/>
    <text class="math" x="213" y="173">⊥</text>
    <text class="math" x="352" y="63">j ∈ D ∖ U</text>
    <text class="math" x="352" y="118">j ∈ D ∩ U</text>
    <text class="math" x="352" y="173">j ∉ D</text>
  </g>
  <text x="9" y="63">RKeyGen in <tspan class="math">e</tspan></text>
  <text x="9" y="118">REnc in <tspan class="math">e</tspan> → <tspan class="math">K<tspan class="sub">e</tspan></tspan></text>
  <text x="9" y="173">RDec in <tspan class="math">j</tspan> → <tspan class="math">K<tspan class="sub">j</tspan></tspan></text>
  <g text-anchor="middle">
    <text class="set" x="513" y="64">{<tspan font-style="italic">e</tspan>, <tspan font-style="italic">j</tspan>}</text>
    <text class="set" x="513" y="119">{<tspan font-style="italic">j</tspan>}</text>
    <text class="set" x="513" y="174">∅</text>
  </g>

  <rect x="7" y="201" width="586" height="63" rx="3" fill="#fcf1ef"/>
  <text class="head" x="16" y="222">Leaking send in round <tspan class="math">e</tspan></text>
  <text class="math" x="300" y="250" text-anchor="middle">r<tspan class="sub">K</tspan> ≠ ⊥ ∨ r<tspan class="sub">E</tspan> ≠ ⊥
    <tspan dx="10">⟹</tspan><tspan dx="10" font-style="normal">vuln<tspan class="sup">rleak</tspan></tspan>(st, (r<tspan class="sub">K</tspan>, r<tspan class="sub">E</tspan>)) = <tspan class="set">{<tspan font-style="italic">e</tspan>, <tspan font-style="italic">j</tspan>}</tspan></text>
</svg>"##

/-- Embed the secret-key lifecycle and its vulnerable epochs in the Opp-RKEM-CKA definition. -/
@[directive]
def oppRkemVulnerableEpochs : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote oppRkemVulnerableEpochsSvg) "100%" "\\textwidth" false) #[])
