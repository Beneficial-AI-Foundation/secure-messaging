/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoManual.Diagrams

/-! # The lifetime of one Opp-RKEM-CKA decapsulation key -/

open Verso Genre Manual Doc Elab
open Lean

/-- Exposed epochs for each stage of the local epoch-(t+1) decapsulation key and for the randomness
returned by a send in epoch t. The corruption rows give only this key slot's contribution. -/
private def oppRkemVulnerableEpochsSvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" class="opp-rkem-slot"
     viewBox="0 0 480 272" width="480" height="272"
     style="display:block;width:100%;max-width:32rem;height:auto;margin:auto"
     role="img" aria-labelledby="opp-rkem-epoch-title" aria-describedby="opp-rkem-epoch-desc">
  <title id="opp-rkem-epoch-title">Epochs exposed by corruption and by a leaking send</title>
  <desc id="opp-rkem-epoch-desc">Let t be a positive epoch. On corruption, a fresh decapsulation key
    in slot t + 1 contributes both t and t + 1. After its update the slot contributes only t + 1,
    and once erased it contributes neither epoch. The coins of key generation or encapsulation
    in epoch t each expose both epochs. A send that returns no coins exposes neither.</desc>
  <style>
    .opp-rkem-slot text { font: 16px Arial, Helvetica, sans-serif; fill: #24292f; }
    .opp-rkem-slot .head { font-weight: bold; }
    .opp-rkem-slot .math { font: italic 18px "Times New Roman", Times, serif; }
    .opp-rkem-slot .exposed { fill: #b42318; stroke: #b42318; }
    .opp-rkem-slot .other { fill: white; stroke: #959ba2; }
    .opp-rkem-slot .mark { font-weight: bold; fill: white; }
  </style>

  <text class="head" x="6" y="23">State corruption</text>
  <text x="146" y="23">(slot <tspan class="math">t + 1</tspan>)</text>
  <g text-anchor="middle">
    <text class="math" x="334" y="23">t</text>
    <text class="math" x="428" y="23">t + 1</text>
  </g>

  <g transform="translate(0 32)">
    <text x="6" y="21">Fresh key after generation</text>
    <rect class="exposed" x="291" width="86" height="28"/>
    <rect class="exposed" x="385" width="86" height="28"/>
    <text class="mark" x="334" y="20" text-anchor="middle">exposed</text>
    <text class="mark" x="428" y="20" text-anchor="middle">exposed</text>
  </g>
  <g transform="translate(0 64)">
    <text x="6" y="21">Updated key after encapsulation</text>
    <rect class="other" x="291" width="86" height="28"/>
    <rect class="exposed" x="385" width="86" height="28"/>
    <text x="334" y="20" text-anchor="middle">—</text>
    <text class="mark" x="428" y="20" text-anchor="middle">exposed</text>
  </g>
  <g transform="translate(0 96)">
    <text x="6" y="21">Empty slot after decapsulation</text>
    <rect class="other" x="291" width="86" height="28"/>
    <rect class="other" x="385" width="86" height="28"/>
    <text x="334" y="20" text-anchor="middle">—</text>
    <text x="428" y="20" text-anchor="middle">—</text>
  </g>

  <path d="M6 138 H472" stroke="#a9afb6"/>
  <text class="head" x="6" y="163">Leaking send in epoch <tspan class="math">t</tspan></text>
  <g text-anchor="middle">
    <text class="math" x="334" y="163">t</text>
    <text class="math" x="428" y="163">t + 1</text>
  </g>
  <g transform="translate(0 172)">
    <text x="6" y="21">Key generation coins <tspan class="math">r<tspan font-size="13" dy="4">K</tspan></tspan></text>
    <rect class="exposed" x="291" width="86" height="28"/>
    <rect class="exposed" x="385" width="86" height="28"/>
    <text class="mark" x="334" y="20" text-anchor="middle">exposed</text>
    <text class="mark" x="428" y="20" text-anchor="middle">exposed</text>
  </g>
  <g transform="translate(0 204)">
    <text x="6" y="21">Encapsulation coins <tspan class="math">r<tspan font-size="13" dy="4">E</tspan></tspan></text>
    <rect class="exposed" x="291" width="86" height="28"/>
    <rect class="exposed" x="385" width="86" height="28"/>
    <text class="mark" x="334" y="20" text-anchor="middle">exposed</text>
    <text class="mark" x="428" y="20" text-anchor="middle">exposed</text>
  </g>
  <g transform="translate(0 236)">
    <text x="6" y="21">No coins</text>
    <rect class="other" x="291" width="86" height="28"/>
    <rect class="other" x="385" width="86" height="28"/>
    <text x="334" y="20" text-anchor="middle">—</text>
    <text x="428" y="20" text-anchor="middle">—</text>
  </g>
</svg>"##

/-- Embed the decapsulation-key lifecycle and its vulnerable epochs in the Opp-RKEM-CKA
definition. -/
@[directive]
def oppRkemVulnerableEpochs : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote oppRkemVulnerableEpochsSvg) "100%" "\\textwidth" false) #[])
