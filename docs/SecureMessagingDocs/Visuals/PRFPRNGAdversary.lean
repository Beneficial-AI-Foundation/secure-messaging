/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoManual.Diagrams

open Verso Genre Manual Doc Elab
open Lean

/-- An example run of the PRF-PRNG game. The adversary corrupts the state, has a PRNG
challenge refused, clears `corr` with `process(⊥)`, and gets two PRF challenges on the same
state. After that, `process` and `corr` are refused. -/
private def prfprngAdversarySvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1090 796" width="1090" height="796" style="display:block;width:100%;height:auto" role="img" aria-label="PRF-PRNG oracle illustration: the game, for a fixed challenge bit b, samples k and F and sets the state to P-Init(k). corr returns the state and sets corr. chall-prng(I1) is refused because corr is set. process with a uniform input returns R1, updates the state and clears corr. chall-prf(I2) returns the next state and an output, real if b = 0 and F(I2) if b = 1, sets prf and leaves the state unchanged. chall-prf(I3) is answered on the same state. process(I4) and corr are refused because prf is set. Each call has a query arrow to the oracle and a dashed reply arrow back.">
  <defs>
    <marker id="ppp-adv-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 1 1 L 9 5 L 1 9" fill="none" stroke="#252525" stroke-width="1.2"/></marker>
    <marker id="ppp-adv-red-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M 1 1 L 9 5 L 1 9" fill="none" stroke="#b42318" stroke-width="1.2"/></marker>
    <style>
      .pp-text { font-family: Arial, sans-serif; font-size: 18px; fill: #171717; }
      .pp-small { font-size: 15px; }
      .pp-math { font-family: "Times New Roman", serif; font-size: 20px; font-style: italic; }
      .pp-red { fill: #b42318; }
      .pp-oracle { fill: none; stroke: #b42318; stroke-width: 1.3; }
      .pp-algorithm { fill: white; stroke: #252525; stroke-width: 1; }
      .pp-flow { fill: none; stroke: #252525; stroke-width: 1.2; marker-end: url(#ppp-adv-arrow); }
      .pp-control { fill: none; stroke: #b42318; stroke-width: 1.4; marker-end: url(#ppp-adv-red-arrow); }
      .pp-reply { fill: none; stroke: #b42318; stroke-width: 1.4; stroke-dasharray: 6 4; marker-end: url(#ppp-adv-red-arrow); }
      .pp-cross { fill: none; stroke: #b42318; stroke-width: 1.7; }
    </style>
  </defs>

  <!-- Key, challenge bit and random function are sampled outside the adversary's view. -->
  <g class="pp-text" text-anchor="middle">
    <rect class="pp-algorithm" x="470" y="40" width="380" height="34"/>
    <text x="660" y="63">k ←$ 𝒦,  σ ← P-Init(k),  F ←$ (ℐ → ℛ)</text>
  </g>

  <!-- The state σ flows through the oracles. -->
  <g class="pp-flow">
    <path d="M660 74 V120"/><path d="M660 186 V210"/><path d="M660 276 V300"/><path d="M660 366 V390"/><path d="M660 456 V480"/><path d="M660 546 V570"/><path d="M660 636 V660"/>
  </g>
  <text class="pp-text pp-small" x="670" y="102">σ</text>

  <!-- The adversary. -->
  <rect class="pp-oracle" x="30" y="99" width="200" height="627"/>
  <text class="pp-text pp-red" x="130" y="125" text-anchor="middle">Adversary 𝒜</text>

  <!-- Each oracle call: a solid query arrow to the oracle and a dashed reply arrow back.
       An X marks a refused query; its reply is ⊥. -->
  <g class="pp-control">
    <path d="M230 143 H520"/><path d="M230 233 H498"/><path d="M230 323 H520"/><path d="M230 413 H520"/><path d="M230 503 H520"/><path d="M230 593 H498"/><path d="M230 683 H498"/>
  </g>
  <g class="pp-reply">
    <path d="M520 163 H230"/><path d="M520 253 H230"/><path d="M520 343 H230"/><path d="M520 433 H230"/><path d="M520 523 H230"/><path d="M520 613 H230"/><path d="M520 703 H230"/>
  </g>
  <path class="pp-cross" d="M504 225 L516 241 M516 225 L504 241"/>
    <path class="pp-cross" d="M504 585 L516 601 M516 585 L504 601"/>
    <path class="pp-cross" d="M504 675 L516 691 M516 675 L504 691"/>

  <!-- Replies. -->
  <g class="pp-text pp-red pp-small" text-anchor="middle">
    <text x="375" y="181">σ</text>
    <text x="375" y="271">⊥</text>
    <text x="375" y="361">R₁</text>
    <text x="375" y="451">(σ′, R₂)</text>
    <text x="375" y="541">(σ″, R₃)</text>
    <text x="375" y="631">⊥</text>
    <text x="375" y="721">⊥</text>
  </g>

  <!-- Red oracle wrappers enclose the black scheme algorithms. -->
  <g class="pp-text" text-anchor="middle">
    <rect class="pp-oracle" x="520" y="120" width="280" height="66"/>
    <text class="pp-red" x="660" y="140">corr</text>
    <rect class="pp-algorithm" x="627" y="151" width="66" height="26"/>
    <text x="660" y="170">σ</text>
    
    <rect class="pp-oracle" x="520" y="210" width="280" height="66"/>
    <text class="pp-red" x="660" y="230">chall-prng(I₁)</text>
    <text class="pp-small" x="660" y="262">refused: corr</text>
    
    <rect class="pp-oracle" x="520" y="300" width="280" height="66"/>
    <text class="pp-red" x="660" y="320">process(⊥)</text>
    <rect class="pp-algorithm" x="612" y="331" width="96" height="26"/>
    <text x="660" y="350">P-Up</text>
    
    <rect class="pp-oracle" x="520" y="390" width="280" height="66"/>
    <text class="pp-red" x="660" y="410">chall-prf(I₂)</text>
    <rect class="pp-algorithm" x="612" y="421" width="96" height="26"/>
    <text x="660" y="440">P-Up</text>
    
    <rect class="pp-oracle" x="520" y="480" width="280" height="66"/>
    <text class="pp-red" x="660" y="500">chall-prf(I₃)</text>
    <rect class="pp-algorithm" x="612" y="511" width="96" height="26"/>
    <text x="660" y="530">P-Up</text>
    
    <rect class="pp-oracle" x="520" y="570" width="280" height="66"/>
    <text class="pp-red" x="660" y="590">process(I₄)</text>
    <text class="pp-small" x="660" y="622">refused: prf</text>
    
    <rect class="pp-oracle" x="520" y="660" width="280" height="66"/>
    <text class="pp-red" x="660" y="680">corr</text>
    <text class="pp-small" x="660" y="712">refused: prf</text>
  </g>

  <!-- Effect of each call on the game state. -->
  <g class="pp-text pp-small">
    <text x="815" y="157">corr ← true</text>
    <text x="815" y="247">𝒜 knows σ</text>
    <text x="815" y="328">I ←$ ℐ, σ updated,</text>
    <text x="815" y="346">corr ← false</text>
    <text x="815" y="418">prf ← true, σ not updated;</text>
    <text x="815" y="436">R₂ ← F(I₂) if b = 1</text>
    <text x="815" y="508">same σ, another input;</text>
    <text x="815" y="526">R₃ ← F(I₃) if b = 1</text>
    <text x="815" y="607">σ stays fixed once prf is set</text>
    <text x="815" y="697">σ stays hidden once prf is set</text>
  </g>

  <!-- The adversary's guess decides the game. -->
  <text class="pp-text" x="545" y="764" text-anchor="middle">𝒜 outputs <tspan class="pp-math">b′</tspan>, the output of Exp<tspan baseline-shift="sub" font-size="13">b</tspan>.</text>
</svg>
"##

/-- Embed the PRF-PRNG oracle illustration using Verso's SVG renderer, including its LaTeX
export support. -/
@[directive]
def prfprngAdversaryIllustration : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote prfprngAdversarySvg) "100%" "\\textwidth" false) #[])
