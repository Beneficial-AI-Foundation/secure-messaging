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
state. After that, `process` and `corr` are refused. Each query arrow carries the oracle call,
and each oracle box shows what the call computes. -/
private def prfprngAdversarySvg : String := r##"
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 880 796" width="880" height="796" style="display:block;width:100%;height:auto" role="img" aria-label="PRF-PRNG oracle illustration: the game, for a fixed challenge bit b, samples k and F and sets the state to P-Init(k). corr sets the corr flag and returns the state. chall-prng(I1) is refused because corr is set. process with no input samples I, clears corr, updates the state and returns R1. chall-prf(I2) sets prf and returns the next state and an output, real if b = 0 and F(I2) if b = 1; the state is not updated. chall-prf(I3) is answered on the same state. process(I4) and corr are refused because prf is set. Each call has a query arrow labeled with the oracle call and a dashed reply arrow back.">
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

  <!-- Key and random function are sampled outside the adversary's view. -->
  <g class="pp-text" text-anchor="middle">
    <rect class="pp-algorithm" x="480" y="40" width="380" height="34"/>
    <text x="670" y="63">k ←$ 𝒦,  σ ← P-Init(k),  F ←$ (ℐ → ℛ)</text>
  </g>

  <!-- The state σ flows through the oracles. -->
  <g class="pp-flow">
    <path d="M670 74 V120"/><path d="M670 186 V210"/><path d="M670 276 V300"/><path d="M670 366 V390"/><path d="M670 456 V480"/><path d="M670 546 V570"/><path d="M670 636 V660"/>
  </g>
  <text class="pp-text pp-small" x="680" y="102">σ</text>

  <!-- The adversary. -->
  <rect class="pp-oracle" x="30" y="99" width="200" height="627"/>
  <text class="pp-text pp-red" x="130" y="125" text-anchor="middle">Adversary 𝒜</text>

  <!-- Each oracle call: a solid query arrow labeled with the call, and a dashed reply arrow
       back. An X marks a refused query; its reply is ⊥. -->
  <g class="pp-control">
    <path d="M230 143 H520"/><path d="M230 233 H498"/><path d="M230 323 H520"/><path d="M230 413 H520"/><path d="M230 503 H520"/><path d="M230 593 H498"/><path d="M230 683 H498"/>
  </g>
  <g class="pp-reply">
    <path d="M520 163 H230"/><path d="M520 253 H230"/><path d="M520 343 H230"/><path d="M520 433 H230"/><path d="M520 523 H230"/><path d="M520 613 H230"/><path d="M520 703 H230"/>
  </g>
  <path class="pp-cross" d="M504 225 L516 241 M516 225 L504 241"/>
  <path class="pp-cross" d="M504 585 L516 601 M516 585 L504 601"/>
  <path class="pp-cross" d="M504 675 L516 691 M516 675 L504 691"/>

  <!-- Queries and replies. -->
  <g class="pp-text pp-red pp-small" text-anchor="middle">
    <text x="375" y="136">corr</text>
    <text x="375" y="226">chall-prng(I₁)</text>
    <text x="375" y="316">process(⊥)</text>
    <text x="375" y="406">chall-prf(I₂)</text>
    <text x="375" y="496">chall-prf(I₃)</text>
    <text x="375" y="586">process(I₄)</text>
    <text x="375" y="676">corr</text>
    <text x="375" y="181">σ</text>
    <text x="375" y="271">⊥</text>
    <text x="375" y="361">R₁</text>
    <text x="375" y="451">(σ′, R₂)</text>
    <text x="375" y="541">(σ″, R₃)</text>
    <text x="375" y="631">⊥</text>
    <text x="375" y="721">⊥</text>
  </g>

  <!-- Each oracle box shows what the call computes. -->
  <g class="pp-text pp-small" text-anchor="middle">
    <rect class="pp-oracle" x="520" y="120" width="300" height="66"/>
    <text x="670" y="158">corr ← true</text>
    <rect class="pp-oracle" x="520" y="210" width="300" height="66"/>
    <text class="pp-small" x="670" y="248">refused: corr is set</text>
    <rect class="pp-oracle" x="520" y="300" width="300" height="66"/>
    <text x="670" y="329">I ←$ ℐ,  corr ← false</text>
    <text x="670" y="349">(σ, R₁) ← P-Up(σ, I)</text>
    <rect class="pp-oracle" x="520" y="390" width="300" height="66"/>
    <text x="670" y="410">prf ← true</text>
    <text x="670" y="429">(σ′, R₂) ← P-Up(σ, I₂)</text>
    <text x="670" y="448">if b = 1: R₂ ← F(I₂)</text>
    <rect class="pp-oracle" x="520" y="480" width="300" height="66"/>
    <text x="670" y="509">(σ″, R₃) ← P-Up(σ, I₃)</text>
    <text x="670" y="529">if b = 1: R₃ ← F(I₃)</text>
    <rect class="pp-oracle" x="520" y="570" width="300" height="66"/>
    <text class="pp-small" x="670" y="608">refused: prf is set</text>
    <rect class="pp-oracle" x="520" y="660" width="300" height="66"/>
    <text class="pp-small" x="670" y="698">refused: prf is set</text>
  </g>

  <!-- The adversary's guess decides the game. -->
  <text class="pp-text" x="440" y="764" text-anchor="middle">𝒜 outputs <tspan class="pp-math">b′</tspan>, the output of Exp<tspan baseline-shift="sub" font-size="13">b</tspan>.</text>
</svg>
"##

/-- Embed the PRF-PRNG oracle illustration using Verso's SVG renderer, including its LaTeX
export support. -/
@[directive]
def prfprngAdversaryIllustration : DirectiveExpanderOf Unit
  | (), _ =>
    ``(Block.other
      (Block.diagram $(quote prfprngAdversarySvg) "100%" "\\textwidth" false) #[])
