/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoBlueprint

/-!
# Cryptographic Notation

All KaTeX macros used across the documentation live here. The string
`cryptoTexPrelude` is registered globally (so every math node can use the
macros) and is also re-attached locally to the math inside game/oracle boxes
(see `SecureMessagingDocs.Visuals.GameBoxes`).

To add notation, edit `cryptoTexPrelude` only — nothing else needs to change.
-/

open Lean Elab Command
open Informal.Macros

/-- Every KaTeX `\newcommand` shared across the docs (sampling, party state and
operations, experiment/advantage helpers). This is the single source of truth
for cryptographic notation. -/
def cryptoTexPrelude : String :=
r#"
% --- generic pseudocode notation ---
\newcommand{\sample}{\mathrel{\overset{\scriptscriptstyle\$}{\leftarrow}}} % uniformly random sampling: x <-$ S
\newcommand{\Return}{\textbf{return}\;}                                    % bold "return" keyword
\newcommand{\req}{\textbf{req}\;}                                          % bold "req" (requirement/guard) keyword
\newcommand{\getsval}{\gets}                                              % deterministic assignment arrow
\newcommand{\todo}{\textbf{[todo]}}                                        % draft marker for missing content
\newcommand{\pif}{\mathsf{if}}                                           % pseudocode "if"
\newcommand{\pthen}{\mathsf{then}}                                       % pseudocode "then"
\newcommand{\pelse}{\mathsf{else}}                                       % pseudocode "else"
\newcommand{\pcommentline}[1]{{\color{gray}/\!/\;{\small #1}}}          % standalone comment, aligned with code
\newcommand{\pcomment}[1]{\qquad\pcommentline{#1}}                     % inline comment, offset from content
\newcommand{\protocolDiff}[1]{\colorbox{##FDEDF3}{\(\color{##98385F}#1\)}} % differences between protocols
\newcommand{\plineno}[1]{{\color{536079}\scriptsize #1{:}}\;\;}       % line number in a game
\newcommand{\pchanged}[1]{\colorbox{dce2ff}{$\displaystyle #1$}}       % steps that differ between games

% --- CKA party state and operations ---
\newcommand{\A}{\mathsf{A}}                              % party A
\newcommand{\B}{\mathsf{B}}                              % party B
\newcommand{\lcka}{\mathsf{l_{\mathsf{CKA}}}}            % CKA initial shared key (l_CKA)
\newcommand{\stA}{\mathsf{st}_{\A}}                     % party A's local state
\newcommand{\stB}{\mathsf{st}_{\B}}                     % party B's local state
\newcommand{\dkA}{\mathsf{dk}_{\A}}                     % A's decapsulation key
\newcommand{\ekA}{\mathsf{ek}_{\A}}                     % A's encapsulation key
\newcommand{\ctzero}{\mathsf{ct}_0}                     % offline ciphertext
\newcommand{\ctone}{\mathsf{ct}_1}                      % online ciphertext
\newcommand{\stct}{\mathsf{st}_{\mathsf{ct}}}           % offline encapsulation state
\newcommand{\ich}{i_{\mathsf{ch}}}                      % chunk counter
\newcommand{\Lch}{L_{\mathsf{ch}}}                      % received chunk set
\newcommand{\chunk}{\mathsf{ch}}                        % encoded chunk
\newcommand{\ack}{\mathsf{ack}}                         % acknowledgement record
\newcommand{\ekrec}{\mathsf{ek\text{-}rec}}             % encapsulation-key acknowledgement
\newcommand{\ctrec}{\mathsf{ct}_0\text{-}\mathsf{rec}}  % offline-ciphertext acknowledgement
\newcommand{\InitA}{\mathsf{Init}\text{-}\A}            % A's initialization algorithm
\newcommand{\InitB}{\mathsf{Init}\text{-}\B}            % B's initialization algorithm
\newcommand{\SendA}{\mathsf{Send}\text{-}\A}            % A's send algorithm
\newcommand{\SendB}{\mathsf{Send}\text{-}\B}            % B's send algorithm
\newcommand{\SendARLeak}{\mathsf{Send}\text{-}\A\text{-}\mathsf{rleak}} % A's randomness-leaking send algorithm
\newcommand{\SendBRLeak}{\mathsf{Send}\text{-}\B\text{-}\mathsf{rleak}} % B's randomness-leaking send algorithm
\newcommand{\RecA}{\mathsf{Rec}\text{-}\A}              % A's receive algorithm
\newcommand{\RecB}{\mathsf{Rec}\text{-}\B}              % B's receive algorithm
\newcommand{\finished}{\mathsf{finished}}               % "party finished" corruption-game predicate
\newcommand{\KeyGen}{\mathsf{KeyGen}}
\newcommand{\Init}{\mathsf{Init}}
\newcommand{\Send}{\mathsf{Send}}
\newcommand{\Recv}{\mathsf{Recv}}
\newcommand{\Gen}{\mathsf{Gen}}
\newcommand{\Encaps}{\mathsf{Encaps}}
\newcommand{\Decaps}{\mathsf{Decaps}}
\newcommand{\Rq}{R_q}                                    % ML-KEM polynomial ring
\newcommand{\Tq}{T_q}                                    % ML-KEM NTT domain
\newcommand{\C}{\mathcal{C}}                             % ciphertext space
\newcommand{\K}{\mathcal{K}}                             % key space
\newcommand{\W}{\mathcal{W}}                             % PRG seed space
\newcommand{\St}{\mathcal{St}}                           % offline state space
\newcommand{\NTT}{\mathsf{NTT}}
\newcommand{\XOF}{\mathsf{XOF}}
\newcommand{\SampleVec}{\mathsf{SampleVec}}
\newcommand{\SamplePoly}{\mathsf{SamplePoly}}
\newcommand{\Compress}{\mathsf{Compress}}
\newcommand{\Decompress}{\mathsf{Decompress}}
\newcommand{\Embed}{\mathsf{Embed}}
\newcommand{\Recover}{\mathsf{Recover}}
\newcommand{\ek}{\mathsf{ek}}
\newcommand{\dk}{\mathsf{dk}}
\newcommand{\ct}{\mathsf{ct}}
\newcommand{\coins}{\mathsf{coins}}
\newcommand{\msgR}[1]{\xrightarrow{\hspace{3em}#1\hspace{3em}}}
\newcommand{\msgL}[1]{\xleftarrow{\hspace{3em}#1\hspace{3em}}}
\newcommand{\concat}{\mathbin{\|}}
\newcommand{\orc}[1]{\textsf{#1}}

% --- Opp-BiKEM / Opp-UniKEM / Opp-RKEM figure notation ---
\newcommand{\ACK}{\mathsf{ACK}}                                    % acknowledgement table
\newcommand{\stres}[1]{\mathsf{st}_{\mathrm{res}\text{-}#1}}       % responder state of party #1
\newcommand{\streq}[1]{\mathsf{st}_{\mathrm{req}\text{-}#1}}       % requester state of party #1
\newcommand{\tres}[1]{t_{\mathrm{res}\text{-}#1}}                  % responder epoch counter of party #1
\newcommand{\treq}[1]{t_{\mathrm{req}\text{-}#1}}                  % requester epoch counter of party #1
\newcommand{\ctxtrec}{\mathsf{ct\text{-}rec}}                      % ciphertext acknowledgement (Opp-BiKEM)
\newcommand{\Encode}{\mathsf{Encode}}                              % erasure-code chunk encoding
\newcommand{\Decode}{\mathsf{Decode}}                              % erasure-code chunk decoding
\newcommand{\CKASend}[1]{\mathsf{CKA}\text{-}\mathsf{Send}\text{-}#1} % CKA-Send-#1 as printed in the paper
\newcommand{\CKARec}[1]{\mathsf{CKA}\text{-}\mathsf{Rec}\text{-}#1}   % CKA-Rec-#1 as printed in the paper

% --- security experiments and advantages ---
\newcommand{\adv}{\mathcal{A}}                          % the adversary
\newcommand{\bit}{\{0,1\}}                               % the set of bits
\newcommand{\Exp}[2]{\mathsf{Exp}^{#1}_{#2}}            % experiment Exp^{goal}_{scheme}
\newcommand{\Enc}{\mathsf{Enc}}                          % encryption oracle/algorithm
\newcommand{\Dec}{\mathsf{Dec}}                          % decryption oracle/algorithm
\newcommand{\Adv}[2]{\mathsf{Adv}^{#1}_{#2}}            % advantage Adv^{goal}_{scheme}
\renewcommand{\Pr}{\operatorname*{Pr}}
\newcommand{\game}[1]{\boxed{\begin{array}{l}#1\end{array}}} % framed pseudocode game box

% oracle names and oracle sets (for the adversary access lists)
\newcommand{\Oenc}{\mathsf{O}\text{-}\mathsf{Enc}}
\newcommand{\Odec}{\mathsf{O}\text{-}\mathsf{Dec}}
\newcommand{\OSendA}{\mathsf{O}\text{-}\mathsf{Send}\text{-}\A}
\newcommand{\OSendB}{\mathsf{O}\text{-}\mathsf{Send}\text{-}\B}
\newcommand{\OSendARLeak}{\mathsf{O}\text{-}\mathsf{Send}\text{-}\A\text{-}\mathsf{rleak}}
\newcommand{\OSendBRLeak}{\mathsf{O}\text{-}\mathsf{Send}\text{-}\B\text{-}\mathsf{rleak}}
\newcommand{\ORecA}{\mathsf{O}\text{-}\mathsf{Rec}\text{-}\A}
\newcommand{\ORecB}{\mathsf{O}\text{-}\mathsf{Rec}\text{-}\B}
\newcommand{\OChall}{\mathsf{O}\text{-}\mathsf{Chall}}
\newcommand{\OChallA}{\mathsf{O}\text{-}\mathsf{Chall}\text{-}\A}
\newcommand{\OChallB}{\mathsf{O}\text{-}\mathsf{Chall}\text{-}\B}
\newcommand{\OCorrA}{\mathsf{O}\text{-}\mathsf{Corr}\text{-}\A}
\newcommand{\OCorrB}{\mathsf{O}\text{-}\mathsf{Corr}\text{-}\B}
\newcommand{\OTransmitA}{\mathsf{O}\text{-}\mathsf{Transmit}\text{-}\A}
\newcommand{\ODeliverB}{\mathsf{O}\text{-}\mathsf{Deliver}\text{-}\B}
\newcommand{\OInjectB}{\mathsf{O}\text{-}\mathsf{Inject}\text{-}\B}
\renewcommand{\O}{\mathcal{O}}
\newcommand{\Ocor}{\mathcal{O}_{\mathsf{cor}}}
\newcommand{\Osec}{\mathcal{O}_{\mathsf{sec}}}
\newcommand{\gamestate}{\textsf{game state:}}
\newcommand{\gameparams}{\textsf{game params:}}
\newcommand{\allow}{\mathsf{allow\text{-}corr}}

% --- RKEM and ratchet simulatability ---
\newcommand{\REnc}{\mathsf{REnc}}                                                    % RKEM encapsulation
\newcommand{\RDec}{\mathsf{RDec}}                                                    % RKEM decapsulation
\newcommand{\RSimKey}{\mathsf{RSimKey}}                                              % key simulator
\newcommand{\RSimCtxt}{\mathsf{RSimCtxt}}                                            % ciphertext simulator
\newcommand{\DRKG}[1]{\mathcal{D}_{\mathsf{RKeyGen}\text{-}\mathsf{#1}}}             % fresh key distribution of party #1
\newcommand{\DRKGup}[1]{\widehat{\mathcal{D}}_{\mathsf{RKeyGen}\text{-}\mathsf{#1}}} % updated key distribution of party #1
\newcommand{\ekh}[1]{\widehat{\mathsf{ek}}_\mathsf{#1}}                              % updated encapsulation key
\newcommand{\dkh}[1]{\widehat{\mathsf{dk}}_\mathsf{#1}}                              % updated decapsulation key
\newcommand{\aux}{\mathsf{aux}}                                                      % simulator auxiliary state
\newcommand{\rand}{\mathsf{rand}}                                                    % algorithm coins
"#

/-- Register `cryptoTexPrelude` once, globally, with VersoBlueprint's TeX-prelude
extension. (The built-in `tex_prelude` command only accepts a string *literal*,
so we add the shared `def` to the extension directly, keeping a single source of
truth for the notation.) -/
elab "register_crypto_tex_prelude" : command => do
  modifyEnv (texPreludeExt.addEntry · cryptoTexPrelude)

register_crypto_tex_prelude

/-- Repair TeX strings where JSON/tab handling turned `\text…` into a tab + `ext…`. -/
def repairTexForMath (s : String) : String :=
  let tab := String.ofList [Char.ofNat 9]
  s.replace (tab ++ "ext") "\\text"

/-- Inline `bp_math` node using the shared prelude id (for game cells, pill captions, …). -/
def bpMathInline (tex : String) : Verso.Output.Html :=
  Verso.Output.Html.tag "code"
    #[("class", "bp_math inline"), ("data-bp-tex-prelude-id", "default")]
    (Verso.Output.Html.text true (repairTexForMath tex))
