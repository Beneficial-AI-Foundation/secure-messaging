/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SecureMessagingDocs.Bibliography
import SecureMessagingDocs.Visuals.GameBoxes
import SecureMessagingDocs.Visuals.ErasureCodeFigures
import SecureMessagingDocs.Chapters.ErasureCodes.Defs
import SecureMessagingDocs.Chapters.ErasureCodes.ReedSolomon
import SecureMessagingDocs.Chapters.ErasureCodes.SPQRReedSolomon
import SecureMessagingDocs.Chapters.ErasureCodes.Payloads

/-! # Blueprint chapter: Erasure Codes -/

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Erasure Codes" =>

*References:*

- {Informal.citet TR25}[]
- {Informal.citet SCKA25}[]
- {Informal.citet RFC5510}[]
- {Informal.citet SPQR_ENC}[]
- {Informal.citet MLKEM_Braid}[]

::::::gameGrid
:::::gameCell "\\textsf{Illustration: erasure codes and their instances}" (kind := "scheme")
:::erasureCodeInstancesFigure
:::
:::::
::::::

{include 1 SecureMessagingDocs.Chapters.ErasureCodes.Defs}

{include 1 SecureMessagingDocs.Chapters.ErasureCodes.ReedSolomon}

{include 1 SecureMessagingDocs.Chapters.ErasureCodes.SPQRReedSolomon}

{include 1 SecureMessagingDocs.Chapters.ErasureCodes.Payloads}

{blueprint_graph}

{blueprint_summary}
