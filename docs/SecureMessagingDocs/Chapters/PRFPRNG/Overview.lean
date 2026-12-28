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
import SecureMessagingDocs.Chapters.PRFPRNG.PRG
import SecureMessagingDocs.Chapters.PRFPRNG.PRF
import SecureMessagingDocs.Chapters.PRFPRNG.PRP
import SecureMessagingDocs.Chapters.PRFPRNG.PRFPRNGSection

/-! # Blueprint chapter: Pseudorandom Primitives -/

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option linter.hashCommand false
set_option doc.verso true

#doc (Manual) "Pseudorandom Primitives" =>

*References:*

- {Informal.citet ACD19}[]

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.PRG}

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.PRF}

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.PRP}

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.PRFPRNGSection}

{blueprint_graph}

{blueprint_summary}
