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
import SecureMessagingDocs.Chapters.FSAEAD.Defs
import SecureMessagingDocs.Chapters.FSAEAD.FromAEADPRG

/-! # Blueprint chapter: Forward-Secure Authenticated Encryption with Associated Data -/

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Forward-Secure Authenticated Encryption with Associated Data" =>

*References:*

- {Informal.citet ACD19}[]

{include 1 SecureMessagingDocs.Chapters.FSAEAD.Defs}

{include 1 SecureMessagingDocs.Chapters.FSAEAD.FromAEADPRG}

{blueprint_graph}

{blueprint_summary}
