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
import SecureMessagingDocs.Chapters.SecureMessaging.Defs
import SecureMessagingDocs.Chapters.SecureMessaging.TripleRatchet
import SecureMessagingDocs.Chapters.SecureMessaging.SCKA

/-! # Blueprint chapter: Secure Messaging -/

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option doc.verso true

#doc (Manual) "Secure Messaging" =>

*References:*

- {Informal.citet ACD19}[]
- {Informal.citet TR25}[]
- {Informal.citet SCKA25}[]

{include 1 SecureMessagingDocs.Chapters.SecureMessaging.Defs}

{include 1 SecureMessagingDocs.Chapters.SecureMessaging.TripleRatchet}

{include 1 SecureMessagingDocs.Chapters.SecureMessaging.SCKA}

{blueprint_graph}

{blueprint_summary}
