/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import SecureMessagingDocs.Chapters.ProofAppendix.PotentialsTransfer
import SecureMessagingDocs.Chapters.ProofAppendix.UpToBadTransfer

/-! # Blueprint chapter: Proof Appendix -/

open Verso.Genre Manual
open Informal

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Proof Appendix" =>

{include 1 SecureMessagingDocs.Chapters.ProofAppendix.PotentialsTransfer}

{include 1 SecureMessagingDocs.Chapters.ProofAppendix.UpToBadTransfer}

{blueprint_graph}

{blueprint_summary}
