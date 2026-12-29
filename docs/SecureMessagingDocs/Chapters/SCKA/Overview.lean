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
import SecureMessagingDocs.Visuals.SCKAFigures
import SecureMessagingDocs.Chapters.SCKA.Defs
import SecureMessagingDocs.Chapters.SCKA.RatchetedAuthenticator
import SecureMessagingDocs.Chapters.SCKA.OppUniKEM
import SecureMessagingDocs.Chapters.SCKA.OppBiKEM
import SecureMessagingDocs.Chapters.SCKA.OppRKEM
import SecureMessagingDocs.Chapters.SCKA.MLKEMBraid
import SecureMessagingDocs.Chapters.SCKA.SPQR
import SecureMessagingDocs.Chapters.SCKA.Errata

/-! # Blueprint chapter: Sparse Continuous Key Agreement -/

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Sparse Continuous Key Agreement" =>

*References:*

- {Informal.citet SCKA25}[]
- {Informal.citet MLKEM_Braid}[]
- {Informal.citet SPQR}[]

::::::gameGrid
:::::gameCell "\\textsf{Illustration: a KEM-based SCKA epoch}" (kind := "scheme")
:::sckaOverviewFigure
:::
:::::
::::::

{include 1 SecureMessagingDocs.Chapters.SCKA.Defs}

{include 1 SecureMessagingDocs.Chapters.SCKA.RatchetedAuthenticator}

{include 1 SecureMessagingDocs.Chapters.SCKA.OppUniKEM}

{include 1 SecureMessagingDocs.Chapters.SCKA.OppBiKEM}

{include 1 SecureMessagingDocs.Chapters.SCKA.OppRKEM}

{include 1 SecureMessagingDocs.Chapters.SCKA.MLKEMBraid}

{include 1 SecureMessagingDocs.Chapters.SCKA.SPQR}

{include 1 SecureMessagingDocs.Chapters.SCKA.Errata}

{blueprint_graph}

{blueprint_summary}
