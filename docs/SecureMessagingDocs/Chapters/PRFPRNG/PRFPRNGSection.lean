import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Chapters.PRFPRNG.Defs
import SecureMessagingDocs.Chapters.PRFPRNG.FromPRPPRG

/-! # Blueprint section: PRF-PRNG -/

open Verso.Genre
open Verso.Genre.Manual

set_option linter.hashCommand false
set_option doc.verso true

#doc (Manual) "PRF-PRNG" =>

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.Defs}

{include 1 SecureMessagingDocs.Chapters.PRFPRNG.FromPRPPRG}
