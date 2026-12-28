import VersoBlueprint.Site
import SecureMessagingDocs.Contents
import SecureMessagingDocs.Visuals.Style

/-!
# Blueprint site entry point

`lake exe vbp build` finds this module and renders the unified manual
`SecureMessagingDocs.Contents` through `SecureMessagingDocs.site`.
`scripts/render-docs-site.sh` runs that build, then overlays the project landing page.
-/

open Verso.Genre Manual
open Informal

namespace SecureMessagingDocs

private partial def outputDir? : List String → Option System.FilePath
  | "--output" :: path :: _ => some path
  | _ :: rest => outputDir? rest
  | [] => none

/-- Verso writes hover docs once to `-verso-docs.json` at the multi-page root;
copy it into every chapter/subsection directory so hover popups work everywhere. -/
private partial def copyHoverDocsToSubdirs (root : System.FilePath) : IO Unit := do
  let docsPath := root / "-verso-docs.json"
  unless ← docsPath.pathExists do
    return ()
  let docs ← IO.FS.readFile docsPath
  let rec visit (dir : System.FilePath) : IO Unit := do
    for entry in ← dir.readDir do
      if ← entry.path.isDir then
        IO.FS.writeFile (entry.path / "-verso-docs.json") docs
        visit entry.path
  visit root

/-- The Blueprint site: the unified manual with the project style. -/
def site (capture : BlueprintCapture) (args : List String) : IO UInt32 := do
  let exitCode ← buildSite capture (%doc SecureMessagingDocs.Contents) args (config := docsConfig)
  if exitCode == 0 then
    if let some out := outputDir? args then
      copyHoverDocsToSubdirs (out / "html-multi")
  pure exitCode

end SecureMessagingDocs
