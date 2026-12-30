/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.GameBoxes

/-! # Display math with links to Lean declarations and crypto panels -/

open Lean Verso Doc Elab Genre Manual

-- The hidden references use the same URL scheme as ordinary references in the manual.
block_extension Block.linkedMath (template : String) where
  data := toJson template
  traverse _ _ _ := pure none
  toTeX := some <| fun _ goB _ _ contents => do
    let blocks ← contents.mapM goB
    return blocks[0]?.getD .empty
  toHtml := some <| fun _ goB _ data contents => do
    let .ok template := fromJson? (α := String) data
      | reportError "Invalid linked math source"; return .empty
    let blocks ← contents.mapM goB
    return .element "sm-linked-math" #[("data-tex", template)] (.seq #[
      blocks[0]?.getD .empty,
      .element "div" #[("hidden", "")] (blocks[1]?.getD .empty)
    ])

/-- In a `linkedMath` fence, `\lean{name}{label}` links to a Lean declaration and
`\cellref{tag}{label}` links to a tagged game cell or a `cellAnchor`, as in prose. -/
@[code_block]
def linkedMath : CodeBlockExpanderOf Unit
  | _, contents => do
    let source := contents.getVersoCodeBlock
    let first :: commands := source.splitOn "\\" | throwError "Empty linked math source"
    let mut template := first
    let mut refs := #[]
    for cmd in commands do
      let (domain, link) ←
        if let some rest := cmd.dropPrefix? "lean{" then
          pure (Verso.Genre.Manual.exampleDomain, rest)
        else if let some rest := cmd.dropPrefix? "cellref{" then
          pure (gameCellDomain, rest)
        else
          template := template ++ "\\" ++ cmd
          continue
      let name := (link.takeWhile (· != '}')).toString
      let tail := (link.drop (name.length + 1)).toString
      unless !name.isEmpty && tail.startsWith "{" do
        throwErrorAt contents "Expected \\lean\{name}\{label} or \\cellref\{tag}\{label}"
      template := template ++ "\\href{#linked-math-" ++ toString refs.size ++ "}" ++ tail
      refs := refs.push (← ``(Verso.Doc.Inline.other
        (Verso.Genre.Manual.Inline.ref $(quote name) (some $(quote domain)) none)
        #[Verso.Doc.Inline.text $(quote name)]))
    let math : Informal.Math.BpMathData := {
      mode := .display
      source := "\\def\\lean#1#2{#2}\\def\\cellref#1#2{#2}\n" ++ source
    }
    ``(Verso.Doc.Block.other (Block.linkedMath $(quote template))
      #[Verso.Doc.Block.para #[Informal.Math.bpMathInline $(quote math)], Verso.Doc.Block.para #[$refs,*]])
