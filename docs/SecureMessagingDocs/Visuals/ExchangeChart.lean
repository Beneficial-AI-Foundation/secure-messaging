/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exchange charts

An exchange chart shows one run of a two-party protocol: a column per party, read from top to
bottom, and the messages as arrows between the columns. `ExchangeChart.toSvg` lays out the text
`ExchangeChart.source` and returns the chart as SVG.

## Source format

Each line of the source is one row of the chart, and blank lines are ignored. For example:

```
# Sender                 |           | # Receiver
[1] Ready(key)           |           | [2] Waiting(key)
`c ← Enc(key, m)`        | --c-->    | Decrypt with `key`.
                         |           | ! Receive :: `m ← Dec(key, c)`
```

* `# text` is a heading and `term :: text` a definition. Both span the chart.
* `left | stream | right | margin` is a row. Trailing empty cells may be omitted.
* A line of `-`, which may hold `+` or `|` between the columns, is a rule. The rows below it
  start at the left edge of their column.

A `left` or `right` cell is empty or one of the following.

* `# text` is the name of the party.
* `[n] Name(args)` is the state numbered `n`, written as notation with `Name` in bold.
  An optional ` :: annotation` appears on the line below, aligned with `Name`.
* `! lead :: text` is a highlighted line.
* `: cell` is a cell of a group of alternatives. Consecutive rows form one group.
* Any other text is a line of text.

A `stream` cell is `--label-->` or `<--label--`, with the label written as notation, optionally
followed by ` :: text` for notation written below the arrow. A `margin` cell is a note, or `<-- [n]` for an arrow along the margin from state `n` to the line of the right
column in its row.

Text is prose, except that backquotes delimit notation. In notation, `x_y` and `x_{y}` set `y` as
a subscript, `*x*` sets `x` in italic and `**x**` in bold. The chart's style sheet determines how
`~x~` and `~~x~~` appear via the `underlined` and `double-underlined` classes, respectively.
Two or more spaces leave a wide gap, and `\` makes the next character literal.

## Style sheet

The chart carries only structure. `ExchangeChart.style` gives the look of these classes:

* `party`, `heading`, `term`, `number`, `stream`, `stream-note`, `margin`: text of a party name,
  a heading, a legend term or state annotation, a state number, a stream label, the text below a
  stream arrow, and a margin note;
* `notation`, with `state-name`, `math-italic`, `sub`, `underlined`, `double-underlined` inside;
* `highlight`: a group holding the `rect`, the accent `path`, the `lead`, and the text of a
  highlighted line;
* `stream-arrow` and `stream-tip`, `bypass` and `bypass-tip`: the arrows and their heads;
* `alternatives`, `rule`: the bracket of a group of alternatives, and a rule.

The layout measures notation as KaTeX_SansSerif at 18px, which the style sheet should set. -/

/-- A chart of an exchange between two parties, described by the text `source`. -/
structure ExchangeChart where
  /-- The `id` of the `<svg>` element. The ids of its title, description, and markers extend
  it. -/
  id : String
  /-- The class of the `<svg>` element, from which the selectors of `style` start. -/
  cssClass : String
  /-- Accessible name of the chart. -/
  title : String
  /-- Accessible description of the chart. -/
  description : String
  /-- Classes that give the fill and stroke of the left and of the right party. -/
  partyClasses : String × String
  /-- Style sheet of the chart. -/
  style : String
  /-- The rows of the chart, in the source format of this module. -/
  source : String
  /-- Least display width in pixels. A narrower container scrolls the chart. -/
  minWidth : Nat := 980

namespace ExchangeChart

/-! ## Text -/

/-- A piece of a line of text set in one style. -/
structure Span where
  /-- The characters of the span. -/
  text : String
  /-- Whether the span is notation rather than prose. -/
  inNotation : Bool := false
  /-- Classes of the span inside notation. -/
  classes : List String := []
  /-- Whether a wide gap precedes the span. -/
  gap : Bool := false

/-- Progress of `parseSpans`: the current style, the characters read in that style, and the
spans completed so far. -/
private structure Reader where
  /-- Whether the reader is between backquotes. -/
  inNotation : Bool := false
  /-- Whether the reader is between `**`. -/
  bold : Bool := false
  /-- Whether the reader is between `*`. -/
  italic : Bool := false
  /-- Number of underlines: 1 between `~`, 2 between `~~`, and 0 otherwise. -/
  underlines : Nat := 0
  /-- The characters read in the current style. -/
  buffer : String := ""
  /-- Whether a wide gap precedes the characters of `buffer`. -/
  gap : Bool := false
  /-- The spans completed so far. -/
  spans : Array Span := #[]

/-- Classes of the current style of a reader. -/
private def Reader.classes (r : Reader) : List String :=
  (if r.bold then ["state-name"] else []) ++ (if r.italic then ["math-italic"] else []) ++
    match r.underlines with
    | 0 => []
    | 1 => ["underlined"]
    | _ => ["double-underlined"]

/-- Complete the span being read. A pending gap stays pending while no character is read. -/
private def Reader.flush (r : Reader) : Reader :=
  if r.buffer.isEmpty then r
  else
    { r with
      buffer := "", gap := false,
      spans := r.spans.push
        { text := r.buffer, inNotation := r.inNotation, classes := r.classes, gap := r.gap } }

/-- Read the inline markup of the module documentation into spans. -/
private partial def parseSpans (r : Reader) : List Char → Array Span
  | [] => r.flush.spans
  | '\\' :: c :: cs => parseSpans { r with buffer := r.buffer.push c } cs
  | '`' :: cs =>
    let r := r.flush
    parseSpans
      { r with inNotation := !r.inNotation, bold := false, italic := false, underlines := 0 } cs
  | ' ' :: ' ' :: cs => parseSpans { r.flush with gap := true } (cs.dropWhile (· == ' '))
  | c :: cs =>
    let literal := fun (_ : Unit) => parseSpans { r with buffer := r.buffer.push c } cs
    if !r.inNotation then literal ()
    else
      match c, cs with
      | '*', '*' :: cs => parseSpans { r.flush with bold := !r.bold } cs
      | '*', _ => parseSpans { r.flush with italic := !r.italic } cs
      | '~', '~' :: cs =>
        parseSpans { r.flush with underlines := if r.underlines == 2 then 0 else 2 } cs
      | '~', _ => parseSpans { r.flush with underlines := if r.underlines == 1 then 0 else 1 } cs
      | '_', _ =>
        let (sub, rest) :=
          match cs with
          | '{' :: cs => (cs.takeWhile (· != '}'), (cs.dropWhile (· != '}')).drop 1)
          | _ => (cs.takeWhile Char.isAlphanum, cs.dropWhile Char.isAlphanum)
        if sub.isEmpty then literal ()
        else
          let r := r.flush
          let span : Span :=
            { text := String.ofList sub, inNotation := true, classes := "sub" :: r.classes,
              gap := r.gap }
          parseSpans { r with gap := false, spans := r.spans.push span } rest
      | _, _ => literal ()

/-- Read prose that may hold notation between backquotes. -/
private def parseText (cs : List Char) : Array Span := parseSpans {} cs

/-- Read notation. -/
private def parseNotation (cs : List Char) : Array Span := parseSpans { inNotation := true } cs

/-- Advance widths of the characters ` ` to `~` in KaTeX_SansSerif, in thousandths of an em.
The characters that the font lacks take their widths from KaTeX_Main. -/
private def advances : Array Nat := #[
  250, 319, 500, 833, 500, 833, 758, 278, 389, 389, 500, 778, 278, 333, 278, 500,
  500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 278, 278, 778, 778, 778, 472,
  667, 667, 667, 639, 722, 597, 569, 667, 708, 278, 472, 694, 542, 875, 708, 736,
  639, 736, 646, 556, 681, 688, 667, 944, 667, 667, 611, 289, 500, 289, 500, 500,
  500, 481, 517, 444, 517, 444, 306, 500, 517, 239, 267, 489, 239, 794, 517, 500,
  517, 517, 342, 383, 361, 517, 461, 683, 461, 461, 435, 500, 278, 500, 500]

/-- Advance width of a character of notation, in em. -/
private def advance (c : Char) : Float :=
  match c with
  | '′' | '’' => 0.275
  | '←' | '→' => 1
  | _ => (advances.getD (c.toNat - 32) 778).toFloat / 1000

/-- Estimated width of a span in pixels: notation at 18px, with subscripts at 0.7em and bold
wider by a tenth, and prose at half an em of 16px per character. -/
private def Span.width (s : Span) : Float :=
  let chars := s.text.toList
  let width :=
    if s.inNotation then
      18 * chars.foldl (· + advance ·) 0 * (if s.classes.contains "sub" then 0.7 else 1) *
        (if s.classes.contains "state-name" then 1.1 else 1)
    else 8 * chars.length.toFloat
  width + if s.gap then 16 else 0

/-- Estimated width of a line of text in pixels. -/
private def width (spans : Array Span) : Float := spans.foldl (· + ·.width) 0

/-! ## Rows -/

/-- The content of a cell in the column of a party. -/
inductive Item where
  /-- The name of the party. -/
  | party (name : String)
  /-- A numbered state and the annotation below its name, if any. -/
  | state (number : String) (label : Array Span) (annotation : String := "")
  /-- A highlighted line. -/
  | highlight (lead : String) (text : Array Span)
  /-- A line of text. -/
  | text (spans : Array Span)

/-- A cell in the column of a party: its content, if any, and whether it belongs to a group of
alternatives. -/
structure Cell where
  /-- The content of the cell. -/
  item : Option Item := none
  /-- Whether the cell belongs to a group of alternatives. -/
  alternative : Bool := false

/-- The content of a margin cell. -/
inductive Margin where
  /-- An empty cell. -/
  | empty
  /-- A note. -/
  | note (spans : Array Span)
  /-- An arrow along the margin from the state numbered `source` to the line of the right column
  in this row. -/
  | arrival (source : String)

/-- A line of the source. -/
inductive Line where
  /-- A heading. -/
  | heading (spans : Array Span)
  /-- A term and its definition. -/
  | definition (term : String) (text : Array Span)
  /-- A rule. -/
  | rule
  /-- A row: the cells of the two parties, the stream between them with its direction, label,
  and text below the arrow, and the margin. -/
  | row (left : Cell) (stream : Option (Bool × Array Span × Array Span)) (right : Cell)
      (margin : Margin)

/-- Remove the spaces at both ends. -/
private def trim (cs : List Char) : List Char :=
  ((cs.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- Split at each occurrence of `separator` that no `\` precedes, and trim the parts. -/
private def split (separator : Char) (cs : List Char) : List (List Char) :=
  go cs [] []
where
  /-- Scan with the current part and the completed parts, both reversed. -/
  go : List Char → List Char → List (List Char) → List (List Char)
    | [], part, parts => (trim part.reverse :: parts).reverse
    | '\\' :: c :: cs, part, parts => go cs (c :: '\\' :: part) parts
    | c :: cs, part, parts =>
      if c == separator then go cs [] (trim part.reverse :: parts) else go cs (c :: part) parts

/-- Split `term :: text` at its first ` :: `. -/
private def splitDefinition (cs : List Char) : Option (List Char × List Char) :=
  go cs []
where
  /-- Scan with the term read so far, reversed. -/
  go : List Char → List Char → Option (List Char × List Char)
    | ' ' :: ':' :: ':' :: ' ' :: text, term => some (trim term.reverse, trim text)
    | c :: cs, term => go cs (c :: term)
    | [], _ => none

/-- Read the content of a cell in the column of a party. -/
private def parseItem (cs : List Char) : Option Item :=
  match cs with
  | [] => none
  | '#' :: ' ' :: name => some (.party (String.ofList (trim name)))
  | '[' :: cs =>
    let label := trim ((cs.dropWhile (· != ']')).drop 1)
    let (label, annotation) := (splitDefinition label).getD (label, [])
    let name : Span :=
      { text := String.ofList (label.takeWhile Char.isAlphanum), inNotation := true,
        classes := ["state-name"] }
    let spans := #[name] ++ parseNotation (label.dropWhile Char.isAlphanum)
    some (.state (String.ofList (cs.takeWhile (· != ']'))) spans (String.ofList annotation))
  | '!' :: ' ' :: cs =>
    match splitDefinition cs with
    | some (lead, text) => some (.highlight (String.ofList lead) (parseText text))
    | none => some (.highlight "" (parseText (trim cs)))
  | _ => some (.text (parseText cs))

/-- Read a cell in the column of a party. -/
private def parseCell (cs : List Char) : Cell :=
  match cs with
  | ':' :: ' ' :: cs => { item := parseItem (trim cs), alternative := true }
  | _ => { item := parseItem cs }

/-- Read a stream cell: whether the arrow points right, its label, and the text below it. -/
private def parseStream (cs : List Char) : Option (Bool × Array Span × Array Span) :=
  let strip := fun (cs : List Char) =>
    cs.dropWhile fun c => c == '-' || c == '<' || c == '>' || c == ' '
  let (arrow, below) := (splitDefinition cs).getD (cs, [])
  if arrow.isEmpty then none
  else
    some (arrow.head? != some '<', parseNotation (strip (strip arrow).reverse).reverse,
      parseNotation below)

/-- Read a margin cell. -/
private def parseMargin (cs : List Char) : Margin :=
  match cs with
  | [] => .empty
  | '<' :: '-' :: '-' :: source =>
    .arrival (String.ofList (source.filter fun c => c != '[' && c != ']' && c != ' '))
  | _ => .note (parseText cs)

/-- Read a line of the source. Blank lines give `none`. -/
private def parseLine (cs : List Char) : Option Line :=
  let cs := trim cs
  if cs.isEmpty then none
  else if cs.contains '-' && cs.all fun c => c == '-' || c == '+' || c == '|' || c == ' ' then
    some .rule
  else
    match split '|' cs, cs with
    | [_], '#' :: ' ' :: heading => some (.heading (parseText (trim heading)))
    | [cell], _ =>
      let left := parseCell cell
      match left, splitDefinition cell with
      | { item := some (.text _), alternative := false }, some (term, text) =>
        some (.definition (String.ofList term) (parseText text))
      | _, _ => some (.row left none {} .empty)
    | cells, _ =>
      some (.row (parseCell (cells.getD 0 [])) (parseStream (cells.getD 1 []))
        (parseCell (cells.getD 2 [])) (parseMargin (cells.getD 3 [])))

/-! ## Layout

Lengths are in pixels of a chart 1200 wide. The left column spans 6 to 406, the stream arrows
411 to 549, and the right column 556 to 1194, with the margin arrows at 1184. A row is as high as
its highest cell: 30 for a state, 36 for a highlighted line, and 21 for text. Its cells are
centred at mid-height, with text baselines 5 below the centre. A state annotation or the text
below a stream arrow adds one line below the row, leaving the stream arrow aligned with the state
name. -/

/-- Write a length with at most one decimal. -/
private def px (x : Float) : String :=
  let tenths := (x * 10).round
  let n := tenths.abs.toUInt64.toNat
  let digits := s!"{n / 10}" ++ if n % 10 == 0 then "" else s!".{n % 10}"
  if tenths < 0 && n != 0 then "-" ++ digits else digits

/-- Escape the characters that XML reserves. -/
private def escape (s : String) : String :=
  s.foldl (init := "") fun out c =>
    out ++ match c with
      | '&' => "&amp;"
      | '<' => "&lt;"
      | '>' => "&gt;"
      | '"' => "&quot;"
      | c => c.toString

/-- An XML element with the given attributes and content. -/
private def element (tag : String) (attributes : List (String × String))
    (content : String := "") : String :=
  let attributes := attributes.foldl (init := "") fun out (name, value) =>
    out ++ s!" {name}=\"{value}\""
  if content.isEmpty then s!"<{tag}{attributes}/>" else s!"<{tag}{attributes}>{content}</{tag}>"

/-- The `<tspan>`s of a line of text. With `wrap`, each run of notation gets the class
`notation`; without it, the enclosing `<text>` has that class. -/
private def tspans (spans : Array Span) (wrap : Bool) : String :=
  let gap := [("dx", "16")]
  let (out, opened) := spans.foldl (init := ("", false)) fun (out, opened) s =>
    let opening := wrap && s.inNotation && !opened
    let attributes :=
      (if s.classes.isEmpty then [] else [("class", " ".intercalate s.classes)]) ++
        if s.gap && !opening then gap else []
    let text := escape s.text
    let run := "<tspan class=\"notation\"" ++ (if s.gap then " dx=\"16\"" else "") ++ ">"
    (out ++ (if opened && !s.inNotation then "</tspan>" else "") ++ (if opening then run else "") ++
        if attributes.isEmpty then text else element "tspan" attributes text,
      wrap && s.inNotation)
  out ++ if opened then "</tspan>" else ""

/-- A `<text>` element starting at `(x, y)`, with the class `cls` if it is not empty. -/
private def text (x y : Float) (spans : Array Span) (cls : String := "") : String :=
  let allNotation := !spans.isEmpty && spans.all (·.inNotation)
  let classes := (if cls.isEmpty then [] else [cls]) ++ if allNotation then ["notation"] else []
  element "text"
    ((if classes.isEmpty then [] else [("class", " ".intercalate classes)]) ++
      [("x", px x), ("y", px y)])
    (tspans spans !allNotation)

/-- A `<path>` element of class `cls` along `d`. -/
private def path (cls d : String) (attributes : List (String × String) := []) : String :=
  element "path" ([("class", cls), ("d", d)] ++ attributes)

/-- Left edge and width of the column of a party. -/
private def column (right : Bool) : Float × Float := if right then (556, 638) else (6, 400)

/-- Height required by the main line of a cell. -/
private def Cell.height (cell : Cell) : Float :=
  match cell.item with
  | none => 0
  | some (.state ..) => 30
  | some (.highlight ..) => 36
  | some _ => 21

/-- Space below the main line for a state's annotation. -/
private def Cell.annotationHeight (cell : Cell) : Float :=
  match cell.item with
  | some (.state _ _ annotation) => if annotation.isEmpty then 0 else 20
  | _ => 0

/-- Progress of the layout. -/
private structure Drawing where
  /-- Top of the next row. -/
  y : Float := 0
  /-- The elements drawn so far. -/
  elements : Array String := #[]
  /-- Whether a rule precedes the next row. -/
  footer : Bool := false
  /-- Whether the group of the protocol steps is open. -/
  steps : Bool := false
  /-- For each numbered state, the right end of its label and the height of its centre. -/
  states : Array (String × Float × Float) := #[]
  /-- The margin arrows: the number of the state each leaves, and the right end and the height of
  the centre of the line it reaches. -/
  arrivals : Array (String × Float × Float) := #[]
  /-- Top and bottom of the open group of alternatives of each party. -/
  alternatives : Option (Float × Float) × Option (Float × Float) := (none, none)

/-- Add an element to a drawing. -/
private def Drawing.push (d : Drawing) (element : String) : Drawing :=
  { d with elements := d.elements.push element }

/-- Draw a cell in the column of a party, in the row centred at height `centre`. -/
private def Drawing.cell (d : Drawing) (chart : ExchangeChart) (right : Bool) (cell : Cell)
    (centre : Float) : Drawing :=
  let x := (column right).1 + if cell.alternative then 12 else 0
  let textX := x + if d.footer then 5 else 44
  match cell.item with
  | none => d
  | some (.state number label annotation) =>
    let cls := if right then chart.partyClasses.2 else chart.partyClasses.1
    let pill := element "rect" [("class", cls), ("width", "30"), ("height", "24"), ("rx", "12")]
    let badge := element "text" [("class", "number"), ("x", "15"), ("y", "17")] (escape number)
    let note := if annotation.isEmpty then "" else
      text 39 (17 + cell.annotationHeight) #[{ text := annotation }] "term"
    let d := d.push <|
      element "g" [("transform", s!"translate({px (x + 5)},{px (centre - 12)})")]
        (pill ++ badge ++ text 39 17 label ++ note)
    { d with states := d.states.push (number, x + 44 + width label, centre) }
  | some (.highlight lead spans) =>
    -- The text starts 86 from the left edge of the box and ends 36 before its right edge.
    let box :=
      element "rect" [("width", px (86 + width spans + 36)), ("height", "28"), ("rx", "3")]
    let lead := element "text" [("class", "lead"), ("x", "10"), ("y", "20")] (escape lead)
    d.push <|
      element "g"
        [("class", "highlight"),
          ("transform", s!"translate({px (textX - 3)},{px (centre - 14)})")]
        (box ++ element "path" [("d", "M1 0 V28")] ++ lead ++ text 86 20 spans)
  | some (.party name) => d.push (text textX (centre + 5) #[{ text := name }] "heading")
  | some (.text spans) => d.push (text textX (centre + 5) spans)

/-- Extend the group of alternatives of a party by a cell, or close the group with its
bracket. -/
private def Drawing.alternative (d : Drawing) (right : Bool) (cell : Option (Cell × Float)) :
    Drawing :=
  let group := if right then d.alternatives.2 else d.alternatives.1
  let update := fun (group : Option (Float × Float)) =>
    if right then (d.alternatives.1, group) else (group, d.alternatives.2)
  match cell, group with
  | some (c@{ item := some item, alternative := true }, centre), _ =>
    let bottom := centre + (if item matches .state .. then 12 else 5) + c.annotationHeight
    { d with alternatives := update (some ((group.map (·.1)).getD (centre - 12), bottom)) }
  | _, some (top, bottom) =>
    let x := (column right).1
    let d := { d with alternatives := update none }
    d.push <|
      path "alternatives" s!"M{px (x + 12)} {px top} H{px (x + 5)} V{px bottom} H{px (x + 12)}"
  | _, none => d

/-- Draw the names of the two parties, each in a box as wide as its column. -/
private def Drawing.parties (d : Drawing) (chart : ExchangeChart) (left right : String) :
    Drawing :=
  let top := d.y + if d.elements.isEmpty then 4 else 16
  let party := fun (isRight : Bool) (name : String) =>
    let (x, w) := column isRight
    let cls := if isRight then chart.partyClasses.2 else chart.partyClasses.1
    let box := [("x", px x), ("y", px top), ("width", px w), ("height", "35"), ("rx", "5")]
    element "rect" (("class", cls) :: box) ++
      element "text" [("class", "party"), ("x", px (x + w / 2)), ("y", px (top + 24))]
        (escape name)
  { (d.push (party false left)).push (party true right) with y := top + 47 }

/-- The right end of the main line of a cell in the right column. -/
private def Drawing.lineEnd (d : Drawing) (cell : Cell) : Float :=
  let x := (column true).1 + if cell.alternative then 12 else 0
  let textX := x + if d.footer then 5 else 44
  match cell.item with
  | some (.state _ label _) => x + 44 + width label
  | some (.highlight _ spans) => textX - 3 + 86 + width spans + 36
  | some (.text spans) => textX + width spans
  | _ => x

/-- Draw a line of the source below the lines drawn so far. -/
private def Drawing.line (chart : ExchangeChart) (d : Drawing) : Line → Drawing
  | .heading spans => { d.push (text 11 (d.y + 26) spans "heading") with y := d.y + 28 }
  | .definition term spans =>
    let label := element "text" [("class", "term"), ("x", "11"), ("y", px (d.y + 24))]
      (escape term)
    { d.push (label ++ text 130 (d.y + 24) spans) with y := d.y + 24 }
  | .rule =>
    let d := (d.alternative false none).alternative true none
    { d.push (path "rule" s!"M6 {px (d.y + 6)} H1194") with y := d.y + 20, footer := true }
  | .row { item := some (.party left), .. } _ { item := some (.party right), .. } _ =>
    d.parties chart left right
  | .row left stream right margin =>
    let d := if d.steps then d else { d.push s!"<g id=\"{chart.id}-steps\">" with steps := true }
    let height := [left.height, right.height, if stream.isSome then 30 else 0,
      if margin matches .note .. then 21 else 0].foldl max 0
    let height := if height == 0 then 21 else height
    let centre := d.y + height / 2
    let d := (d.alternative false (some (left, centre))).alternative true (some (right, centre))
    let d := (d.cell chart false left centre).cell chart true right centre
    let d :=
      match stream with
      | none => d
      | some (toRight, label, below) =>
        let line := if toRight then s!"M411 {px centre} H549" else s!"M549 {px centre} H411"
        let d := (d.push (text 480 (centre - 8) label "stream")).push <|
          path "stream-arrow" line [("marker-end", s!"url(#{chart.id}-tip)")]
        if below.isEmpty then d else d.push (text 480 (centre + 20) below "stream-note")
    let d :=
      match margin with
      | .note spans => d.push (text 1168 (centre + 5) spans "margin")
      | .arrival source => { d with arrivals := d.arrivals.push (source, d.lineEnd right, centre) }
      | .empty => d
    let below : Float := match stream with
      | some (_, _, below) => if below.isEmpty then 0 else 24
      | none => 0
    { d with y := d.y + height + max below (max left.annotationHeight right.annotationHeight) }

/-- The margin arrow from the state numbered `source` to the line ending at `x` with centre at
height `y`: it leaves the label of `source`, follows the margin, and ends after the line. -/
private def Drawing.arrow (d : Drawing) (chart : ExchangeChart) (source : String) (x y : Float) :
    String :=
  match d.states.find? (·.1 == source) with
  | some (_, x₁, y₁) =>
    path "bypass" s!"M{px (x₁ + 6)} {px y₁} H1184 V{px y} H{px (x + 6)}"
      [("marker-end", s!"url(#{chart.id}-bypass-tip)")]
  | none => ""

/-- The chart as an SVG element. -/
def toSvg (chart : ExchangeChart) : String :=
  let lines := (split '\n' chart.source.toList).filterMap parseLine
  let d := lines.foldl (Drawing.line chart) {}
  let d := (d.alternative false none).alternative true none
  let arrows := d.arrivals.map fun (source, x, y) => d.arrow chart source x y
  let height := px (d.y + 9)
  let marker := fun (suffix cls : String) =>
    element "marker"
      [("id", s!"{chart.id}-{suffix}"), ("viewBox", "0 0 10 10"), ("refX", "9"), ("refY", "5"),
        ("markerWidth", "6"), ("markerHeight", "6"), ("orient", "auto")]
      (path cls "M1 1 L9 5 L1 9")
  let definitions :=
    marker "tip" "stream-tip" ++ marker "bypass-tip" "bypass-tip" ++ element "style" [] chart.style
  element "svg"
    [("xmlns", "http://www.w3.org/2000/svg"), ("id", chart.id), ("class", chart.cssClass),
      ("viewBox", s!"0 0 1200 {height}"), ("width", "1200"), ("height", height),
      ("style", s!"display:block;width:100%;min-width:{chart.minWidth}px;height:auto"),
      ("role", "img"), ("aria-labelledby", s!"{chart.id}-title"),
      ("aria-describedby", s!"{chart.id}-desc {chart.id}-steps")]
    ("\n".intercalate <|
      [element "title" [("id", s!"{chart.id}-title")] (escape chart.title),
        element "desc" [("id", s!"{chart.id}-desc")] (escape chart.description),
        element "defs" [] definitions] ++
      d.elements.toList ++ arrows.toList ++ if d.steps then ["</g>"] else [])

end ExchangeChart
