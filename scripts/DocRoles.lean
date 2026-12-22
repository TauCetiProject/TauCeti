module

public meta import Lean.Elab.DocString
public meta import Lean.Elab.DocString.Builtin
public meta import Lean.DocString.Parser
public meta import Lean.Elab.SyntheticMVars

/-!
# Verso docstring roles for TauCeti

Human-owned metaprogramming that `TauCeti/` modules import, since meta code may not live there.

`{forward}` names a declaration of the current module, including one declared later in the file.
A module docstring is elaborated before the module's declarations exist, so `{name}` cannot refer
to them; `{forward}` records a deferred check instead. The trusted audit (`audit-driver`, phase
`audit-doc-references`) runs every TauCeti deferred check on the built environment and fails on a
name that does not resolve. doc-gen4 renders the reference as a link to the declaration.

`{forward_lean}` does the same for a Lean term, so a module docstring can write terms in the
file's own declarations, such as `smulX m - smulX n`. Elaborating a term needs the library's
notation, which the trusted audit's import does not load, so the audit skips these checks and the
environment lint (`scripts/lint-env.sh`, in its docstring scan) runs them instead.

The `table` code block holds a Markdown pipe table whose cells are elaborated as docstring text.
Its payload is `TauCeti.DocTable`, which TauCeti's doc-gen4 renders as an HTML table.
-/

public section

open Lean Elab Doc

/--
A reference to a declaration of the current module, which may be declared later in the file: write
{lit}`{forward}` followed by the declaration's name in backticks. It renders like {lit}`{name}`. The
name is checked once the module is built, against the module's own declarations, in the namespace
and with the `open` declarations in effect at the reference. As with {lit}`{name}`,
{lit}`{forward (full := A.B.c)}` followed by a suffix of that name in backticks shows the suffix and
checks the full name.
-/
@[doc_role]
meta def forward (full : Option Ident := none) (xs : TSyntaxArray ``Lean.Doc.Parser.inline) :
    DocM (Inline ElabInline) := do
  Lean.Doc.name full (.import #[← getMainModule]) xs

namespace TauCeti

/--
The data of a {lit}`{forward_lean}` reference: a term whose elaboration waits for the build. The
environment lint and the trusted audit recognize these checks by this type's name.
-/
meta structure PostponedTerm where
  /-- The term's source text. -/
  src : String
  /-- The namespace to elaborate the term in, or {lit}`.anonymous` for the reference's own. -/
  ns : Name := .anonymous
deriving TypeName

/--
Elaborates the term of a {lit}`{forward_lean}` reference, failing on any elaboration error. An
unknown identifier that is a valid strict auto-bound name ({lit}`n`, {lit}`m₁`, {lit}`α`) is bound
as a variable, so the term may use variables the docstring introduces in prose; a longer unknown
name is an error. Private declarations are not visible, as in any module importing this one.
-/
@[deferred_doc_check PostponedTerm]
meta def checkPostponedTerm : Lean.Doc.DeferredCheckHandler := fun d => do
  let some ⟨src, ns⟩ := d.get? PostponedTerm
    | throwError "internal error: expected a `PostponedTerm`"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok stx => pure stx
    | .error e => throwError "cannot parse `{src}` as a term: {e}"
  let elaborate : Lean.Elab.Term.TermElabM Unit :=
    Lean.Elab.Term.withoutErrToSorry <| Lean.Elab.Term.withAutoBoundImplicit do
      let e ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      discard <| instantiateMVars e
  let inNamespace (c : Core.Context) := if ns.isAnonymous then c else { c with currNamespace := ns }
  let saved ← Core.getAndEmptyMessageLog
  try
    withTheReader Core.Context inNamespace <|
      withOptions (·.setBool `autoImplicit true |>.setBool `relaxedAutoImplicit false) <|
        discard <| elaborate.run'.run'
    if let some m := (← Core.getMessageLog).toList.find? (·.severity == .error) then
      throwError m.data
  finally
    Core.setMessageLog saved

end TauCeti

open TauCeti in
/--
A Lean term that may mention declarations of the current module, including ones declared later
in the file: write {lit}`{forward_lean}` followed by the term in backticks. It renders as code. The
term is elaborated once the module is built, in the namespace and with the `open` declarations in
effect at the reference; {lit}`{forward_lean (ns := A.B)}` elaborates it in namespace {lit}`A.B`
instead, which lets a module docstring use the short names of the file's declarations. Short
unknown identifiers such as {lit}`n` are bound as variables (see {lit}`checkPostponedTerm`).
-/
@[doc_role]
meta def forward_lean (ns : Option Ident := none) (xs : TSyntaxArray ``Lean.Doc.Parser.inline) :
    DocM (Inline ElabInline) := do
  let s ← Lean.Doc.onlyCode xs
  let src := s.getVersoCode
  let ns := (ns.map (·.getId)).getD .anonymous
  return .deferred (← Lean.Doc.addDeferredCheck (.mk (PostponedTerm.mk src ns))
    #[← getMainModule] (← getRef)) #[.code src]

namespace TauCeti

/--
The payload of a {lit}`table` code block: the alignment of each column, one of {lit}`"left"`,
{lit}`"center"`, {lit}`"right"` or {lit}`""` (unspecified). The block's content is one bullet list
per row, the first row being the header, with one item per cell.
-/
meta structure DocTable where
  /-- The alignment of each column. -/
  alignments : Array String
deriving TypeName, Repr

namespace DocTable

/-- Whether the row is a Markdown table delimiter row such as {lit}`|---|:--:|`. -/
private meta def isDelimiterRow (cells : Array String) : Bool :=
  !cells.isEmpty && cells.all fun c =>
    let c := c.trimAscii.copy
    !c.isEmpty && c.any (· == '-') && c.all (fun ch => ch == '-' || ch == ':')

/-- The alignment that a delimiter cell such as {lit}`:--:` specifies. -/
private meta def alignmentOf (cell : String) : String :=
  let c := cell.trimAscii.copy
  match c.startsWith ":", c.endsWith ":" with
  | true, true => "center"
  | true, false => "left"
  | false, true => "right"
  | false, false => ""

/--
Splits a table row into cells, returning each cell's byte range within the line. A {lit}`|` inside
inline code, or escaped as {lit}`\|`, does not separate cells. The leading and trailing
{lit}`|` are optional.
-/
private meta def cellRanges (line : String) : Array (String.Pos.Raw × String.Pos.Raw) := Id.run do
  let mut bounds : Array String.Pos.Raw := #[]
  let mut p : String.Pos.Raw := 0
  let mut tick : Nat := 0 -- the length of the backtick run opening the current code span
  let stop := line.rawEndPos
  while p < stop do
    let c := p.get line
    if c == '\\' && tick == 0 then
      p := (p.next line).next line
      continue
    if c == '`' then
      let mut q := p
      let mut n := 0
      while q < stop && q.get line == '`' do
        q := q.next line
        n := n + 1
      if tick == 0 then tick := n
      else if tick == n then tick := 0
      p := q
      continue
    if c == '|' && tick == 0 then bounds := bounds.push p
    p := p.next line
  -- Cells lie between consecutive bars, plus the text before the first and after the last bar.
  let starts := #[(0 : String.Pos.Raw)] ++ bounds.map (·.next line)
  let ends := bounds.push stop
  let mut out := #[]
  for i in [0:starts.size] do
    let s := starts[i]!
    let e := ends[i]!
    let text := String.Pos.Raw.extract line s e
    -- Drop the empty text outside a leading or trailing bar.
    if (i == 0 || i + 1 == starts.size) && text.trimAscii.isEmpty then continue
    out := out.push (s, e)
  return out

end DocTable

end TauCeti

open TauCeti

open Lean.Parser in
/--
A table, written as a Markdown pipe table inside the code block: a header row, a delimiter row such
as {lit}`|---|:--:|` and body rows. Each cell is docstring text, so it may contain roles, inline
code and maths, which are checked as in the rest of the docstring. A {lit}`|` inside a cell must be
escaped as {lit}`\|` or be inside inline code.
-/
@[doc_code_block]
meta def table (code : VersoCodeBlock) : DocM (Block ElabInline ElabBlock) := do
  let text ← getFileMap
  let env ← getEnv
  let mut rows : Array (Array (Array (Inline ElabInline))) := #[]
  let mut alignments : Array String := #[]
  for line in code.getVersoCodeBlockLines do
    let str := line.getVersoCodeLine
    let str := if str.endsWith "\n" then (str.dropEnd 1).copy else str
    if str.trimAscii.isEmpty then continue
    let ranges := DocTable.cellRanges str
    let cellTexts := ranges.map fun (s, e) => String.Pos.Raw.extract str s e
    if DocTable.isDelimiterRow cellTexts then
      if rows.size != 1 then
        throwErrorAt line "The delimiter row of a table must follow its header row"
      alignments := cellTexts.map DocTable.alignmentOf
      continue
    let some linePos := line.raw.getPos? (canonicalOnly := true)
      | throwErrorAt line "A table needs the source positions of its rows"
    let mut cells := #[]
    for (s, e) in ranges do
      let cellText := String.Pos.Raw.extract str s e
      if cellText.trimAscii.isEmpty then
        cells := cells.push #[]
        continue
      -- Parse the cell in place, so that messages point at the right position.
      let lead := cellText.length - (cellText.trimAsciiStart.copy.length)
      let startPos : String.Pos.Raw := ⟨linePos.byteIdx + s.byteIdx + lead⟩
      let trail := cellText.length - cellText.trimAsciiEnd.copy.length
      let endPos : String.Pos.Raw := ⟨linePos.byteIdx + e.byteIdx - trail⟩
      let endPos := if endPos ≤ text.source.rawEndPos then endPos else text.source.rawEndPos
      let ictx := mkInputContext text.source (← getFileName) (endPos := endPos)
        (endPos_valid := by simp only [endPos]; split <;> simp [*])
      let st := (Lean.Doc.Parser.textLineFn { allowNewlines := false }).run ictx
        { env, options := ← getOptions } (getTokenTable env)
        ((mkParserState text.source).setPos startPos)
      if !st.allErrors.isEmpty then
        throwError (st.toErrorMsg ictx)
      if !ictx.atEnd st.pos then
        throwError ((st.mkError "end of table cell").toErrorMsg ictx)
      let stx := st.stxStack.back
      let inlines := if stx.isOfKind nullKind then stx.getArgs else #[stx]
      cells := cells.push (← inlines.mapM fun x => elabInline ⟨x⟩)
    rows := rows.push cells
  if rows.size < 1 then throwErrorAt code "A table needs a header row"
  if alignments.isEmpty then
    throwErrorAt code "A table needs a delimiter row such as `|---|---|` after its header row"
  let width := alignments.size
  for row in rows do
    if row.size != width then
      throwErrorAt code m!"Every row of a table needs {width} cells, but a row has {row.size}"
  let content : Array (Block ElabInline ElabBlock) := rows.map fun row =>
    .ul (row.map fun cell => ⟨#[.para cell]⟩)
  return .other (.custom (.mk (DocTable.mk alignments))) content
