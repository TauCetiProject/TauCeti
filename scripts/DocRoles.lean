module

public meta import Lean.Elab.DocString
public meta import Lean.Elab.DocString.Builtin

/-!
# Verso docstring roles for TauCeti

Human-owned metaprogramming that `TauCeti/` modules import, since meta code may not live there.

`{forward}` names a declaration of the current module, including one declared later in the file.
A module docstring is elaborated before the module's declarations exist, so `{name}` cannot refer
to them; `{forward}` records a deferred check instead. The trusted audit (`audit-driver`, phase
`audit-doc-references`) runs every TauCeti deferred check on the built environment and fails on a
name that does not resolve. doc-gen4 renders the reference as a link to the declaration.
-/

public section

open Lean Elab Doc

/--
A reference to a declaration of the current module, which may be declared later in the file: write
{lit}`{forward}` followed by the declaration's name in backticks. It renders like {lit}`{name}`. The
name is checked once the module is built, against the module's own declarations, in the namespace
and with the `open` declarations in effect at the reference.
-/
@[doc_role]
meta def forward (xs : TSyntaxArray ``Lean.Doc.Parser.inline) : DocM (Inline ElabInline) := do
  Lean.Doc.name none (.import #[← getMainModule]) xs
