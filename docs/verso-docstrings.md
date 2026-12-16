# Converting a module to Verso docstrings

A module with the line `set_option doc.verso true` (at column 0, after the imports and before the
module docstring) has its docstrings parsed as Verso rather than Markdown. Verso checks names, terms
and references when the file is built, and doc-gen4 renders them as links with hovers. This guide
collects the rules and the common mistakes.

## What the build checks, and what it does not

A converted module fails to build when a docstring has a code span without a role, a role whose
name or term does not elaborate, a `[text][key]` reference link, or a fenced code block with a
language Verso does not know. Only the first error in each docstring is reported, so rebuild until
the file is clean.

Some mistakes compile and render wrongly. Run, from the project root,

```sh
uvx --from git+https://github.com/TauCetiProject/TauCetiTools@main \
  tauceti-tools script verso_docstrings.py --base origin/main TauCeti/Path/To/File.lean
```

It reports
`$x$` maths, `<https://...>` autolinks, pipe tables outside a `table` block, `**x**`, and each
`*x*` that was Markdown emphasis and is now Verso bold. `lake lint` runs the same check without
`--base`.

A `{forward}` or `{forward_lean}` reference is not checked by `lake build`: a misspelled one builds.
The trusted audit checks `{forward}` references, and the environment lint (`lake lint`, and the
lint step of CI) checks `{forward_lean}` ones. After building the module, check both with a scratch
file outside the repository:

```lean
import TauCeti.Path.To.File
open Lean in
#eval show CoreM Unit from do
  let fs ← Lean.Doc.DeferredCheck.run (· == `TauCeti.Path.To.File)
  for (_, c, e) in fs do IO.println s!"FAIL {c.sourceString}: {← e.toString}"
```

run with `lake env lean Scratch.lean`; it prints nothing when every reference resolves.

## Code spans and names

Every code span in a docstring needs a role:

* `{name}` for a constant. It renders the text as written, so keep the spelling the Markdown
  showed: when that short spelling does not resolve, write
  `` {name (full := TauCeti.Foo.bar)}`bar` ``.
* `{forward}` for a declaration of the current module that the docstring precedes. Module
  docstrings need it for every declaration of their own file; declaration docstrings need it for
  later declarations. It needs `import scripts.DocRoles`. Write the name fully qualified, or as it
  resolves in the namespace and `open` declarations at the docstring; to show a short name, write
  `` {forward (full := TauCeti.Foo.bar)}`bar` ``.
* `{forward_lean}` for a Lean term that mentions such declarations, which `{lean}` cannot elaborate
  yet, such as `` {forward_lean}`smulX m - smulX n` ``. The environment lint elaborates it once the
  module is built, in the namespace and `open` declarations at the docstring; a module docstring, which sits
  outside the file's namespaces, writes `` {forward_lean (ns := TauCeti.Foo)}`...` ``. Short
  unknown identifiers (`n`, `m₁`, `α`) are bound as variables; anything longer must resolve. It
  needs `import scripts.DocRoles`, and like `{forward}` it is not checked by the build (see above).
* `` {name (scope := "TauCeti.Other.Module")}`TauCeti.Other.decl` `` for a declaration in a module
  this one does not import, and for a `private` declaration of an imported module.
* `{module}` for an imported module, and `{module -checked}` for one that is not imported.
* `{lean}` for a Lean term that elaborates with exactly the meaning the prose intends. Variables of
  the declaration are in scope; variables bound inside its statement are not. Beware terms that
  type-check with another meaning: `1 - n` in `ℕ` is truncated, and `(0, 1)` is a pair, not an
  interval. When in doubt, use maths.
* `{tactic}`, `{attr}` and `{option}` for tactics, attributes and options.
* `{lit}` for text that is code but names nothing checkable: a string, a file path, a fragment of
  syntax.

## Maths

Write mathematical notation as LaTeX maths, inline as `` $`x^2` `` and displayed as
`` $$`\sum_i i` ``, including notation the Markdown wrote as Unicode inside a code span
(`` `O(U) ⊗̂ O(V)` `` becomes `` $`\mathcal{O}(U) \mathbin{\widehat{\otimes}} \mathcal{O}(V)` ``).
Nothing checks the LaTeX when building, so read each formula back against the original, and check
the rendered page when you can. A Lean expression that is meant as code, rather than notation,
takes `{lean}` instead.

## Text

* Emphasis is `_x_` and bold is `*x*`. Markdown's `*x*` (emphasis) and `**x**` change meaning.
* Escape a literal `*`, `_` or `[` in prose as `\*`, `\_` or `\[`, and a bracketed label such as
  `[Key]` as `\[Key\]`.
* Links are `[text](url)`, or `` {url}`https://...` `` to show the URL itself.
* Lines are at most 100 characters. A role's code cannot be wrapped, so write a name too long for
  its line as `{lit}`.

## Citations

Cite a bibliography entry with Mathlib's role `{cite "key"}[A. Author, _Title_]`. The key must have
an entry in `docbuild/docs/references.bib` (`docs/references.bib` links to it), or the build
fails; add the entry if it is missing. doc-gen4 renders the citation as a link to the
bibliography.

## Tables and code blocks

Put a Markdown pipe table in a `table` code block (it needs `import scripts.DocRoles`):

````
```table
| symbol | local index |
|:--|--:|
| $`\mathrm{I}_n` | $`n` |
```
````

Each cell is docstring text, checked like the rest of the docstring. A `|` inside a cell is
written `\|` or sits inside a code span. doc-gen4 renders the block as an HTML table.

A ` ```lean ` block must contain Lean that elaborates. Other verbatim text, such as an ASCII
diagram, goes in a fence with no language.
