# Documentation facts file

Progress reporting needs, for one exact documented commit, the declarations TauCeti contains:
names, kinds, canonical documentation links, source files and line ranges, and docstrings. Read
from the HTML site, that is the declaration index plus thousands of module pages, and a deploy can
land between any two of those requests, so a reader can mix two builds. The same facts are
therefore also served as one file, `/docs/facts.json.gz`, deployed together with the pages it
summarizes. One request returns one build.

The consumer is TauCetiProgress
(https://github.com/TauCetiProject/TauCetiProgress/issues/26). A reader that needs the same facts
again later, for example to resume a report after another deploy, keeps its own copy: the site
only serves the current file.

## Format

Gzipped UTF-8 JSON with sorted keys and no insignificant whitespace:

- `schema_version`: integer 1.
- `source_commit`: the documented commit, the same as `/docs/SOURCE_SHA`.
- `provenance`: `toolchain` (the `lean-toolchain` pin) and `doc_gen` (`<repository>@<rev>`).
- `modules`: every documented source path, declaration-free modules included (as `{}`), mapped to
  `{full_name: {kind, url, file, start, end, doc}}`. `kind` is doc-gen4's rendered kind
  (`theorem`, `def`, `abbrev`, `noncomputable instance`, ...), `url` the canonical page and
  fragment under the documentation base, `start`/`end` inclusive 1-based lines (both null when
  doc-gen4 has no range), and `doc` the raw docstring source text (empty when none).

Declarations are the ones doc-gen4 renders as declarations on module pages, as the legacy HTML
reader saw them: compiler-generated ones (`deriving` instances and their fields) are included,
constructors and structure fields (rendered inside their parent) are not.
`docs_facts_fixture/facts.json` is the uncompressed file for real doc-gen4 output of three small
modules; `scripts/test_docs_facts.py` keeps it current.

## Producer

`scripts/docs_facts.py export` runs in `api-docs.yml` right after doc-gen4 and reads only its
output: the module pages, `declarations/declaration-data.bmp` and the `api-docs.db` analysis
database. No Lean runs and no source is parsed. It refuses, and writes nothing, unless:

- the documented modules are exactly the `TauCeti/` Lean files at `SOURCE_SHA`;
- each page shows exactly the declarations the database marks for rendering (less constructors),
  each appears in the index at that page, ranges agree with the database (including whether there
  is one), and every source link names its module's database source URL;
- every module analyzed at an older commit (doc-gen4 analysis is incremental) is byte-identical
  at `SOURCE_SHA`.

The file is written beside `SOURCE_SHA`, so it is cached and deployed with the tree it describes,
including when a Pages run reuses an older tree. A failed export only leaves the file out of that
tree, with a warning; the documentation still deploys, readers fall back to the HTML pages, and
the next hourly `api-docs.yml` run exports again. Set the repository variable `DOCS_BASE_URL` to
change the documentation base used in `url` (default `https://taucetiproject.org/docs`).

# Declaration statements file

An audit of a roadmap section compares the section with the statements of the declarations
credited to it. `/docs/statements.json.gz` gives every declaration of the facts file its statement
as doc-gen4 printed it for the same build, so the comparison is against one documented commit.
`source_commit` pairs it with the facts file of the same build.

## Format

Gzipped UTF-8 JSON with sorted keys and no insignificant whitespace, like the facts file:

- `schema`: the string `tauceti-statements/v1`.
- `source_commit`: the documented commit, the same as `/docs/SOURCE_SHA`.
- `toolchain`: the `lean-toolchain` pin; `doc_gen` and `mathlib`: `<repository>@<rev>` of
  doc-gen4 and Mathlib in the docs project's Lake manifest.
- `declarations`: `{full_name: {module, kind, type, args, extends, sorried, statement_sha256}}`, for
  exactly the declarations of the facts file:
  - `module`: the module name (`TauCeti.Foo.Bar`).
  - `kind`: the rendered kind, as in the facts file.
  - `args`: the binders doc-gen4 shows before the colon, in order, each
    `{binder, implicit}`: `binder` is the binder's text (`(n : ℕ)`, `{x : X}`, `[Group G]`) and
    `implicit` is true for every binder that is not `( )` explicit.
  - `extends`: a structure's or class's parents as its header shows them after `extends`, in
    order (`["InnerFibration p"]`); `[]` for every other declaration and for a structure without
    parents.
  - `type`: the text after the colon. For a theorem this is the proposition, for a `def`,
    `instance` or `abbrev` the type, for a structure, class or inductive its sort. Nothing is
    unfolded: this is what the module page shows.
  - `sorried`: doc-gen4's flag that the declaration's own value contains `sorryAx`. It is set only
    for theorems, definitions and instances, and does not follow other declarations, including
    auxiliary lemmas a tactic proof generated.
  - `statement_sha256`: see below.

`args`, `extends` and `type` are the plain text of doc-gen4's rendered code, the pretty printer's output with
its line breaks and indentation, as the page shows it. Definition bodies, structure fields and
constructors are not part of a statement and are not in the file.

## `statement_sha256`

The hash of the normalised statement text, which a consumer recomputes from `args`, `extends` and
`type`:

1. Join `binder` of each argument in order, then, if `extends` is not empty, `extends` and the
   parents joined by `, `, then `:`, then `type`, separated by single spaces. A declaration without
   arguments or parents gives `: <type>`; a structure `S (p : P) extends A p, B : Prop` gives
   `(p : P) extends A p, B : Prop`.
2. Scan the text from left to right. A string literal (`"` to the next `"` not escaped by `\`,
   a raw line break and a `\`-newline gap included), a character literal (`'`, then one
   character other than `\` and `'` or one of Lean's escapes `\\ \" \' \n \r \t \xHH \uHHHH`,
   then `'`, where the opening `'` does not follow a character that can continue a Lean name, so
   a prime ending a name opens none: a character Python's `\w` matches, `'`, `!`, `?`, or one in
   U+0391–U+03FB, U+1D62–U+1D6A, U+1F00–U+1FFE, U+2080–U+209C, U+2100–U+214F, U+2C7C or
   U+1D49C–U+1D59F, the ranges Lean's `isLetterLike` and `isSubScriptAlnum` add) and an escaped identifier (`«` to the next `»`) are each kept
   as they are. Outside them, replace every line break (U+000A, with a U+000D before it if there
   is one) together with the spaces and tabs that follow it by one space. An opener with no
   closer after it is ordinary text. Then remove leading and trailing spaces. Nothing else is
   changed: a run of spaces on one line is kept, since it may be the content of a string
   literal, and no Unicode normalisation is applied.
3. Take the SHA-256 of the UTF-8 bytes, as 64 lowercase hexadecimal digits.

```python
LINE_BREAK = re.compile(
    r"""("(?:\\.|[^"\\])*"|(?<![\w'!?\u0391-\u03fb\u1d62-\u1d6a\u1f00-\u1ffe\u2080-\u209c\u2100-\u214f\u2c7c\U0001d49c-\U0001d59f])'(?:\\(?:[\\"'nrt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'|«[^»]*»)|\r?\n[ \t]*""",
    re.S)
parents = ["extends", ", ".join(extends)] if extends else []
text = " ".join([a["binder"] for a in args] + parents + [":", type])
text = LINE_BREAK.sub(lambda m: m.group(1) or " ", text).strip(" ")
hashlib.sha256(text.encode()).hexdigest()
```

The normalisation removes only line breaking, which depends on the printer's width. Lean prints a
line break in a string or character literal as `\n`, so a printed literal holds none; one that
does is content, and literals that differ give different hashes. Anything else
the printer changes changes the hash: a Lean or doc-gen4 bump that prints a statement differently
changes its hash without the statement having changed. Compare hashes between files with the
same `toolchain` and `doc_gen`, or treat a change across a bump as a prompt to look again.

## Not in v1

- Dependencies (`uses`): doc-gen4 records none. The only references in its database are the
  links in the printed statement, which name the constants the printer shows, not what a proof
  uses.
- Mathlib and core declarations: with `DOCGEN_LOCAL_MODULE_ROOTS` set, doc-gen4 analyzes only
  TauCeti's modules. Every other declaration has a name-only database row, which under
  `DOCGEN_LINK_HOVERS=table` carries the whole signature as one plain string, without arguments,
  `sorried` or a source commit.

## Producer

`scripts/docs_statements.py export` runs in `api-docs.yml` after the facts export, on the same doc
tree and database, and writes `statements.json.gz` beside `SOURCE_SHA`. It takes the declarations,
modules, kinds and module pages from the facts exporter's own collection, so every refusal above
applies. For each declaration it reads the `name_info.type`, `declaration_args.binder` and
`structure_parents.type` blobs, which are doc-gen4's `RenderedCode` serialized with leansqlite's
`ToBinary`, and takes their text. It also refuses, and writes nothing, unless each declaration's
type, each binder and its `extends` clause are equal to those of the signature on its module page,
which doc-gen4 renders from the same rows, once every run of ASCII whitespace outside string and
character literals and `«…»` identifiers is read as one space on both sides; and unless `implicit`
is true exactly for the binders that do not open with `(` and that the page marks implicit. The
literals are recognized as in the hash above. Failure is
handled as for the facts file: the tree is saved and deployed without the file, with a warning.
`docs_facts_fixture/statements.json` is the uncompressed file for the fixture;
`scripts/test_docs_statements.py` keeps it current.
