#!/usr/bin/env python3
"""Export the declaration statements file served at /docs/statements.json.gz.

An audit of a roadmap section compares the section with the statements of the declarations
credited to it, and has to know that those statements are the ones of one documented commit. This
file gives every declaration of `facts.json.gz` its statement as doc-gen4 printed it, from the same
build. See `docs-facts.md` beside this file for the format and for how `statement_sha256` is
computed.

`export` runs in api-docs.yml after the facts export, on the same doc-gen4 tree and database, and
writes `statements.json.gz` beside `SOURCE_SHA`. `check` validates a file.

Nothing here runs Lean. The declarations, their modules and kinds are exactly those the facts
exporter accepts (`docs_facts.collect`, with all its cross-checks); the statement of each is read
from doc-gen4's analysis database, where it is stored as serialized `RenderedCode`, and must agree
with the signature on the declaration's rendered page.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import html
import pathlib
import re
import sqlite3
import sys
import zlib

import docs_facts as facts
from docs_facts import FactsError, _require

SCHEMA = "tauceti-statements/v1"
STATEMENTS_NAME = "statements.json.gz"

# A string literal, a character literal (Lean's escapes) or an escaped identifier, which the hash
# and the page comparison both keep whole: whitespace inside one is content. A prime after a
# character that can continue a name opens no character literal: `\w`, `'`, `!`, `?` and the
# ranges Lean's `isLetterLike` and `isSubScriptAlnum` add (Init/Meta/Defs.lean), `℘` among them.
_LITERAL = r"""("(?:\\.|[^"\\])*"|(?<![\w'!?\u0391-\u03fb\u1d62-\u1d6a\u1f00-\u1ffe\u2080-\u209c\u2100-\u214f\u2c7c\U0001d49c-\U0001d59f])'(?:\\(?:[\\"'nrt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'|«[^»]*»)"""
# Any other line break with its indentation is layout. `statement_sha256` depends on this text:
# the format's consumers hold a copy of it.
_LINE_BREAK = re.compile(_LITERAL + r"|\r?\n[ \t]*", re.S)
# For the page comparison any other run of ASCII whitespace is layout, so a no-break space is
# content wherever it stands.
_LITERAL_OR_SPACE = re.compile(_LITERAL + r"|[ \t\r\n]+", re.S)
# A quoted attribute may hold `>`: doc-gen4 puts a binder's Lean type, `=>` included, in `title`.
_TAG = re.compile(r"""<(?:[^>"']|"[^"]*"|'[^']*')*>""")
_HEADER_RE = re.compile(r'<div class="decl_header">(.*?)<div class="decl_type">(.*?)</div>', re.S)
_EXTENDS = '<span class="decl_extends">'
_ARGS = '<span class="decl_args">'
_IMPLICIT = '<span class="impl_arg">'


# ----- statement text ------------------------------------------------------------------------


def statement_text(args, type_text, parents=()) -> str:
    """The normalised statement: binders, `extends` and the parents joined by `, ` if there are
    any, `:` and type, joined by spaces, each line break and the indentation after it replaced by
    one space, except inside a string or character literal or `«…»`. Spaces on a line are kept:
    they may be a string literal's."""
    extends = ["extends", ", ".join(parents)] if parents else []
    joined = " ".join([*(a["binder"] for a in args), *extends, ":", type_text])
    return _LINE_BREAK.sub(lambda m: m.group(1) or " ", joined).strip(" ")


def statement_sha256(args, type_text, parents=()) -> str:
    """The SHA-256 of the UTF-8 bytes of `statement_text(args, type_text, parents)`, as 64
    lowercase hexadecimal digits: the `statement_sha256` of the format."""
    return hashlib.sha256(statement_text(args, type_text, parents).encode("utf-8")).hexdigest()


# ----- doc-gen4's RenderedCode blobs ---------------------------------------------------------
#
# The encoding is leansqlite's `ToBinary` as instantiated by doc-gen4 (`DocGen4/RenderedCode.lean`):
# `TaggedText` is a byte 0 (text: String), 1 (tag: Tag, TaggedText) or 2 (append: Array); `Tag` a
# byte 0-8, where 2 carries a `Name` and 8 a `String`; `Name` a byte 0 (anonymous), 1 (str: Name,
# String) or 2 (num: Name, Nat); `String` a Nat byte length and UTF-8; `Array` a Nat count and its
# items; `Nat` little-endian base 128 with the high bit marking continuation.


class _Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def byte(self) -> int:
        _require(self.pos < len(self.data), "no more data")
        self.pos += 1
        return self.data[self.pos - 1]

    def nat(self) -> int:
        value = shift = 0
        while True:
            b = self.byte()
            value |= (b & 0x7F) << shift
            if b < 0x80:
                return value
            shift += 7

    def string(self) -> str:
        size = self.nat()
        end = self.pos + size
        _require(end <= len(self.data), "string runs past the end")
        try:
            text = self.data[self.pos:end].decode("utf-8")
        except UnicodeDecodeError as exc:
            raise FactsError(f"invalid UTF-8: {exc}") from exc
        self.pos = end
        return text

    def name(self):
        # Serialized outermost constructor first, so the payloads follow in reverse order.
        ctors = []
        while (b := self.byte()) != 0:
            _require(b in (1, 2), f"expected 0...2 for Name, got {b}")
            ctors.append(b)
        for b in reversed(ctors):
            self.string() if b == 1 else self.nat()

    def tag(self):
        b = self.byte()
        _require(b <= 8, f"expected 0...8 for Tag, got {b}")
        if b == 2:
            self.name()
        elif b == 8:
            self.string()


def plaintext(blob) -> str:
    """The text of a serialized `RenderedCode`, without its tags (doc-gen4's `plaintext`)."""
    _require(isinstance(blob, bytes), "not a blob")
    reader = _Reader(blob)
    out = []
    # Pre-order serialization: counting the values still to read keeps deep terms off the stack.
    pending = 1
    while pending:
        pending -= 1
        b = reader.byte()
        if b == 0:
            out.append(reader.string())
        elif b == 1:
            reader.tag()
            pending += 1
        elif b == 2:
            pending += reader.nat()
        else:
            raise FactsError(f"expected 0...2 for TaggedText, got {b}")
    _require(reader.pos == len(blob), f"{len(blob) - reader.pos} bytes were not read")
    return "".join(out)


# ----- export --------------------------------------------------------------------------------


def _decode(blob, what):
    try:
        return plaintext(blob)
    except FactsError as exc:
        raise FactsError(f"database: {what} is undecodable: {exc}") from exc


def _db_signatures(db_path, wanted):
    """`{(module, name): (type, sorried, args, parents)}` for the rendered declarations in `wanted`."""
    db = sqlite3.connect(f"file:{pathlib.Path(db_path).resolve()}?mode=ro", uri=True)
    try:
        rows: dict[tuple[str, str], tuple] = {}
        positions: dict[tuple[str, int], tuple[str, str]] = {}
        for module, position, name, type_blob, sorried in db.execute(
                "SELECT module_name, position, name, type, sorried FROM name_info WHERE render = 1"):
            if (module, name) not in wanted:
                continue
            _require((module, name) not in rows, f"database: {name} is recorded twice in {module}")
            _require(sorried in (0, 1), f"database: {name} has sorried = {sorried!r}")
            rows[(module, name)] = (_decode(type_blob, f"type of {name}"), bool(sorried), [], [])
            positions[(module, position)] = (module, name)
        for module, position, sequence, binder, implicit in db.execute(
                "SELECT module_name, position, sequence, binder, is_implicit FROM declaration_args"
                " ORDER BY module_name, position, sequence"):
            key = positions.get((module, position))
            if key is None:
                continue
            args = rows[key][2]
            _require(sequence == len(args) and implicit in (0, 1),
                     f"database: arguments of {key[1]} are not a sequence from 0")
            args.append({"binder": _decode(binder, f"argument {sequence} of {key[1]}"),
                         "implicit": bool(implicit)})
        for module, position, sequence, parent in db.execute(
                "SELECT module_name, position, sequence, type FROM structure_parents"
                " ORDER BY module_name, position, sequence"):
            key = positions.get((module, position))
            if key is None:
                continue
            parents = rows[key][3]
            _require(sequence == len(parents), f"database: parents of {key[1]} are not a sequence from 0")
            parents.append(_decode(parent, f"parent {sequence} of {key[1]}"))
    except sqlite3.Error as exc:
        raise FactsError(f"{db_path}: unreadable doc-gen4 database: {exc}") from exc
    finally:
        db.close()
    return rows


def _layout(text: str) -> str:
    """`text` with each run of ASCII whitespace outside a string or character literal or `«…»` as
    one space, and none at either end. Two texts agree when they are equal after that; a run is
    never removed, so text joined or split at a run does not agree."""
    return _LITERAL_OR_SPACE.sub(lambda m: m.group(1) or " ", text).strip(" ")


def _shown(fragment: str) -> str:
    """The text of an HTML fragment, laid out as by `_layout`."""
    return _layout(html.unescape(_TAG.sub("", fragment)))


def _explicit(binder: str) -> bool:
    """Whether a binder is `( )` explicit, which is all doc-gen4's `is_implicit` records."""
    return binder.lstrip().startswith("(")


def _page_signatures(segments, page: str) -> dict[str, tuple[str, list, str | None, str]]:
    """`{name: (kind and name, [(binder, implicit)], extends clause or None, type)}` as a module
    page shows them, from its `_page_segments`. doc-gen4 puts each binder in its own `decl_args`
    span, inside an `impl_arg` span when it is implicit, then a structure's `extends` and its
    parents, then a `decl_args` of `:` (DocGen4/Output/Module.lean `docInfoHeader`)."""
    out = {}
    for name, segment in segments:
        header = _HEADER_RE.search(segment)
        _require(header is not None, f"{page}: declaration {name} has no signature; unrecognized markup")
        head, marked, parents = header.group(1).partition(_EXTENDS)
        parts = head.split(_ARGS)
        args = [(_shown(part), before.rstrip().endswith(_IMPLICIT)) for before, part in zip(parts, parts[1:])]
        extends = None
        if marked:
            clause = parents.split(_ARGS)
            _require(len(clause) == 2 and _shown(clause[1]) == ":",
                     f"{page}: declaration {name} has no signature; unrecognized markup")
            extends = _shown(clause[0])
        else:
            _require(bool(args) and args[-1] == (":", False),
                     f"{page}: declaration {name} has no signature; unrecognized markup")
            args.pop()
        out[name] = (_shown(parts[0]), args, extends, _shown(header.group(2)))
    return out


def collect(doc_dir, db_path, repo, root, source_commit):
    """The statements payload for one doc-gen4 tree, without provenance.

    Covers exactly the declarations `docs_facts.collect` accepts for the same tree, and refuses
    whatever that refuses. Raises FactsError if a statement cannot be decoded or disagrees with
    the declaration's page.
    """
    pages = {}

    def visit(module, path, page, segments):
        pages[path] = (module, page, _page_signatures(segments, page))

    documented = facts.collect(doc_dir, db_path, repo, root, source_commit, visit=visit)
    signatures = _db_signatures(db_path, {(module, name) for module, _, shown in pages.values()
                                          for name in shown})
    declarations = {}
    for path, decls in documented["modules"].items():
        module, page, shown = pages[path]
        for name, info in decls.items():
            _require((module, name) in signatures, f"database: {name} is not rendered in {module}")
            type_text, sorried, args, parents = signatures[(module, name)]
            head, shown_args, shown_extends, shown_type = shown[name]
            # The page is rendered from the same database, so a decoding error shows up here. Its
            # markup lays the signature out differently; the database holds plain text, where `<$>`
            # is an operator and `&lt;` is itself.
            _require(shown_type == _layout(type_text), f"{page}: type of {name} differs from the database")
            _require(head == _layout(info["kind"] + " " + name)
                     and shown_args == [(_layout(a["binder"]), a["implicit"]) for a in args],
                     f"{page}: arguments of {name} differ from the database")
            _require(shown_extends == (_layout("extends " + ", ".join(parents)) if parents else None),
                     f"{page}: parents of {name} differ from the database")
            _require(all(a["implicit"] != _explicit(a["binder"]) for a in args),
                     f"database: an argument of {name} is marked implicit against its binder")
            declarations[name] = {
                "module": module,
                "kind": info["kind"],
                "type": type_text,
                "args": args,
                "extends": parents,
                "sorried": sorried,
                "statement_sha256": statement_sha256(args, type_text, parents),
            }
    return {"schema": SCHEMA, "source_commit": documented["source_commit"], "declarations": declarations}


_TOOLCHAIN = re.compile(r"\S+")
_PACKAGE = re.compile(r"\S+@[0-9a-f]{40}")


def _filled(value) -> bool:
    return isinstance(value, str) and value.strip() != ""


def validate(packed: bytes) -> dict:
    """Check a statements file's structure and hashes; return the payload."""
    try:
        raw = gzip.decompress(packed)
    except (OSError, EOFError, zlib.error) as exc:
        raise FactsError(f"statements: invalid gzip: {exc}") from exc
    data = facts._strict_json(raw, "statements")
    _require(data.get("schema") == SCHEMA, "statements: unsupported schema")
    _require(isinstance(data.get("source_commit"), str)
             and facts._SHA40.fullmatch(data["source_commit"]) is not None,
             "statements: invalid source commit")
    _require(isinstance(data.get("toolchain"), str) and _TOOLCHAIN.fullmatch(data["toolchain"]) is not None
             and all(isinstance(data.get(k), str) and _PACKAGE.fullmatch(data[k]) is not None
                     for k in ("doc_gen", "mathlib")),
             "statements: missing or invalid toolchain/doc-gen/mathlib provenance")
    declarations = data.get("declarations")
    _require(isinstance(declarations, dict) and declarations, "statements: no declarations")
    for name, info in declarations.items():
        _require(name and isinstance(info, dict), f"statements: invalid declaration {name!r}")
        _require(set(info) == {"module", "kind", "type", "args", "extends", "sorried", "statement_sha256"},
                 f"statements: unexpected fields for {name}")
        _require(_filled(info["module"]) and _filled(info["kind"]) and _filled(info["type"])
                 and type(info["sorried"]) is bool,
                 f"statements: invalid module/kind/type/sorried for {name}")
        args = info["args"]
        _require(isinstance(args, list) and all(
            isinstance(a, dict) and set(a) == {"binder", "implicit"} and _filled(a["binder"])
            and type(a["implicit"]) is bool and a["implicit"] != _explicit(a["binder"]) for a in args),
            f"statements: invalid args for {name}")
        parents = info["extends"]
        _require(isinstance(parents, list) and all(_filled(p) for p in parents),
                 f"statements: invalid extends for {name}")
        try:
            digest = statement_sha256(args, info["type"], parents)
        except UnicodeEncodeError as exc:
            raise FactsError(f"statements: the statement of {name} is not valid Unicode: {exc}") from exc
        _require(info["statement_sha256"] == digest,
                 f"statements: statement_sha256 does not match the statement of {name}")
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    exp = sub.add_parser("export", help="write statements.json.gz from a doc-gen4 tree")
    exp.add_argument("--doc-dir", required=True)
    exp.add_argument("--db", required=True)
    exp.add_argument("--repo", required=True)
    exp.add_argument("--root", default="TauCeti")
    exp.add_argument("--toolchain-file", required=True)
    exp.add_argument("--docs-manifest", required=True, help="the docs project's lake-manifest.json")
    exp.add_argument("--out", help=f"default: <doc-dir>/{STATEMENTS_NAME}")
    chk = sub.add_parser("check", help="validate a statements file")
    chk.add_argument("file")
    args = parser.parse_args(argv)
    try:
        if args.command == "export":
            doc_dir = pathlib.Path(args.doc_dir)
            payload = collect(doc_dir, args.db, args.repo, args.root, facts.read_source_commit(doc_dir))
            payload["toolchain"] = pathlib.Path(args.toolchain_file).read_text().strip()
            payload["doc_gen"] = facts.package_provenance(args.docs_manifest)
            payload["mathlib"] = facts.package_provenance(args.docs_manifest, "mathlib")
            packed = facts.pack(payload)
            validate(packed)
            facts.write_once(args.out or doc_dir / STATEMENTS_NAME, packed)
            print(f"exported statements for {payload['source_commit']}: "
                  f"{len(payload['declarations'])} declarations, {len(packed)} bytes compressed")
        else:
            data = validate(pathlib.Path(args.file).read_bytes())
            print(f"valid statements for {data['source_commit']}")
    except FactsError as exc:
        print(f"::error title=Declaration statements::{exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
