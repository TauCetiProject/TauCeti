#!/usr/bin/env python3
"""Tests for scripts/docs_statements.py, the declaration statements producer.

Run with: python3 scripts/test_docs_statements.py
Regenerate the published fixture with: python3 scripts/test_docs_statements.py --regenerate

The doc tree and database are the facts fixture (`docs_facts_fixture/`), whose recorded database has
its type blobs emptied. `SIGNATURES` puts statements back: each is a `RenderedCode` tree whose text
is the signature on the fixture's real module page, serialized here as doc-gen4 does at the pinned
revision. The blobs are therefore constructed, not recorded; see the fixture README.
"""

import contextlib
import gzip
import hashlib
import html
import io
import json
import pathlib
import re
import sqlite3
import sys
import tempfile
import unittest

# Read before importing test_docs_facts, which removes the flag from sys.argv.
REGENERATE = "--regenerate" in sys.argv
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import docs_facts as facts  # noqa: E402
import docs_statements as statements  # noqa: E402
from test_docs_facts import FIXTURE, Workspace  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.37.0-rc1"
DOC_GEN = "https://github.com/kim-em/doc-gen4@d6c7f3c374c8d0e125791f7998652d8cb87eefca"
MATHLIB = "https://github.com/leanprover-community/mathlib4@31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
PROVENANCE = {"toolchain": TOOLCHAIN, "doc_gen": DOC_GEN, "mathlib": MATHLIB}


# ----- doc-gen4's `ToBinary RenderedCode`, for building blobs ---------------------------------


def _nat(n):
    out = bytearray()
    while n >= 0x80:
        out.append((n & 0x7F) | 0x80)
        n >>= 7
    out.append(n)
    return bytes(out)


def _string(s):
    data = s.encode("utf-8")
    return _nat(len(data)) + data


def _name_bytes(parts):
    return b"\x01" * len(parts) + b"\x00" + b"".join(_string(p) for p in parts)


def T(s):
    return b"\x00" + _string(s)


def A(*xs):
    return b"\x02" + _nat(len(xs)) + b"".join(T(x) if isinstance(x, str) else x for x in xs)


def C(name, inner):
    return b"\x01\x02" + _name_bytes(name.split(".")) + (T(inner) if isinstance(inner, str) else inner)


def O(inner):
    return b"\x01\x07" + (T(inner) if isinstance(inner, str) else inner)


def V(type_, inner):
    return b"\x01\x08" + _string(type_) + (T(inner) if isinstance(inner, str) else inner)


def SORT(inner):
    return b"\x01\x04" + T(inner)


# Each statement as on the fixture's module pages: `(type blob, [(binder blob, implicit)])`.
SIGNATURES = {
    ("Demo.A", "Demo.alpha"): (C("True", "True"), []),
    ("Demo.A", "Demo.Point"): (SORT("Type"), []),
    ("Demo.A", "Demo.instReprPoint.repr"): (
        O(A(C("Demo.Point", "Point"), " → ", O(A(C("Nat", "Nat"), " → ", C("Std.Format", "Std.Format"))))), []),
    ("Demo.A", "Demo.instReprPoint"): (O(A(C("Repr", "Repr"), " ", C("Demo.Point", "Point"))), []),
    ("Demo.A", "Demo.instDecidableEqPoint.decEq"): (
        O(A(C("Decidable", "Decidable"), " (", O("x✝"), " ", C("Eq", "="), " ", O("x✝¹"), ")")),
        [(A("(", O("x✝ "), O("x✝¹"), " : ", C("Demo.Point", "Point"), ")"), False)]),
    ("Demo.A", "Demo.instDecidableEqPoint"): (
        O(A(C("DecidableEq", "DecidableEq"), " ", C("Demo.Point", "Point"))), []),
    ("Demo.A", "Demo.Colour"): (SORT("Type"), []),
    ("Demo.A", "Demo.instInhabitedColour"): (
        O(A(C("Inhabited", "Inhabited"), " ", C("Demo.Colour", "Colour"))), []),
    ("Demo.A", "Demo.instInhabitedPoint"): (
        O(A(C("Inhabited", "Inhabited"), " ", C("Demo.Point", "Point"))), []),
    ("Demo.A", "Demo.undocumented"): (
        C("Nat", "Nat"), [(A("(", O("n"), " : ", C("Nat", "Nat"), ")"), False)]),
    ("Demo.A", "Demo.Shiny"): (SORT("Type"), [(A("(", O("α"), " : ", SORT("Type"), ")"), False)]),
    ("Demo.A", "Demo.Short"): (SORT("Type"), []),
    ("Demo.A", "Demo.secret"): (C("Nat", "Nat"), []),
    ("Demo.A", "Demo.demoAxiom"): (A(O("1"), " ", C("Eq", "="), " ", O("1")), []),
    ("Demo.Sub.B", "Demo.Sub.beta"): (C("True", "True"), []),
    ("Demo.Sub.B", "Demo.Sub.gamma"): (
        A(V("Nat", "n"), " ", C("HAdd.hAdd", "+"), " ", O("0"), " ", C("Eq", "="), " ", V("Nat", "n")),
        [(A("(", V("Nat", "n"), " : ", C("Nat", "Nat"), ")"), False)]),
}

# doc-gen4's `declaration_args` and `structure_parents` tables (DocGen4/DB/Schema.lean), which the
# facts fixture omits. No fixture structure has a parent; tests add one.
ARGS_DDL = """CREATE TABLE declaration_args (
  module_name TEXT NOT NULL,
  position INTEGER NOT NULL,
  sequence INTEGER NOT NULL,
  binder BLOB NOT NULL,
  is_implicit INTEGER NOT NULL,
  PRIMARY KEY (module_name, position, sequence)
);
CREATE TABLE structure_parents (
  module_name TEXT NOT NULL,
  position INTEGER NOT NULL,
  sequence INTEGER NOT NULL,
  projection_fn TEXT NOT NULL,
  type BLOB NOT NULL,
  PRIMARY KEY (module_name, position, sequence)
);"""


class StatementsWorkspace(Workspace):
    def docs(self, source_commit=None):
        doc, db = super().docs(source_commit)
        conn = sqlite3.connect(db)
        conn.executescript(ARGS_DDL)
        for (module, name), (type_blob, args) in SIGNATURES.items():
            (position,) = conn.execute("SELECT position FROM name_info WHERE module_name = ? AND name = ?",
                                       (module, name)).fetchone()
            conn.execute("UPDATE name_info SET type = ? WHERE module_name = ? AND position = ?",
                         (type_blob, module, position))
            for sequence, (binder, implicit) in enumerate(args):
                conn.execute("INSERT INTO declaration_args VALUES (?, ?, ?, ?, ?)",
                             (module, position, sequence, binder, int(implicit)))
        conn.commit()
        conn.close()
        return doc, db

    def statements(self, source_commit=None):
        doc, db = self.docs(source_commit)
        return statements.collect(doc, db, self.repo, "Demo", source_commit or self.analyzed)


def _sql(db, query, *params):
    conn = sqlite3.connect(db)
    conn.execute(query, params)
    conn.commit()
    conn.close()


class DecodingTests(unittest.TestCase):
    def test_hand_encoded_blob(self):
        # append #[tag (const `Nat.succ) (text "succ"), text " é"], byte by byte.
        blob = bytes([2, 2,                      # append, 2 items
                      1, 2,                      # tag, Tag.const
                      1, 1, 0,                   # Name.str (Name.str .anonymous _) _
                      3, *b"Nat", 4, *b"succ",   # innermost component first
                      0, 4, *b"succ",            # text "succ"
                      0, 3, 0x20, 0xC3, 0xA9])   # text " é" (3 UTF-8 bytes)
        self.assertEqual(statements.plaintext(blob), "succ é")
        self.assertEqual(blob, A(C("Nat.succ", "succ"), " é"))

    def test_multibyte_lengths_and_deep_nesting(self):
        long = "x" * 300
        self.assertEqual(statements.plaintext(T(long)), long)
        deep = T("core")
        for _ in range(5000):
            deep = O(deep)
        self.assertEqual(statements.plaintext(deep), "core")
        numbered = b"\x01\x02" + b"\x02\x01\x00" + _string("foo") + _nat(130) + T("foo.130")
        self.assertEqual(statements.plaintext(numbered), "foo.130")

    def test_malformed_blobs_are_refused(self):
        for blob, message in [(b"", "no more data"), (T("ab")[:-1], "past the end"),
                              (T("a") + b"\x00", "not read"), (b"\x03", "TaggedText"),
                              (b"\x01\x09" + T("a"), "Tag"), (b"\x00\x01\xff", "UTF-8"),
                              (b"\x01\x02\x03", "Name")]:
            with self.subTest(blob=blob):
                with self.assertRaisesRegex(facts.FactsError, message):
                    statements.plaintext(blob)
        with self.assertRaisesRegex(facts.FactsError, "not a blob"):
            statements.plaintext("text")


class StatementTextTests(unittest.TestCase):
    def test_parents_are_part_of_the_statement(self):
        self.assertEqual(statements.statement_text([], "Type", ["Base", "Inhabited\n    α"]),
                         "extends Base, Inhabited α : Type")
        self.assertEqual(statements.statement_text([{"binder": "(α : Type)", "implicit": False}], "Type", ["B α"]),
                         "(α : Type) extends B α : Type")
        # a declaration without parents hashes as before parents were exported
        self.assertEqual(statements.statement_sha256([], "True", []), hashlib.sha256(b": True").hexdigest())
        self.assertNotEqual(statements.statement_sha256([], "Type", ["Base"]),
                            statements.statement_sha256([], "Type", ["Other"]))
        self.assertNotEqual(statements.statement_sha256([], "Type", ["A", "B"]),
                            statements.statement_sha256([], "Type", ["B", "A"]))

    def test_normalisation_and_hash(self):
        args = [{"binder": "(n : Nat)", "implicit": False}, {"binder": "{m\n    : Nat}", "implicit": True}]
        self.assertEqual(statements.statement_text(args, "n +\n    0 =\r\n  m "), "(n : Nat) {m : Nat} : n + 0 = m")
        self.assertEqual(statements.statement_text([], "True"), ": True")
        self.assertEqual(statements.statement_sha256([], "True"),
                         hashlib.sha256(b": True").hexdigest())
        # Spaces on one line may be a string literal's, so they are part of the statement.
        self.assertNotEqual(statements.statement_sha256([], 's = "a  b"'),
                            statements.statement_sha256([], 's = "a b"'))
        # a line break inside an escaped identifier is part of the name
        self.assertEqual(statements.statement_text([], "«a\n b» =\n  «a b»"), ": «a\n b» = «a b»")
        self.assertEqual(statements.statement_text([], "a b"), ": a b")

    def test_hash_reads_literals_and_escaped_identifiers_as_units(self):
        # docs-facts.md and the consumers of the statements file hold this text verbatim.
        self.assertEqual(
            statements._LINE_BREAK.pattern,
            r"""("(?:\\.|[^"\\])*"|(?<![\w'!?\u0391-\u03fb\u1d62-\u1d6a\u1f00-\u1ffe\u2080-\u209c\u2100-\u214f\u2c7c\U0001d49c-\U0001d59f])'(?:\\(?:[\\"'nrt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'|«[^»]*»)|\r?\n[ \t]*""")
        self.assertTrue(statements._LINE_BREAK.flags & re.S)
        text, sha = statements.statement_text, statements.statement_sha256
        self.assertEqual(sha([], "'«' = '«' ∧ True ∧ '»' = '»'"),
                         sha([], "'«' = '«' ∧\n  True ∧ '»' = '»'"))
        self.assertNotEqual(sha([], "'«' = '«' ∧ True"), sha([], "'«' = '»' ∧ True"))
        self.assertEqual(text([], 's = "«" ∧\n  t = "»"'), ': s = "«" ∧ t = "»"')
        self.assertEqual(text([], "«a\"b» =\n  «c\"d»"), ': «a"b» = «c"d»')
        self.assertEqual(text([], "«a'b» =\n  «c'd»"), ": «a'b» = «c'd»")
        for escape in ["\\'", "\\\\", '\\"', "\\n", "\\t", "\\x41", "\\u00AB", '"', "«"]:
            self.assertEqual(text([], f"'{escape}' =\n  «x»"), f": '{escape}' = «x»")
        self.assertEqual(text([], "f' a' b' =\n  g'' x!' y?'"), ": f' a' b' = g'' x!' y?'")
        # Lean's names also continue through its letter-like symbols and subscripts
        for name in ["f℘'", "x₁'", "𝒜'", "aₙ'"]:
            spaced = name + """ '"' "a\n  b" """
            self.assertEqual(text([], spaced), ": " + spaced.strip())
        self.assertEqual(text([], "f' «a' =\n  b»"), ": f' «a' =\n  b»")
        # Lean prints a line break in a string as `\n`; a raw one is content.
        self.assertEqual(text([], 's = "a\n  b"'), ': s = "a\n  b"')
        self.assertNotEqual(sha([], 's = "a\n  b"'), sha([], 's = "a b"'))
        self.assertEqual(text([], 's = "a\\\n  b" ∧\n t'), ': s = "a\\\n  b" ∧ t')
        self.assertEqual(text([], 's = "\\"«" ∧\n t = "»"'), ': s = "\\"«" ∧ t = "»"')
        # an opener without a closer is ordinary text
        for odd in ['a " b =\n  c', "a « b =\n  c", "a ' b =\n  c", "'\\q' =\n  c"]:
            self.assertEqual(text([], odd), ": " + odd.replace("\n  ", " "))

    def test_page_comparison_keeps_tokens_and_literal_whitespace(self):
        self.assertEqual(statements._layout(' f  x =\n  "a  b" ∧ c = \'"\' ∧ d  = "\\" e"'),
                         'f x = "a  b" ∧ c = \'"\' ∧ d = "\\" e"')
        self.assertNotEqual(statements._layout('s = "a  b"'), statements._layout('s = "a b"'))
        self.assertNotEqual(statements._layout("f x"), statements._layout("fx"))
        self.assertNotEqual(statements._layout("«a  b»"), statements._layout("«a b»"))
        # a character literal's content, a no-break space included, is not layout
        self.assertNotEqual(statements._layout("'\u00a0' = '\u00a0'"), statements._layout("' ' = '\u00a0'"))
        self.assertNotEqual(statements._layout("c = ' '"), statements._layout("c = '\t'"))
        self.assertEqual(statements._layout("f'  x' =\n '\\u{a0}'"), "f' x' = '\\u{a0}'")
        self.assertNotEqual(statements._layout("a\u00a0b"), statements._layout("a b"))
        # a prime ending a name, `!` or `?` included, opens no character literal
        for name in ["f'", "f!'", "f?'", "f℘'", "x₁'", "𝒜'"]:
            spaced = name + """ '"' "a  b" = True"""
            self.assertNotEqual(statements._layout(spaced), statements._layout(spaced.replace("a  b", "a b")))
        # only ASCII whitespace is layout at either end too
        self.assertNotEqual(statements._layout("\u00a0x"), statements._layout("x"))
        self.assertEqual(statements._layout("«a  b»  =\n «c»"), "«a  b» = «c»")


class ExportTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.ws = StatementsWorkspace(pathlib.Path(self.tmp.name))

    def tearDown(self):
        self.tmp.cleanup()

    def test_covers_exactly_the_facts_declarations(self):
        data = self.ws.statements()
        documented = self.ws.collect()["modules"]
        self.assertEqual(data["source_commit"], self.ws.analyzed)
        self.assertEqual(sorted(data["declarations"]),
                         sorted(name for decls in documented.values() for name in decls))
        for path, decls in documented.items():
            for name, info in decls.items():
                self.assertEqual(data["declarations"][name]["kind"], info["kind"])
                self.assertEqual(data["declarations"][name]["module"], path[:-5].replace("/", "."))

    def test_statements_as_on_the_pages(self):
        decls = self.ws.statements()["declarations"]
        gamma = decls["Demo.Sub.gamma"]
        self.assertEqual(gamma["type"], "n + 0 = n")
        self.assertEqual(gamma["args"], [{"binder": "(n : Nat)", "implicit": False}])
        self.assertFalse(gamma["sorried"])
        self.assertEqual(gamma["statement_sha256"], hashlib.sha256(b"(n : Nat) : n + 0 = n").hexdigest())
        self.assertEqual(decls["Demo.instDecidableEqPoint.decEq"]["args"][0]["binder"], "(x✝ x✝¹ : Point)")
        self.assertEqual(decls["Demo.instReprPoint.repr"]["type"], "Point → Nat → Std.Format")
        self.assertEqual(decls["Demo.Short"]["kind"], "abbrev")
        self.assertEqual(decls["Demo.Point"]["args"], [])

    def _with_parents(self, database, shown):
        """Collect after giving `Demo.Point` the parent blobs `database` and the page the parents
        `shown`, rendered as doc-gen4 renders them."""
        doc, db = self.ws.docs()
        conn = sqlite3.connect(db)
        (position,) = conn.execute("SELECT position FROM name_info WHERE name = 'Demo.Point'").fetchone()
        for sequence, blob in enumerate(database):
            conn.execute("INSERT INTO structure_parents VALUES ('Demo.A', ?, ?, ?, ?)",
                         (position, sequence, f"Demo.Point.to{sequence}", blob))
        conn.commit()
        conn.close()
        page = doc / "Demo" / "A.html"
        text = page.read_text()
        at = text.index('<span class="decl_args"> :</span>', text.index('<div class="decl" id="Demo.Point">'))
        if shown:
            rendered = ", ".join(f'<span id="Demo.Point.to{i}"><a href="#">{html.escape(p, quote=False)}</a></span>'
                                 for i, p in enumerate(shown))
            text = text[:at] + '<span class="decl_extends">extends</span> ' + rendered + text[at:]
        page.write_text(text)
        return statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)["declarations"]["Demo.Point"]

    def test_parents_on_a_structure_header_are_exported(self):
        point = self._with_parents([C("Demo.Base", "Base"), A(C("Inhabited", "Inhabited"), " ", O("α"))],
                                   ["Base", "Inhabited α"])
        self.assertEqual((point["args"], point["extends"], point["type"]), ([], ["Base", "Inhabited α"], "Type"))
        self.assertEqual(point["statement_sha256"],
                         hashlib.sha256("extends Base, Inhabited α : Type".encode()).hexdigest())
        self.assertEqual(self.ws.statements()["declarations"]["Demo.Point"]["extends"], [])

    def test_parents_disagreeing_with_the_page_are_refused(self):
        for database, shown in [([C("Demo.Base", "Base")], []), ([], ["Base"]),
                                ([C("Demo.Base", "Base")], ["Other"]),
                                ([T("A"), T("B")], ["B", "A"])]:
            with self.subTest(database=database, shown=shown):
                with self.assertRaisesRegex(facts.FactsError, "parents of Demo.Point differ"):
                    self._with_parents(database, shown)

    def test_sorried_and_implicit_flags_come_from_the_database(self):
        doc, db = self.ws.docs()
        _sql(db, "UPDATE name_info SET sorried = 1 WHERE name = 'Demo.Sub.gamma'")
        _sql(db, "UPDATE declaration_args SET is_implicit = 1, binder = ? WHERE module_name = 'Demo.Sub.B'",
             T("{n : Nat}"))
        page = doc / "Demo" / "Sub" / "B.html"
        text = page.read_text()
        start = text.index('<span class="decl_args">', text.index('id="Demo.Sub.gamma"'))
        end = text.index('<span class="decl_args"> :</span>', start)
        page.write_text(text[:start] + '<span class="impl_arg"><span class="decl_args"><span class="fn">{n : Nat}'
                        '</span></span> </span>' + text[end:])
        gamma = statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)["declarations"]["Demo.Sub.gamma"]
        self.assertTrue(gamma["sorried"])
        self.assertEqual(gamma["args"], [{"binder": "{n : Nat}", "implicit": True}])

    def test_operators_and_entities_in_a_statement_are_text(self):
        doc, db = self.ws.docs()
        plain = "f <$> x = g <*> y ∧ s = \"&lt;\""
        _sql(db, "UPDATE name_info SET type = ? WHERE name = 'Demo.Sub.gamma'", T(plain))
        page = doc / "Demo" / "Sub" / "B.html"
        text = page.read_text()
        start = text.index('<div class="decl_type">', text.index('id="Demo.Sub.gamma"'))
        end = text.index("</div>", start)
        text = text[:start] + '<div class="decl_type">' + html.escape(plain, quote=False) + text[end:]
        binder = "(h : f <$> x = \"&amp;\")"
        _sql(db, "UPDATE declaration_args SET binder = ? WHERE module_name = 'Demo.Sub.B'", T(binder))
        start = text.index('<span class="decl_args">', text.index('id="Demo.Sub.gamma"'))
        end = text.index('<span class="decl_args"> :</span>', start)
        page.write_text(text[:start] + '<span class="decl_args">' + html.escape(binder, quote=False)
                        + "</span>" + text[end:])
        gamma = statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)["declarations"]["Demo.Sub.gamma"]
        self.assertEqual(gamma["type"], plain)
        self.assertEqual([a["binder"] for a in gamma["args"]], [binder])

    def test_greater_than_in_a_page_attribute_is_not_text(self):
        doc, db = self.ws.docs()
        page = doc / "Demo" / "Sub" / "B.html"
        text = page.read_text()
        start = text.index('<span class="decl_args">', text.index('id="Demo.Sub.gamma"'))
        end = text.index('<span class="decl_args"> :</span>', start)
        shown = '<span class="fn" title="i ∈ t.bind fun p => {p.1}">n</span>'
        page.write_text(text[:start] + f'<span class="decl_args">({shown} : Nat)</span>' + text[end:])
        gamma = statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)["declarations"]["Demo.Sub.gamma"]
        self.assertEqual(gamma["args"], [{"binder": "(n : Nat)", "implicit": False}])

    def test_literal_contents_are_compared_with_the_page(self):
        def collect(database_type, page_type):
            doc, db = self.ws.docs()
            _sql(db, "UPDATE name_info SET type = ? WHERE name = 'Demo.Sub.gamma'", T(database_type))
            page = doc / "Demo" / "Sub" / "B.html"
            text = page.read_text()
            start = text.index('<div class="decl_type">', text.index('id="Demo.Sub.gamma"'))
            end = text.index("</div>", start)
            page.write_text(text[:start] + '<div class="decl_type">' + html.escape(page_type, quote=False)
                            + text[end:])
            return statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)
        cases = ["'\u00a0' = '\u00a0'", """f!' '"' "a  b" = True""", """f?' '"' "a  b" = True""",
                 """f℘' '"' "a  b" = True""", """x₁' '"' "a  b" = True"""]
        for database_type in cases:
            with self.subTest(database_type=database_type):
                gamma = collect(database_type, database_type)["declarations"]["Demo.Sub.gamma"]
                self.assertEqual(gamma["type"], database_type)
        for database_type, page_type in [(cases[0], "' ' = '\u00a0'"),
                                          *((c, c.replace("a  b", "a b")) for c in cases[1:])]:
            with self.subTest(database_type=database_type, page_type=page_type):
                with self.assertRaisesRegex(facts.FactsError, "type of Demo.Sub.gamma differs"):
                    collect(database_type, page_type)

    def test_database_disagreeing_with_the_page_is_refused(self):
        cases = [
            ("UPDATE name_info SET type = ? WHERE name = 'Demo.Sub.gamma'", (A(O("n"), " = ", O("n")),),
             "type of Demo.Sub.gamma differs"),
            ("UPDATE declaration_args SET binder = ? WHERE module_name = 'Demo.Sub.B'", (T("(m : Nat)"),),
             "arguments of Demo.Sub.gamma differ"),
            # layout aside, the page shows the database's tokens: none joined, none split
            ("UPDATE declaration_args SET binder = ? WHERE module_name = 'Demo.Sub.B'", (T("(n :Nat)"),),
             "arguments of Demo.Sub.gamma differ"),
            ("UPDATE declaration_args SET is_implicit = 1 WHERE module_name = 'Demo.Sub.B'", (),
             "arguments of Demo.Sub.gamma differ"),
            ("DELETE FROM declaration_args WHERE module_name = 'Demo.A'", (),
             "arguments of Demo.instDecidableEqPoint.decEq differ"),
            ("UPDATE declaration_args SET sequence = 1 WHERE module_name = 'Demo.Sub.B'", (),
             "not a sequence"),
            ("UPDATE name_info SET type = X'' WHERE name = 'Demo.alpha'", (), "Demo.alpha .*undecodable"),
            ("UPDATE name_info SET sorried = 2 WHERE name = 'Demo.alpha'", (), "sorried"),
            (("INSERT INTO structure_parents SELECT module_name, position, 1, 'x', ? FROM name_info"
              " WHERE name = 'Demo.Point'"), (T("Base"),), "parents of Demo.Point are not a sequence"),
        ]
        for query, params, message in cases:
            with self.subTest(message=message):
                doc, db = self.ws.docs()
                _sql(db, query, *params)
                with self.assertRaisesRegex(facts.FactsError, message):
                    statements.collect(doc, db, self.ws.repo, "Demo", self.ws.analyzed)

    def test_refusals_of_the_facts_export_apply(self):
        self.ws.write("Demo/Sub/B.lean", "module\n")
        later = self.ws.commit("edit")
        with self.assertRaisesRegex(facts.FactsError, "Demo/Sub/B.lean was analyzed at"):
            self.ws.statements(later)

    def test_cli_writes_the_file_into_the_tree_once(self):
        doc, db = self.ws.docs()
        toolchain = self.ws.root / "lean-toolchain"
        toolchain.write_text(TOOLCHAIN + "\n")
        manifest = self.ws.root / "lake-manifest.json"
        manifest.write_text(json.dumps({"packages": [
            {"name": "mathlib", "url": MATHLIB.split("@")[0], "rev": MATHLIB.split("@")[1]},
            {"name": "«doc-gen4»", "url": DOC_GEN.split("@")[0], "rev": DOC_GEN.split("@")[1]}]}))
        argv = ["export", "--doc-dir", str(doc), "--db", str(db), "--repo", str(self.ws.repo),
                "--root", "Demo", "--toolchain-file", str(toolchain), "--docs-manifest", str(manifest)]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(statements.main(argv), 0)
        target = doc / statements.STATEMENTS_NAME
        packed = target.read_bytes()
        self.assertEqual(target.stat().st_mode & 0o777, 0o644)
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(statements.main(argv), 1)
        self.assertIn("already exists", err.getvalue())
        self.assertEqual(target.read_bytes(), packed)
        data = statements.validate(packed)
        self.assertEqual({k: data[k] for k in PROVENANCE}, PROVENANCE)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(statements.main(["check", str(target)]), 0)
        self.assertEqual(packed, facts.pack({**self.ws.statements(), **PROVENANCE}))

    def test_published_fixture_is_current(self):
        """`docs_facts_fixture/statements.json` is exactly what this exporter emits for the fixture."""
        raw = gzip.decompress(facts.pack({**self.ws.statements(), **PROVENANCE}))
        expected = FIXTURE / "statements.json"
        if REGENERATE:
            expected.write_bytes(raw)
        self.assertEqual(expected.read_bytes(), raw, "run with --regenerate after an intended format change")


class ValidationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.payload = {**StatementsWorkspace(pathlib.Path(self.tmp.name)).statements(), **PROVENANCE}

    def tearDown(self):
        self.tmp.cleanup()

    def test_validation_rejects_malformed_statements(self):
        statements.validate(facts.pack(self.payload))
        gamma = lambda p: p["declarations"]["Demo.Sub.gamma"]
        broken = [
            (lambda p: gamma(p).update(type="n = n"), "statement_sha256 does not match"),
            (lambda p: gamma(p)["args"][0].update(binder="(m : Nat)"), "statement_sha256 does not match"),
            (lambda p: gamma(p)["args"][0].update(implicit=0), "invalid args"),
            (lambda p: gamma(p)["args"][0].update(implicit=True), "invalid args"),
            (lambda p: gamma(p).update(sorried=0), "sorried"),
            (lambda p: gamma(p).update(uses=[]), "unexpected fields"),
            (lambda p: gamma(p).update(type=" \n"), "module/kind/type"),
            (lambda p: gamma(p)["args"][0].update(binder="", implicit=True), "invalid args"),
            (lambda p: gamma(p).update(extends=[""]), "invalid extends"),
            (lambda p: gamma(p).pop("extends"), "unexpected fields"),
            (lambda p: gamma(p).update(extends=["Base"]), "statement_sha256 does not match"),
            (lambda p: gamma(p).update(type="s = \"\ud800\""), "not valid Unicode"),
            (lambda p: p.pop("mathlib"), "provenance"),
            (lambda p: p.update(mathlib="None@None"), "provenance"),
            (lambda p: p.update(doc_gen="https://github.com/kim-em/doc-gen4@main"), "provenance"),
            (lambda p: p.update(toolchain=""), "provenance"),
            (lambda p: p.update(schema="tauceti-statements/v2"), "unsupported schema"),
            (lambda p: p.update(source_commit="HEAD"), "source commit"),
            (lambda p: p.update(declarations={}), "no declarations"),
        ]
        for mutate, message in broken:
            with self.subTest(message=message):
                bad = json.loads(json.dumps(self.payload))
                mutate(bad)
                with self.assertRaisesRegex(facts.FactsError, message):
                    statements.validate(facts.pack(bad))
        with self.assertRaisesRegex(facts.FactsError, "gzip"):
            statements.validate(facts.pack(self.payload)[:-8])
        packed = bytearray(facts.pack(self.payload))
        packed[len(packed) // 2] ^= 0xFF  # corrupt deflate data, header and trailer intact
        with self.assertRaisesRegex(facts.FactsError, "gzip"):
            statements.validate(bytes(packed))

    def test_provenance_needs_a_repository_and_a_commit(self):
        manifest = pathlib.Path(self.tmp.name) / "lake-manifest.json"
        for package in [{"name": "mathlib"}, {"name": "mathlib", "url": "u", "rev": "main"},
                        {"name": "mathlib", "url": "", "rev": "0" * 40}]:
            with self.subTest(package=package):
                manifest.write_text(json.dumps({"packages": [package]}))
                with self.assertRaisesRegex(facts.FactsError, "no repository URL or commit"):
                    facts.package_provenance(manifest, "mathlib")


if __name__ == "__main__":
    unittest.main()
