#!/usr/bin/env python3
"""Tests of `assumption_index.py`: location-aware lookup, reviewed choices and the failures on
ambiguous or stale entries; and every current survey key through the checked-in index.

Synthetic Lean files are written to a temporary directory only.
"""
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import assumption_index as A  # noqa: E402

LEAN = """namespace MobilityMatters.Assemble.Engine

/-- the topology -/
inductive Topology where
  | ring
  | path
deriving DecidableEq

-- atlas: fam/network/ring
-- atlas: fam/network/path
def Topology.ok : Topology → Prop
  | .ring => True
  | .path => False

end MobilityMatters.Assemble.Engine

namespace MobilityMatters
namespace Graphs

-- atlas: fam/network/ring
def IsRing : Prop := True

theorem IsRing.trivial : IsRing := trivial

end Graphs
end MobilityMatters
"""


class Index(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.root = self.dir.name
        os.makedirs(os.path.join(self.root, "M"))
        Path(self.root, "M/E.lean").write_text(LEAN)
        A.declarations.cache_clear()
        A._kinds.cache_clear()
        A.manifest_meanings.cache_clear()
        # the tags as catalogue.scan_lean reports them: (name, file:line of the declaration or of the tag)
        self.atlas = {"fam/network/ring": [("Assemble.Engine.Topology.ok", "M/E.lean:11"), ("Graphs.IsRing", "M/E.lean:21")],
                      "fam/network/path": [("Assemble.Engine.Topology.ok", "M/E.lean:11")]}

    def tearDown(self):
        self.dir.cleanup()

    def test_nested_namespaces_are_located(self):
        self.assertEqual(A.locate("Graphs.IsRing", "M/E.lean", self.root), 21)
        self.assertEqual(A.locate("Assemble.Engine.Topology.ok", "M/E.lean", self.root), 11)
        self.assertEqual(A.locate("Assemble.Engine.Topology.path", "M/E.lean", self.root), 6)  # constructor
        self.assertIsNone(A.locate("Graphs.IsRing", "M/Other.lean", self.root))
        self.assertEqual(A.enclosing("M/E.lean", 12, self.root), ("Assemble.Engine.Topology.ok", 11))

    def test_ambiguous_first_match_fails(self):
        with self.assertRaisesRegex(A.IndexError_, "no canonical one is chosen"):
            A.resolve_all(["fam/network/ring", "fam/network/path"], self.atlas, {}, self.root, engines=False)

    def test_reviewed_choice_among_tags(self):
        data = {"fam/network/ring": {"canonical": {"decl": "Graphs.IsRing", "file": "M/E.lean", "note": "general"}}}
        r = A.resolve_all(["fam/network/ring", "fam/network/path"], self.atlas, data, self.root, engines=False)
        self.assertEqual(r["fam/network/ring"]["status"], "chosen")
        self.assertEqual(r["fam/network/ring"]["canonical"]["line"], 21)
        self.assertEqual([a["decl"] for a in r["fam/network/ring"]["alternatives"]], ["Assemble.Engine.Topology.ok"])
        self.assertEqual(r["fam/network/path"]["status"], "tagged")

    def test_choice_outside_the_tags_fails(self):
        data = {"fam/network/ring": {"canonical": {"decl": "Graphs.IsRing.trivial", "file": "M/E.lean"}}}
        with self.assertRaisesRegex(A.IndexError_, "not exactly one of its tags"):
            A.resolve_all(["fam/network/ring"], self.atlas, data, self.root, engines=False)

    def test_untagged_mapped_missing_unreviewed_and_stale(self):
        keys = ["fam/network/tree", "fam/network/star", "fam/network/grid"]
        data = {"fam/network/tree": {"canonical": {"decl": "Graphs.IsRing", "file": "M/E.lean", "note": "x"},
                                     "alternatives": [{"decl": "Assemble.Engine.Topology.ok", "file": "M/E.lean"}]},
                "fam/network/star": {"missing": {"reason": "no engine", "evidence": "M/E.lean:1", "tasks": [7]}}}
        r = A.resolve_all(keys, {}, data, self.root, engines=False)
        self.assertEqual([r[k]["status"] for k in keys], ["mapped", "missing", "unreviewed"])
        self.assertEqual(r["fam/network/star"]["missing"]["tasks"], [7])
        stale = dict(data, **{"fam/network/tree": {"canonical": {"decl": "Graphs.IsTree", "file": "M/E.lean"}}})
        with self.assertRaisesRegex(A.IndexError_, "not declared in M/E.lean"):
            A.resolve_all(keys, {}, stale, self.root, engines=False)
        with self.assertRaisesRegex(A.IndexError_, "no longer has"):
            A.resolve_all(keys[1:], {}, data, self.root, engines=False)
        both = {"fam/network/tree": {"canonical": {"decl": "Graphs.IsRing", "file": "M/E.lean"},
                                     "missing": {"reason": "x"}}}
        with self.assertRaisesRegex(A.IndexError_, "either canonical or missing"):
            A.resolve_all(["fam/network/tree"], {}, both, self.root, engines=False)


class CurrentKeys(unittest.TestCase):
    """Every key of the live survey resolves through the checked-in index: no ambiguity, no stale
    declaration, no unreviewed key."""

    def test_all_current_keys(self):
        import catalogue
        A.declarations.cache_clear()
        A._kinds.cache_clear()
        atlas, _, _ = catalogue.scan_lean()
        keys = A.survey_keys()
        resolved = A.resolve_all(keys, atlas)
        self.assertEqual(set(resolved), set(keys))
        c = A.counts(resolved)
        self.assertEqual(c.get("unreviewed", 0), 0, [k for k, r in resolved.items() if r["status"] == "unreviewed"])
        for k, r in resolved.items():
            if r["canonical"]:
                self.assertIsNotNone(A.locate(r["canonical"]["decl"], r["canonical"]["file"]), k)
            else:
                self.assertEqual(r["status"], "missing", k)
                self.assertTrue(r["missing"]["reason"], k)


if __name__ == "__main__":
    unittest.main()
