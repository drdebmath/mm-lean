#!/usr/bin/env python3
"""Standalone contract tests for validate_result_ownership's optional links.

These test ownership metadata only, not compiler or source-bridge certification.
Run serially with: python3 scripts/test_ownership_obligation_links.py
"""

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


_SPEC = importlib.util.spec_from_file_location(
    "ownership_obligation_links_registry",
    Path(__file__).resolve().with_name("build_work_registry.py"),
)
_REGISTRY = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_REGISTRY)


class OwnershipObligationLinksTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        evidence = b"-- Local ownership evidence; not a Lean certificate.\n"
        (self.root / "owned.lean").write_bytes(evidence)
        self.evidence_hash = hashlib.sha256(evidence).hexdigest()
        self.sid = "test/fsync/result/Primary"
        self.other_sid = "test/fsync/result/Other"
        self.excluded_sid = "test/excluded/result/Excluded"
        self.claim = "Claims.test.obligation_Primary_fsync_0"
        self.other_claim = "Claims.test.obligation_Other_fsync_0"
        self.cat = {
            "records": [
                self.record(self.sid, self.claim),
                self.record(self.other_sid, self.other_claim),
                self.record(
                    self.excluded_sid,
                    "Claims.test.obligation_Excluded_fsync_0",
                    excluded=True,
                ),
            ]
        }
        self.entry = self.make_entry("primary-result", "Primary")
        self.doc = {
            "schema": "source-result-validation-v1",
            "entries": [self.entry],
        }

    @staticmethod
    def record(sid, declaration, excluded=False):
        return {
            "source_id": sid,
            "generated_declarations": [declaration],
            "expected_declarations": [declaration],
            "excluded_family": excluded,
        }

    def make_entry(self, result_id, namespace):
        prefix = "MobilityMatters." + namespace
        return {
            "result_id": result_id,
            "kind": "formal-model-result",
            "status": "OWNERSHIP_ONLY",
            "source_ids": [],
            "scope": "Ownership of the stated formal-model result only.",
            "ownership": {
                "review_status": "OWNERSHIP_REVIEWED",
                "contract_id": result_id + "-contract",
                "canonical_theorem": prefix + ".canonical",
                "exports": [prefix + ".exported"],
                "aliases": {
                    prefix + ".alias": prefix + ".canonical",
                    prefix + ".older_alias": prefix + ".alias",
                    prefix + ".export_alias": prefix + ".exported",
                },
                "alternative_proofs": [prefix + ".alternative"],
                "components": [prefix + ".component"],
                "dependencies": [],
                "evidence_files": {"owned.lean": self.evidence_hash},
            },
        }

    def link(self, **overrides):
        link = {
            "source_id": self.sid,
            "declaration": self.claim,
            "theorem": "MobilityMatters.Primary.canonical",
            "model": "MobilityMatters.Models.primary",
            "scope": "Formal obligation linkage, not source certification.",
        }
        link.update(overrides)
        return link

    def set_links(self, *links, entry=None):
        target = self.entry if entry is None else entry
        target["ownership"]["obligation_links"] = list(links)

    def validate(self):
        # Neither successful validation nor rejection may promote/mutate input.
        before_doc = copy.deepcopy(self.doc)
        before_cat = copy.deepcopy(self.cat)
        try:
            return _REGISTRY.validate_result_ownership(
                self.doc, self.cat, root=self.root
            )
        finally:
            self.assertEqual(self.doc, before_doc)
            self.assertEqual(self.cat, before_cat)

    def rejects(self):
        with self.assertRaises(SystemExit):
            self.validate()

    def assert_link_markers(self, result, count):
        links = result["obligation_links"]
        self.assertIsInstance(links, list)
        self.assertEqual(len(links), count)
        for link in links:
            self.assertEqual(link["proof_certification"], "NONE_FROM_OWNERSHIP")
            self.assertEqual(link["source_certification"], "NONE_FROM_OWNERSHIP")
        return links

    def test_links_never_enter_source_certificate_pipeline(self):
        self.set_links(self.link())
        self.entry['ownership']['evidence_files'] = {
            str(self.root / 'owned.lean'): self.evidence_hash}
        path = self.root / 'source-result-validation.json'
        path.write_text(json.dumps(self.doc))
        with patch.object(_REGISTRY, 'SOURCE_RESULT_VALIDATION', path):
            verified, stale, count = _REGISTRY.validate_source_result_bridges(
                [{'source_id': self.sid}], self.cat, {}, [])
        self.assertEqual(verified, {})
        self.assertEqual(stale, [])
        self.assertEqual(count, 0)
        self.assertEqual(json.loads(path.read_text()), self.doc)
        self.assertEqual(self.entry['status'], 'OWNERSHIP_ONLY')
        self.assertEqual(self.entry['source_ids'], [])

    def test_live_ten_record_inventory_is_not_certification(self):
        root = Path(__file__).resolve().parents[1]
        doc = json.loads((root / 'data/source-result-validation.json').read_text())
        cat = json.loads((root / 'data/statement-catalogue.json').read_text())
        before = copy.deepcopy(doc)
        result = _REGISTRY.validate_result_ownership(doc, cat, root=root)
        links = self.assert_link_markers(result, 13)
        self.assertEqual(len({r['source_id'] for r in links}), 13)
        self.assertEqual(len({r['declaration'] for r in links}), 13)
        self.assertEqual(len({r['result_id'] for r in links}), 7)
        linked = {r['result_id'] for r in links}
        for entry in doc['entries']:
            if entry['result_id'] in linked:
                self.assertEqual(entry['status'], 'OWNERSHIP_ONLY')
                self.assertEqual(entry['source_ids'], [])
        self.assertEqual(doc, before)
        owners = result['endpoint_owners']
        native_upper = 'MobilityMatters.Survey.EvacuationLine.Native.Wireless.nativeModelLineWirelessUpper3'
        self.assertEqual(owners[native_upper], 'wireless-line-opposite-direction-upper')
        lower = next(e for e in doc['entries'] if e['result_id'] ==
                     'wireless-line-evacuation-ratio-three-obstruction')
        self.assertIn('wireless-line-opposite-direction-upper', lower['ownership']['dependencies'])
        self.assertEqual(result['stale_ownership_evidence'], [])

    def test_absent_links_preserve_backwards_compatibility(self):
        result = self.validate()
        self.assertEqual(result["obligation_links"], [])
        reviewed = result["reviewed_ownership"]["primary-result"]
        self.assertEqual(reviewed["evidence_status"], "FRESH")
        self.assertEqual(reviewed["proof_certification"], "NONE_FROM_OWNERSHIP")
        self.assertEqual(result["stale_ownership_evidence"], [])
        self.assertEqual(result["unreviewed_result_ids"], [])

    def test_valid_links_are_deterministic_and_not_certificates(self):
        other = self.make_entry("other-result", "Other")
        self.doc["entries"].append(other)
        first = self.link()
        second = self.link(
            source_id=self.other_sid,
            declaration=self.other_claim,
            theorem="MobilityMatters.Other.canonical",
        )
        self.set_links(first, self.link(model="MobilityMatters.Models.secondary"))
        self.set_links(second, entry=other)
        result = self.validate()
        links = self.assert_link_markers(result, 3)
        # Each output row retains the explicit, unmodified link and its owner.
        for entry in self.doc["entries"]:
            for link in entry["ownership"]["obligation_links"]:
                matches = [
                    row for row in links
                    if all(row.get(key) == value for key, value in link.items())
                ]
                self.assertEqual(len(matches), 1)
                self.assertEqual(matches[0]["result_id"], entry["result_id"])
        self.doc["entries"].reverse()
        self.entry["ownership"]["obligation_links"].reverse()
        self.assertEqual(self.validate()["obligation_links"], links)
        for entry in self.doc["entries"]:
            self.assertEqual(entry["source_ids"], [])
            self.assertEqual(entry["status"], "OWNERSHIP_ONLY")

    def test_links_must_be_a_list(self):
        for value in (None, {}, "links", 1, True, (self.link(),)):
            with self.subTest(value=value):
                self.entry["ownership"]["obligation_links"] = value
                self.rejects()
        self.set_links()
        self.assertEqual(self.validate()["obligation_links"], [])

    def test_link_items_have_exactly_the_required_fields(self):
        for value in (None, [], "link", 1):
            with self.subTest(item=value):
                self.set_links(value)
                self.rejects()
        for key in self.link():
            with self.subTest(missing=key):
                link = self.link()
                del link[key]
                self.set_links(link)
                self.rejects()
        for key in ("unexpected", "status", "proof_certification", "source_ids"):
            with self.subTest(extra=key):
                self.set_links(self.link(**{key: "VERIFIED"}))
                self.rejects()

    def test_scope_is_nonempty_trimmed_text(self):
        for scope in (None, False, 1, [], "", " \t\n", " padded", "padded ", "text\n"):
            with self.subTest(scope=scope):
                self.set_links(self.link(scope=scope))
                self.rejects()

    def test_unknown_and_excluded_source_ids_are_rejected(self):
        for sid in ("missing", "", None, [], self.excluded_sid):
            with self.subTest(source_id=sid):
                declaration = (
                    self.cat["records"][2]["generated_declarations"][0]
                    if sid == self.excluded_sid else self.claim
                )
                self.set_links(self.link(source_id=sid, declaration=declaration))
                self.rejects()

    def test_declaration_must_match_the_source_claim(self):
        for declaration in (
            self.other_claim,
            "Claims.test.obligation_Missing_fsync_0",
            "MobilityMatters." + self.claim,
            "MobilityMatters.Primary.canonical",
            "",
            None,
            [],
        ):
            with self.subTest(declaration=declaration):
                self.set_links(self.link(declaration=declaration))
                self.rejects()

    def test_theorem_and_model_require_valid_qualified_names(self):
        for field in ("theorem", "model"):
            for name in (
                None, [], 3, "", "canonical", "Other.Models.primary",
                "MobilityMatters", "MobilityMatters..bad",
                "MobilityMatters.Bad.", "MobilityMatters.3bad",
                "MobilityMatters.Bad-name", "MobilityMatters.Bad name",
                " MobilityMatters.Primary.canonical",
                "MobilityMatters.Primary.canonical\n",
            ):
                with self.subTest(field=field, name=name):
                    self.set_links(self.link(**{field: name}))
                    self.rejects()

    def test_foreign_component_and_alternative_endpoints_are_rejected(self):
        other = self.make_entry("other-result", "Other")
        self.doc["entries"].append(other)
        for theorem in (
            "MobilityMatters.Other.canonical",
            "MobilityMatters.Other.exported",
            "MobilityMatters.Other.alias",
            "MobilityMatters.Primary.component",
            "MobilityMatters.Primary.alternative",
            "MobilityMatters.Primary.unowned",
        ):
            with self.subTest(theorem=theorem):
                self.set_links(self.link(theorem=theorem))
                self.rejects()
        # Repeat with the foreign owner last, to catch one-pass validation bugs.
        self.doc["entries"].reverse()
        self.set_links(self.link(theorem="MobilityMatters.Other.canonical"))
        self.rejects()

    def test_canonical_exports_and_same_owner_alias_chains_are_accepted(self):
        for suffix in ("canonical", "exported", "alias", "older_alias", "export_alias"):
            with self.subTest(endpoint=suffix):
                self.set_links(self.link(theorem="MobilityMatters.Primary." + suffix))
                self.assert_link_markers(self.validate(), 1)

    def test_duplicate_four_key_link_rejected_even_with_different_scope(self):
        for scope in (self.link()["scope"], "A different scope does not create a new link."):
            with self.subTest(scope=scope):
                self.set_links(self.link(), self.link(scope=scope))
                self.rejects()

    def test_different_backend_links_for_the_same_owner_are_accepted(self):
        # The uniqueness key is (source_id, declaration, theorem, model).
        for second in (
            self.link(model="MobilityMatters.Models.another_backend"),
            self.link(theorem="MobilityMatters.Primary.exported"),
        ):
            with self.subTest(second=second):
                self.set_links(self.link(), second)
                self.assert_link_markers(self.validate(), 2)

    def test_two_owners_cannot_link_the_same_source_claim(self):
        other = self.make_entry("other-result", "Other")
        self.doc["entries"].append(other)
        self.set_links(self.link())
        self.set_links(
            self.link(
                theorem="MobilityMatters.Other.canonical",
                model="MobilityMatters.Models.other_backend",
            ),
            entry=other,
        )
        self.rejects()
        self.doc["entries"].reverse()
        self.rejects()

    def test_link_cannot_collide_with_another_owners_top_source_ids(self):
        # VERIFIED is valid here without a complete bridge certificate: this API
        # validates ownership, not validate_source_result_bridges' extra schema.
        other = self.make_entry("certificate-result", "Certificate")
        other.update(status="VERIFIED", source_ids=[self.sid])
        self.doc["entries"].append(other)
        self.set_links(self.link())
        self.rejects()
        self.doc["entries"].reverse()
        self.rejects()

    def test_same_owner_top_source_ids_and_link_can_coexist(self):
        self.entry.update(status="VERIFIED", source_ids=[self.sid])
        self.set_links(self.link())
        result = self.validate()
        self.assert_link_markers(result, 1)
        self.assertEqual(
            result["reviewed_ownership"]["primary-result"]["proof_certification"],
            "NONE_FROM_OWNERSHIP",
        )
        self.assertEqual(self.entry["status"], "VERIFIED")
        self.assertEqual(self.entry["source_ids"], [self.sid])


if __name__ == "__main__":
    unittest.main(verbosity=2)
