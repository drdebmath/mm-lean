#!/usr/bin/env python3
"""Contract tests for the read-only linked-source drift audit.

Only temporary source snapshots are used. These checks confer no source or
proof certification. Run serially after the sibling helper is integrated.
"""

import builtins
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


_SPEC = importlib.util.spec_from_file_location(
    "linked_source_drift_registry",
    Path(__file__).resolve().with_name("build_work_registry.py"),
)
_REGISTRY = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_REGISTRY)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


class LinkedSourceDriftTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.source_root = self.root / "problems"
        self.source_root.mkdir()
        self.path = self.source_root / "fam.json"
        self.snapshot = {
            "id": "fam",
            "title": "Snapshot family title",
            "variants": [{
                "id": "v",
                "assumptions": {"domain": "line"},
                "results": [{
                    "text": "A source result",
                    "enabled": False,
                    "assumes": {"scheduler": "FSYNC"},
                }],
            }],
        }
        self.write_current(self.snapshot)
        self.sid = "fam/v/result/Paper"
        self.cat = {
            "source_root": str(self.source_root),
            "records": [self.make_record(self.sid)],
        }
        self.links = [{"source_id": self.sid}]

    def write_current(self, document, path=None):
        (path or self.path).write_bytes(
            (json.dumps(document, ensure_ascii=False, indent=2) + "\n").encode()
        )

    def make_record(self, sid, index=0):
        variant = self.snapshot["variants"][0]
        raw = variant["results"][index]
        return {
            "source_id": sid,
            "family": "fam",
            "variant": "v",
            "excluded_family": False,
            "raw_record": copy.deepcopy(raw),
            "preserved_assumptions": {
                "variant": copy.deepcopy(variant["assumptions"]),
                "record": copy.deepcopy(raw.get("assumes", raw.get("assumptions", {}))),
            },
            "source_locator": {
                "file": str(self.path),
                "json_pointer": f"/variants/0/results/{index}",
                "sha256": digest(self.path.read_bytes()),
            },
        }

    def filesystem_snapshot(self):
        # Preserve symlinks as links: do not follow an escaping target here.
        result = {}
        for path in sorted(self.root.rglob("*")):
            name = str(path.relative_to(self.root))
            if path.is_symlink():
                result[name] = ("symlink", str(path.readlink()))
            elif path.is_file():
                result[name] = ("file", path.read_bytes())
            else:
                result[name] = ("directory",)
        return result

    def audit(self):
        before_cat = copy.deepcopy(self.cat)
        before_links = copy.deepcopy(self.links)
        before_files = self.filesystem_snapshot()
        try:
            report = _REGISTRY.audit_linked_source_drift(self.cat, self.links)
        finally:
            self.assertEqual(self.cat, before_cat)
            self.assertEqual(self.links, before_links)
            self.assertEqual(self.filesystem_snapshot(), before_files)
        self.assert_report_contract(report)
        return report

    def assert_report_contract(self, report):
        for key in ("records", "files"):
            self.assertIsInstance(report[key], list)
        self.assertEqual(report['scope'], 'OWNERSHIP_LINKED_SOURCE_RECORDS_ONLY')
        self.assertEqual(report['file_gate_scope'],
                         'BYTES_AND_READABILITY_ONLY_NOT_FULL_REGISTRY_ACCEPTANCE')
        self.assertIs(report['theorem_semantics_audited'], False)
        for key in ("source_certification", "proof_certification"):
            self.assertEqual(report[key], "NONE_FROM_DRIFT_AUDIT")
        for key in ("writes_performed", "family_defaults_audited", "models_audited"):
            self.assertIs(report[key], False)
        records = {record["source_id"]: record for record in self.cat["records"]}
        comparison_fields = (
            "family_id_equal", "variant_id_equal", "record_equal",
            "variant_assumptions_equal", "record_assumptions_equal",
        )
        context_fields = comparison_fields
        for row in report["records"]:
            self.assertEqual(row["source_locator"], records[row["source_id"]]["source_locator"])
            for field in ("candidate", "file_status", "diagnostic"):
                self.assertIn(field, row)
            self.assertIn(row["file_gate"], ("MATCH", "BLOCKED"))
            for field in comparison_fields:
                value = row[field]
                self.assertTrue(value is None or type(value) is bool, (field, value))
        for file in report["files"]:
            for field in (
                "recorded_path", "snapshot_sha256", "candidate",
                "current_sha256", "status", "file_gate",
            ):
                self.assertIn(field, file)
            self.assertIn(file["file_gate"], ("MATCH", "BLOCKED"))
        counts = report["counts"]
        expected = {
            "records": len(report["records"]),
            "files": len(report["files"]),
            "file_gate_blocked_records": sum(
                row["file_gate"] == "BLOCKED" for row in report["records"]
            ),
            "raw_record_equal": sum(row["record_equal"] is True for row in report["records"]),
            "variant_assumptions_equal": sum(
                row["variant_assumptions_equal"] is True for row in report["records"]
            ),
            "context_equal": sum(
                all(row[field] is True for field in context_fields)
                for row in report["records"]
            ),
        }
        for key, value in expected.items():
            self.assertIs(type(counts[key]), int)
            self.assertEqual(counts[key], value, key)

    def assert_single(self, report, gate):
        self.assertEqual(len(report["records"]), 1)
        self.assertEqual(len(report["files"]), 1)
        row, file = report["records"][0], report["files"][0]
        self.assertEqual(row["source_id"], self.sid)
        self.assertEqual(row["file_gate"], gate)
        self.assertEqual(file["file_gate"], gate)
        self.assertEqual(row["file_status"], file["status"])
        self.assertEqual(file["recorded_path"], self.cat["records"][0]["source_locator"]["file"])
        self.assertEqual(file["snapshot_sha256"], self.cat["records"][0]["source_locator"]["sha256"])
        return row, file

    def assert_context(self, row, **overrides):
        expected = dict.fromkeys((
            "family_id_equal", "variant_id_equal", "record_equal",
            "variant_assumptions_equal", "record_assumptions_equal",
        ), True)
        expected.update(overrides)
        for field, value in expected.items():
            self.assertIs(row[field], value, field)

    def test_invalid_snapshot_hash_and_nonstandard_json_fail_closed(self):
        wanted = self.cat['records'][0]['source_locator']['sha256']
        for value in (None, 'X' * 64, wanted.upper()):
            with self.subTest(hash=value):
                self.cat['records'][0]['source_locator']['sha256'] = value
                row, file = self.assert_single(self.audit(), 'BLOCKED')
                self.assertEqual(file['status'], 'INVALID_SNAPSHOT')
                self.assertIsNone(row['record_equal'])
        self.cat['records'][0]['source_locator']['sha256'] = wanted
        for value in ('NaN', 'Infinity', '1e999'):
            with self.subTest(constant=value):
                self.path.write_bytes(('{"bad":' + value + '}').encode())
                self.cat['records'][0]['source_locator']['sha256'] = digest(self.path.read_bytes())
                row, file = self.assert_single(self.audit(), 'BLOCKED')
                self.assertEqual(file['status'], 'INVALID_JSON')
                self.assertIsNone(row['record_equal'])

    def test_family_identity_and_invalid_pointer_context_are_not_hidden(self):
        current = copy.deepcopy(self.snapshot)
        current['id'] = 'another-family'
        self.write_current(current)
        row, _ = self.assert_single(self.audit(), 'BLOCKED')
        self.assertIs(row['family_id_equal'], False)
        self.assertIs(row['record_equal'], True)
        self.assertEqual(self.audit()['counts']['context_equal'], 0)
        self.write_current(self.snapshot)
        for pointer in ('/variants/-1/results/0', '/variants/00/results/0', '/variants/0/results/-1'):
            with self.subTest(pointer=pointer):
                self.cat['records'][0]['source_locator']['json_pointer'] = pointer
                row, _ = self.assert_single(self.audit(), 'MATCH')
                self.assertIsNone(row['record_equal'])
                self.assertFalse(row['context_equal'])
                self.assertIn('pointer error', row['diagnostic'])

    def test_actual_confined_reader_is_called_once_per_current_file(self):
        self.snapshot['variants'][0]['results'].append({'text': 'Second'})
        self.write_current(self.snapshot)
        second = 'fam/v/result/Second'
        self.cat['records'] = [self.make_record(self.sid), self.make_record(second, 1)]
        self.links = [{'source_id': self.sid}, {'source_id': second}, {'source_id': self.sid}]
        globals_ = _REGISTRY.audit_linked_source_drift.__globals__
        original = globals_['_read_confined']
        calls = []
        def counted(*args):
            calls.append(args)
            return original(*args)
        with patch.dict(globals_, {'_read_confined': counted}):
            report = self.audit()
        self.assertEqual(len(calls), 1)
        self.assertEqual(report['counts']['records'], 2)

    def test_readonly_cli_does_not_override_strict_registry_gate(self):
        claim = 'Claims.fam.obligation_Paper_v_0'
        self.cat['records'][0]['generated_declarations'] = [claim]
        catalogue_path = self.root / 'catalogue.json'
        catalogue_path.write_text(json.dumps(self.cat))
        evidence = self.root / 'owned.lean'
        evidence.write_bytes(b'-- ownership fixture, not a proof\n')
        validation = {'schema': 'source-result-validation-v1', 'entries': [{
            'result_id': 'r', 'kind': 'formal-model-result', 'status': 'OWNERSHIP_ONLY',
            'source_ids': [], 'scope': 'Inventory only.', 'ownership': {
                'review_status': 'OWNERSHIP_REVIEWED', 'contract_id': 'contract',
                'canonical_theorem': 'MobilityMatters.Test.proof', 'exports': [],
                'aliases': {}, 'alternative_proofs': [], 'components': [], 'dependencies': [],
                'evidence_files': {str(evidence): digest(evidence.read_bytes())},
                'obligation_links': [{
                    'source_id': self.sid, 'declaration': claim,
                    'theorem': 'MobilityMatters.Test.proof', 'model': 'MobilityMatters.Test.model',
                    'scope': 'Not type/source certification.'}]
            }}]}
        validation_path = self.root / 'validation.json'
        validation_path.write_text(json.dumps(validation))
        output, prose = self.root / 'registry.json', self.root / 'registry.md'
        output.write_text('historical registry')
        prose.write_text('historical report')
        current = copy.deepcopy(self.snapshot)
        current['title'] = 'Unrelated change'
        self.write_current(current)
        before = self.filesystem_snapshot()
        stream = io.StringIO()
        with patch.object(_REGISTRY, 'CAT', catalogue_path), \
             patch.object(_REGISTRY, 'SOURCE_RESULT_VALIDATION', validation_path), \
             patch.object(_REGISTRY, 'OUT', output), patch.object(_REGISTRY, 'REPORT', prose), \
             patch('sys.argv', ['registry', '--audit-linked-sources']), patch('sys.stdout', stream):
            _REGISTRY.main()
        report = json.loads(stream.getvalue())
        self.assertEqual(report['counts']['file_gate_blocked_records'], 1)
        self.assertEqual(report['counts']['context_equal'], 1)
        self.assertEqual(report['source_certification'], 'NONE_FROM_DRIFT_AUDIT')
        self.assertEqual(self.filesystem_snapshot(), before)
        locator = self.cat['records'][0]['source_locator']
        with self.assertRaisesRegex(SystemExit, 'stale catalogue source hash'):
            _REGISTRY.resolve_catalogue_source(locator['file'], locator['sha256'], self.source_root)

    def test_escaping_candidates_never_reach_actual_confined_reader(self):
        outside = self.root / 'outside.json'
        outside.write_bytes(self.path.read_bytes())
        self.path.unlink()
        self.path.symlink_to(outside)
        globals_ = _REGISTRY.audit_linked_source_drift.__globals__
        calls = []
        def forbidden(*args):
            calls.append(args)
            raise AssertionError('escaped candidate reached source reader')
        with patch.dict(globals_, {'_read_confined': forbidden}):
            row, _ = self.assert_single(self.audit(), 'BLOCKED')
        self.assertEqual(calls, [])
        self.assertEqual(row['file_status'], 'INVALID_PATH')

    def test_nested_snapshot_byte_match_is_strict_registry_acceptance(self):
        # the survey keeps its problems in per-section folders since its version of
        # 2 Nov 2026, so the registry accepts a nested locator inside the source root
        # (a path outside the root is still rejected: `--self-test` of the registry)
        nested = self.source_root / 'nested' / self.path.name
        nested.parent.mkdir()
        self.path.rename(nested)
        self.cat['records'][0]['source_locator']['file'] = str(nested)
        row, _ = self.assert_single(self.audit(), 'MATCH')
        self.assertTrue(row['context_equal'])
        locator = self.cat['records'][0]['source_locator']
        self.assertEqual(
            _REGISTRY.resolve_catalogue_source(locator['file'], locator['sha256'], self.source_root),
            nested.read_bytes())

    def test_byte_exact_snapshot(self):
        report = self.audit()
        row, file = self.assert_single(report, "MATCH")
        self.assert_context(row)
        self.assertEqual(file["candidate"], str(self.path))
        self.assertEqual(row["candidate"], str(self.path))
        self.assertEqual(file["current_sha256"], file["snapshot_sha256"])
        self.assertEqual(report["counts"]["context_equal"], 1)

    def test_byte_identical_relocation_keeps_original_locator(self):
        candidate = self.source_root / "nested" / self.path.name
        candidate.parent.mkdir()
        self.path.rename(candidate)
        report = self.audit()
        row, file = self.assert_single(report, "MATCH")
        self.assert_context(row)
        self.assertEqual(row["candidate"], str(candidate))
        self.assertEqual(file["candidate"], str(candidate))
        self.assertEqual(file["current_sha256"], file["snapshot_sha256"])
        self.assertFalse(self.path.exists())

    def test_irrelevant_family_change_blocks_file_but_not_context(self):
        current = copy.deepcopy(self.snapshot)
        current["title"] = "An irrelevant edited family title"
        self.write_current(current)
        report = self.audit()
        row, file = self.assert_single(report, "BLOCKED")
        self.assertEqual(file["status"], "FILE_DRIFT")
        self.assertEqual(file["current_sha256"], digest(self.path.read_bytes()))
        self.assertNotEqual(file["current_sha256"], file["snapshot_sha256"])
        self.assert_context(row)
        self.assertEqual(report["counts"]["raw_record_equal"], 1)
        self.assertEqual(report["counts"]["context_equal"], 1)

    def test_raw_record_change_is_diagnostic_not_a_refreshed_snapshot(self):
        current = copy.deepcopy(self.snapshot)
        current["variants"][0]["results"][0]["text"] = "Changed result"
        self.write_current(current)
        row, file = self.assert_single(self.audit(), "BLOCKED")
        self.assertEqual(file["status"], "FILE_DRIFT")
        self.assert_context(row, record_equal=False)
        self.assertTrue(row["diagnostic"])

    def test_canonical_diagnostic_distinguishes_false_from_zero(self):
        # Python structural equality would incorrectly equate these JSON values.
        for location in ("raw", "variant_assumptions", "record_assumptions"):
            with self.subTest(location=location):
                snapshot = copy.deepcopy(self.snapshot)
                if location == "variant_assumptions":
                    snapshot["variants"][0]["assumptions"]["flag"] = False
                elif location == "record_assumptions":
                    snapshot["variants"][0]["results"][0]["assumes"]["flag"] = False
                self.snapshot = snapshot
                self.write_current(snapshot)
                self.cat["records"] = [self.make_record(self.sid)]
                current = copy.deepcopy(snapshot)
                variant = current["variants"][0]
                if location == "raw":
                    variant["results"][0]["enabled"] = 0
                    differences = {"record_equal": False}
                elif location == "variant_assumptions":
                    variant["assumptions"]["flag"] = 0
                    differences = {"variant_assumptions_equal": False}
                else:
                    variant["results"][0]["assumes"]["flag"] = 0
                    differences = {"record_equal": False, "record_assumptions_equal": False}
                self.write_current(current)
                row, _ = self.assert_single(self.audit(), "BLOCKED")
                self.assert_context(row, **differences)
                self.assertTrue(row["diagnostic"])

    def test_explicit_variant_assumptions_change(self):
        current = copy.deepcopy(self.snapshot)
        current["variants"][0]["assumptions"]["domain"] = "ring"
        self.write_current(current)
        row, _ = self.assert_single(self.audit(), "BLOCKED")
        self.assert_context(row, variant_assumptions_equal=False)
        self.assertTrue(row["diagnostic"])

    def test_record_assumptions_change_with_either_supported_spelling(self):
        for key in ("assumes", "assumptions"):
            with self.subTest(key=key):
                raw = self.snapshot["variants"][0]["results"][0]
                raw.pop("assumes", None)
                raw.pop("assumptions", None)
                raw[key] = {"scheduler": "FSYNC"}
                self.write_current(self.snapshot)
                self.cat["records"] = [self.make_record(self.sid)]
                current = copy.deepcopy(self.snapshot)
                current["variants"][0]["results"][0][key]["scheduler"] = "SSYNC"
                self.write_current(current)
                row, _ = self.assert_single(self.audit(), "BLOCKED")
                self.assert_context(row, record_equal=False, record_assumptions_equal=False)
                self.assertTrue(row["diagnostic"])

    def test_variant_reordering_does_not_autoattach_identical_raw_record(self):
        other = copy.deepcopy(self.snapshot["variants"][0])
        other["id"] = "other-v"
        self.snapshot["variants"].append(other)
        self.write_current(self.snapshot)
        self.cat["records"] = [self.make_record(self.sid)]
        current = copy.deepcopy(self.snapshot)
        current["variants"].reverse()
        self.write_current(current)
        report = self.audit()
        row, _ = self.assert_single(report, "BLOCKED")
        self.assert_context(row, variant_id_equal=False)
        self.assertEqual(row["source_locator"]["json_pointer"], "/variants/0/results/0")
        self.assertEqual(report["counts"]["context_equal"], 0)
        self.assertTrue(row["diagnostic"])

    def test_missing_and_ambiguous_basename_are_blocked_before_hash_selection(self):
        original = self.path.read_bytes()
        self.path.unlink()
        row, file = self.assert_single(self.audit(), "BLOCKED")
        self.assertIsNone(file["candidate"])
        self.assertIsNone(file["current_sha256"])
        self.assert_context(row, **dict.fromkeys((
            "family_id_equal", "variant_id_equal", "record_equal",
            "variant_assumptions_equal", "record_assumptions_equal",
        )))
        for directory, raw in (("one", original), ("two", b"different bytes")):
            candidate = self.source_root / directory / self.path.name
            candidate.parent.mkdir()
            candidate.write_bytes(raw)
        row, file = self.assert_single(self.audit(), "BLOCKED")
        self.assertIsNone(file["candidate"])
        self.assertIsNone(file["current_sha256"])
        self.assertIsNone(row["record_equal"])
        self.assertTrue(row["diagnostic"])

    def test_escaping_symlinks_and_outside_recorded_paths_are_never_read(self):
        outside = self.root / "outside.json"
        outside.write_bytes(self.path.read_bytes())
        original_read_bytes = Path.read_bytes
        original_read_text = Path.read_text
        original_open, original_io_open = builtins.open, io.open

        def check_path(path):
            if isinstance(path, (str, bytes, Path)):
                resolved = Path(path.decode() if isinstance(path, bytes) else path).resolve()
                self.assertTrue(resolved.is_relative_to(self.source_root), resolved)

        def read_bytes(path, *args, **kwargs):
            check_path(path)
            return original_read_bytes(path, *args, **kwargs)

        def read_text(path, *args, **kwargs):
            check_path(path)
            return original_read_text(path, *args, **kwargs)

        def guarded_open(path, *args, **kwargs):
            check_path(path)
            return original_open(path, *args, **kwargs)

        def guarded_io_open(path, *args, **kwargs):
            check_path(path)
            return original_io_open(path, *args, **kwargs)

        for case in ("direct_symlink", "relocated_symlink", "outside_locator"):
            with self.subTest(case=case):
                if self.path.exists() or self.path.is_symlink():
                    self.path.unlink()
                nested = self.source_root / "nested" / self.path.name
                if nested.is_symlink():
                    nested.unlink()
                self.cat["records"][0]["source_locator"]["file"] = str(self.path)
                if case == "direct_symlink":
                    self.path.symlink_to(outside)
                elif case == "relocated_symlink":
                    nested.parent.mkdir(exist_ok=True)
                    nested.symlink_to(outside)
                else:
                    self.cat["records"][0]["source_locator"]["file"] = str(outside)
                before = (copy.deepcopy(self.cat), copy.deepcopy(self.links), self.filesystem_snapshot())
                # Call directly: the wrapper's own filesystem snapshot legitimately
                # reads the outside fixture, while the audit must never do so.
                with patch.object(Path, "read_bytes", read_bytes), \
                     patch.object(Path, "read_text", read_text), \
                     patch("builtins.open", guarded_open), \
                     patch("io.open", guarded_io_open):
                    report = _REGISTRY.audit_linked_source_drift(self.cat, self.links)
                self.assertEqual((self.cat, self.links, self.filesystem_snapshot()), before)
                self.assert_report_contract(report)
                row, file = self.assert_single(report, "BLOCKED")
                self.assertIsNone(file["current_sha256"])
                self.assertIsNone(row["record_equal"])
                self.assertTrue(row["diagnostic"])

    def test_invalid_json_and_missing_pointer_are_reported_without_crashing(self):
        for case in ("invalid_json", "missing_pointer"):
            with self.subTest(case=case):
                if case == "invalid_json":
                    self.path.write_bytes(b'{"variants": [broken JSON\n')
                else:
                    current = copy.deepcopy(self.snapshot)
                    current["variants"][0]["results"] = []
                    self.write_current(current)
                row, file = self.assert_single(self.audit(), "BLOCKED")
                self.assertEqual(file["current_sha256"], digest(self.path.read_bytes()))
                self.assertIsNone(row["record_equal"])
                self.assertTrue(row["diagnostic"])

    def test_unknown_or_excluded_source_id_raises_without_side_effects(self):
        for case in ("unknown", "excluded"):
            with self.subTest(case=case):
                self.cat["records"][0]["excluded_family"] = case == "excluded"
                self.links = [{"source_id": "unknown" if case == "unknown" else self.sid}]
                with self.assertRaises(SystemExit):
                    self.audit()

    def test_duplicate_backend_links_deduplicate_sources_and_cache_current_file(self):
        self.snapshot["variants"][0]["results"].append({"text": "Another result"})
        self.write_current(self.snapshot)
        other_sid = "fam/v/result/Other"
        self.cat["records"] = [self.make_record(self.sid), self.make_record(other_sid, 1)]
        self.links = [{"source_id": sid} for sid in (self.sid, other_sid, self.sid, other_sid)]
        original_read_bytes = Path.read_bytes
        reads = []

        def read_bytes(path):
            if path.resolve() == self.path:
                reads.append(str(path))
            return original_read_bytes(path)

        # Keep the filesystem snapshot reads outside the cache measurement.
        before = (copy.deepcopy(self.cat), copy.deepcopy(self.links), self.filesystem_snapshot())
        with patch.object(Path, "read_bytes", read_bytes):
            report = _REGISTRY.audit_linked_source_drift(self.cat, self.links)
        self.assertEqual((self.cat, self.links, self.filesystem_snapshot()), before)
        self.assert_report_contract(report)
        self.assertEqual(len(report["records"]), 2)
        self.assertEqual({row["source_id"] for row in report["records"]}, {self.sid, other_sid})
        self.assertEqual(len(report["files"]), 1)
        self.assertEqual(report["counts"]["raw_record_equal"], 2)
        # Implementations using read_text/open need not call read_bytes at all;
        # if read_bytes is used, the current file must not be reread per source.
        self.assertLessEqual(len(reads), 1)

    def test_deterministic_report_with_no_input_or_filesystem_mutation(self):
        second_path = self.source_root / "other.json"
        second_path.write_bytes(self.path.read_bytes())
        second = copy.deepcopy(self.cat["records"][0])
        second["source_id"] = "fam/v/result/OtherFile"
        second["source_locator"]["file"] = str(second_path)
        self.cat["records"].append(second)
        self.links = [{"source_id": second["source_id"]}, {"source_id": self.sid}]
        first = self.audit()
        self.assertEqual(first, self.audit())
        self.cat["records"].reverse()
        self.links.reverse()
        self.links.append(copy.deepcopy(self.links[0]))
        self.assertEqual(first, self.audit())
        # The audit is ordinary JSON diagnostic data, not certificate artifacts.
        self.assertEqual(json.loads(json.dumps(first, sort_keys=True)), first)


if __name__ == "__main__":
    unittest.main()
