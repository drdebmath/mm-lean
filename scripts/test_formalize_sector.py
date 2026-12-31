#!/usr/bin/env python3
"""Focused, fail-closed regression for the reviewed positive-team source bound."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

import claims_source

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('formalize_sector', ROOT / 'scripts/formalize.py')
formalize = importlib.util.module_from_spec(spec)
spec.loader.exec_module(formalize)


class SectorStatementTests(unittest.TestCase):
    def setUp(self):
        self.prob = {'id': 'evacuation'}
        self.variant = {'id': 'disk-many-f2f', 'title': 'Many face-to-face robots, disk',
                        'assumptions': {'faults': 'none', 'speeds': 'equal', 'domain': 'disk'}}
        self.result = {'ref': 'Czyzowicz2014Evacuating', 'role': 'best',
                       'time': r'3+2\pi/k', 'note': 'Introductory and current best.'}

    def emit(self, variant=None, result=None, suffix='', measure=None):
        out = []
        formalize.emit_result(self.prob, variant or self.variant, result or self.result,
                              0, out, extra_suffix=suffix, extra_measure=measure)
        return '\n'.join(out)

    def test_preserves_positive_team_real_family(self):
        text = self.emit()
        self.assertIn('∀ k : ℕ, 0 < k → RClaim M (Bound.exact k)', text)
        self.assertIn('(RBound.atMost (3 + 2 * Real.pi / (k : ℝ)))', text)
        self.assertNotIn('could not be read off', text)
        self.assertNotIn('M.team', text)

    def test_checked_in_declaration_is_exact_generated_record(self):
        text = self.emit()
        self.assertIn(text, claims_source.claims_text(str(ROOT)))

    def test_source_changes_fail_closed(self):
        for field, value in [('time', r'3+\pi/k'), ('ref', 'OtherPaper'), ('agents', '3')]:
            result = dict(self.result, **{field: value})
            with self.subTest(field=field), self.assertRaises(SystemExit):
                self.emit(result=result)
        variant = copy.deepcopy(self.variant)
        variant['assumptions']['faults'] = 'crash'
        with self.assertRaises(SystemExit):
            self.emit(variant=variant)

    def test_no_unreviewed_extra_measure_or_suffix(self):
        with self.assertRaises(SystemExit):
            self.emit(suffix='_moves', measure='moves')

    def test_other_parameterized_rows_remain_unparsed(self):
        variant = dict(self.variant, id='unreviewed-variant')
        text = self.emit(variant=variant)
        self.assertNotIn('∀ k : ℕ', text)
        self.assertIn('could not be read off', text)

    def test_current_external_source_record_matches(self):
        path = ROOT.parent / 'MobilityMatters/data/problems/search-evacuation/evacuation.json'
        if not path.exists():
            self.skipTest('external read-only survey checkout not present')
        source = json.loads(path.read_text())
        variant = next(v for v in source['variants'] if v['id'] == 'disk-many-f2f')
        self.assertEqual(self.emit(variant=variant, result=variant['results'][0]), self.emit())


class SectorTableTests(unittest.TestCase):
    """The reviewed table of team-indexed evacuation bounds (5 Nov 2026)."""

    def test_every_table_entry_matches_the_source_and_claims(self):
        path = ROOT.parent / 'MobilityMatters/data/problems/search-evacuation/evacuation.json'
        if not path.exists():
            self.skipTest('external read-only survey checkout not present')
        source = json.loads(path.read_text())
        claims = claims_source.claims_text(str(ROOT))
        for (prob, vid, j), (_, team, bound) in formalize.SECTOR_TEAM_UPPER_TABLE.items():
            with self.subTest(variant=vid):
                variant = next(v for v in source['variants'] if v['id'] == vid)
                out = []
                formalize.emit_result({'id': prob}, variant, variant['results'][j], j, out)
                text = '\n'.join(out)
                self.assertIn('∀ k : ℕ, %s → RClaim M (Bound.exact k)' % team, text)
                self.assertIn('(RBound.atMost (%s))' % bound, text)
                self.assertNotIn('Nat.sqrt', text)
                self.assertIn(text, claims)


class DegreeClassTests(unittest.TestCase):
    """Agent bounds in the maximum degree are stated per degree class."""

    def test_claim_with_degree_agents_and_bigO_time(self):
        notes = []
        got = formalize.degree_class(
            'Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) '
            '(Bound.bigO (fun w => (M.size w ^ 2)))', notes)
        self.assertEqual(got, '∃ C : ℕ, ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → '
                         '∃ alg : M.Algo, M.agents alg ≤ (d + 1) ∧ '
                         '(∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ '
                         '∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ '
                         'M.timeBounded alg w ∧ M.time alg w ≤ C * (M.size w ^ 2) + C')
        self.assertTrue(notes)

    def test_theta_keeps_lower_half(self):
        got = formalize.degree_class(
            'ThetaBoundTime M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) '
            '(Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))', [])
        self.assertTrue(got.endswith(') ∧ NeedsOmegaTime M (fun w => (M.size w ^ 2))'))

    def test_other_agent_bounds_untouched(self):
        for prop in ['Claim M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.finite)',
                     'Claim M (Bound.atMost (fun w => (M.degree w + M.size w))) (Bound.finite) '
                     '(Bound.finite) (Bound.finite)',
                     'Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 '
                     '(M.degree w))) (Bound.finite)']:
            with self.subTest(prop=prop):
                self.assertEqual(formalize.degree_class(prop, []), prop)

    def test_fails_closed_on_memory_bound(self):
        with self.assertRaises(SystemExit):
            formalize.degree_class(
                'Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) '
                '(Bound.bigO (fun w => M.size w)) (Bound.finite)', [])


if __name__ == '__main__':
    unittest.main()
