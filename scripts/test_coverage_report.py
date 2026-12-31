#!/usr/bin/env python3
"""Tests of the reconciliation, snapshot and orphan logic of `coverage_report.py`.

Synthetic rows, catalogues and hub databases only: no survey file, claims file or hub database
is written. The full report is exercised by running `coverage_report.py --out <scratch path>`.
"""
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import coverage_report as C  # noqa: E402


def row(family, variant, kind, index, entry, definitions=(), snapshot=''):
    return dict(key=(family, variant, kind, str(index)), entry=entry, expected=list(definitions),
                definitions=list(definitions), notes=[], branches=[], reason='', snapshot=snapshot)


def catalogue(*records):
    return {'records': [dict(family=f, variant=v, kind=k, ref=ref, occurrence=occ, raw_record=raw)
                        for f, v, k, ref, occ, raw in records], 'source_files': []}


def hub(path, *tasks):
    con = sqlite3.connect(path)
    con.execute('create table tasks(id integer primary key, title text, brief text, files text, '
                'status text, accepted_at real)')
    con.executemany('insert into tasks(id, title, brief, files, status, accepted_at) values (?,?,?,?,?,?)',
                    [(i, t, '', json.dumps(files), st, acc) for i, t, files, st, acc in tasks])
    con.commit()
    con.close()


class Reconciliation(unittest.TestCase):
    def test_two_definitions_for_one_result(self):
        rows = [row('fam', 'v', 'result', 0, {'ref': 'A'}, ['obligation_A_v_0', 'obligation_A_v_0_moves']),
                row('fam', 'v', 'lower bound', 0, {'ref': 'B'}, ['obligation_lb_B_v_0']),
                row('fam', 'v', 'open question', 0, 'Q?')]
        actual = {('fam', n): 'Claims/Fam/V.lean' for n in
                  ('obligation_A_v_0', 'obligation_A_v_0_moves', 'obligation_lb_B_v_0')}
        rec = C.reconcile(rows, actual, [])
        self.assertEqual((rec['first'], rec['additional'], rec['orphans'], rec['definitions']), (2, 1, 0, 3))
        self.assertEqual([r['key'] for r in rec['multi']], [('fam', 'v', 'result', '0')])
        text = C.render(rows, actual, [], 1, 1, dict(available=False))
        self.assertIn('3 checked-in definitions = 2 entries with a definition + 1 additional definitions '
                      'of the 1 entries with more than one + 0 orphan definitions', text)
        self.assertIn('`obligation_A_v_0`, `obligation_A_v_0_moves` (1 additional)', text)
        self.assertIn('None: every checked-in definition maps to a survey entry.', text)

    def test_reconciliation_detects_an_inconsistent_count(self):
        rows = [row('fam', 'v', 'result', 0, {}, ['obligation_A_v_0'])]
        with self.assertRaises(ValueError):
            C.reconcile(rows, {('fam', 'obligation_A_v_0'): 'x', ('fam', 'extra'): 'x'}, [])


class Orphans(unittest.TestCase):
    def test_unmatched_declaration_pending_or_unexplained(self):
        rows = [row('fam', 'v', 'result', 0, {}, ['obligation_A_v_0'])]
        actual = {('fam', 'obligation_A_v_0'): 'Claims/Fam/V.lean',
                  ('fam', 'obligation_new_v_1'): 'Claims/Fam/V.lean',
                  ('fam', 'obligation_stray_w_0'): 'Claims/Fam/W.lean',
                  ('fam', 'obligation_old_u_0'): 'Claims/Fam/U.lean'}
        unmatched = sorted(set(actual) - {('fam', 'obligation_A_v_0')})
        with tempfile.TemporaryDirectory() as d:
            db = Path(d) / 'hub.db'
            hub(db, (1, 'Audit of v', ['Claims/Fam/V.lean'], 'planned', None),
                (2, 'Old audit of v', ['Claims/Fam/V.lean'], 'done', 1.0),
                (3, 'Accepted audit of u', ['Claims/Fam/U.lean'], 'done', 2.0),
                (4, 'Cancelled audit of w', ['Claims/Fam/W.lean'], 'cancelled', None))
            orphans = C.explain_orphans(unmatched, actual, db)
            # the database is opened read-only and is not modified
            self.assertEqual(sqlite3.connect(db).execute('select count(*) from tasks').fetchone()[0], 4)
        status = {name: [t[0] for t in owners] for _, name, _, owners in orphans}
        self.assertEqual(status, {'obligation_new_v_1': [1], 'obligation_old_u_0': [], 'obligation_stray_w_0': []})
        text = C.render(rows, actual, unmatched, 1, 1, dict(available=False), orphans=orphans)
        self.assertIn('pending: claims file owned by hub task #1 (planned) Audit of v', text)
        self.assertEqual(text.count('UNEXPLAINED'), 2)
        self.assertIn('| orphan (no survey entry) | 0 | 0 | 0 | 3 |', text)

    def test_done_without_acceptance_is_unfinished(self):
        with tempfile.TemporaryDirectory() as d:
            db = Path(d) / 'hub.db'
            hub(db, (5, 'Submitted audit', ['Claims/Fam/V.lean'], 'done', None))
            owners = C.claims_owners({'Claims/Fam/V.lean'}, db)
        self.assertEqual(owners['Claims/Fam/V.lean'], [(5, 'done, not accepted', 'Submitted audit')])

    def test_missing_database_explains_nothing(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(dict(C.claims_owners({'Claims/Fam/V.lean'}, Path(d) / 'absent.db')), {})


class Snapshot(unittest.TestCase):
    CAT = catalogue(('fam', 'v', 'result', 'A', 0, {'ref': 'A', 'time': 'O(n)'}),
                    ('fam', 'v', 'result', 'B', 1, {'ref': 'B', 'time': 'O(1)'}),
                    ('fam', 'v', 'optimality', 'time', None, {'status': 'tight'}),
                    ('fam', 'gone', 'open', 'content-x', 0, 'Old question?'))

    def test_newly_added_family_variant_and_record(self):
        rows = [row('fam', 'v', 'result', 0, {'ref': 'A', 'time': 'O(n)'}),
                row('fam', 'v', 'result', 1, {'ref': 'B', 'time': 'O(log n)'}),
                row('fam', 'v', 'result', 2, {'ref': 'C'}),
                row('fam', 'v', 'optimality', 'time', {'status': 'tight'}),
                row('fam', 'w', 'lower bound', 0, {'ref': 'D'}),
                row('newfam', 'x', 'lower bound', 0, {'ref': 'E'})]
        out = C.compare_catalogue(rows, self.CAT)
        self.assertEqual([r['snapshot'] for r in rows], ['', 'changed', 'new', '', 'new variant', 'new family'])
        self.assertEqual(out['new_families'], ['newfam'])
        self.assertEqual(out['new_variants'], [('fam', 'w'), ('newfam', 'x')])
        self.assertEqual(out['removed'], [('fam', 'gone', 'open question', '0')])

    def test_moved_record(self):
        rows = [row('fam', 'v', 'result', 0, {'ref': 'Z'}), row('fam', 'v', 'result', 1, {'ref': 'A', 'time': 'O(n)'})]
        C.compare_catalogue(rows, self.CAT)
        self.assertEqual([r['snapshot'] for r in rows], ['changed', 'moved'])

    def test_new_family_is_untriaged_not_fatal(self):
        new = row('newfam', 'x', 'lower bound', 0, {'ref': 'E', 'bound': 'Omega(n)'}, snapshot='new family')
        new['reason'] = 'scoped claim withheld (see generator evidence)'
        self.assertEqual(C.classify_or_untriaged(new)[0], 'n')
        old = dict(new, snapshot='')
        with self.assertRaisesRegex(ValueError, 'Unclassified entry'):
            C.classify_or_untriaged(old)


if __name__ == '__main__':
    unittest.main()
