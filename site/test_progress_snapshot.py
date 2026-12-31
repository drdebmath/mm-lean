#!/usr/bin/env python3
"""Non-writing tests for work-registry snapshot presentation."""
import copy
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
progress = runpy.run_path(str(ROOT / 'site/build_progress.py'), run_name='progress_test')
render = progress['dependency_queues']


def fixture():
    keys = ('source_records', 'generated_ids', 'fresh_source_reviews',
            'source_audits_pending', 'excluded_source_records',
            'artifact_link_audits_pending', 'legacy_work_groups')
    return {'counts': dict.fromkeys(keys, 0), 'queues': {}, 'source_records': [],
            'tasks': [], 'source_result_validation': {}}


class SnapshotPresentationTests(unittest.TestCase):
    def setUp(self):
        self.registry = fixture()

    def display(self):
        with patch.dict(render.__globals__, {'read': lambda _: json.dumps(self.registry)}), \
             patch('os.path.isfile', return_value=True):
            return render()

    def test_historical_records_and_escaping_preserve_data(self):
        record = {'result_id': '<id & "x">', 'scope': '<scope & "x">',
                  'source_ids': ['<source & "x">'], 'status': 'VERIFIED',
                  'checked_sources': {'proof.lean': 'old-hash'},
                  'audit': {'exports': ['actual.proof']}}
        self.registry['source_result_validation'] = {'record': record, 'bad<key>': None,
                                                     'empty': {}, 'partial': {'result_id': 'partial'}}
        before = copy.deepcopy(self.registry)
        output = self.display()
        self.assertIn('snapshot claims: 4', output)
        self.assertIn('current freshness is unverified', output)
        self.assertIn('Stale or missing evidence does not imply the result is false', output)
        self.assertIn('not the presence or validity of proof evidence', output)
        self.assertEqual(output.count('Historical record</td>'), 1)
        self.assertEqual(output.count('Malformed entry</td>'), 3)
        for text in ('&lt;id &amp; &quot;x&quot;&gt;', '&lt;scope &amp; &quot;x&quot;&gt;',
                     '&lt;source &amp; &quot;x&quot;&gt;', 'bad&lt;key&gt;'):
            self.assertIn(text, output)
        self.assertNotIn('<scope', output)
        self.assertNotIn('evidence is retained', output)
        self.assertNotIn('Verified scope', output)
        self.assertEqual(self.registry, before)

    def test_collections_missing_invalid_and_empty(self):
        self.registry.pop('source_result_validation')
        self.assertIn('snapshot collection unavailable or invalid', self.display())
        for value in (None, [], 'invalid', 42):
            with self.subTest(value=value):
                self.registry['source_result_validation'] = value
                output = self.display()
                self.assertIn('snapshot collection unavailable or invalid', output)
                self.assertIn('does not imply any result is false', output)
                self.assertNotIn('snapshot claims: 0', output)
                self.assertNotIn('evidence is retained', output)
        self.registry['source_result_validation'] = {}
        output = self.display()
        self.assertIn('snapshot claims: 0', output)
        self.assertNotIn('Malformed entry</td>', output)
        self.assertNotIn('evidence is retained', output)

    def test_all_task_statuses_historical_escaped_and_malformed(self):
        self.registry['tasks'] = [
            {'id': 'frontier/one', 'title': '<frontier>', 'status': 'DONE_AFTER_VALIDATION',
             'details': {'draft_status': '<draft & text>', 'deliverable': '<deliver>',
                         'effort_band': '<effort>'}},
            {'id': 'prereq/one', 'title': '<shared>', 'status': 'VERIFIED_BY_SOURCE_CERTIFICATE'},
            {'id': 'frontier/two', 'title': 'missing'},
            {'id': 'prereq/two', 'title': 'invalid', 'status': {'bad': 1}},
            {'id': 'prereq/three', 'title': 'empty', 'status': ''},
            {'id': 'frontier/three', 'title': 'escaped', 'status': '<status &>'},
        ]
        output = self.display()
        for status in ('DONE_AFTER_VALIDATION', 'VERIFIED_BY_SOURCE_CERTIFICATE',
                       '&lt;status &amp;&gt;'):
            self.assertIn('Historical snapshot status: ' + status + '; current validity unverified', output)
        self.assertEqual(output.count('Historical snapshot status: Unavailable or malformed; '
                                      'current validity unverified'), 3)
        for text in ('&lt;frontier&gt;', '&lt;shared&gt;', '&lt;draft &amp; text&gt;',
                     '&lt;deliver&gt;', '&lt;effort&gt;'):
            self.assertIn(text, output)
        self.assertIn('Historical snapshot text (not current verification):', output)
        self.assertNotIn('<draft', output)

    def test_artifact_counts_are_scoped_snapshot_not_live_proof_status(self):
        self.registry['counts']['artifact_link_audits_pending'] = 204
        output = self.display()
        self.assertIn('<b>204</b> local file records await linkage audit', output)
        self.assertIn('historical, scoped snapshot, not a current inventory or theorem discovery', output)
        self.assertIn('python3 scripts/build_statement_catalogue.py --audit-artifacts', output)
        self.assertIn('does not certify proof status or discover all Lean theorems', output)

    def test_checkpoint_is_in_page_and_preserves_qualifiers(self):
        checkpoint = progress['formalization_checkpoint']()
        page = (ROOT / 'site/progress.html').read_text(encoding='utf-8')
        self.assertEqual(page.count(checkpoint), 1)
        for text in ('not a source certification',
                     'These are not executions of Q4',
                     'conditional on graph closure and safety',
                     'not a certified paper algorithm',
                     'validated as metadata only',
                     'backend exports, aliases, proof reuse and derived exactness are not independent results'):
            self.assertIn(text, checkpoint)
        self.assertNotIn('17/0', page)
        self.assertNotIn('assumption values defined in Lean (8 missing', page)

    def test_grid_time_row_adds_exactly_one_claim(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/dispersion.md'
        current = table.read_text(encoding='utf-8')
        row = next(line for line in current.splitlines()
                   if line.startswith('| `obligation_lb_Kshemkalyani2020Grids_grid_0` |'))
        # 6 Nov 2026 (later): the generated discharge has its non-vacuity witness, the
        # uniform solver of the same model (UniformRotorSolver.solver_grid), so the row is
        # plain PROVED; the movement relaxation and the 5 Nov discharge are kept as history
        self.assertIn('| PROVED — 6 Nov 2026 (uniform solver)', row)
        self.assertIn('UniformRotorRows.obligation_lb_Kshemkalyani2020Grids_grid_0_nonvacuous', row)
        self.assertIn('PROVED (EXPLICIT MOVEMENT RELAXATION)', row)   # the history is kept
        self.assertIn('PROVED over the generated `model_grid`', row)
        baseline_row = ' | '.join(row.split(' | ')[:-1]) + ' | STATED ONLY |'
        baseline = current.replace(row, baseline_row)
        after = count('dispersion')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('dispersion')[0]
        # the generated obligation with its non-vacuity witness: one proved claim
        self.assertEqual(after['proved'], before['proved'] + 1)
        self.assertEqual(after['stated'], before['stated'] - 1)
        for key in ('restricted', 'refuted', 'pending', 'vacuous', 'partial'):
            self.assertEqual(after[key], before[key])

    def test_wireless_exports_add_three_rows_not_three_independent_results(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/evacuation-line.md'
        current = table.read_text(encoding='utf-8')
        names = ('obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0',
                 'obligation_lb_Bampas2019Speeds_line_wireless_1',
                 'obligation_optimal_time_line_wireless')
        baseline = current
        for name in names:
            row = next(line for line in current.splitlines()
                       if line.startswith('| ') and f'`{name}`' in line)
            self.assertIn('| **PROVED** |', row)
            baseline = baseline.replace(row, row.replace('| **PROVED** |', '| **STATED ONLY** |'))
        after = count('evacuation')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('evacuation')[0]
        self.assertEqual(after['proved'], before['proved'] + 3)
        self.assertIn('one independent lower-bound result', progress['formalization_checkpoint']())
        data = json.loads((ROOT / 'data/source-result-validation.json').read_text())
        owners = [e for e in data['entries']
                  if e.get('result_id') == 'wireless-line-evacuation-ratio-three-obstruction']
        self.assertEqual(len(owners), 1)
        owned = owners[0]['ownership']
        self.assertEqual(owned['canonical_theorem'],
                         'MobilityMatters.Survey.EvacuationLine.TwoRunLower.ratio_ge_three')
        for export in ('czyzowicz_lower', 'bampas_lower_two', 'wireless_optimal'):
            self.assertIn('MobilityMatters.Survey.EvacuationLine.WirelessBridge.' + export,
                          owned['exports'])

    def test_f2f_upper_adds_two_exports_of_one_reused_adapter(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/evacuation-line.md'
        current = table.read_text(encoding='utf-8')
        names = ('obligation_BaezaYates1995Parallel_line_f2f_0',
                 'obligation_Chrobak2015GroupSearch_line_f2f_1')
        baseline = current
        for name in names:
            row = next(line for line in current.splitlines()
                       if line.startswith('| ') and f'`{name}`' in line)
            self.assertIn('| **PROVED** |', row)
            baseline = baseline.replace(row, row.replace('| **PROVED** |', '| **STATED ONLY** |'))
        after = count('evacuation')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('evacuation')[0]
        self.assertEqual(after['proved'], before['proved'] + 2)
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('one synchronized-doubling adapter', checkpoint)
        self.assertIn('stronger scale-free statement are not transcribed', checkpoint)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        owners = [e for e in entries if e.get('result_id') == 'face-to-face-line-evacuation-doubling-upper']
        self.assertEqual(len(owners), 1)
        self.assertEqual(len(owners[0]['ownership']['exports']), 5)

    def test_rays_rows_restated_by_audit_228_and_pair_proof_shared(self):
        # Audit #228 (accepted 20 Nov 2026) restated the three rays-junction rows on the
        # generated model; the former per-m proofs are retired to remarks, so the rows
        # are STATED ONLY until proof task #388 lands.
        table = ROOT / 'verify/survey/evacuation-line.md'
        current = table.read_text(encoding='utf-8')
        names = ('obligation_Brandt2020Rays_rays_junction_0',
                 'obligation_lb_Brandt2020Rays_rays_junction_0',
                 'obligation_optimal_time_rays_junction')
        for name in names:
            row = next(line for line in current.splitlines()
                       if line.startswith('| ') and f'`{name}`' in line)
            self.assertIn('| STATED ONLY |', row)
            self.assertNotIn('| **PROVED** |', row)
            self.assertIn('Audit #228', row)
        self.assertIn('no full varying-team model endpoint', progress['formalization_checkpoint']())
        line = (ROOT / 'MobilityMatters/Survey/EvacuationLineWirelessLower.lean').read_text()
        shared = (ROOT / 'MobilityMatters/Survey/EvacuationPairLower.lean').read_text()
        self.assertIn('PairLower.line_pair_ratio_ge_three', line)
        self.assertNotIn('let H : Set', line)
        two_run = (ROOT / 'MobilityMatters/Survey/EvacuationTwoRunLower.lean').read_text()
        self.assertEqual(shared.count('let H : Set'), 0)
        self.assertIn('TwoRunLower.ratio_ge_three', shared)
        self.assertEqual(two_run.count('let H : Set'), 1)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        owners = [e for e in entries if e.get('result_id') ==
                  'wireless-line-evacuation-ratio-three-obstruction']
        self.assertEqual(len(owners), 1)
        self.assertIn('MobilityMatters.Survey.EvacuationLine.RaysBridge.brandt_lower',
                      owners[0]['ownership']['exports'])

    def test_grid_memory_adds_one_row_with_accounting_limits(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/dispersion.md'
        current = table.read_text(encoding='utf-8')
        row = next(line for line in current.splitlines()
                   if line.startswith('| `obligation_lb_Kshemkalyani2020Grids_grid_1` |'))
        self.assertIn('PROVED (EXPLICIT COUNTED-MEMORY RELAXATION)', row)
        baseline = current.replace(row, ' | '.join(row.split(' | ')[:-1]) + ' | STATED ONLY |')
        after = count('dispersion')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('dispersion')[0]
        self.assertEqual(after['restricted'], before['restricted'] + 1)
        self.assertEqual(after['proved'], before['proved'])
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('recoverable-ID accounting', checkpoint)
        self.assertIn('cross-write simulation and the generated free-ID assembler are not certified', checkpoint)
        self.assertNotIn('the grid memory and upper-bound rows remain open', checkpoint)
        data = json.loads((ROOT / 'data/source-result-validation.json').read_text())
        owners = [e for e in data['entries'] if e.get('result_id') ==
                  'dispersion-square-grid-counted-id-memory-obstruction']
        self.assertEqual(len(owners), 1)
        self.assertEqual(owners[0]['ownership']['canonical_theorem'],
                         'MobilityMatters.Survey.Dispersion.GridMemory.bits_lower_of_reaches')

    def test_oriented_rows_reuse_existing_two_canonical_owners(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/dispersion.md'
        current = table.read_text(encoding='utf-8')
        baseline = current
        # Since 6 Nov 2026 (team from the instance) row `_1` is the counted-memory corollary
        # (restricted); row `_0` is plain PROVED (later on 6 Nov: the generated discharge with
        # the uniform solver), and keeps the movement relaxation
        # (`GridOrientedExport.orientedtime`) as history.  Both reuse the two canonical owners.
        for suffix, mark in (('0', 'GridOrientedExport.orientedtime'), ('1', 'COROLLARY')):
            name = 'obligation_lb_Kshemkalyani2020Grids_grid_oriented_' + suffix
            row = next(line for line in current.splitlines()
                       if line.startswith(f'| `{name}` |'))
            self.assertIn(mark, row)
            baseline = baseline.replace(row, ' | '.join(row.split(' | ')[:-1]) + ' | STATED ONLY |')
        after = count('dispersion')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('dispersion')[0]
        self.assertEqual(after['restricted'], before['restricted'] + 1)
        self.assertEqual(after['proved'], before['proved'] + 1)
        self.assertIn('zero new independent proofs', progress['formalization_checkpoint']())
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        for owner, export in (
            ('dispersion-square-grid-time-obstruction', 'orientedtime'),
            ('dispersion-square-grid-counted-id-memory-obstruction', 'orientedmemory')):
            matches = [e for e in entries if e.get('result_id') == owner]
            self.assertEqual(len(matches), 1)
            self.assertIn('MobilityMatters.Survey.Dispersion.GridOrientedExport.' + export,
                          matches[0]['ownership']['exports'])

    def test_disk_three_sector_adds_one_concrete_upper_row(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/evacuation-disk.md'
        current = table.read_text(encoding='utf-8')
        name = 'obligation_Czyzowicz2014Evacuating_disk_three_f2f_0'
        row = next(line for line in current.splitlines()
                   if line.startswith('| ') and f'`{name}`' in line and '| **PROVED** |' in line)
        baseline = current.replace(row, row.replace('| **PROVED** |', '| **STATED ONLY** |'))
        after = count('evacuation')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('evacuation')[0]
        self.assertEqual(after['proved'], before['proved'] + 1)
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('3 + 2π/3', checkpoint)
        self.assertIn('actual discovery and communication', checkpoint)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        owners = [e for e in entries if e.get('result_id') == 'disk-three-face-to-face-sector-upper']
        self.assertEqual(len(owners), 1)
        self.assertEqual(owners[0]['ownership']['canonical_theorem'],
                         'MobilityMatters.Survey.EvacuationDisk.Sector.Assembled.all_teams_upper')
        self.assertIn('MobilityMatters.Survey.EvacuationDisk.ThreeSector.source_upper',
                      owners[0]['ownership']['exports'])
        self.assertEqual(len(owners[0]['ownership']['evidence_files']), 14)
        self.assertIn('MobilityMatters.Survey.EvacuationDisk.ThreeSector.Assembled.source_upper',
                      owners[0]['ownership']['exports'])

    def test_disk_two_wireless_two_backends_add_only_one_row(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/evacuation-disk.md'
        current = table.read_text(encoding='utf-8')
        name = 'obligation_Czyzowicz2014Evacuating_disk_two_wireless_0'
        row = next(line for line in current.splitlines()
                   if line.startswith('| ') and f'`{name}`' in line and '| **PROVED** |' in line)
        baseline = current.replace(row, row.replace('| **PROVED** |', '| **STATED ONLY** |'))
        after = count('evacuation')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('evacuation')[0]
        self.assertEqual(after['proved'], before['proved'] + 1)
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('1 + 2π/3 + √3', checkpoint)
        self.assertIn('every well-formed instance of the unchanged generated model', checkpoint)
        self.assertIn('One new row, two backend exports', checkpoint)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        owners = [e for e in entries if e.get('result_id') == 'disk-two-wireless-opposite-arcs-upper']
        self.assertEqual(len(owners), 1)
        ownership = owners[0]['ownership']
        self.assertEqual(ownership['canonical_theorem'],
                         'MobilityMatters.Survey.EvacuationDisk.TwoWireless.source_upper')
        self.assertIn('MobilityMatters.Survey.EvacuationDisk.TwoWireless.Assembled.source_upper',
                      ownership['exports'])
        self.assertEqual(len(ownership['evidence_files']), 6)

    def test_native_disk_exports_retain_single_source_row_and_owner(self):
        current = (ROOT / 'verify/survey/evacuation-disk.md').read_text(encoding='utf-8')
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        for variant, owner, namespace in (
            ('disk_three_f2f', 'disk-three-face-to-face-sector-upper', 'ThreeSector'),
            ('disk_two_wireless', 'disk-two-wireless-opposite-arcs-upper', 'TwoWireless'),
        ):
            name = 'obligation_Czyzowicz2014Evacuating_' + variant + '_0'
            rows = [line for line in current.splitlines()
                    if line.startswith('| ') and f'`{name}`' in line and '| **PROVED** |' in line]
            self.assertEqual(len(rows), 1)
            backend = 'MobilityMatters.Survey.EvacuationDisk.' + namespace + '.Assembled.source_upper'
            matches = [e for e in entries if backend in e.get('ownership', {}).get('exports', [])]
            self.assertEqual([e['result_id'] for e in matches], [owner])
            self.assertFalse(any(e.get('ownership', {}).get('canonical_theorem') == backend
                                 for e in entries))
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('first-world discovery and meeting witnesses', checkpoint)
        self.assertIn('no additional row or owner', checkpoint)

    def test_many_f2f_numeric_family_reuses_existing_owner(self):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        table = ROOT / 'verify/survey/evacuation-disk.md'
        current = table.read_text(encoding='utf-8')
        name = 'obligation_Czyzowicz2014Evacuating_disk_many_f2f_0'
        row = next(line for line in current.splitlines()
                   if line.startswith('| ') and f'`{name}`' in line and '| **PROVED** |' in line)
        baseline = current.replace(row, row.replace('| **PROVED** |', '| **STATED ONLY** |'))
        after = count('evacuation')[0]
        def before_read(path):
            return baseline if Path(path).resolve() == table.resolve() else original_read(path)
        with patch.dict(count.__globals__, {'read': before_read}):
            before = count('evacuation')[0]
        self.assertEqual(after['proved'], before['proved'] + 1)
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('for every k ≥ 1', checkpoint)
        self.assertIn('generator and obligation now preserve this full numerical', checkpoint)
        self.assertIn('no tracker override was used', checkpoint)
        self.assertNotIn(name, progress['weakened_obligations']())
        self.assertIn('One additional upper row, no additional owner', checkpoint)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        primary = 'MobilityMatters.Survey.EvacuationDisk.Sector.Assembled.all_teams_upper'
        owners = [e for e in entries if e.get('ownership', {}).get('canonical_theorem') == primary]
        self.assertEqual([e['result_id'] for e in owners], ['disk-three-face-to-face-sector-upper'])
        self.assertIn('MobilityMatters.Survey.EvacuationDisk.Sector.Assembled.source_upper',
                      owners[0]['ownership']['exports'])
        self.assertEqual(owners[0]['ownership']['contract_id'],
                         'unit-disk-positive-team-sector-f2f-real-upper-v2')

    def test_native_line_backends_do_not_duplicate_rows_or_owners(self):
        table = (ROOT / 'verify/survey/evacuation-line.md').read_text(encoding='utf-8')
        for name in ('obligation_BaezaYates1995Parallel_line_f2f_0',
                     'obligation_Chrobak2015GroupSearch_line_f2f_1',
                     'obligation_BaezaYates1995Parallel_line_wireless_0',
                     'obligation_Bampas2019Speeds_line_wireless_1'):
            rows = [line for line in table.splitlines() if line.startswith('| ')
                    and f'`{name}`' in line and '| **PROVED** |' in line]
            self.assertEqual(len(rows), 1)
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('ratio × exit distance', checkpoint)
        self.assertIn('no new mathematical results or rows', checkpoint)
        self.assertIn('Native F2F lower-nine, distinct speeds and rays remain open', checkpoint)
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        by_id = {e['result_id']: e for e in entries}
        f2f = by_id['face-to-face-line-evacuation-doubling-upper']['ownership']
        self.assertEqual(f2f['canonical_theorem'],
                         'MobilityMatters.Survey.EvacuationLine.DoublingAdapter.line_f2f_atMost_nine')
        self.assertIn('MobilityMatters.Survey.EvacuationLine.Native.F2F.nativeModelLineF2Fupper9',
                      f2f['exports'])
        # The evidence list grows as engine files gain ownership (19 Nov 2026: 11); require the core six.
        self.assertGreaterEqual(len(f2f['evidence_files']), 6)
        wireless = by_id['wireless-line-evacuation-ratio-three-obstruction']['ownership']
        self.assertIn('MobilityMatters.Survey.EvacuationLine.Native.Wireless.nativeModelLineWirelessUpper3',
                      wireless['components'])
        self.assertGreaterEqual(len(wireless['evidence_files']), 12)
        self.assertFalse(any(e['result_id'].startswith('native-line-') for e in entries))

    def test_native_wireless_lower_is_existing_pair_owner_and_rows(self):
        text = (ROOT / 'verify/survey/evacuation-line.md').read_text(encoding='utf-8')
        for name in ('obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0',
                     'obligation_lb_Bampas2019Speeds_line_wireless_1',
                     'obligation_optimal_time_line_wireless'):
            rows = [line for line in text.splitlines() if line.startswith('| ')
                    and f'`{name}`' in line and '| **PROVED** |' in line]
            self.assertEqual(len(rows), 1)
            self.assertIn('Native.WirelessLower.', rows[0])
        entries = json.loads((ROOT / 'data/source-result-validation.json').read_text())['entries']
        primary = 'MobilityMatters.Survey.EvacuationLine.TwoRunLower.ratio_ge_three'
        owners = [e for e in entries if e.get('ownership', {}).get('canonical_theorem') == primary]
        self.assertEqual([e['result_id'] for e in owners],
                         ['wireless-line-evacuation-ratio-three-obstruction'])
        ownership = owners[0]['ownership']
        self.assertEqual(ownership['contract_id'],
                         'two-actual-runs-separated-exits-unit-speed-real-ratio-v3')
        self.assertIn('MobilityMatters.Survey.EvacuationLine.PairLower.pair_ratio_ge_three',
                      ownership['exports'])
        self.assertIn('MobilityMatters.Survey.EvacuationLine.Native.WirelessLower.native_real_lower',
                      ownership['exports'])
        self.assertIn('MobilityMatters.Survey.EvacuationLine.Native.WirelessLower.native_nonvacuous',
                      ownership['components'])
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('two legal admitted worlds', checkpoint)
        self.assertIn('an admitted cost-two candidate', checkpoint)

    def test_source_owner_inventory_links_do_not_promote_results(self):
        doc = json.loads((ROOT / 'data/source-result-validation.json').read_text())
        entries = doc['entries']
        rows = [(e, link) for e in entries
                for link in e.get('ownership', {}).get('obligation_links', [])]
        self.assertEqual(len(rows), 13)
        self.assertEqual(len({link['source_id'] for _, link in rows}), 13)
        self.assertEqual(len({e['result_id'] for e, _ in rows}), 7)
        for entry, link in rows:
            self.assertEqual(entry['status'], 'OWNERSHIP_ONLY')
            self.assertEqual(entry['source_ids'], [])
            self.assertIn(link['theorem'], entry['ownership']['exports'])
        upper = next(e for e in entries if e['result_id'] == 'wireless-line-opposite-direction-upper')
        self.assertEqual(upper['ownership']['canonical_theorem'],
                         'MobilityMatters.Survey.EvacuationLine.WirelessClonedUpper.cloned_real_exact')
        self.assertIn('MobilityMatters.Survey.EvacuationLine.line_wireless_result',
                      upper['ownership']['alternative_proofs'])
        self.assertEqual(upper['ownership']['aliases'], {})
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('27 explicit canonical ownership entries', checkpoint)
        self.assertIn('inventory links only, not proof or source certification', checkpoint)
        self.assertIn('stored full work-registry snapshot remains historical', checkpoint)

    def test_linked_source_drift_checkpoint_stays_blocked(self):
        checkpoint = progress['formalization_checkpoint']()
        self.assertIn('all thirteen remain blocked by whole-file hash drift', checkpoint)
        self.assertIn('No hashes or certificates were refreshed', checkpoint)
        self.assertIn('model/default semantics were not audited', checkpoint)
        self.assertIn('verify/linked-source-drift.md', checkpoint)

    def test_counts_are_escaped(self):
        for key in self.registry['counts']:
            self.registry['counts'][key] = f'<script>{key}&</script>'
        output = self.display()
        for key in self.registry['counts']:
            self.assertIn(f'&lt;script&gt;{key}&amp;&lt;/script&gt;', output)
            self.assertNotIn(f'<script>{key}', output)


class ModelPageTests(unittest.TestCase):
    """The model-by-model page: structure, honest counts, the focus model's plan."""

    @classmethod
    def setUpClass(cls):
        progress['build'].__globals__['WEAK'] = progress['weakened_obligations']()
        cls.records = progress['family_records']()
        cls.tot = progress['totals'](cls.records)
        cls.page = (ROOT / 'site/progress.html').read_text(encoding='utf-8')

    def test_sections_in_order_focus_model_first(self):
        ids = ['id="headline"', 'id="focus"', 'id="model-mobile-agents-on-graphs"',
               'id="model-mobile-robots-in-the-plane"', 'id="model-search-in-geometric-domains"',
               'id="model-programmable-matter"', 'id="more"']
        positions = [self.page.index(i) for i in ids]
        self.assertEqual(positions, sorted(positions))
        # the long historical material sits inside closed <details>, below the models
        history = self.page.index('<details id="history">')
        self.assertGreater(history, self.page.index('id="more"'))
        self.assertGreater(self.page.index('id="canonical-formalization-checkpoint"'), history)
        self.assertGreater(self.page.index('<details id="pipeline">'), self.page.index('id="more"'))

    def test_families_grouped_by_their_survey_model(self):
        by = {r['fam']: r['model'] for r in self.records}
        self.assertEqual(by['dispersion'], 'mobile-agents-on-graphs')
        self.assertEqual(by['exploration'], 'mobile-agents-on-graphs')
        self.assertEqual(by['evacuation'], 'search-in-geometric-domains')
        self.assertEqual(by['gathering'], 'mobile-robots-in-the-plane')
        self.assertEqual(by['leader-election-amoebots'], 'programmable-matter')
        section = self.page[self.page.index('id="model-mobile-agents-on-graphs"'):
                            self.page.index('id="model-mobile-robots-in-the-plane"')]
        self.assertIn('<b>dispersion</b>', section)
        self.assertNotIn('<b>evacuation</b>', section)

    def test_counts_come_from_the_data_and_partition_the_obligations(self):
        import sys; sys.path.insert(0, str(ROOT / 'scripts')); import claims_source
        claims = claims_source.claims_text(str(ROOT))
        import re
        n = len(re.findall(r'^def (?:obligation_|open_)\w+ (?:\(M : Model(?:WithClass|\.With(?:Nat|Real) [^)]*)?\)|: Prop :=)', claims, re.M))
        self.assertEqual(self.tot['obligations'], n)
        parts = sum(self.tot[k] for k in progress['CLASS_KEYS']) + self.tot['untracked'] + self.tot['excluded']
        self.assertEqual(parts, n)
        self.assertIn(f'<b>{self.tot["proved"]}</b> of the survey\'s <b>{n}</b> generated obligations',
                      self.page)
        # the survey data is read from its per-section folders: variants are not zero
        self.assertGreater(self.tot['variants'], 200)

    def test_coverage_denominator_and_missing_entries(self):
        import json
        import re
        report = (ROOT / 'verify/survey/00-coverage.md').read_text()
        summary = json.loads(re.search(r'<!-- coverage-summary: (.+?) -->', report).group(1))
        sentence = (f'{summary["without_definition"]} of {summary["entries"]} survey entries '
                    'have no generated obligation.')
        # Derived from the data, not frozen (15 Nov 2026): the generated definitions are counted in
        # the claims files, and every survey entry either has one or is counted as missing.
        defs = sum(len(re.findall(r'^def (?:obligation_|open_)\w+', p.read_text(), flags=re.M))
                   for p in (ROOT / 'MobilityMatters/Formalization/Claims').rglob('*.lean'))
        self.assertEqual(summary['definitions'], defs)
        # Derived from the survey data (19 Nov 2026): the frozen 2006 went stale as the survey grew.
        problems = [json.loads(q.read_text()) for q in (ROOT.parent / 'MobilityMatters/data/problems').rglob('*.json')]
        self.assertEqual(summary['entries'], sum(len(v.get(f) or []) for pr in problems for v in pr.get('variants', [])
                                                 for f in ('results', 'lower_bounds', 'optimality', 'open')))
        self.assertLessEqual(summary['without_definition'], summary['entries'])
        self.assertIn(sentence, self.page)
        home = (ROOT / 'site/index.html').read_text()
        self.assertIn(f'of {defs} generated obligations<br>', home)
        self.assertIn(sentence, home)
        self.assertNotIn(f'of {defs} survey obligations', home)

    def test_classification_of_status_cells(self):
        classify = progress['classify']
        cases = {
            'PROVED': 'proved',
            'PROVED** (GENERATED `MODEL_BASE`, 2 NOV 2026): `X`': 'proved',
            'PROVED (SUB-FAMILY): `X` (PAPERPATHMODEL); GENERATED MODEL: NO DISCHARGE '
            '(THE VACUOUS ONE WAS WITHDRAWN WITH S11)': 'restricted',
            'PROVED (SUB-FAMILY: `N ≥ 6`), UPGRADE OF A `VACUOUS`': 'restricted',
            'PROVED (EXPLICIT MOVEMENT RELAXATION)**': 'restricted',
            'PROVED (PAPER MODEL)': 'restricted',
            'PROVED (IN THE MODEL OF THE LIBRARY)': 'restricted',
            'PROVED (WEAKENED)': 'restricted',
            'PROVED (NON-VACUITY PENDING)': 'pending',
            'PROVED (VACUOUS) (`LB_X_VACUOUS`)': 'vacuous',
            'PROVED (VACUOUS) (IN THE MODEL OF THE LIBRARY)': 'vacuous',
            'NEGATION PROVED': 'refuted',
            'STATED ONLY (AS ROW 8)': 'stated',
        }
        for cell, cls in cases.items():
            with self.subTest(cell=cell):
                self.assertEqual(classify(cell), cls)
        self.assertEqual(classify('PROVED', weak=True), 'restricted')

    def test_how_many_question_counts_only_with_an_explicit_value(self):
        # AGENTS.md, 12 Nov 2026: a bare `∃ c, …ComplexityIs M c` follows from any one solver
        book = progress['book']
        bare = frozenset({'open_x_0'})
        cases = [
            ('open_x_0', 'PROVED', 'vacuous'),
            ('open_x_0', 'PROVED — 12 NOV 2026: `NAME` (BY THE LEAST COUNT)', 'vacuous'),
            ('open_x_0', 'PROVED — ANSWERED: `AGENTCOMPLEXITYIS ASSEMBLE 3`', 'proved'),
            ('open_x_0', 'PROVED: `COLOURCOMPLEXITYIST M.MODEL 2`', 'proved'),
            ('open_x_0', 'PROVED: `AGENTCOMPLEXITYISON MODEL_RING (FUN W => 5 ∣ M.SIZE W) 7`',
             'proved'),
            ('open_x_0', 'PROVED: `AGENTCOMPLEXITYISON MODEL_RING (FUN W => 5 ∣ M.SIZE W) C`',
             'vacuous'),
            ('open_x_0', 'PARTIAL: 2 ≤ C ≤ 5', 'partial'),
            ('open_x_0', 'STATED ONLY', 'stated'),
            ('open_x_0', 'PROVED (SUB-FAMILY)', 'restricted'),
            ('open_y_0', 'PROVED', 'proved'),
        ]
        for name, cell, cls in cases:
            with self.subTest(name=name, cell=cell):
                self.assertEqual(book(name, cell, bare), cls)

    def test_live_how_many_questions_and_the_answered_grid_row(self):
        bare = progress['bare_complexity_questions']()
        self.assertIn('open_ring_fsync_perpetual_crash_exploration_luminous_0', bare)
        self.assertIn('open_grid_fsync_stop_exploration_luminous_0', bare)
        self.assertIn('open_ring_oblivious_exploration_2', bare)
        rows = progress['family_rows']
        name = 'open_grid_fsync_stop_exploration_luminous_0'
        self.assertEqual(rows('exploration-luminous')[name], 'proved')
        # without the explicit value the same row does not count
        original_read = rows.__globals__['read']
        path = ROOT / 'verify/survey/exploration-luminous.md'
        current = path.read_text(encoding='utf-8')
        self.assertIn('`AgentComplexityIs assemble 3`', current)
        changed = current.replace('`AgentComplexityIs assemble 3`', 'the least team')
        def changed_read(p):
            return changed if Path(p).resolve() == path.resolve() else original_read(p)
        with patch.dict(rows.__globals__, {'read': changed_read}):
            self.assertEqual(rows('exploration-luminous')[name], 'vacuous')

    def _swap(self, fam, table, name, old, new):
        count = progress['family_counts']
        original_read = count.__globals__['read']
        path = ROOT / 'verify/survey' / table
        current = path.read_text(encoding='utf-8')
        # the row in force: a later table of the tracker overrides an earlier one
        row = [line for line in current.splitlines()
               if line.startswith(f'| `{name}` |')][-1]
        self.assertIn(old, row)
        changed = current.replace(row, row.replace(old, new, 1))
        def changed_read(p):
            return changed if Path(p).resolve() == path.resolve() else original_read(p)
        before = count(fam)[0]
        with patch.dict(count.__globals__, {'read': changed_read}):
            after = count(fam)[0]
        return before, after

    def test_sub_family_rows_are_not_promoted(self):
        before, after = self._swap('dispersion', 'dispersion.md',
                                   'obligation_lb_Augustine2018Tradeoffs_byzantine_2',
                                   'PROVED (SUB-FAMILY)', 'STATED ONLY (SUB-FAMILY)')
        self.assertEqual(after['restricted'], before['restricted'] - 1)
        self.assertEqual(after['proved'], before['proved'])
        self.assertEqual(after['vacuous'], before['vacuous'])

    def test_generated_ring_time_row_is_proved_with_uniform_solver(self):
        # 6 Nov 2026: after the team switch the generated discharge had no non-vacuity
        # witness (the row was the paper-model discharge, restricted); later that day the
        # uniform solver (UniformRotorSolver.solver_ring) gives it, and the row is PROVED
        before, after = self._swap('dispersion', 'dispersion.md',
                                   'obligation_lb_Kshemkalyani2019Efficient_ring_0',
                                   'PROVED — 6 Nov 2026 (uniform solver)',
                                   'STATED ONLY — 6 Nov 2026 (uniform solver)')
        self.assertEqual(after['proved'], before['proved'] - 1)
        self.assertEqual(after['restricted'], before['restricted'])

    def test_generated_directed_time_row_is_proved_with_uniform_solver(self):
        # the row was PROVED (NON-VACUITY PENDING) until the uniform solver of 6 Nov 2026; since
        # 12 Nov 2026 it is proved over the directed engine with the rotor program as witness
        # (DirectedRows.rotor_solves); marking it pending again moves it back
        before, after = self._swap('dispersion', 'dispersion.md',
                                   'obligation_lb_Italiano2022Directed_directed_0',
                                   'PROVED — 12 Nov 2026, over the directed engine',
                                   'PROVED (NON-VACUITY PENDING) — 12 Nov 2026, over the directed engine')
        self.assertEqual(after['pending'], before['pending'] + 1)
        self.assertEqual(after['proved'], before['proved'] - 1)

    def test_crash_time_rows_are_proved_with_crash_tolerant_solver(self):
        # 6 Nov 2026 (later): the parity rotor-router (CrashRotorSolver.solver_crash*) is the
        # non-vacuity witness of the three crash time rows in their generated models
        rows = progress['family_rows']('dispersion')
        for name in ('obligation_lb_Kshemkalyani2019Efficient_crash_0',
                     'obligation_lb_Kshemkalyani2020Grids_crash_grid_0',
                     'obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0'):
            self.assertEqual(rows.get(name), 'proved')
        before, after = self._swap('dispersion', 'dispersion.md',
                                   'obligation_lb_Kshemkalyani2019Efficient_crash_0',
                                   'PROVED — 6 Nov 2026 (uniform crash-tolerant solver)',
                                   'PROVED (SUB-FAMILY) — 6 Nov 2026 (uniform crash-tolerant solver)')
        self.assertEqual(after['proved'], before['proved'] - 1)
        self.assertEqual(after['restricted'], before['restricted'] + 1)

    def test_non_vacuity_pending_row_is_its_own_category(self):
        # a pending row is its own category, never counted as proved
        self.assertEqual(progress['classify']('PROVED (NON-VACUITY PENDING)'), 'pending')
        self.assertEqual(progress['classify']('PROVED'), 'proved')
        # the Diks row was promoted on 2 Nov once CHOOSE-NEXT certified non-vacuity
        rows = progress['family_rows']('exploration')
        self.assertEqual(rows.get('obligation_lb_Diks2004Tree_trees_perpetual_0'), 'proved')
        self.assertIn('non-vacuity pending', self.page)

    def test_plan_parser_reads_tags_steps_and_falls_back(self):
        plan = progress['progress_plan']
        text = ('## 1. Defects\n\nD1. **[REPAIRED 1 Nov]** **First defect.** text\n\n'
                'D2. **[IMPLEMENTED 2 Nov: `x`]** **Second.** text\n\n'
                'D3. **Third.** text *Repair:* do it. More.\n\n'
                '## 2. Order\n\n**Phase A: repairs (D1–D3)** — x\n\n'
                '**Phase B: blocks** — B1, B3 DONE 2 Nov; B2 ring DONE (`f`):\n'
                '1. *One:* a\n2. *Two:* b\n3. *Three:* c\n4. *Four:* d\n\n'
                '**Phase C: dispersion lower bounds**\n1. DONE 2 Nov for `base`. x\n2. y\n\n'
                '**Phase D: exploration** (after D2)\n0. DONE 2 Nov: z; non-vacuity needs a solver.\n'
                '1. w\n')
        p = plan.parse_plan(text)
        self.assertTrue(p['parsed'])
        self.assertEqual([(d['id'], d['kind']) for d in p['defects']],
                         [('D1', 'done'), ('D2', 'done'), ('D3', 'open')])
        self.assertEqual(p['defects'][2]['fix'], 'Repair: do it.')
        kinds = {ph['letter']: [s['kind'] for s in ph['steps']] for ph in p['phases']}
        self.assertEqual(kinds['A'], ['done', 'done', 'open'])
        self.assertEqual(kinds['B'], ['done', 'done', 'done', 'open'])
        self.assertEqual(kinds['C'], ['partly', 'open'])
        self.assertEqual(kinds['D'], ['partly', 'open'])
        fallback = plan.parse_plan('nothing here')
        self.assertFalse(fallback['parsed'])
        self.assertEqual([d['id'] for d in fallback['defects']], ['D1', 'D2', 'D3', 'D4', 'D5'])

    def test_live_plan_file_parses(self):
        plan = progress['progress_plan']
        p = plan.parse_plan((ROOT / plan.PLAN_FILE).read_text(encoding='utf-8'))
        self.assertTrue(p['parsed'])
        self.assertEqual([ph['letter'] for ph in p['phases']], ['A', 'B', 'C', 'D'])
        kinds = {d['id']: d['kind'] for d in p['defects']}
        self.assertEqual(kinds['D1'], 'done')
        focus = self.page[self.page.index('id="focus"'):self.page.index('id="model-mobile-agents-on-graphs"')]
        for d in p['defects']:
            self.assertIn(f'<span class="pg-code">{d["id"]}</span>', focus)

    def test_markup_balanced_and_tables_scroll_in_containers(self):
        from html.parser import HTMLParser
        void = {'area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link', 'meta',
                'source', 'track', 'wbr', 'path', 'circle'}
        class Check(HTMLParser):
            def __init__(self):
                super().__init__()
                self.stack, self.errors = [], []
            def handle_starttag(self, tag, attrs):
                if tag not in void:
                    self.stack.append(tag)
            def handle_endtag(self, tag):
                if tag in void:
                    return
                if self.stack and self.stack[-1] == tag:
                    self.stack.pop()
                else:
                    self.errors.append(tag)
        c = Check()
        c.feed(self.page)
        self.assertEqual(c.errors, [])
        self.assertEqual(c.stack, [])
        top = self.page[self.page.index('id="headline"'):self.page.index('id="more"')]
        self.assertEqual(top.count('<table'), top.count('<div class="pg-table"><table'))
        self.assertIn('.pg-table{max-width:100%;overflow-x:auto', self.page)
        self.assertIn('prefers-color-scheme', (ROOT / 'site/style.css').read_text(encoding='utf-8'))


class PlaneAsyncQualifierTests(unittest.TestCase):
    """Since 11 Nov 2026 the plane assembler's ASYNC runs are event runs (stale snapshots,
    robots seen while moving): no plane row may carry the old "(SSYNC SEMANTICS)" qualifier as
    its status -- a row is either a real ASYNC result or back to STATED ONLY."""

    def test_no_plane_row_carries_ssync_semantics(self):
        import re
        marked = []
        for fam in sorted(progress['PLANE_FAMILIES']):
            ids = progress['claim_ids'](fam)
            for path in progress['family_files'](fam):
                for line in Path(path).read_text(encoding='utf-8').splitlines():
                    if not line.startswith('|') or '---' in line:
                        continue
                    cells = [c.strip().upper().strip('*_` ')
                             for c in line.strip().strip('|').split('|')]
                    status = next((c for c in cells if c.startswith('PROVED')), None)
                    if status is None:
                        continue
                    names = re.findall(r"`((?:Claims\.[\w.]+\.)?(?:obligation|open)_\w+)`", line)
                    name = next((n.split('.')[-1] for n in names
                                 if n.split('.')[-1] in ids), None)
                    if name is None:
                        continue
                    if progress['PLANE_ASYNC_QUALIFIER'] in progress['status_qualifier'](status):
                        marked.append((fam, name))
        self.assertEqual(marked, [])

    def test_unmarked_row_is_not_counted_as_proved(self):
        self.assertEqual(progress['classify']('PROVED (TEAM 2) (SSYNC SEMANTICS)'), 'restricted')


if __name__ == '__main__':
    unittest.main()
