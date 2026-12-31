#!/usr/bin/env python3
"""Audit survey-entry coverage without writing or compiling any Lean source.

Replay formalize.emit_problem in memory, intercepting declaration/comment sinks. Actual
coverage is checked against claims_source.claims_files, by family and exact identifier.

The report stamps the digests of the inputs it read (survey, generator, claims, trackers and the
statement catalogue), lists the survey records that are new or changed relative to
`data/statement-catalogue.json`, and computes its reconciliation from the counters of its tables
(repair 4 of the formalisation audit of 23 Nov 2026).

A checked-in definition that matches no survey entry is an orphan. An orphan in a claims file that
an unfinished hub task owns (read-only from the hub database) is reported as pending: an in-flight
audit has written its claims row before its generator patch landed. Any other orphan stops the run.

    python3 scripts/coverage_report.py [--out PATH] [--hub-db PATH] [--catalogue PATH]
"""
import argparse
import collections
import hashlib
import inspect
import json
import os
from pathlib import Path
import re
import sqlite3
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import formalize as F
import claims_source

KINDS = ('result', 'lower bound', 'optimality', 'open question')
REPORT = ROOT / 'verify/survey/00-coverage.md'
SURVEY = ROOT.parent / 'MobilityMatters/data/problems'
CATALOGUE = ROOT / 'data/statement-catalogue.json'
HUB_DB = Path(os.environ.get('LEAN_HUB_DB', '../lean-hub/hub.db'))
#: the statement catalogue's kind names for this report's kinds
CATALOGUE_KIND = {'result': 'result', 'lower bound': 'lower_bound', 'optimality': 'optimality', 'open question': 'open'}
#: hub task states whose claims files may hold a row ahead of the generator
UNFINISHED = ('open', 'planned', 'ready', 'waiting', 'claimed', 'blocked', 'checking')


def audit(catalogue=None):
    actual = {}
    for path in claims_source.claims_files(str(ROOT)):
        text = Path(path).read_text()
        ns = re.findall(r'^namespace (\w+)', text, re.M)
        if len(ns) > 1:
            for name in re.findall(r'^def ((?:obligation_|open_)\w+)\b', text, re.M):
                key = (ns[1], name)
                if key in actual:
                    raise ValueError(f'Duplicate declaration: {key}')
                actual[key] = str(Path(path).relative_to(ROOT))
    rows, current = [], []
    original_def, original_note = F.emit_def, F.emit_note
    originals = {}

    def declaration(out, text, name, vn, prop, notes=()):
        current[-1]['expected'].append(name)
        # 11 Dec 2026 (coordinator): `formalize.emit_def` also emits a companion row beside the
        # original (`COMPANION_ROWS`, hub task 512); the replay must expect it too.
        comp = getattr(F, 'COMPANION_ROWS', {}).get((getattr(out, 'family', None), name))
        if comp and not isinstance(prop, F.VerbatimProp):
            current[-1]['expected'].append(name + comp['suffix'])

    def comment(out, text, notes=()):
        caller = inspect.currentframe().f_back
        current[-1]['notes'].append(' '.join(n.removeprefix('-- ') for n in notes))
        current[-1]['branches'].append(f"scripts/formalize.py:{caller.f_lineno} `{caller.f_code.co_name}` → `emit_note`")

    def wrap(kind, fn):
        def call(prob, variant, *args, **kwargs):
            index, entry = (args[0], args[1]) if kind == 'optimality' else (args[1], args[0])
            # Results with time and moves are separate calls for the same survey entry.
            key = (prob['id'], variant['id'], kind, str(index))
            row = next((r for r in reversed(rows) if r['key'] == key), None)
            if row is None:
                row = dict(key=key, entry=entry, expected=[], notes=[], branches=[])
                rows.append(row)
            current.append(row)
            try:
                return fn(prob, variant, *args, **kwargs)
            finally:
                current.pop()
        return call

    F.emit_def, F.emit_note = declaration, comment
    F.DECLARATIONS_INTERCEPTED = True
    for kind, name in zip(KINDS, ('emit_result', 'emit_lower_bound', 'emit_optimality', 'emit_open')):
        originals[name] = getattr(F, name)
        setattr(F, name, wrap(kind, originals[name]))
    problems = [json.loads(p.read_text()) for p in sorted(SURVEY.rglob('*.json'))]
    try:
        for prob in problems:
            if prob['id'] != 'segment-search':
                F.emit_problem(prob, [])
            else:
                output = []
                F.emit_segment_problem(prob, output)  # includes source fingerprint guard
                names = re.findall(r'^def ((?:obligation_|open_)\w+)\b', '\n'.join(output), re.M)
                for v in prob['variants']:
                    for kind, entries in [('result', v.get('results', [])), ('lower bound', v.get('lower_bounds', [])),
                                          ('optimality', v.get('optimality', {})), ('open question', v.get('open', []))]:
                        pairs = sorted(entries.items()) if isinstance(entries, dict) else enumerate(entries)
                        for i, entry in pairs:
                            expected = [n for n in names if n.endswith('_' + F.variant_name(v) + '_' + str(i))
                                        and n.startswith('obligation_lb_' if kind == 'lower bound' else 'obligation_Kranakis') ] if kind in ('result', 'lower bound') else []
                            rows.append(dict(key=(prob['id'], v['id'], kind, str(i)), entry=entry,
                                             expected=expected, notes=['Tightness summaries repeat the result/lower-bound rows; open questions are prose, not additional claims.'] if not expected else [],
                                             branches=['scripts/formalize.py:7164 `emit_segment_problem` (explicit eight-row migration)'] if not expected else []))
    finally:
        F.emit_def, F.emit_note = original_def, original_note
        F.DECLARATIONS_INTERCEPTED = False
        for name, fn in originals.items():
            setattr(F, name, fn)
    expected_entries = sum(len(v.get(field) or []) for p in problems for v in p.get('variants', [])
                           for field in ('results', 'lower_bounds', 'optimality', 'open'))
    if len(rows) != expected_entries or len({r['key'] for r in rows}) != len(rows):
        raise ValueError('Entry ledger is incomplete or contains duplicate keys')
    snapshot = compare_catalogue(rows, catalogue)
    matched = set()
    for r in rows:
        family, variant, kind, i = r['key']
        r['definitions'] = [n for n in r['expected'] if (F.ident(family), n) in actual]
        matched.update((F.ident(family), n) for n in r['definitions'])
        if not r['definitions']:
            r['reason'] = reason(r)
            if r['expected']:
                r['notes'].append('Generator emits a declaration in memory, but the checked-in claims lack it: ' + ', '.join(r['expected']))
            if kind == 'lower bound' or (kind == 'optimality' and r['entry'].get('status') == 'tight'):
                r['class'], r['feature'] = classify_or_untriaged(r)
    # 9 Dec 2026 (coordinator, after the acceptance of hub task 886): a repair-6 single-half row whose
    # emission depends on another row of `out` (scattering/limited time: `_lower` needs its lower-bound
    # row) is not emitted in the intercepted replay; take its name from the committed ledger instead.
    try:
        ledger = json.loads((ROOT / 'MobilityMatters/Formalization/TightnessLedger.json').read_text())
    except (OSError, ValueError):
        ledger = {}
    by_key = {r['key']: r for r in rows}
    for e in ledger.values():
        if not isinstance(e, dict) or not e.get('stated') or not e.get('family'):
            continue
        r = by_key.get((e['family'], e.get('variant'), 'optimality', e.get('measure')))
        short = e['stated'].split('.')[-1]
        if r is not None and not r['definitions'] and (F.ident(e['family']), short) in actual \
                and (F.ident(e['family']), short) not in matched:
            r['definitions'] = [short]
            r['notes'].append('Matched through the committed TightnessLedger.json (repair 6 single half).')
            r.pop('reason', None)
            matched.add((F.ident(e['family']), short))
    unmatched = sorted(set(actual) - matched)
    return rows, actual, unmatched, len(problems), sum(len(p.get('variants', [])) for p in problems), snapshot


# ---------------------------------------------------------------- snapshot identities

def sha256(data):
    return hashlib.sha256(data).hexdigest()


def tree_digest(paths, base):
    """One digest over (relative path, file digest) pairs, so a rename or an edit changes it."""
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(str(Path(p).relative_to(base)).encode() + b'\0' + sha256(Path(p).read_bytes()).encode() + b'\n')
    return h.hexdigest()


def load_catalogue(path=None):
    path = Path(path or CATALOGUE)
    if not path.exists():
        return None
    data = path.read_bytes()
    cat = json.loads(data)
    cat['_sha256'] = sha256(data)
    cat['_path'] = path
    return cat


def catalogue_key(record):
    """The coverage key of a statement-catalogue record: optimality by measure, the rest by index."""
    kind = {v: k for k, v in CATALOGUE_KIND.items()}[record['kind']]
    index = record['ref'] if record['kind'] == 'optimality' else str(record['occurrence'])
    return (record['family'], record['variant'], kind, index)


def compare_catalogue(rows, catalogue):
    """Mark each row new, changed or unchanged relative to the statement catalogue's snapshot.

    Sets r['snapshot'] to '' (same record at the same place), 'changed' (same place, different
    record), 'moved' (an identical record of the variant and kind sits at another index), 'new'
    (no record at this place; `new family` / `new variant` when the catalogue lacks those).
    Returns the counters and the catalogue records the live survey no longer has.
    """
    out = dict(available=catalogue is not None, counts=collections.Counter(), removed=[],
               new_families=[], new_variants=[], changed_sources=[])
    if catalogue is None:
        for r in rows:
            r['snapshot'] = ''
        return out
    cat = {}
    by_content = collections.defaultdict(set)
    for rec in catalogue['records']:
        key = catalogue_key(rec)
        cat[key] = rec['raw_record']
        by_content[key[:3]].add(json.dumps(rec['raw_record'], sort_keys=True))
    families = {k[0] for k in cat}
    variants = {k[:2] for k in cat}
    live = set()
    for r in rows:
        key = r['key']
        live.add(key)
        if key[0] not in families:
            r['snapshot'] = 'new family'
        elif key[:2] not in variants:
            r['snapshot'] = 'new variant'
        elif key in cat and cat[key] == r['entry']:
            r['snapshot'] = ''
        elif json.dumps(r['entry'], sort_keys=True) in by_content[key[:3]]:
            r['snapshot'] = 'moved'
        elif key in cat:
            r['snapshot'] = 'changed'
        else:
            r['snapshot'] = 'new'
        out['counts'][r['snapshot'] or 'unchanged'] += 1
    out['removed'] = sorted(set(cat) - live)
    out['new_families'] = sorted({r['key'][0] for r in rows if r['snapshot'] == 'new family'})
    out['new_variants'] = sorted({r['key'][:2] for r in rows if r['snapshot'] in ('new family', 'new variant')})
    recorded = {Path(s['path']).name: s['sha256'] for s in catalogue.get('source_files', [])}
    for p in sorted(SURVEY.rglob('*.json')):
        if recorded.get(p.name) != sha256(p.read_bytes()):
            out['changed_sources'].append(p.name + ('' if p.name in recorded else ' (new)'))
    return out


def snapshot_identities(catalogue):
    """Digests of every input the report reads, for reconciling it with other inventories."""
    problems = sorted(SURVEY.rglob('*.json'))
    claims = claims_source.claims_files(str(ROOT))
    families = {json.loads(p.read_text())['id'] for p in problems}
    trackers = [ROOT / 'verify/survey' / f'{f}.md' for f in sorted(families)]
    present = [p for p in trackers if p.exists()]
    ids = {
        'survey': (tree_digest(problems, SURVEY), f'{len(problems)} problem files under `../MobilityMatters/data/problems`'),
        'generator': (sha256((ROOT / 'scripts/formalize.py').read_bytes()), '`scripts/formalize.py`'),
        'claims': (tree_digest(claims, ROOT), f'{len(claims)} claims files under `MobilityMatters/Formalization/Claims`'),
        'trackers': (tree_digest(present, ROOT), f'{len(present)} family trackers `verify/survey/<family>.md`'
                     + (f'; no tracker for {", ".join(p.stem for p in trackers if not p.exists())}'
                        if len(present) < len(trackers) else '')),
    }
    if catalogue is not None:
        c = catalogue.get('counts', {})
        ids['catalogue'] = (catalogue['_sha256'], f'`data/statement-catalogue.json`: {c.get("families")} families, '
                            f'{c.get("variants")} variants, {c.get("records")} records')
    else:
        ids['catalogue'] = ('absent', '`data/statement-catalogue.json` not found: no record is marked new or changed')
    return ids


# ---------------------------------------------------------------- orphan definitions

def claims_owners(paths, db=None):
    """{claims path: [(task id, status, title)]} of the unfinished hub tasks that own it.

    Read-only (`mode=ro`). A task is unfinished when its state is not done or cancelled, or when it
    is done without coordinator acceptance (its generator patch lands with the acceptance). An
    unreadable database owns nothing, so every orphan then stays unexplained.
    """
    db = Path(db or HUB_DB)
    owners = collections.defaultdict(list)
    if not paths or not db.exists():
        return owners
    try:
        con = sqlite3.connect(f'file:{db}?mode=ro', uri=True, timeout=5)
        try:
            found = con.execute('select id, status, accepted_at, title, files from tasks').fetchall()
        finally:
            con.close()
    except sqlite3.Error as e:
        print(f'warning: hub database not readable ({e}); every orphan definition is unexplained', file=sys.stderr)
        return owners
    for tid, status, accepted, title, files in found:
        if status in UNFINISHED or (status == 'done' and accepted is None):
            label = status if status != 'done' else 'done, not accepted'
            for f in json.loads(files or '[]'):
                if f in paths:
                    owners[f].append((tid, label, title))
    return owners


def explain_orphans(unmatched, actual, db=None):
    """[(family, name, path, owners)] for every orphan; owners empty means unexplained."""
    owners = claims_owners({actual[k] for k in unmatched}, db)
    return [(fam, name, actual[(fam, name)], sorted(owners.get(actual[(fam, name)], [])))
            for fam, name in unmatched]


def reconcile(rows, actual, unmatched):
    """The identity behind the TOTAL row: every checked-in definition is the first definition of
    an entry, an additional definition of an entry with several, or an orphan."""
    first = sum(1 for r in rows if r['definitions'])
    additional = sum(len(r['definitions']) - 1 for r in rows if len(r['definitions']) > 1)
    if first + additional + len(unmatched) != len(actual):
        raise ValueError(f'Definition reconciliation fails: {first} + {additional} + {len(unmatched)} != {len(actual)}')
    return dict(first=first, additional=additional, orphans=len(unmatched), definitions=len(actual),
                multi=[r for r in rows if len(r['definitions']) > 1])


def reason(r):
    kind, entry = r['key'][2], r['entry']
    notes = ' '.join(r['notes'])
    if r['expected']:
        return 'generated declaration absent from checked-in claims'
    if r['key'][0] == 'segment-search':
        return ('duplicate tightness summary' if entry.get('status') == 'tight' else 'non-tight summary excluded by special migration') if kind == 'optimality' else 'prose question excluded by special migration'
    if kind == 'optimality' and entry.get('status') not in ('tight', 'impossible'):
        return 'status not a claim: ' + str(entry.get('status', ''))
    # 16 Nov 2026, hub task 86: reviewed reasons (`OPTIMALITY_NOT_STATED` of formalize.py)
    if 'Not stated (withdrawn' in notes:
        return 'withdrawn after review: contradicts another row of the model'
    if kind == 'optimality' and 'Not stated: [' in notes:
        return 'reviewed: the source\'s shape needs model work'
    # 16 Nov 2026, hub task 64: reviewed reasons (`LOWER_NOT_STATED` of formalize.py)
    if 'Not stated (reviewed lower bound' in notes:
        return 'reviewed: needs the family\'s variant model, or the record overclaims the source'
    if 'PER_INSTANCE_UNIFORM' in notes and 'Framework cannot state' in notes:
        return 'audited scope or benchmark not represented'
    if 'preconditions' in notes and 'cannot state' in notes:
        return 'conditional precondition not represented'
    if 'not one of' in notes or 'not a measure of' in notes:
        return 'unsupported measure'
    if 'exact value' in notes:
        return 'exact resource value not recognized'
    if 'mentions quantities' in notes:
        return 'bound not parsed / model quantities unavailable'
    if 'does not record a value' in notes:
        return 'no usable optimality value'
    return 'scoped claim withheld (see generator evidence)'


def classify(r):
    family, variant, kind, index = r['key']
    entry = r['entry']
    note = entry.get('note', '')
    raw = entry.get('bound', note)
    if r['reason'] == 'duplicate tightness summary':
        return 'c', 'Not an additional claim: summary duplicates emitted bounds.'
    if family == 'separation' and kind == 'optimality':
        return 'c', 'No optimal resource assertion: colours are input data, or the note is a dash.'
    if (family, variant, kind) == ('flocking', 'basic', 'optimality'):
        # 19 Nov 2026, hub task 253: withdrawn (`OPTIMALITY_NOT_STATED`); no model, no solvability result
        return 'c', ('No optimal resource assertion: 0 colours is the OBLOT assumption (colours_oblivious); '
                     'tightness presupposes solvability, which [Gervasi2004Flocking] does not prove (sect. 5 p.337).')
    if (family, variant, kind) == ('convergence', 'limited-async', 'optimality'):
        # 19 Nov 2026, hub task 189: withdrawn (`RESULT_NOT_STATED`) with the variant's two results
        return 'b', ('k-ASYNC scheduler (engine finding PE5) and connected start: the upper half is the '
                     'withdrawn [Katreniak2011Convergence] / [Kirkpatrick2024Separating] rows; over full ASYNC '
                     'it would state [Kirkpatrick2024Separating] Sect. 8 Q2 (open) as solved.')
    if kind == 'optimality':
        if family == 'collision-free-exploration' and note == 'No pebbles.':
            return 'a', 'Existing Claim with zero pebble resource; recognize the no-pebbles wording (note_value/note_is_exact_value).'
        if (family, variant) == ('black-hole-search', 'tokens'):
            # 16 Nov 2026, hub task 86 (review of 15 Nov, #39): withdrawn; not wiring.
            return 'b', ('Token-load measure on M.Algo: [Balamohan2016Tokens] Theorem 1 (p.5) needs t = O(1) '
                         'tokens; without a token budget the per-degree-class lower half contradicts '
                         'obligation_Dobrev2013Tokens_tokens_0 (Delta+1 agents, O(Delta^2) tokens). '
                         'Token model: tasks 16-18, 25.')
        if (family, variant) in {('black-hole-search', 'async-whiteboards'),
                                  ('broadcast-agents', 'dynamic-complete')}:
            # 14 Nov 2026, hub task 39: `exploration-recolourable/once` is not wiring. Its bound
            # is per size ("for every n there is a graph of size n", [Bockenhauer2023Inports]
            # Theorem 4) on the colours used in the instance; the generated lower-bound row is
            # per instance on the algorithm's palette. It falls to the family's (b) class below.
            return 'a', 'Existing Claim plus uniform QuestionOn lower bound with degree/size-dependent resource; bypass scalar-only AgentComplexityIs/ColourComplexityIs selection.'
        if family in {'mutual-visibility', 'uniform-circle-formation'} or (family, variant) in {
                ('gathering', 'two-fcom-rigid'), ('gathering', 'lights-async'),
                ('black-hole-search', 'emerging-sync'), ('collision-free-exploration', 'two-presence-pebbles'),
                ('collision-free-exploration', 'two-presence-pebbles-bipartite'),
                ('exploration-recolourable', 'recolourable'), ('exploration-recolourable', 'label-guided')}:
            return 'a', 'Existing Claim and uniform resource lower-bound shapes express the stated interval/constant order; keep the exact minimum open and preserve the upper-result team/time scope.'
        if family == 'collaborative-exploration' and variant in {'large-global', 'large-local'}:
            # 14 Nov 2026, hub task 40: not wiring. `RoundUpper M depth` on the model's team class
            # (`team = large` is `n <= k`) is refuted on paper by [Disser2020General] Theorem 2.5
            # (k = n agents need D^2/3 rounds on some tree); the source's class is k = D n^gamma.
            return 'b', 'Team class k = D*n^gamma (gamma > 1) of [Dereniowski2015Fast] as a scope of the O(D) upper half; the model admits every k >= n, where Theta(D) fails for k = n ([Disser2020General] Theorem 2.5).'
    if kind == 'lower bound' and family == 'collaborative-exploration' and variant == 'tree-n-agents' and index == '1':
        return 'a', 'Existing NeedsOmega with Model.diameter; D is already a static-tree quantity (diameter_scope).'
    if kind == 'lower bound' and family == 'uniform-circle-formation':
        return 'c', 'Counting triviality (at least one colour), not an algorithmic impossibility; per_instance/PER_INSTANCE_UNIFORM explicitly withholds it.'
    if (family, variant, kind, index) == ('ring-deployment', 'oriented', 'lower bound', '0'):
        # 18 Nov 2026, hub task 120: withdrawn (`LOWER_NOT_STATED`); the precondition is the unoriented ring
        return 'c', ('Not a claim about this variant: [Flocchini2008Deployment] Thm 1 (p. 71) needs the unoriented ring, '
                     'not a value of `oriented`; proved in the paper\'s model (UnorientedBridge.flocchini2008_theorem1).')
    if kind == 'lower bound' and family == 'uniform-deployment-graphs':
        return 'a', 'Existing QuestionOn with divisibility of Model.size by Model.team; register the reviewed class instead of parsing prose.'
    if (family, variant, kind, index) == ('uniform-deployment-myopic', 'ssync-quiescent', 'lower bound', '0'):
        return 'b', ('Ring visibility radius as an observation parameter, a size/team-dependent threshold floor(n/k), '
                     'and the non-uniform start class of [Shibata2026Myopic] Theorem 2; the bound holds even under FSYNC '
                     'with common direction and any number of colours.')
    if (family, variant, kind, index) == ('uniform-deployment-myopic', 'ssync-quiescent', 'optimality', 'visibility'):
        return 'b', ('The visibility threshold floor(n/k) requires a ring model parameterized by the observation radius; '
                     'preserve the FSYNC lower half and the SSYNC quiescent upper half '
                     '([Shibata2026Myopic] Theorems 2 and 4).')
    if (family, kind, index) == ('hybrid-maintenance', 'lower bound', '0'):
        if variant in {'line', 'tree'}:
            return 'b', ('Hybrid maintenance with tile faults, detection by visiting or carrying a tile, and a temporal '
                         'predicate requiring infinitely many visits to each non-faulty tile. Preserve the line theorem\'s '
                         'scope after the last fault ([Nokhanji2023Dynamic] Theorem 2; [Wang2026Tree] Theorem 1).')
        if variant == 'line-many-no-direction':
            return 'b', ('Hybrid maintenance with deterministic agents, collision exclusion and no common direction. '
                         'The admissible instances must include the FSYNC symmetric start with two agents at the ends '
                         'of an odd line and one faulty centre tile ([Nokhanji2023Dynamic] Theorem 1).')
    if family == 'scattering' and variant == 'weak-multiplicity':
        return 'b', 'Expected-round measure and a negated O(1) lower-bound shape; natural worst-case time is not expected time.'
    if family in {'near-gathering', 'gathering'}:
        return 'b', 'Initial Euclidean diameter (Delta_0), plus contracting/local-convex-hull program class where stated; graph diameter is not this quantity.'
    if family == 'scattering':
        return 'b', 'Geometric parameter g and conservative-program class, with its quadratic lower bound.'
    if 'NP-hard' in raw or family == 'energy-delivery':
        return 'b', 'Planner decision/optimization problem, polynomial-time reduction and complexity-class assumptions; budget/approximation ratio is not runtime.'
    if family == 'black-hole-search':
        return 'b', 'Knowledge/connectivity scope for impossibility, or missing-edge parameter mu and interval resource specification; preserve the recorded conditional model.'
    if family == 'broadcast-agents':
        return 'b', 'Dynamic graph minimum degree/bond size, source-distance or graph-class worst-case resource complexity; static maximum degree/diameter cannot substitute.'
    if family == 'collaborative-exploration':
        return 'b', 'Scoped online-tree adversary, team/depth range and competitive or move lower bound, including little-o precision where present.'
    if family == 'collision-free-exploration':
        return 'b', 'Fractional minimum-degree spanning-tree LP value Delta-star as an instance quantity.'
    if family == 'decontamination':
        return 'b', 'Instance search number/optimal team or competitive benchmark (and monotone-strategy class); preserve nonconstant team complexity.'
    if family == 'dispersion':
        return 'b', ('Label-space and additional-memory semantics for silent sensing assemblers; wire genuine labels, not the default-zero Model.labelSpace.'
                     if variant.startswith('silent') else 'Directed deficiency/diameter and DFS-program class, unreachable-start predicate or variable Byzantine budget as recorded; bidirected replacement loses this scope.')
    if family == 'dynamic-exploration':
        return 'b', 'Temporal-graph parameter eta (maximum edge absence) in the team bound.'
    if family == 'exploration-luminous':
        return 'b', ('Variable crash budget f in model and resource bound.' if 'crash' in variant else
                     'Separate scheduler/visibility/chirality classes and audited conditional lower bounds; a claimed exact value cannot erase the note’s proof gap.')
    if family == 'exploration-recolourable':
        return 'b', 'Per-node colour/degree resource or size-dependent interval complexity, including the initial colour c_0.'
    if family == 'exploration':
        return 'b', 'Resource/parameter support for this record: ' + {
            'known-n': 'little-omega and universally quantified epsilon (not ordinary Omega).',
            'memoryless-pebbles': 'movable pebble count as a resource, distinct from working bits.',
            'directed-pebble': 'directed out-degree (not undirected maximum degree).',
            'directed-labelled': 'directed deficiency phi.',
            'dynamic-ring': 'recurrence T, gap delta and additive-error lower-bound shape.',
            'dynamic-labelled': 'dynamic schedule and unknown-size termination scope.'}.get(variant, 'reviewed source scope.')
    if family == 'gathering-graphs':
        return 'b', 'Variable fault budget f, known/unknown size and team knowledge in the resource complexity.'
    if family == 'gathering-oblivious-graphs':
        return 'b', 'Start-distance/native graph start predicates (blind/weak multiplicity, towers and symmetry); no populated generic start-distance contract for these assemblers.'
    if family == 'map-construction':
        return 'b', 'Graph distinguishability/knowledge restriction for the impossible map task.'
    if family == 'oblivious-exploration':
        return 'b', 'Size-class-dependent team complexity (parity, divisibility, coprimality), retaining omitted-proof qualifiers and worst-case quantifiers.'
    if family == 'online-exploration':
        return 'b', 'Edge-weight estimate ratio vartheta and real competitive-cost model.'
    if family == 'rendezvous':
        return 'b', 'Source quantity/shape: ' + ('ball-volume at start distance' if 'infinite-trees' in variant else
            'node-label maximum and iterated logarithm' if 'node-labels' in variant else
            'path weight W on infinitely branching graphs' if variant == 'infinite-degrees' else
            'exponential-in-distance worst-case delay' if variant == 'anonymous' else 'number of leaves nu and its memory bound') + '.'
    if family == 'treasure-hunt':
        return 'b', 'Instance quantity/benchmark: ' + {'infinite-degrees': 'path weight on infinite-degree graphs',
            'labelled': 'local edge-volume e(d)', 'advice': 'advice-versus-cost C tradeoff',
            'pebbles': 'target distance d (not populated in this assembler)'}.get(variant, 'source-specific cost') + '.'
    if family in {'pattern-formation', 'leader-election-plane', 'separation', 'shape-formation-amoebots', 'leader-election-amoebots'}:
        return 'b', 'Native configuration/symmetry, scheduler or unique-colour predicate from the preconditions; register a faithful scoped impossibility.'
    if family == 'pattern-sequences':
        # 16 Nov 2026, hub task 64 (review REVISE #64): the reviewed obstacle per row
        if (variant, index) == ('lights-async', '0'):
            return 'b', ('Variant model of pattern-sequences (sequence instance, symmetricity classes alpha, '
                         'multiplicity mu); [Das2020Luminous] Thm 18 (p. 90596) is per instance. Follow-up model task.')
        if (variant, index) == ('dancing-sequential', '0'):
            return 'b', ('Record overclaims [Feletti2026Dancing] Thm 1 (p. 8: one choreography of length '
                         '2(C(n+k-1,k-1)+1) defeats every algorithm); survey-data correction, and a variant model for Thm 1.')
        return 'b', 'Sequence symmetry/multiplicity or length and binomial-capacity resource tradeoff.'
    if family == 'energy-distribution-amoebots':
        return 'b', 'Number of energy sources s as a populated instance quantity.'
    if family == 'evacuation':
        return 'b', 'Servant count/speed or fetch-angle parameter and trigonometric/piecewise real bound, with the recorded parameter domain.'
    if family == 'moving-target-search':
        return 'b', 'Negated real asymptotic O bound with universally quantified positive epsilon and target-speed limit; existing upper RClaim is insufficient.'
    if family == 'patrolling':
        return 'b', 'Strategy comparison counterexample, or fault budget/weighted edge length and Eulerian/CPT benchmark for real idle-time bounds.'
    if family == 'deciding-agents':
        return 'b', 'Input/certificate verification and no-instance semantics (Proposition 7), not generic goal impossibility.'
    if family == 'hybrid-shape-formation':
        # 22 Nov 2026, hub task 133 (contract approved 17 Nov, released 18 Nov): the six rows are
        # withdrawn (`RESULT_NOT_STATED` and the lower-bound/optimality tables of scripts/formalize.py)
        return 'b', ('Hybrid engine: one finite-state agent moving passive tiles (triangular lattice; '
                     'face-centred cubic for `space`), with the carry bit, the papers\' connectivity rule and, for '
                     '[Friemel2026Tile], target sensing; the generated models are amoebot models (every tile runs '
                     'the program) and are not it.')
    if family == 'coating-amoebots':
        # 23 Nov 2026, hub task 132 (contract approved 17 Nov, Step 2 in progress): the coating rows are
        # withdrawn (`RESULT_NOT_STATED` and the lower-bound table of scripts/formalize.py)
        return 'b', ('Object-aware amoebot engine (object visible and impenetrable, neighbour memory, fixed '
                     'orientations; planned hub task 144) with the per-variant inputs ValidUniversal/ValidSilbot '
                     'of Survey/CoatingAmoebots/Goal.lean; the generated models admit an empty object.')
    if (family, variant, kind, index) == ('universal-pattern-formation', 'sequential', 'lower bound', '0'):
        # 23 Nov 2026, hub task 326: withdrawn (`RESULT_NOT_STATED`); Theorem 1 is an FSYNC impossibility
        return 'c', ('Not a claim about this variant: [Flocchini2026Universal] Thm 1 (p. 6) is an FSYNC '
                     'impossibility; under a sequential scheduler the paper solves UPF* (Thms 2-3). Belongs to an '
                     'fsync variant (survey-data correction).')
    if (family, variant, kind, index) == ('k-grouping', 'no-compass', 'optimality', 'colours'):
        # 23 Nov 2026, hub task 270 (ruling of 20 Nov, R2): withdrawn (`RESULT_NOT_STATED`)
        return 'c', ('No optimal resource assertion: 0 colours is the OBLOT assumption (colours_oblivious), and '
                     'no algorithm solves the variant for k > 1 ([Efrima2009Partition] Prop. 3.3, PROVED as the '
                     'lower bound of no-compass), so the upper half is false (argued).')
    if (family, variant) == ('k-grouping', 'randomized-ssync') and kind in ('result', 'optimality'):
        # 23 Nov 2026, hub task 270 (ruling of 20 Nov, R5/R6): withdrawn (`RESULT_NOT_STATED`)
        return 'b', ('Randomized plane engine: fresh coins against an adaptive adversary and a probability-1 goal '
                     '([Efrima2009Partition] Prop. 2.18); the plane engine reads randomness as an adversarial start '
                     'tape (finding PE-random-tape). No model (PLANE_SKIP).')
    if family == 'uniform-circle-formation' and variant in ('fat-ssync', 'fat-async-limited') and kind in ('result', 'optimality'):
        # 23 Nov 2026, hub task 321 (ruling of 23 Nov 2026): withdrawn (`RESULT_NOT_STATED`, engine finding PL-fat)
        return 'b', ('Fat-robot plane engine: collision-freedom along move segments, a common unit (the radius) and, '
                     'for fat-async-limited, common origin, the given circle and visibility relative to the radius '
                     '([Mondal2017Uniform], [Mondal2020Uniform]); the generated fat models impose the bodies at the start only.')
    if (family, kind, index) == ('mutual-visibility', 'lower bound', '0') and \
            variant in ('lights-async-time', 'lights-ssync-nonrigid', 'lights', 'lights-async-one-axis', 'fsta-ssync'):
        # 25 Nov 2026, hub tasks 293 (F1(c)), 294 (C-a) and 292 (rows 3, 9): withdrawn (`RESULT_NOT_STATED`, engine
        # finding PE-weak-termination); the colour optimalities keep their upper half (`_upper`)
        return 'b', ('Round- and event-run halt for mutual visibility (engine task #1405): an absorbing halt bit '
                     'that freezes light and position, fairness only for robots that never halt, and a halting '
                     'goal; the generated goal reads stillness (`StoppedFrom`), weak termination, under which '
                     '[DiLuna2017Mutual] fn. 1 p. 55 calls the one-colour question open.')
    if (family, variant, kind, index) == ('mutual-visibility', 'fat-fsync', 'lower bound', '0'):
        # 25 Nov 2026, hub task 291 (C1): withdrawn (`RESULT_NOT_STATED`); inherited from point
        # robots, not reproved for discs; the colour optimality keeps its upper half (`_upper`)
        return 'b', ('Fat-robot plane engine (task #718: the sources\' boundary-point sight, collisions along moves, '
                     'per-row start classes) and a halting goal (engine task #1405): the one-colour bound is inherited '
                     'from point robots ([Alsaedi2022Fat] pp. 3, 16), where it needs irrevocable termination '
                     '([DiLuna2017Mutual] Section 7 and fn. 1, p. 55); the generated goal `GoalFat` asks for sight once.')
    raise ValueError('Unclassified entry: ' + repr(r['key']))


def classify_or_untriaged(r):
    """`classify`, except that a record the statement catalogue does not have yet (a new family,
    variant or record, or a changed record) is reported as untriaged instead of stopping the run."""
    try:
        return classify(r)
    except ValueError as e:
        if not str(e).startswith('Unclassified entry') or not r.get('snapshot'):
            raise
        return 'n', f'Not yet triaged: survey record {r["snapshot"]} since the statement catalogue.'


def cell(value):
    return str(value).replace('|', '&#124;').replace('\n', ' ')


def render(rows, actual, unmatched, problems, variants, snapshot, identities=None, orphans=None):
    identities = identities or {}
    orphans = orphans if orphans is not None else [(f, n, actual[(f, n)], []) for f, n in unmatched]
    rec = reconcile(rows, actual, unmatched)
    counts = collections.Counter(r['key'][2] for r in rows)
    with_def = collections.Counter(r['key'][2] for r in rows if r['definitions'])
    lines = ['# Survey-entry coverage', '',
             'Generated by `python3 scripts/coverage_report.py`. No Lean compiler is invoked; no Lean file is written.', '',
             f'Source: live `../MobilityMatters/data/problems/**/*.json`: {problems} problems, {variants} variants. '
             'Definitions: exact family-qualified identifiers read through `claims_source.claims_files()`.', '']
    if identities:
        lines += ['| Input | SHA-256 | Scope |', '|---|---|---|']
        lines += [f'| {name} | `{digest}` | {cell(scope)} |' for name, (digest, scope) in identities.items()]
        lines += ['', f'<!-- coverage-snapshot: {json.dumps({k: v[0] for k, v in identities.items()}, sort_keys=True)} -->', '']
    lines += ['Each row below is one survey entry. A result can emit both time and moves definitions. '
              'Coverage means a definition exists, not that its proposition is faithful or proved; even text-only `True` open definitions count here. '
              'Omission evidence comes from replaying `formalize.emit_problem` in memory and capturing the actual `emit_note` call site and notes. '
              '`emit_segment_problem` has a separate explicit policy. Classification is an implementation triage, not source-paper acceptance.', '',
              '| Kind | Entries | With definition | Without definition | Definitions |', '|---|---:|---:|---:|---:|']
    for kind in KINDS:
        lines.append(f'| {kind} | {counts[kind]} | {with_def[kind]} | {counts[kind]-with_def[kind]} | {sum(len(r["definitions"]) for r in rows if r["key"][2] == kind)} |')
    missing = sum(not r['definitions'] for r in rows)
    lines += [f'| orphan (no survey entry) | 0 | 0 | 0 | {rec["orphans"]} |'] if rec['orphans'] else []
    lines += [f'| TOTAL | {len(rows)} | {len(rows)-missing} | {missing} | {len(actual)} |', '',
              f'<!-- coverage-summary: {json.dumps(dict(entries=len(rows), without_definition=missing, definitions=len(actual)), sort_keys=True)} -->', '',
              '## Missing entries by reason', '', '| Kind | Reason | Count |', '|---|---|---:|']
    reasons = collections.Counter((r['key'][2], r['reason']) for r in rows if not r['definitions'])
    lines += [f'| {k} | {why} | {n} |' for (k, why), n in sorted(reasons.items())]
    lines += ['', '## Classification of omitted lower bounds and tight optimality', '',
              '(a) Existing shapes suffice after parser/selection or reviewed-scope wiring; do not generate here. '
              '(b) New model quantity, measure or logical shape needed. (c) Not an additional claim. '
              '(n) Not yet triaged: the record is new or changed since the statement catalogue.', '',
              '| Kind | a | b | c | n |', '|---|---:|---:|---:|---:|']
    for kind in ('lower bound', 'optimality'):
        c = collections.Counter(r['class'] for r in rows if r['key'][2] == kind and 'class' in r)
        lines.append(f'| {kind} | {c["a"]} | {c["b"]} | {c["c"]} | {c["n"]} |')
    lines += ['', '## Reconciliation', '']
    # every number below comes from the counters of the tables above
    lines.append(f'{rec["definitions"]} checked-in definitions = {rec["first"]} entries with a definition '
                 f'+ {rec["additional"]} additional definitions of the {len(rec["multi"])} entries with more than one '
                 f'+ {rec["orphans"]} orphan definitions (no survey entry). '
                 'The entry total and the definition total have different units: their difference is not a number of missing entries.')
    lines.append('')
    if rec['multi']:
        lines += ['### Entries with more than one definition', '', '| Entry | Definitions |', '|---|---|']
        lines += [f'| {cell("/".join(r["key"][:2]) + " " + r["key"][2] + " " + r["key"][3])} | '
                  + ', '.join(f'`{n}`' for n in r['definitions']) + ' |' for r in rec['multi']]
        lines.append('')
    lines += ['### Orphan definitions', '']
    if orphans:
        lines += ['| Family | Definition | Claims file | Status |', '|---|---|---|---|']
        for fam, name, path, owners in orphans:
            status = ('pending: claims file owned by ' + '; '.join(f'hub task #{tid} ({st}) {title}' for tid, st, title in owners)
                      if owners else 'UNEXPLAINED: no unfinished hub task owns the claims file')
            lines.append(f'| {fam} | `{name}` | `{path}` | {cell(status)} |')
    else:
        lines.append('None: every checked-in definition maps to a survey entry.')
    missing_lb = counts['lower bound'] - with_def['lower bound']
    missing_opt = counts['optimality'] - with_def['optimality']
    tight = sum(1 for r in rows if r['key'][2] == 'optimality' and not r['definitions'] and r['entry'].get('status') == 'tight')
    prefix = 'status not a claim: '
    status = {why[len(prefix):]: n for (k, why), n in reasons.items() if k == 'optimality' and why.startswith(prefix)}
    lines += ['', f'Exact family-qualified matching finds {missing_lb} lower bounds and {missing_opt} optimality rows without a definition '
              f'({tight} of them tight). Nonclaim optimality statuses: '
              + (', '.join(f'{n} {s or "(none)"}' for s, n in sorted(status.items(), key=lambda x: (-x[1], x[0]))) or 'none') + ' (the reasons table above). '
              'Suffix matching is not a valid identity check: e.g. dispersion/byzantine suffixes can match strong-byzantine, '
              'and lower-bound suffixes can match results if the declaration prefix is omitted.', '']
    lines += ['## Survey records relative to the statement catalogue', '']
    if not snapshot['available']:
        lines += ['The statement catalogue is absent: no record is compared.', '']
    else:
        sc = snapshot['counts']
        lines += ['Each ledger row carries its state in the column *Snapshot*: *new family*, *new variant*, *new* (no catalogued record at '
                  'this place), *changed* (a different record at the same place), *moved* (an identical record of the variant and kind '
                  'at another index) or empty (unchanged). Declarations generated for new or changed records have not been through the '
                  'catalogue\'s provenance review.', '',
                  '| State | Entries |', '|---|---:|']
        lines += [f'| {k} | {sc[k]} |' for k in ('unchanged', 'changed', 'moved', 'new', 'new variant', 'new family') if sc[k]]
        lines += [f'| removed (catalogued, no longer live) | {len(snapshot["removed"])} |', '']
        if snapshot['new_families']:
            lines += ['New families: ' + ', '.join(f'`{f}`' for f in snapshot['new_families']) + '.', '']
        if snapshot['new_variants']:
            lines += ['New variants: ' + ', '.join(f'`{f}/{v}`' for f, v in snapshot['new_variants']) + '.', '']
        if snapshot['removed']:
            lines += ['Removed records: ' + ', '.join(f'`{"/".join(k[:2])} {k[2]} {k[3]}`' for k in snapshot['removed']) + '.', '']
        if snapshot['changed_sources']:
            lines += [f'Survey files whose SHA-256 differs from the catalogue\'s ({len(snapshot["changed_sources"])}): '
                      + ', '.join(f'`{s}`' for s in snapshot['changed_sources']) + '.', '']
    lines += ['## Entry ledger', '']
    last = None
    for r in rows:
        family, variant, kind, index = r['key']
        if (family, variant) != last:
            lines += [f'### {family}/{variant}', '', '| Entry (zero-based index or measure) | Survey record | Definition or omission | Classification | Snapshot |', '|---|---|---|---|---|']
            last = (family, variant)
        evidence = ', '.join(f'`{n}`' for n in r['definitions']) if r['definitions'] else (r['reason'] + '; ' + '; '.join(r['branches']) + '; ' + ' '.join(r['notes']))
        if len(r['definitions']) > 1:
            evidence += f' ({len(r["definitions"]) - 1} additional)'
        classification = f'({r["class"]}) {r["feature"]}' if 'class' in r else ''
        lines.append('| ' + ' | '.join(map(cell, (f'{kind} {index}', json.dumps(r['entry'], ensure_ascii=False, sort_keys=True), evidence, classification, r.get('snapshot', '')))) + ' |')
    return '\n'.join(lines) + '\n'


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--out', type=Path, default=REPORT, help='report path (default: verify/survey/00-coverage.md)')
    ap.add_argument('--hub-db', type=Path, default=HUB_DB, help='hub database, read only, for orphan ownership')
    ap.add_argument('--catalogue', type=Path, default=CATALOGUE, help='statement catalogue to compare the survey with')
    args = ap.parse_args(argv)
    catalogue = load_catalogue(args.catalogue)
    rows, actual, unmatched, problems, variants, snapshot = audit(catalogue)
    orphans = explain_orphans(unmatched, actual, args.hub_db)
    text = render(rows, actual, unmatched, problems, variants, snapshot, snapshot_identities(catalogue), orphans)
    # write only on change: the site autobuild watches verify/survey and runs this before every build
    if not args.out.exists() or args.out.read_text() != text:
        args.out.write_text(text)
    print(f'{len(rows)} entries; {sum(bool(r["definitions"]) for r in rows)} with definitions; {sum(not r["definitions"] for r in rows)} without; {len(actual)} definitions')
    pending = [o for o in orphans if o[3]]
    if pending:
        print('Pending definitions (claims file owned by an unfinished hub task): '
              + '; '.join(f'{fam}.{name} (#{", #".join(str(t[0]) for t in owners)})' for fam, name, _, owners in pending))
    new = snapshot['counts']
    if snapshot['available'] and sum(n for k, n in new.items() if k != 'unchanged'):
        print('Survey records not in the statement catalogue: ' + ', '.join(f'{n} {k}' for k, n in sorted(new.items()) if k != 'unchanged'))
    unexplained = [(fam, name) for fam, name, _, owners in orphans if not owners]
    if unexplained:
        raise SystemExit('Unmatched definitions: ' + repr(unexplained))


if __name__ == '__main__':
    main()
