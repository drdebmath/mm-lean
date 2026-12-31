#!/usr/bin/env python3
"""Build a provenance inventory for raw survey statements and generated Lean claims."""
import argparse
import hashlib
import importlib.util
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path('../MobilityMatters/data/problems')
EXCLUDED = {'exploration-recolourable', 'map-construction'}
CLAIMS = ROOT / 'MobilityMatters/Formalization/Claims.lean'
OUT = ROOT / 'data/statement-catalogue.json'
REPORT = ROOT / 'verify/statement-catalogue.md'

# Avoid creating bytecode while importing the local generator, including when
# argparse accepts an abbreviated spelling of a read-only mode.
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('formalize', ROOT / 'scripts/formalize.py')
formalize = importlib.util.module_from_spec(spec)
sys.modules['formalize'] = formalize
spec.loader.exec_module(formalize)

def digest(b): return hashlib.sha256(b).hexdigest()

# This is the historical file inventory, not an enumeration of Lean theorems.
ARTIFACT_GLOBS = [('MobilityMatters/Theorems', '*.lean'),
                  ('MobilityMatters/Variants', '**/*.lean'), ('proof', '*.md')]

def discover_artifacts(root):
    artifacts=[]
    for folder, pattern in ARTIFACT_GLOBS:
        base=root/folder
        if base.exists():
            for p in sorted(x for x in base.glob(pattern) if x.is_file()):
                artifacts.append({'path':str(p.relative_to(root)), 'sha256':digest(p.read_bytes()),
                                  'linkage':'UNREVIEWED'})
    return artifacts

def audit_artifact_snapshot(root, stored):
    """Compare the stored catalogue with the current file inventory, without writes.

    New and changed files are candidates for review, not independent results or
    certified proofs. The freshness comparison uses the historical globs. A
    supplemental path-only Lean scan exposes files outside those globs. Neither
    scan filters by Git tracking or discovers theorem declarations.
    """
    old={item['path']:item for item in stored}
    if len(old)!=len(stored):
        raise SystemExit('duplicate stored artifact paths')
    current={item['path']:item for item in discover_artifacts(root)}
    new=[current[p] for p in sorted(current.keys()-old.keys())]
    missing=[old[p] for p in sorted(old.keys()-current.keys())]
    changed=[{'path':p, 'stored_sha256':old[p]['sha256'],
              'current_sha256':current[p]['sha256'], 'linkage':'UNREVIEWED'}
             for p in sorted(old.keys() & current.keys())
             if old[p]['sha256']!=current[p]['sha256']]
    # Expose Lean files outside the historical globs as paths only. This is not
    # a declaration inventory, an ownership decision, or a proof-status audit.
    lean_root=root/'MobilityMatters'
    lean_files={str(p.relative_to(root)) for p in lean_root.rglob('*.lean') if p.is_file()}
    if (root/'MobilityMatters.lean').is_file():
        lean_files.add('MobilityMatters.lean')
    outside=[{'path':p, 'in_stored_catalogue':p in old} for p in sorted(lean_files-current.keys())]
    return {'scope':{'globs':[f'{folder}/{pattern}' for folder,pattern in ARTIFACT_GLOBS],
                     'supplemental_lean_paths':['MobilityMatters.lean','MobilityMatters/**/*.lean'],
                     'git_tracking_filter':False, 'theorem_discovery':False},
            'stored_count':len(old), 'current_count':len(current),
            'unchanged_count':len(old.keys() & current.keys())-len(changed),
            'new_unreviewed':new, 'changed_unreviewed':changed, 'missing_from_scan':missing,
            'lean_files_outside_historical_globs':outside}

def pointer_get(obj, pointer):
    cur = obj
    for part in pointer.lstrip('/').split('/'):
        part = part.replace('~1','/').replace('~0','~')
        cur = cur[int(part)] if isinstance(cur,list) else cur[part]
    return cur

def content_hash(raw):
    return hashlib.sha256(json.dumps(raw,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def assign_stable_ids(records):
    """Keep unique legacy IDs; use content fingerprints for colliding or anonymous rows."""
    grouped={}
    for r in records:
        ref=r['ref']
        if r['kind']=='open' and r.get('anonymous_open'):
            ref='content-'+content_hash(r['raw_record'])
        base='/'.join((r['family'],r['variant'],r['kind'],ref))
        r['stable_base']=base
        grouped.setdefault(base,[]).append(r)
    ids=[]
    for base, rows in grouped.items():
        if len(rows)==1:
            rows[0]['source_id']=base
            continue
        hashes={}
        for r in rows: hashes.setdefault(content_hash(r['raw_record']),[]).append(r)
        for fingerprint, same in hashes.items():
            for i,r in enumerate(same,1):
                # Numeric occurrence is used only for payloads that are byte-for-byte equal.
                tail=fingerprint if len(same)==1 else f'{fingerprint}#duplicate-{i}'
                r['source_id']=base+'#'+tail
    return records

def assert_order_independent_ids():
    sample=[{'family':'fam','variant':'v','kind':'result','ref':'Paper','raw_record':{'role':'A'}},
            {'family':'fam','variant':'v','kind':'result','ref':'Paper','raw_record':{'role':'B'}},
            {'family':'fam','variant':'v','kind':'open','ref':'ignored-position','anonymous_open':True,'raw_record':{'text':'Q'}},
            {'family':'fam','variant':'v','kind':'lower_bound','ref':'PaperLB','raw_record':{'bound':'x'}},
            {'family':'fam','variant':'v','kind':'lower_bound','ref':'PaperLB','raw_record':{'bound':'x'}}]
    def mapping(rows):
        copied=[dict(x) for x in rows]
        assign_stable_ids(copied)
        return {r['source_id']:content_hash(r['raw_record']) for r in copied}
    if mapping(sample)!=mapping(list(reversed(sample))):
        raise SystemExit('stable source ID association changed under source record reordering')

def test_artifact_audit():
    """Exercise freshness, discovery scope, ordering, and duplicate rejection."""
    import tempfile, unittest
    t=unittest.TestCase()
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        def put(path, text):
            p=root/path
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(text)
            return p
        old_file=put('MobilityMatters/Theorems/Old.lean','old')
        put('MobilityMatters/Theorems/Unchanged.lean','same')
        missing=put('proof/missing.md','missing')
        stored=discover_artifacts(root)
        old_file.write_text('changed')
        missing.unlink()
        put('MobilityMatters/Variants/A/New.lean','new')
        put('MobilityMatters/Variants/Root.lean','new')
        put('MobilityMatters/Theorems/Nested/Excluded.lean','excluded')
        out_of_scope=put('MobilityMatters/Survey/Excluded.lean','excluded')
        put('MobilityMatters.lean','root')
        put('proof/nested/excluded.md','excluded')
        stored.append({'path':'MobilityMatters/Survey/Excluded.lean',
                       'sha256':digest(out_of_scope.read_bytes()),'linkage':'UNREVIEWED'})
        result=audit_artifact_snapshot(root,stored)
        t.assertEqual([x['path'] for x in result['new_unreviewed']],
                      ['MobilityMatters/Variants/A/New.lean','MobilityMatters/Variants/Root.lean'])
        t.assertEqual([x['path'] for x in result['changed_unreviewed']],['MobilityMatters/Theorems/Old.lean'])
        t.assertEqual([x['path'] for x in result['missing_from_scan']],
                      ['MobilityMatters/Survey/Excluded.lean','proof/missing.md'])
        t.assertEqual(result['lean_files_outside_historical_globs'],[
            {'path':'MobilityMatters.lean','in_stored_catalogue':False},
            {'path':'MobilityMatters/Survey/Excluded.lean','in_stored_catalogue':True},
            {'path':'MobilityMatters/Theorems/Nested/Excluded.lean','in_stored_catalogue':False}])
        t.assertEqual((result['stored_count'],result['current_count'],result['unchanged_count']),(4,4,1))
        empty=audit_artifact_snapshot(root/'absent',[])
        t.assertEqual((empty['stored_count'],empty['current_count']), (0,0))
        t.assertEqual(empty['lean_files_outside_historical_globs'],[])
        t.assertTrue(all(x['linkage']=='UNREVIEWED' for x in result['new_unreviewed']+result['changed_unreviewed']))
        # Match the original per-folder sorted-set glob implementation exactly.
        historical=[]
        for folder,patterns in [('MobilityMatters/Theorems',['*.lean']),
                                ('MobilityMatters/Variants',['**/*.lean']),('proof',['*.md'])]:
            base=root/folder
            if base.exists():
                historical.extend(str(p.relative_to(root)) for p in sorted(
                    {x for pat in patterns for x in base.glob(pat) if x.is_file()}))
        t.assertEqual([x['path'] for x in discover_artifacts(root)],historical)
        with t.assertRaisesRegex(SystemExit,'duplicate stored artifact paths'):
            audit_artifact_snapshot(root,stored+[stored[0]])
    print('Artifact inventory tests passed.')

def main():
    ap=argparse.ArgumentParser()
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--audit-artifacts',action='store_true',
                      help='Read-only comparison with the stored artifact snapshot; not theorem discovery')
    mode.add_argument('--self-test-artifacts',action='store_true',
                      help='Run small temporary-directory artifact inventory tests')
    args=ap.parse_args()
    if args.self_test_artifacts:
        test_artifact_audit()
        return
    if args.audit_artifacts:
        print(json.dumps(audit_artifact_snapshot(ROOT,json.loads(OUT.read_text())['artifacts']),
                         ensure_ascii=False,indent=2,sort_keys=True))
        return
    # the survey keeps its problems in per-section folders since its version of 2 Nov 2026
    files=sorted(SOURCE.glob('**/*.json'), key=lambda p: p.name); claims_text=__import__('claims_source').claims_text(str(ROOT))
    decls=set(); namespace=[]
    for line in claims_text.splitlines():
        m=re.match(r'namespace (\S+)',line)
        if m: namespace.append(m.group(1)); continue
        m=re.match(r'end(?:\s+(\S+))?$',line)
        if m and namespace:
            if m.group(1) is None or m.group(1)==namespace[-1]: namespace.pop()
            continue
        m=re.match(r'def ([A-Za-z0-9_]+)\s',line)
        if m and namespace and namespace[0]=='Claims' and (m.group(1).startswith('obligation_') or m.group(1).startswith('open_')):
            decls.add('.'.join(namespace+[m.group(1)]))
    records=[]; source_entries=[]; variants=[]; occurrence={}
    for fp in files:
        b=fp.read_bytes(); prob=json.loads(b); family=prob['id']; source_entries.append({'path':str(fp),'sha256':digest(b)})
        for vi,v in enumerate(prob.get('variants',[])):
            variants.append((family,v['id'])); raw_records=[]
            for kind,key in [('result','results'),('lower_bound','lower_bounds')]:
                for i,raw in enumerate(v.get(key) or []):
                    ref=str(raw.get('ref') or ('content-'+content_hash(raw)))
                    raw_records.append((kind,ref,i,raw,key))
            for measure,raw in sorted((v.get('optimality') or {}).items()): raw_records.append(('optimality',measure,None,raw,'optimality'))
            for i,raw in enumerate(v.get('open') or []):
                explicit_ref=raw.get('ref') if isinstance(raw,dict) else None
                raw_records.append(('open',str(explicit_ref) if explicit_ref else 'content-'+content_hash(raw),i,raw,'open'))
            # Each generator-returned definition is paired using its real emitted local name.
            for kind,ref,i,raw,key in raw_records:
                base='/'.join((family,v['id'],kind,ref))
                ptr=f'/variants/{vi}/{key}'
                if kind in ('result','lower_bound','open'): ptr+=f'/{i}'
                elif kind=='optimality': ptr+=f'/{ref}'
                resolved=pointer_get(prob,ptr)
                if resolved!=raw: raise SystemExit(f'JSON pointer mismatch: {fp} {ptr}')
                # Establish declaration association by exact generator output naming rules using the emitted
                # comments/definitions for this record. The emitted local names are recorded per call below.
                local_names=record_names(prob,v,kind,ref,i,raw)
                expected=['Claims.'+formalize.ident(family)+'.'+x for x in local_names]
                anonymous_open=kind=='open' and not (isinstance(raw,dict) and raw.get('ref'))
                records.append({'family':family,'variant':v['id'],'kind':kind,'ref':ref,'occurrence':i,'anonymous_open':anonymous_open,
                    'source_locator':{'file':str(fp),'json_pointer':ptr,'sha256':digest(b)},'raw_record':raw,
                    'preserved_assumptions':{'variant':v.get('assumptions',{}),'record':raw.get('assumes',raw.get('assumptions',{})) if isinstance(raw,dict) else {}},
                    'preconditions':raw.get('preconditions',[]) if isinstance(raw,dict) else [],'notes':raw.get('note','') if isinstance(raw,dict) else '',
                    'excluded_family':family in EXCLUDED,'expected_declarations':expected,
                    'generated_declarations':[x for x in expected if x in decls],
                    'unmatched_expected_declarations':[x for x in expected if x not in decls],
                    'withdrawn_not_stated':(withdrawn:=withdrawal(prob,v,kind,ref,i)),
                    'declaration_linkage':'UNREVIEWED' if any(x in decls for x in expected) else
                        ('WITHDRAWN_NOT_STATED' if withdrawn and not expected else 'UNSUPPORTED_OR_COMMENT_ONLY'),
                    'independent_result_group':{'candidate':base,'review_status':'UNREVIEWED'}})
    assign_stable_ids(records)
    assert_order_independent_ids()
    owners={}
    for r in records:
        for q in r['generated_declarations']: owners.setdefault(q,[]).append(r['source_id'])
    ambiguities=[{'declaration':q,'source_records':ids,'reason':'Declaration is linked to multiple raw records.'} for q,ids in sorted(owners.items()) if len(ids)>1]
    linked=set(owners); unmapped=sorted(decls-linked)
    ambiguities += [{'declaration':q,'reason':'Generated declaration has no exact source record mapping.'} for q in unmapped]
    if ambiguities or any(r['unmatched_expected_declarations'] for r in records):
        raise SystemExit(f'mapping is ambiguous or incomplete: {len(ambiguities)} ambiguities, {sum(bool(r["unmatched_expected_declarations"]) for r in records)} records with unmatched expected declarations')
    artifacts=discover_artifacts(ROOT)
    ids=[r['source_id'] for r in records]
    if len(ids)!=len(set(ids)): raise SystemExit('duplicate stable source IDs')
    if sum(1 for _ in records)!=sum(len(v.get('results') or [])+len(v.get('lower_bounds') or [])+len(v.get('optimality') or {})+len(v.get('open') or []) for f in files for v in json.loads(f.read_text()).get('variants',[])):
        raise SystemExit('raw source record retention mismatch')
    data={'schema_version':1,'source_root':str(SOURCE),'source_files':source_entries,
          'counts':{'families':len(files),'variants':len(variants),'records':len(records),'generated_declarations':len(decls),'linked_declarations':len(linked),'unmapped_declarations':len(unmapped),'excluded_families':sorted(EXCLUDED)},
          'records':records,'unmapped_declarations':unmapped,'ambiguities':ambiguities,'artifacts':artifacts}
    output=json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n'
    report=(f"# Statement catalogue audit\n\nFamilies: {len(files)}; variants: {len(variants)}; raw records: {len(records)}; generated declarations: {len(decls)}; linked: {len(linked)}; unmapped: {len(unmapped)}.\n\n"
        f"Excluded families retained: {', '.join(sorted(EXCLUDED))}. Independent-result groups and local artifact linkage remain UNREVIEWED.\n\n"
        f"## Ambiguities\n\n"+('\n'.join(f"- `{a['declaration']}`: {a['reason']}" for a in ambiguities) if ambiguities else 'None detected.')+'\n\n'
        f"Standalone artifacts inventoried: {len(artifacts)} (presence is not proof).\n")
    if args.check:
        stale=[str(p.relative_to(ROOT)) for p,w in [(OUT,output),(REPORT,report)] if not p.exists() or p.read_text()!=w]
        if stale: raise SystemExit('stale/missing deterministic outputs: '+', '.join(stale))
        if unmapped or ambiguities: raise SystemExit(f'mapping certification failed: {len(unmapped)} unmapped, {len(ambiguities)} ambiguities')
        print(f'OK: {len(records)} raw records; {len(decls)} declarations mapped; {len(artifacts)} artifacts.')
    else:
        OUT.write_text(output); REPORT.write_text(report)
        print(f'Wrote {len(records)} records; {len(decls)} declarations mapped; {len(unmapped)} unmapped.')

# Names emitted per family by a real generator run, keyed by (variant id, kind, index or measure).
_EMITTED={}
_EMITTERS=(('emit_result','result'),('emit_lower_bound','lower_bound'),
           ('emit_optimality','optimality'),('emit_open','open'))

def emitted_names(prob):
    """Run the generator's own `emit_problem` on one family and record, for every survey record,
    the local names its emitter returned (18 Nov 2026).

    The emitters depend on the per-variant scope that `emit_problem` sets (the diameter and
    rendezvous-label scopes, the variant's tables), so calling them one at a time gives other
    names than the generated files; here they run in the generator's own order and context.
    Only the outermost emitter call is recorded, so an emitter that calls another one does not
    misattribute names.  The family `segment-search` has its own writer
    (`emit_segment_problem`): its section of each variant states `results[j]` as
    `obligation_<Ref>_<variant>_<j>` and `lower_bounds[j]` as `obligation_lb_<Ref>_<variant>_<j>`,
    and states nothing for its optimality summaries and prose open questions."""
    fam=prob['id']
    if fam in _EMITTED: return _EMITTED[fam]
    names={}
    if fam==formalize.SEGMENT_FAMILY:
        lines=[]; formalize.emit_segment_problem(prob,lines)
        by_name={formalize.variant_name(v):v['id'] for v in prob.get('variants',[])}
        for m in re.finditer(r"^section (\w+)\n.*?^end \1$","\n".join(lines),re.M|re.S):
            for d in re.findall(r'^def (obligation_\w+?_(\d+)) ',m.group(0),re.M):
                kind='lower_bound' if d[0].startswith('obligation_lb_') else 'result'
                names.setdefault((by_name[m.group(1)],kind,int(d[1])),[]).append(d[0])
    else:
        depth=[0]; saved={attr:getattr(formalize,attr) for attr,_ in _EMITTERS}
        def wrap(fn,kind):
            def emitter(prob_,v,raw,index,out,*a,**kw):
                depth[0]+=1
                try: n=fn(prob_,v,raw,index,out,*a,**kw)
                finally: depth[0]-=1
                if depth[0]==0:
                    # emit_optimality(prob, v, meas, info, out): the measure is the key
                    got=names.setdefault((v['id'],kind,raw if kind=='optimality' else index),[])
                    if n: got.append(n)
                return n
            return emitter
        try:
            for attr,kind in _EMITTERS: setattr(formalize,attr,wrap(saved[attr],kind))
            formalize.emit_problem(prob,[])
        finally:
            for attr,fn in saved.items(): setattr(formalize,attr,fn)
    _EMITTED[fam]=names
    return names

def record_names(prob,v,kind,ref,i,raw):
    """Return the exact local declaration names the generator emitted for this record."""
    index=ref if kind=='optimality' else i
    return list(emitted_names(prob).get((v['id'],kind,index),[]))

def withdrawal(prob,v,kind,ref,i):
    """The reviewed table that withdraws this record as NOT STATED, if any: the record is then
    deliberately without a declaration (a comment block in the claims), not unmatched."""
    fam,vid=prob['id'],v['id']
    tables=[]
    if kind in ('result','lower_bound','optimality'):
        key=(fam,vid,{'result':'result','lower_bound':'lower','optimality':'optimality'}[kind],
             ref if kind=='optimality' else i)
        if key in formalize.RESULT_NOT_STATED: tables.append(('RESULT_NOT_STATED',key))
    if kind=='lower_bound' and (fam,vid,i) in formalize.LOWER_NOT_STATED:
        tables.append(('LOWER_NOT_STATED',(fam,vid,i)))
    if kind=='optimality' and (fam,vid,ref) in formalize.OPTIMALITY_NOT_STATED:
        tables.append(('OPTIMALITY_NOT_STATED',(fam,vid,ref)))
    return [{'table':t,'key':list(k)} for t,k in tables]

if __name__=='__main__': main()
