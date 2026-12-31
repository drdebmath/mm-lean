#!/usr/bin/env python3
"""Join source, contract, generated-obligation, and legacy tracker inventories."""
import argparse, hashlib, json, re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
CAT=ROOT/'data/statement-catalogue.json'; CONTRACT=ROOT/'data/contract-inventory.json'
TRACKER=ROOT/'data/remaining-tasks-2026-10-25.json'
REVIEWS=ROOT/'data/contract-reviews.json'
WORK_VALIDATION=ROOT/'data/work-validation.json'
REVIEWED_CONTRACTS=ROOT/'data/reviewed-source-contracts-2026-10-26.json'
FRONTIER=ROOT/'data/reviewed-proof-frontier.json'
SOURCE_RESULT_VALIDATION=ROOT/'data/source-result-validation.json'
OUT=ROOT/'data/work-registry.json'; REPORT=ROOT/'verify/work-registry.md'

def sha(b): return hashlib.sha256(b).hexdigest()

def resolve_catalogue_source(path, expected_hash, source_root):
    """Resolve a missing flat survey path only to one byte-identical relocated file.

    Keep the recorded locator and hash unchanged. A present but changed file, an
    ambiguous basename, an escaping symlink, or changed content is never a relocation.
    This does not resolve or refresh bridge certificate evidence.
    """
    path=Path(path); root=Path(source_root)
    # the catalogue records nested paths since the survey's version of 2 Nov 2026
    # (`problems/<section>/<id>.json`); a path outside the root is still invalid
    if not path.is_absolute() or not path.is_relative_to(root) or path==root:
        raise SystemExit('invalid catalogue source path: '+str(path))
    if path.exists() or path.is_symlink():
        candidates=[path]
    else:
        candidates=sorted(root.rglob(path.name)) if root.is_dir() else []
    if len(candidates)!=1:
        raise SystemExit(f'missing or ambiguous catalogue source: {path} ({len(candidates)} candidates)')
    candidate=candidates[0]
    if not candidate.is_file() or not candidate.resolve().is_relative_to(root.resolve()):
        raise SystemExit('invalid catalogue source candidate: '+str(candidate))
    raw=candidate.read_bytes()
    if sha(raw)!=expected_hash:
        raise SystemExit(f'stale catalogue source hash: {path} (candidate: {candidate})')
    return raw

def parse_axiom_audit_log(text):
    """Parse complete Lean axiom-output lines, not quoted text in diagnostics.

    Lean may wrap the list of axioms across lines. This validates the output
    format only; a matching text log does not prove which command produced it.
    """
    found={}
    pattern=(r"^'([^'\r\n]+)' (?:depends on axioms: "
             r"\[[ \t\r\n]*([A-Za-z0-9_.]+(?:[ \t\r\n]*,[ \t\r\n]*[A-Za-z0-9_.]+)*)[ \t\r\n]*\]"
             r"|does not depend on any axioms)[ \t]*\r?$")
    for match in re.finditer(pattern,text,re.M):
        if match[1] in found:
            raise SystemExit('duplicate source-result axiom audit output: '+match[1])
        found[match[1]]={x.strip() for x in (match[2] or '').split(',') if x.strip()}
    return found


def retirement(rec, label):
    """Return a record's `retired` marker, or None (18 Nov 2026, after hub task 139).

    A review or bridge whose evidence was deleted or changed is retired, not
    re-hashed: re-certifying without a new reading would be self-certification.
    The marker is {'date': 'YYYY-MM-DD', 'reason': str}; the record's original
    content stays in its file as history.  A retired record is never validated
    as evidence, never counted as fresh or reviewed, and never certifies anything;
    its source audit returns to READY_FOR_AUDIT.
    """
    r=rec.get('retired') if isinstance(rec,dict) else None
    if r is None: return None
    if (not isinstance(r,dict) or set(r)!={'date','reason'} or not isinstance(r['date'],str)
            or re.fullmatch(r'\d{4}-\d{2}-\d{2}',r['date']) is None
            or not isinstance(r['reason'],str) or not r['reason'].strip()):
        raise SystemExit('invalid retired marker: '+label)
    return r


def ptrget(obj,p):
    cur=obj
    for x in p.lstrip('/').split('/'):
        x=x.replace('~1','/').replace('~0','~')
        cur=cur[int(x)] if isinstance(cur,list) else cur[x]
    return cur

def _load_drift_auditor():
    """Load trusted local program code without sys.path changes or pyc writes.

    Direct CLI and importlib callers use the same pure diagnostic helper. No
    external survey files are read until the returned function is called.
    """
    path=Path(__file__).with_name('linked_source_drift.py')
    namespace={'__name__':'work_registry_linked_source_drift'}
    exec(compile(path.read_text(encoding='utf-8'),str(path),'exec'),namespace)
    return namespace['audit_linked_source_drift']


audit_linked_source_drift=_load_drift_auditor()


def validate_obligation_links(entries, cat, source_owner):
    """Inventory-only source/obligation joins, never proof or source certificates.

    Entry ownership has already been validated. Names and declaration membership
    are checked, not Lean types, declaration existence, or source fidelity.
    Inputs, top-level source_ids, statuses and certificates are never changed.
    """
    segment = r"[A-Za-z_][A-Za-z0-9_']*"
    qualified = re.compile(r"MobilityMatters(?:\." + segment + r")+")
    declaration_name = re.compile(r"Claims\." + segment + r"\.obligation_[A-Za-z0-9_']+")
    fields = {"source_id", "declaration", "theorem", "model", "scope"}
    records = {record["source_id"]: record for record in cat["records"]}
    declaration_owners = {}
    rows = []

    def reject(rid, reason):
        raise SystemExit("invalid ownership obligation_links: " + rid + ": " + reason)

    def matches(pattern, value):
        return isinstance(value, str) and pattern.fullmatch(value) is not None

    for rid in sorted(entries):
        ownership = entries[rid].get("ownership", {})
        if "obligation_links" not in ownership:
            continue
        links = ownership["obligation_links"]
        if not isinstance(links, list):
            reject(rid, "obligation_links must be a list")
        if not links:
            continue
        # Shared components and alternative proofs do not own public exports.
        endpoints = {ownership["canonical_theorem"], *ownership["exports"], *ownership["aliases"]}
        assignments = set()
        for link in links:
            if not isinstance(link, dict) or set(link) != fields:
                reject(rid, "link requires exactly source_id, declaration, theorem, model, scope")
            sid = link["source_id"]
            if not isinstance(sid, str) or sid not in records:
                reject(rid, "unknown source_id")
            record = records[sid]
            if record["excluded_family"]:
                reject(rid, "excluded source_id: " + sid)
            declaration = link["declaration"]
            if not matches(declaration_name, declaration):
                reject(rid, "malformed Claims obligation declaration")
            if declaration not in record["generated_declarations"]:
                reject(rid, "declaration does not belong to source record: " + declaration)
            theorem, model, scope = link["theorem"], link["model"], link["scope"]
            if not matches(qualified, theorem) or not matches(qualified, model):
                reject(rid, "malformed MobilityMatters theorem/model")
            if not isinstance(scope, str) or not scope or scope != scope.strip():
                reject(rid, "scope must be nonempty and trimmed")
            if theorem not in endpoints:
                reject(rid, "theorem is not owned by this entry: " + theorem)
            if sid in source_owner and source_owner[sid] != rid:
                reject(rid, "conflict with top-level source certificate owner: " + sid)
            assignment = (sid, declaration, theorem, model)
            if assignment in assignments:
                reject(rid, "duplicate theorem/model assignment regardless of scope")
            assignments.add(assignment)
            obligation = (sid, declaration)
            if obligation in declaration_owners and declaration_owners[obligation] != rid:
                reject(rid, "source/declaration belongs to multiple result owners: " + sid)
            declaration_owners[obligation] = rid
            rows.append({**link, "result_id": rid,
                         "proof_certification": "NONE_FROM_OWNERSHIP",
                         "source_certification": "NONE_FROM_OWNERSHIP"})
    return sorted(rows, key=lambda row: (row["result_id"], row["source_id"],
        row["declaration"], row["theorem"], row["model"], row["scope"]))


def validate_result_ownership(doc, cat, root=ROOT):
    """Check explicit ownership only; absent metadata is UNREVIEWED, never inferred.

    This reserves names even if evidence is stale, but certifies neither Lean types
    nor source fidelity. Components are shared references, not owned endpoints.
    """
    if not isinstance(doc,dict) or doc.get('schema')!='source-result-validation-v1' or not isinstance(doc.get('entries'),list):
        raise SystemExit('invalid source-result-validation schema')
    known_sources={r['source_id']:r for r in cat['records']}
    entries={}; source_owner={}; endpoint_owner={}; owned={}; unreviewed=[]; stale=[]; retired_ownership=[]
    def nonempty(x): return isinstance(x,str) and bool(x.strip()) and x==x.strip()
    def names(xs, label):
        # A deliberately conservative, unescaped ASCII subset prevents alternate
        # spellings and malformed segments from bypassing exact-string ownership.
        # This is not Lean name resolution or a declaration-existence check.
        qualified=r"MobilityMatters(?:\.[A-Za-z_][A-Za-z0-9_']*)+"
        if not isinstance(xs,list) or any(not isinstance(x,str) or re.fullmatch(qualified,x) is None for x in xs) or len(set(xs))!=len(xs):
            raise SystemExit('invalid/duplicate ownership '+label)
        return xs
    for e in doc['entries']:
        if not isinstance(e,dict) or not nonempty(e.get('result_id')) or e['result_id'] in entries:
            raise SystemExit('invalid/duplicate source-result result_id')
        rid=e['result_id']; entries[rid]=e
        sids=e.get('source_ids')
        if not isinstance(sids,list) or any(not isinstance(s,str) or s not in known_sources or known_sources[s]['excluded_family'] for s in sids) or len(set(sids))!=len(sids):
            raise SystemExit('invalid ownership source_ids: '+rid)
        for sid in sids:
            if sid in source_owner: raise SystemExit('source_id belongs to multiple canonical result groups: '+sid)
            source_owner[sid]=rid
        if e.get('kind')=='algorithm-counterexample' and e.get('status')!='OWNERSHIP_ONLY':
            raise SystemExit('algorithm-counterexample requires OWNERSHIP_ONLY status: '+rid)
        if e.get('status')=='OWNERSHIP_ONLY':
            # Top-level source_ids reserve source-certificate ownership. Nested
            # obligation_links are separate, explicitly non-certifying inventory.
            allowed={'result_id','kind','status','source_ids','scope','ownership'}
            # 18 Nov 2026: an ownership record may carry the `retired` marker (see `retirement`)
            if (e.get('kind') not in ('report-extension','formal-model-result','algorithm-counterexample') or sids
                    or 'ownership' not in e or set(e)-{'retired'}!=allowed):
                raise SystemExit('ownership-only entry must have source-free ownership metadata only: '+rid)
        elif not sids:
            raise SystemExit('source-result bridge requires source_ids: '+rid)
        if 'ownership' not in e:
            unreviewed.append(rid)
            continue
        o=e['ownership']
        fields={'review_status','contract_id','canonical_theorem','exports','aliases','alternative_proofs','components','dependencies','evidence_files'}
        if not isinstance(o,dict) or set(o) not in (fields, fields|{'obligation_links'}) or o['review_status']!='OWNERSHIP_REVIEWED' or not nonempty(o['contract_id']) or not nonempty(e.get('scope')):
            raise SystemExit('invalid reviewed ownership metadata: '+rid)
        canonical=names([o['canonical_theorem']], 'canonical theorem')[0]
        exports=names(o['exports'], 'exports'); alternatives=names(o['alternative_proofs'], 'alternative proofs')
        names(o['components'], 'components')
        aliases=o['aliases']
        if not isinstance(aliases,dict): raise SystemExit('ownership aliases must map names to targets: '+rid)
        names(list(aliases), 'aliases')
        for target in aliases.values(): names([target], 'alias target')
        endpoints=[canonical]+exports+alternatives+list(aliases)
        if len(set(endpoints))!=len(endpoints): raise SystemExit('duplicate ownership endpoint/role: '+rid)
        for name in endpoints:
            if name in endpoint_owner: raise SystemExit('endpoint belongs to multiple canonical result groups: '+name)
            endpoint_owner[name]=rid
        # Aliases can end at a corollary, but never at an alternative proof or
        # component: listing it would falsely assert same-type compatibility.
        terminals={canonical,*exports}; resolved={}
        for alias in aliases:
            trail=set(); target=alias
            while target in aliases:
                if target in trail: raise SystemExit('ownership alias cycle: '+target)
                trail.add(target); target=aliases[target]
            if target not in terminals: raise SystemExit('dangling ownership alias: '+alias)
            resolved[alias]=target
        deps=o['dependencies']
        if not isinstance(deps,list) or any(not nonempty(d) for d in deps) or len(set(deps))!=len(deps):
            raise SystemExit('invalid ownership dependencies: '+rid)
        evidence=o['evidence_files']
        if not isinstance(evidence,dict) or not evidence or any(not nonempty(p) or not isinstance(h,str) or re.fullmatch(r'[0-9a-f]{64}',h) is None for p,h in evidence.items()):
            raise SystemExit('ownership requires evidence hashes: '+rid)
        fresh=True
        for p,h in evidence.items():
            ep=Path(p); ep=ep if ep.is_absolute() else root/ep
            if not ep.is_file() or sha(ep.read_bytes())!=h: fresh=False
        retired_own=retirement(e,'ownership '+rid) is not None
        if retired_own:
            # 18 Nov 2026: retired ownership (evidence deleted or changed by hub task 139) is
            # never fresh and never counted as stale-but-live; it is listed on its own
            fresh=False; retired_ownership.append(rid)
        elif not fresh: stale.append(rid)
        owned[rid]={'contract_id':o['contract_id'],'canonical_theorem':canonical,
                    'resolved_aliases':resolved,'evidence_status':'FRESH' if fresh else 'STALE',
                    'proof_certification':'NONE_FROM_OWNERSHIP'}
    graph={rid:e.get('ownership',{}).get('dependencies',[]) for rid,e in entries.items()}
    visiting=set(); visited=set()
    def visit(rid):
        if rid not in entries: raise SystemExit('dangling ownership dependency: '+rid)
        if rid in visiting: raise SystemExit('ownership dependency cycle: '+rid)
        if rid in visited: return
        visiting.add(rid)
        for dep in graph[rid]: visit(dep)
        visiting.remove(rid); visited.add(rid)
    for rid in entries: visit(rid)
    links=validate_obligation_links(entries, cat, source_owner)
    return {'reviewed_ownership':owned,'unreviewed_result_ids':unreviewed,
            'obligation_links':links,
            'stale_ownership_evidence':stale,'retired_ownership':retired_ownership,'endpoint_owners':endpoint_owner,
            'coverage':'EXPLICIT_ENTRIES_ONLY; CATALOGUE_ARTIFACT_LINKAGE_UNCHANGED'}


def validate_source_result_bridges(joins, cat, reviews, normalized_reviews):
    """Load independently audited theorem bridges; never infer them from tracker/frontier metadata."""
    if not SOURCE_RESULT_VALIDATION.exists():
        return {}, [], 0
    doc=json.loads(SOURCE_RESULT_VALIDATION.read_text())
    validate_result_ownership(doc, cat)
    known={r['source_id']:r for r in joins}
    normalized_ids={r['source_id'] for r in normalized_reviews}
    declarations={r['source_id']:r['generated_declarations'] for r in cat['records']}
    result_ids=set(); source_owner={}; verified={}; stale=[]
    allowed_axioms={'propext','Classical.choice','Quot.sound'}
    for e in doc['entries']:
        # Ownership review is not a compiler/source bridge certificate.
        if e.get('status')=='OWNERSHIP_ONLY': continue
        if not isinstance(e,dict): raise SystemExit('source-result entry must be an object')
        rid=e.get('result_id'); sids=e.get('source_ids')
        if not isinstance(rid,str) or not rid or rid in result_ids: raise SystemExit('invalid/duplicate source-result result_id')
        result_ids.add(rid)
        # 18 Nov 2026: a retired bridge keeps its history but is stale evidence.
        if retirement(e,'source-result '+rid) is not None:
            stale.append(rid); continue
        if not isinstance(sids,list) or not sids or any(not isinstance(s,str) or s not in known or known[s]['excluded_family'] for s in sids) or len(set(sids))!=len(sids):
            raise SystemExit('source-result bridge has invalid source_ids: '+rid)
        for sid in sids:
            if sid not in reviews or sid not in normalized_ids: raise SystemExit('source-result bridge requires fresh normalized source review: '+sid)
            if sid in source_owner: raise SystemExit('source_id belongs to multiple canonical result groups: '+sid)
            source_owner[sid]=rid
        if e.get('status')!='VERIFIED' or not isinstance(e.get('scope'),str) or not e['scope'].strip():
            raise SystemExit('source-result bridge requires VERIFIED status and nonempty scope: '+rid)
        exports=e.get('exports')
        if not isinstance(exports,list) or not exports or any(not isinstance(x,str) or not x.strip() or ' ' in x for x in exports) or len(set(exports))!=len(exports):
            raise SystemExit('source-result bridge requires unique qualified exports: '+rid)
        gm=e.get('generated_declarations')
        if gm is not None:
            expected={sid:declarations[sid] for sid in sids}
            if gm!=expected: raise SystemExit('source-result generated declaration mapping mismatch: '+rid)
        checked=e.get('checked_sources'); checks=e.get('checks'); audit=e.get('audit')
        if not isinstance(checked,dict) or not checked or not isinstance(checks,list) or not checks or any(not isinstance(c,dict) or c.get('exit_code')!=0 or not isinstance(c.get('command'),str) or not c['command'].strip() or not isinstance(c.get('result'),str) or not c['result'].strip() for c in checks):
            raise SystemExit('source-result bridge requires checked sources and successful nonempty checks: '+rid)
        if not isinstance(audit,dict) or not isinstance(audit.get('path'),str) or not isinstance(audit.get('exports'),list) or set(audit['exports'])!=set(exports):
            raise SystemExit('source-result audit/export mismatch: '+rid)
        axioms=audit.get('allowed_axioms')
        if not isinstance(axioms,list) or len(axioms)!=len(set(axioms)) or not set(axioms)<=allowed_axioms:
            raise SystemExit('source-result bridge has disallowed axioms: '+rid)
        audit_path=Path(audit['path']); audit_path=audit_path if audit_path.is_absolute() else ROOT/audit_path
        audit_resolved=audit_path.resolve()
        checked_resolved={((Path(p) if Path(p).is_absolute() else ROOT/p).resolve()):h for p,h in checked.items()}
        if audit_resolved not in checked_resolved: raise SystemExit('source-result checked_sources must include exact audit path: '+rid)
        if REVIEWED_CONTRACTS.resolve() not in checked_resolved: raise SystemExit('source-result checked_sources must include normalized source review JSON: '+rid)
        completed=e.get('completed_frontier_tasks',[])
        if not isinstance(completed,list) or len(set(completed))!=len(completed):
            raise SystemExit('invalid completed frontier task list: '+rid)
        if completed:
            frontier_doc=json.loads(FRONTIER.read_text())
            frontier_by_id={t['id']:t for t in frontier_doc['tasks']}
            if FRONTIER.resolve() not in checked_resolved:
                raise SystemExit('completed frontier tasks require checked frontier evidence: '+rid)
            for tid in completed:
                if tid not in frontier_by_id or not set(frontier_by_id[tid]['source_ids'])<=set(sids):
                    raise SystemExit('completed frontier task outside certified source scope: '+str(tid))
        # Evidence may include the normalized source review JSON; hashes must be fresh.
        fresh=True
        for p,h in checked.items():
            ep=Path(p); ep=ep if ep.is_absolute() else ROOT/ep
            if not ep.is_file() or not isinstance(h,str) or sha(ep.read_bytes())!=h: fresh=False
        if not audit_path.is_file(): fresh=False
        else:
            audit_text=audit_path.read_text(errors='replace')
            if any(re.search(r'^#print axioms '+re.escape(name)+r'\s*$',audit_text,re.M) is None for name in exports):
                raise SystemExit('source-result audit lacks #print axioms for every export: '+rid)
        audit_log=audit.get('log')
        if not isinstance(audit_log,str) or not audit_log:
            raise SystemExit('source-result bridge needs an axiom audit log: '+rid)
        lp=Path(audit_log); lp=lp if lp.is_absolute() else ROOT/lp
        if lp.resolve() not in checked_resolved:
            raise SystemExit('source-result checked_sources must include axiom audit log: '+rid)
        if not lp.is_file(): fresh=False
        elif fresh:
            found=parse_axiom_audit_log(lp.read_text())
            if any(name not in found or not found[name]<=set(axioms) for name in exports):
                raise SystemExit('source-result axiom audit output missing or disallowed: '+rid)
        if fresh:
            verified[rid]=e
        else: stale.append(rid)
    return verified, stale, len(verified)

def refresh_ownership_evidence(doc, review, root=ROOT, date=None):
    """Refresh the evidence hashes of reviewed OWNERSHIP_ONLY records (hub task 86, 16 Nov 2026).

    `review` maps a result_id to {'note': str, 'add_evidence': [paths]}: a human review that the
    record's owned declarations still hold in the current files.  Only the named records change:
    their `evidence_files` gain the listed files and every hash is recomputed; status, scope and
    every other field stay as they are.  Each refresh is logged, dated, in the top-level list
    `ownership_evidence_reviews` (old and new hash per changed file).  Certifies nothing."""
    import datetime
    date=date or datetime.date.today().isoformat()
    entries={e.get('result_id'):e for e in doc['entries']}
    log=doc.setdefault('ownership_evidence_reviews',[])
    for rid,r in review.items():
        e=entries.get(rid)
        if e is None or 'ownership' not in e: raise SystemExit('no reviewed ownership record: '+rid)
        if e.get('status')!='OWNERSHIP_ONLY': raise SystemExit('refresh is for OWNERSHIP_ONLY records only: '+rid)
        note=r.get('note')
        if not isinstance(note,str) or not note.strip(): raise SystemExit('refresh needs a review note: '+rid)
        ev=e['ownership']['evidence_files']; changed={}
        for p in r.get('add_evidence',[]):
            if p in ev: raise SystemExit('evidence file already listed: %s (%s)'%(p,rid))
            ev[p]=None
        for p in list(ev):
            ep=Path(p); ep=ep if ep.is_absolute() else root/ep
            if not ep.is_file(): raise SystemExit('evidence file missing: %s (%s)'%(p,rid))
            h=sha(ep.read_bytes())
            if ev[p]!=h: changed[p]=[ev[p],h]; ev[p]=h
        log.append({'date':date,'result_id':rid,'status_unchanged':e['status'],'note':note.strip(),
                    'changed_evidence':changed})
    return doc

def main():
    ap=argparse.ArgumentParser()
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--check-ownership',action='store_true',help='Read-only ownership validation; no external source inventory or output generation')
    mode.add_argument('--audit-linked-sources',action='store_true',help='Read-only linked-record drift diagnostics. MATCH is byte/readability only, not registry acceptance; never updates hashes or certificates')
    mode.add_argument('--self-test',action='store_true',help='Run small ownership regression tests without generating files')
    mode.add_argument('--refresh-ownership-evidence',metavar='REVIEW_JSON',help='Recompute the evidence hashes of the OWNERSHIP_ONLY records named in REVIEW_JSON ({result_id: {note, add_evidence}}), after a review that their owned declarations still hold; logs a dated note per record, never changes a status')
    a=ap.parse_args()
    if a.refresh_ownership_evidence:
        doc=json.loads(SOURCE_RESULT_VALIDATION.read_text())
        refresh_ownership_evidence(doc,json.loads(Path(a.refresh_ownership_evidence).read_text()))
        SOURCE_RESULT_VALIDATION.write_text(json.dumps(doc,indent=2,ensure_ascii=False))
        print('refreshed:',', '.join(json.loads(Path(a.refresh_ownership_evidence).read_text())))
        return
    if a.self_test:
        run_ownership_tests()
        return
    cat=json.loads(CAT.read_text())
    ownership=validate_result_ownership(json.loads(SOURCE_RESULT_VALIDATION.read_text()),cat)
    if a.audit_linked_sources:
        report=audit_linked_source_drift(cat, ownership['obligation_links'])
        report['stale_ownership_evidence']=ownership['stale_ownership_evidence']
        print(json.dumps(report,ensure_ascii=False,indent=2,sort_keys=True))
        return
    if a.check_ownership:
        print(json.dumps(ownership,indent=2,sort_keys=True))
        if ownership['stale_ownership_evidence']: raise SystemExit('stale ownership evidence')
        return
    con=json.loads(CONTRACT.read_text()); old=json.loads(TRACKER.read_text())
    if cat['source_root']!=con['source_root']: raise SystemExit('source roots differ')
    sources={}
    for entry in cat['source_files']:
        raw=resolve_catalogue_source(entry['path'],entry['sha256'],cat['source_root'])
        fn=Path(entry['path']).name
        if fn in sources: raise SystemExit('duplicate catalogue source basename: '+fn)
        sources[fn]=json.loads(raw)
    cmap={}
    for r in con['records']:
        k=(r['source_file'],r['source_pointer'])
        if k in cmap: raise SystemExit(f'duplicate contract inventory join key: {k}')
        cmap[k]=r
    tracker={r['key']:r for r in old['records']}
    joins=[]; missing=[]; used=set(); decl_to_tracker={}
    for r in cat['records']:
        loc=r['source_locator']; fn=Path(loc['file']).name; key=(fn,loc['json_pointer'])
        if key not in cmap: missing.append(key); continue
        cr=cmap[key]; used.add(key)
        if cr['source_sha256']!=loc['sha256'] or ptrget(sources[fn],loc['json_pointer'])!=r['raw_record'] or cr['raw_content']!=r['raw_record']:
            raise SystemExit(f'source record mismatch at {key}')
        legacy=[]
        for d in r['generated_declarations']:
            tr=tracker.get(d)
            if tr:
                legacy.append({'id':d,'status':tr['status'],'overall_rank':tr.get('overall_rank'),
                               'readiness':tr.get('readiness'),'metadata_only':True})
                decl_to_tracker[d]=tr
        joins.append({'source_id':r['source_id'],'source_file':fn,'json_pointer':loc['json_pointer'],
                      'sha256':loc['sha256'],'contract_ref':f'{fn}#{loc["json_pointer"]}',
                      'catalogue_ref':r['source_id'],'legacy_tracker':legacy,
                      'excluded_family':r['excluded_family'],'generated_declarations':r['generated_declarations']})
    extras=sorted(set(cmap)-used)
    if missing or extras: raise SystemExit(f'inventory source join mismatch: missing contract={len(missing)}, extra contract={len(extras)}')
    declaration_ids={d for r in cat['records'] for d in r['generated_declarations']}
    if declaration_ids!=set(tracker):
        raise SystemExit(f'exact generated ID coverage mismatch: catalogue={len(declaration_ids)} tracker={len(tracker)}')
    if len(joins)!=len(cat['records']): raise SystemExit('catalogue record join incomplete')

    excluded={r['source_id'] for r in joins if r['excluded_family']}
    # Optional human review layer. It can mark a source audit reviewed, but never
    # certifies a theorem or transfers status from the legacy progress table.
    reviews={}; stale_reviews=[]; retired_reviews=[]
    if REVIEWS.exists():
        review_doc=json.loads(REVIEWS.read_text())
        review_rows=review_doc.get('reviews',review_doc.get('records',[])) if isinstance(review_doc,dict) else review_doc
        known={r['source_id']:r for r in joins}
        for rv in review_rows:
            sid=rv['source_id']
            if sid not in known: raise SystemExit(f'contract review has unknown source_id: {sid}')
            # 18 Nov 2026: retired reviews are history only, never fresh evidence.
            if retirement(rv,'contract review '+sid) is not None:
                retired_reviews.append(sid); continue
            fresh=rv.get('source_sha256')==known[sid]['sha256']
            for evpath,evhash in rv.get('evidence_files',{}).items():
                ep=(ROOT/evpath).resolve()
                if not ep.exists() or not ep.is_file() or sha(ep.read_bytes())!=evhash: fresh=False
            if fresh: reviews[sid]=rv
            else: stale_reviews.append(sid)
    # Reviewed semantic interpretations retain an exact source join; their
    # implementation assessments are audits, never theorem certificates.
    normalized_reviews=[]; retired_normalized=[]
    if REVIEWED_CONTRACTS.exists():
        normalized_doc=json.loads(REVIEWED_CONTRACTS.read_text())
        normalized_reviews=[]
        known_records={r['source_id']:r for r in cat['records']}
        normalized_ids=set()
        for nr in normalized_doc.get('records',[]):
            sid=nr['source_id']
            if sid in normalized_ids or sid not in known_records:
                raise SystemExit('invalid/duplicate normalized source review: '+sid)
            normalized_ids.add(sid)
            # 18 Nov 2026: a retired normalized review is not joined or counted.
            if retirement(nr,'normalized review '+sid) is not None:
                retired_normalized.append(sid); continue
            normalized_reviews.append(nr)
            source_record=known_records[sid]
            if nr.get('source_locator')!=source_record['source_locator'] or nr.get('raw_record')!=source_record['raw_record']:
                raise SystemExit('normalized review source join mismatch: '+sid)
            if nr.get('shared_contract') not in normalized_doc.get('shared_contracts',{}):
                raise SystemExit('missing shared semantic contract: '+sid)
            if sid not in reviews:
                raise SystemExit('normalized review needs fresh source evidence: '+sid)
            if nr.get('required_repairs')!=reviews[sid].get('required_repairs'):
                raise SystemExit('normalized/review repair lists differ: '+sid)

    source_result_validation, stale_source_result_validation, verified_source_result_bridges = validate_source_result_bridges(joins,cat,reviews,normalized_reviews)
    for result_id,entry in source_result_validation.items():
        for sid in entry['source_ids']:
            reviews[sid]=dict(reviews[sid])
            reviews[sid]['source_result_validation']=entry

    work_evidence={}; stale_work_evidence=[]
    if WORK_VALIDATION.exists():
        work_doc=json.loads(WORK_VALIDATION.read_text())
        evidence_rows=work_doc.get('entries',[]) if isinstance(work_doc,dict) else work_doc
        allowed_shared={'prereq/claim-scope-api','prereq/operational-goal-cost',
                        'prereq/catalogue-inventory-consistency',
                        'prereq/reviewed-claim-migration',
                        'prereq/matter-correctness-contract',
                        'prereq/uniform-time-specification','prereq/matter-atomic-execution',
                        'prereq/matter-edge-flag-runtime','prereq/matter-cyclic-port-geometry'}
        for ev in evidence_rows:
            tid=ev.get('task_id')
            if tid not in allowed_shared: raise SystemExit(f'work validation may only verify shared prerequisites: {tid}')
            if ev.get('status')!='VERIFIED': continue
            checked=ev.get('checked_sources') or {}
            checks=ev.get('checks') or []
            fresh=bool(checked) and bool(checks) and all(c.get('exit_code')==0 for c in checks)
            for path,want in checked.items():
                p=Path(path); p=p if p.is_absolute() else ROOT/p
                if not p.is_file() or sha(p.read_bytes())!=want: fresh=False
            audit=ev.get('audit') or {}
            if audit:
                apath=Path(audit.get('path','')); apath=apath if apath.is_absolute() else ROOT/apath
                audit_key=str(apath)
                checked_hash=next((h for path,h in checked.items() if str((ROOT/path).resolve() if not Path(path).is_absolute() else Path(path).resolve())==audit_key),None)
                if not apath.is_file() or not checked_hash or sha(apath.read_bytes())!=checked_hash or not audit.get('exports') or not isinstance(audit.get('allowed_axioms'),list): fresh=False
            if fresh: work_evidence[tid]=ev
            else: stale_work_evidence.append(tid)
    tasks=[]; edges=[]
    def task(tid,kind,status,title,source_ids=None,details=None):
        tasks.append({'id':tid,'kind':kind,'status':status,'title':title,'source_ids':source_ids or [],'details':details or {}})
    prereq_status=lambda tid,default: 'VERIFIED' if tid in work_evidence else default
    task('prereq/catalogue-inventory-consistency','shared-prerequisite',prereq_status('prereq/catalogue-inventory-consistency','DONE_AFTER_VALIDATION'),'Catalogue and contract inventory consistency',details={'validation':'Strict source-file + JSON-pointer + raw-content/hash join executed by this generator.'})
    task('prereq/claim-scope-api','claim-api',prereq_status('prereq/claim-scope-api','UNVERIFIED'),'Claim-scope API implementation and evidence',details={'evidence_required':'Parent records implementation and semantic validation; this registry does not certify it.','validation_evidence':work_evidence.get('prereq/claim-scope-api')})
    task('prereq/operational-goal-cost','operational-semantics',prereq_status('prereq/operational-goal-cost','PENDING'),'Operational goal and cost repair',details={'evidence_required':'Goal/cost semantics and validation evidence. Per-record applicability remains an UNKNOWN_REQUIRED_ASSESSMENT until source review.','validation_evidence':work_evidence.get('prereq/operational-goal-cost')})
    for tid,title in [
        ('prereq/reviewed-claim-migration','Six reviewed impossibility scopes in the claim generator'),
        ('prereq/matter-correctness-contract','Matter universal correctness and valid initial admission'),
        ('prereq/uniform-time-specification','Least uniform deadlines and unbounded-time specification'),
        ('prereq/matter-atomic-execution','Atomic scheduling and physical invariants for the occupancy engine')]:
        task(tid,'shared-prerequisite',prereq_status(tid,'PENDING'),title,
             details={'validation_evidence':work_evidence.get(tid),
                      'scope':'A checked interface component; not certification of all source models or algorithms.'})
    task('prereq/matter-edge-flag-runtime','shared-prerequisite',
         prereq_status('prereq/matter-edge-flag-runtime','IMPLEMENTED_UNVERIFIED'),
         'Boundary flags and paired-handover runtime',details={
             'validation_evidence':work_evidence.get('prereq/matter-edge-flag-runtime'),
             'implementation_report':'docs/matter-edge-flag-runtime-2026-10-26.md',
             'scope':'Geometric ports, endpoint flags and coupled atomic transitions. Narrow validation appears only with a fresh component certificate; wider source adapters and algorithms remain open.'})
    edges.append({'from':'prereq/matter-atomic-execution','to':'prereq/matter-edge-flag-runtime','kind':'prerequisite'})
    task('prereq/matter-cyclic-port-geometry','shared-prerequisite',
         prereq_status('prereq/matter-cyclic-port-geometry','IMPLEMENTED_UNVERIFIED'),
         'Cyclic port labels and actual anonymous observations',details={
             'validation_evidence':work_evidence.get('prereq/matter-cyclic-port-geometry'),
             'implementation_report':'docs/matter-cyclic-port-verification-2026-10-26.md',
             'scope':'Explicit six/ten-port ordering, source zero-edge criterion, arbitrary local frames/translations and numeric observations. Movement/flag protocols and source-model migration remain separate.'})
    edges.append({'from':'prereq/matter-edge-flag-runtime','to':'prereq/matter-cyclic-port-geometry','kind':'prerequisite'})
    for tid,title,requirement in [
        ('prereq/matter-port-communication','Matter boundary ports and source-specific communication',
         'The edge-flag runtime and cyclic geometry are separate checked components when certified. Select source-specific flag/shared-memory semantics and migrate the actual model/program interface.'),
        ('prereq/matter-paired-handover','Matter paired handover transitions',
         'Paired geometry/enabling/invariants are implemented in the edge-flag runtime. Connect each selected source protocol and generated model; canonical public-memory operations remain separate.'),
        ('prereq/matter-persistent-orientation','Matter persistent orientation and port relabeling',
         'The geometric cyclic-label adapter treats arbitrary fixed local frames and zero rays. Bind pre-move commands and post-move source state updates to actual transitions before model migration.')]:
        task(tid,'operational-semantics','PENDING',title,details={
            'requirement':requirement,
            'source_audit':'docs/matter-communication-contract-2026-10-26.md',
            'scope':'Runtime prerequisite; applicability to each source result still requires its contract review.'})
        edges.append({'from':'prereq/catalogue-inventory-consistency','to':tid,'kind':'prerequisite'})
        edges.append({'from':tid,'to':'prereq/operational-goal-cost','kind':'prerequisite'})
        edges.append({'from':'prereq/matter-edge-flag-runtime','to':tid,'kind':'prerequisite'})
    edges.append({'from':'prereq/matter-cyclic-port-geometry','to':'prereq/matter-port-communication','kind':'prerequisite'})
    edges.append({'from':'prereq/matter-cyclic-port-geometry','to':'prereq/matter-persistent-orientation','kind':'prerequisite'})
    edges.append({'from':'prereq/matter-correctness-contract','to':'prereq/matter-atomic-execution','kind':'prerequisite'})
    edges.append({'from':'prereq/matter-atomic-execution','to':'prereq/operational-goal-cost','kind':'prerequisite'})
    edges += [{'from':'prereq/catalogue-inventory-consistency','to':'prereq/claim-scope-api','kind':'prerequisite'}]
    edges += [{'from':'prereq/catalogue-inventory-consistency','to':'prereq/operational-goal-cost','kind':'prerequisite'}]
    edges += [{'from':'prereq/claim-scope-api','to':'prereq/reviewed-claim-migration','kind':'prerequisite'},
              {'from':'prereq/catalogue-inventory-consistency','to':'prereq/matter-correctness-contract','kind':'prerequisite'},
              {'from':'prereq/uniform-time-specification','to':'prereq/operational-goal-cost','kind':'prerequisite'},
              {'from':'prereq/matter-correctness-contract','to':'prereq/operational-goal-cost','kind':'prerequisite'}]
    for j in joins:
        sid=j['source_id']
        if sid in excluded: continue
        aid='audit/source/'+sid; rid='repair/source/'+sid
        rv=reviews.get(sid,{})
        reviewed=str(rv.get('source_review_status','')).upper() in {'REVIEWED','SOURCE_REVIEWED','DONE','COMPLETE'}
        audit_status='DONE_SOURCE_REVIEWED' if reviewed else 'READY_FOR_AUDIT'
        details={'contract_audit_status':rv.get('source_review_status','UNREVIEWED'),
                 'goal_cost_assessment':'UNKNOWN_REQUIRED_ASSESSMENT',
                 'reviewed_result_kind':rv.get('result_kind'),'required_repairs':rv.get('required_repairs',[])}
        task(aid,'source-contract-audit',audit_status,'Audit source statement and assumptions',[sid],details)
        repairs=rv.get('required_repairs',[])
        if reviewed and 'prereq/claim-scope-api' in work_evidence:
            if repairs: repair_status='READY_FOR_REPAIR_PLANNING'
            elif any(x.get('status')=='proved' for x in j['legacy_tracker']): repair_status='REFERENCE_PROOF_AVAILABLE'
            else: repair_status='READY_FOR_REPAIR_PLANNING'
        else: repair_status='BLOCKED_ON_PREREQUISITE' if reviewed else 'BLOCKED_ON_AUDIT'
        task(rid,'statement-model-repair-or-proof-planning',repair_status,'Repair statement/model contract or plan proof',[sid],{
            'blocked_by':aid,'semantic_certification':'NONE','required_repairs':repairs,
            'independent_result_id':rv.get('independent_result_id'),
            'proof_status':rv.get('proof_status') if rv.get('validation_evidence') else 'METADATA_ONLY',
            'review_claimed_proof_status':rv.get('proof_status'),'validation_evidence_supplied':bool(rv.get('validation_evidence'))})
        edges.append({'from':'prereq/catalogue-inventory-consistency','to':aid,'kind':'prerequisite'})
        edges.append({'from':aid,'to':rid,'kind':'audit-gate'})
        edges.append({'from':'prereq/claim-scope-api','to':rid,'kind':'prerequisite'})
    # A reviewed frontier is an explicit work decomposition, independent of
    # legacy file-presence ranks. Its source audits and report hashes must be fresh.
    frontier_tasks=[]
    if FRONTIER.exists():
        fd=json.loads(FRONTIER.read_text())
        for path,want in fd.get('evidence_files',{}).items():
            ep=ROOT/path
            if not ep.is_file() or sha(ep.read_bytes())!=want:
                raise SystemExit('stale reviewed-frontier evidence: '+path)
        for ft in fd.get('tasks',[]):
            if not ft['id'].startswith('frontier/'):
                raise SystemExit('reviewed frontier task has an invalid id: '+ft['id'])
            if ft['status'] not in {'PENDING','READY_FOR_REPAIR_PLANNING'}:
                raise SystemExit('frontier cannot certify proof completion: '+ft['id'])
            # 18 Nov 2026: a task whose source audit was retired is blocked on a new
            # audit; its input status is kept as metadata and never upgraded.
            retired_audits=[sid for sid in ft.get('source_ids') or [] if sid in retired_reviews and sid not in reviews]
            if not ft.get('source_ids') or any((sid not in reviews and sid not in retired_audits) or sid in excluded for sid in ft['source_ids']):
                raise SystemExit('frontier task needs fresh in-scope source audits: '+ft['id'])
            certificates=[rid for rid,ev in source_result_validation.items()
                          if ft['id'] in ev.get('completed_frontier_tasks',[])]
            details=dict(ft.get('details') or {})
            if certificates: details['source_result_certificates']=certificates
            status='VERIFIED_BY_SOURCE_CERTIFICATE' if certificates else ft['status']
            if retired_audits:
                if certificates: raise SystemExit('retired source audit cannot carry a certificate: '+ft['id'])
                status='BLOCKED_ON_AUDIT'
                details.update(frontier_input_status=ft['status'],retired_source_audits=retired_audits)
            task(ft['id'],ft['kind'],status,ft['title'],ft['source_ids'],details)
            frontier_tasks.append(ft['id'])
        edges.extend(fd.get('edges',[]))
        if any(row['task_id'] not in frontier_tasks for row in fd.get('candidate_order',[])):
            raise SystemExit('reviewed frontier order references an unknown task')
    # Exclusions remain represented and retain their source provenance, without entering active queues.
    task('excluded/source-records','excluded-source-records','EXCLUDED','Excluded source records',sorted(excluded),{'families':cat['counts']['excluded_families']})
    for art in cat['artifacts']:
        tid='audit/artifact/'+art['path']
        task(tid,'artifact-link-audit','READY_FOR_AUDIT','Audit standalone artifact linkage',details={'path':art['path'],'sha256':art['sha256'],'linkage':'UNREVIEWED'})
        edges.append({'from':'prereq/catalogue-inventory-consistency','to':tid,'kind':'prerequisite'})
    # Explicitly evidenced algorithm counterexample remains its own work kind.
    shrink=[g for g in old.get('work_groups',[]) if g.get('family')=='mutual-visibility' and 'Shrink' in str(g.get('evidence',''))]
    if shrink:
        task('support/algorithm-counterexample/shrink-collision','algorithm-counterexample','READY_FOR_AUDIT','Verify Shrink collision as an algorithm-specific counterexample',details={'legacy_evidence':shrink[0].get('evidence'),'scope':'Does not close existential or other mutual-visibility rows.'})

    ids={t['id'] for t in tasks}
    if len(ids)!=len(tasks): raise SystemExit('duplicate work task ids')
    edge_keys={(e['from'],e['to'],e.get('kind')) for e in edges}
    if len(edge_keys)!=len(edges): raise SystemExit('duplicate dependency edges')
    for e in edges:
        if e['from'] not in ids or e['to'] not in ids: raise SystemExit(f'missing dependency endpoint: {e}')
    graph={x:[] for x in ids}
    for e in edges: graph[e['from']].append(e['to'])
    visiting=set(); visited=set()
    def visit(x):
        if x in visiting: raise SystemExit('dependency cycle at '+x)
        if x in visited:return
        visiting.add(x)
        for y in graph[x]:visit(y)
        visiting.remove(x);visited.add(x)
    for x in ids:visit(x)
    audit_ids=[t['id'] for t in tasks if t['kind']=='source-contract-audit' and t['status']=='READY_FOR_AUDIT']
    contract_tasks=[t['id'] for t in tasks if t['kind'] in ('statement-model-repair-or-proof-planning','claim-api','operational-semantics')]
    artifacts=[t for t in tasks if t['kind']=='artifact-link-audit']
    oldgroups=[]
    for g in old.get('work_groups',[]):
        oldgroups.append({'family':g.get('family'),'variant':g.get('variant'),'legacy_overall_rank':g.get('overall_rank'),
                          'legacy_readiness':g.get('readiness'),'rank_interpretation':'COVERAGE_ONLY_METADATA','obligation_keys':g.get('obligation_keys',[])})
    candidate_ids={r['source_id']:reviews.get(r['source_id'],{}).get('independent_result_id') or r['source_id'] for r in joins}
    reviewed_candidate_groups={candidate_ids[sid] for sid,rv in reviews.items() if rv.get('independent_result_id')}
    counts={'source_records':len(joins),'nonexcluded_source_records':len(joins)-len(excluded),'excluded_source_records':len(excluded),
      'generated_ids':len(declaration_ids),'tracker_statuses':{},'tracker_proved':sum(1 for r in tracker.values() if r['status']=='proved'),
      'independent_result_candidate_groups':len(set(candidate_ids.values())),
      'independent_result_candidate_groups_unreviewed':len(set(candidate_ids.values())-reviewed_candidate_groups),
      'independent_result_links_reviewed':sum(1 for sid,v in reviews.items() if v.get('independent_result_id')),
      'source_audits_pending':len(audit_ids),'artifact_link_audits_pending':len(artifacts),'ready_proof_bridges':0,
      'legacy_work_groups':len(oldgroups),'legacy_ranks':'COVERAGE_ONLY','fresh_source_reviews':len(reviews),'stale_source_reviews_ignored':len(stale_reviews),
      'retired_source_reviews':len(retired_reviews),'retired_normalized_source_contracts':len(retired_normalized),
      'normalized_source_contracts':len(normalized_reviews),'reviewed_frontier_tasks':len(frontier_tasks),
      'verified_source_result_bridges':verified_source_result_bridges,
      'fresh_shared_validation_evidence':len(work_evidence),'stale_shared_validation_evidence_ignored':len(stale_work_evidence)}
    for tr in tracker.values(): counts['tracker_statuses'][tr['status']]=counts['tracker_statuses'].get(tr['status'],0)+1
    queues={'contract_model_repairs':contract_tasks,'ready_proof_bridges':[],'source_audits':audit_ids,
            'mathematical_research':[],'reviewed_frontier':frontier_tasks,'supporting_algorithm_counterexamples':[t['id'] for t in tasks if t['kind']=='algorithm-counterexample']}
    data={'schema':'work-registry-v2','description':'Deterministic dependency registry with normalized references. Legacy tracker values are metadata only; presence, status and ranks do not certify semantics or proofs.',
      'counts':counts,'queues':queues,'tasks':tasks,'dependencies':edges,'source_records':joins,'legacy_work_groups':oldgroups,
      'artifact_link_audits':artifacts,'source_reviews':reviews,'stale_source_reviews_ignored':stale_reviews,
      'retired_source_reviews':retired_reviews,'retired_normalized_source_contracts':retired_normalized,
      'result_ownership':ownership,
      'shared_validation_evidence':work_evidence,'stale_shared_validation_evidence_ignored':stale_work_evidence,
      'source_result_validation':source_result_validation,'stale_source_result_validation_ignored':stale_source_result_validation,
      'validation':{'source_join':'STRICT_FILE_POINTER_RAW_HASH','exact_generated_id_coverage':True,'dependency_graph':'ACYCLIC','legacy_tracker_semantics':'METADATA_ONLY','review_freshness':'SOURCE_HASH_AND_EVIDENCE_HASH','work_validation_scope':'SHARED_PREREQUISITES_ONLY','source_result_validation':'EXPLICIT_FRESH_SOURCE_AND_COMPILER_EVIDENCE_ONLY','proof_certification':'NOT_INFERRED_FROM_TRACKER_OR_FRONTIER'}}
    encoded=json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n'
    report=('# Work registry audit\n\n'+f"Source records: {len(joins)}; active: {len(joins)-len(excluded)}; excluded: {len(excluded)}; generated IDs: {len(declaration_ids)}; tracker-marked proved: {counts['tracker_proved']} (legacy metadata); independent-result candidate groups: {counts['independent_result_candidate_groups']}; groups unreviewed: {counts['independent_result_candidate_groups_unreviewed']}.\n\n"
      f"Pending source audits: {len(audit_ids)}; artifact link audits: {len(artifacts)}; ready proof bridges: 0. Legacy groups: {len(oldgroups)}; all old ranks are COVERAGE_ONLY. Fresh source reviews: {len(reviews)}; stale reviews ignored: {len(stale_reviews)}; fresh shared validation evidence: {len(work_evidence)}; stale validation evidence ignored: {len(stale_work_evidence)}.\n\n"
      f"Normalized reviewed source contracts: {len(normalized_reviews)}; explicit reviewed frontier tasks: {len(frontier_tasks)}. These describe work and do not certify proofs.\n\n"
      f"Retired source reviews (history only, audits reopened): {len(retired_reviews)}; retired normalized contracts: {len(retired_normalized)}; stale or retired source-result bridges: {len(stale_source_result_validation)}.\n\n"
      '## Queue policy\n\nPer-record contract/model work is blocked on its source audit and the claim-scope API. Goal/cost implementation is a separate shared task; each source audit records goal/cost applicability as UNKNOWN_REQUIRED_ASSESSMENT. Mathematical research is empty absent explicit evidence. Algorithm-specific counterexamples are listed separately and never discharge adjacent existential rows.\n\n'
      '## Validation\n\nStrict file, JSON pointer, source hash, raw-record equality, exact generated-ID coverage, unique task/edge, dependency endpoint and cycle checks passed. Reviewed interpretations match exact source payloads; frontier evidence hashes and source-audit prerequisites are current. Frontier input cannot assign completed proof statuses.\n')
    if a.check:
        stale=[str(p.relative_to(ROOT)) for p,w in [(OUT,encoded),(REPORT,report)] if not p.exists() or p.read_text()!=w]
        if stale:raise SystemExit('stale/missing outputs: '+', '.join(stale))
        print(f"OK: {len(joins)} source rows, {len(declaration_ids)} IDs, {len(edges)} dependency edges, acyclic.")
    else:
        OUT.write_text(encoded);REPORT.write_text(report)
        print(f"Wrote registry: {len(joins)} source rows, {len(declaration_ids)} IDs, {len(edges)} edges.")

def run_ownership_tests():
    """Embedded here because this increment may not add project test files.

    Run with --self-test; fixtures use only a disposable system temporary directory.
    """
    import copy
    import tempfile
    import unittest
    from unittest.mock import patch

    class OwnershipTests(unittest.TestCase):
        def setUp(self):
            self.tmp=tempfile.TemporaryDirectory(prefix='registry-ownership-')
            self.addCleanup(self.tmp.cleanup)
            self.root=Path(self.tmp.name)
            evidence=self.root/'endpoint.lean'; evidence.write_text('-- test fixture\n')
            self.cat={'records':[{'source_id':s,'excluded_family':False,'generated_declarations':[]} for s in ('s1','s2')]}
            self.entry={'result_id':'report-result','source_ids':[], 'status':'OWNERSHIP_ONLY',
                'kind':'report-extension','scope':'One reviewed local contract, not a source bridge.',
                'ownership':{'review_status':'OWNERSHIP_REVIEWED','contract_id':'local-contract-v1',
                    'canonical_theorem':'MobilityMatters.Test.canonical',
                    'exports':['MobilityMatters.Test.corollary'],
                    'aliases':{'MobilityMatters.Test.old':'MobilityMatters.Test.corollary',
                               'MobilityMatters.Test.older':'MobilityMatters.Test.old'},
                    'alternative_proofs':['MobilityMatters.Test.certificate'],
                    'components':['MobilityMatters.Test.model'],'dependencies':[],
                    'evidence_files':{str(evidence):sha(evidence.read_bytes())}}}
            self.doc={'schema':'source-result-validation-v1','entries':[self.entry]}

        def validate(self): return validate_result_ownership(self.doc,self.cat,self.root)
        def rejects(self, message):
            with self.assertRaisesRegex(SystemExit,message): self.validate()
        def second(self):
            e=copy.deepcopy(self.entry); e['result_id']='other-result'
            o=e['ownership']; o['canonical_theorem']='MobilityMatters.Other.canonical'
            o['exports']=[]; o['aliases']={}; o['alternative_proofs']=[]
            self.doc['entries'].append(e)
            return e

        def test_catalogue_relocation_requires_unique_identical_bytes(self):
            root=self.root/'problems'; root.mkdir()
            old=root/'family.json'; nested=root/'domain'; nested.mkdir()
            moved=nested/old.name; moved.write_bytes(b'{"v":1}')
            h=sha(moved.read_bytes())
            self.assertEqual(resolve_catalogue_source(old,h,root),b'{"v":1}')
            moved.write_bytes(b'{"v":2}')
            with self.assertRaisesRegex(SystemExit,'stale catalogue source hash'):
                resolve_catalogue_source(old,h,root)
            moved.write_bytes(b'{"v":1}')
            other=root/'other'; other.mkdir(); (other/old.name).write_bytes(b'{"v":1}')
            with self.assertRaisesRegex(SystemExit,'ambiguous catalogue source'):
                resolve_catalogue_source(old,h,root)
            old.write_bytes(b'{"v":2}')
            with self.assertRaisesRegex(SystemExit,'stale catalogue source hash'):
                resolve_catalogue_source(old,h,root)
            with self.assertRaisesRegex(SystemExit,'invalid catalogue source path'):
                resolve_catalogue_source(self.root/'outside.json',h,root)

        def test_catalogue_relocation_rejects_escape_and_missing(self):
            root=self.root/'problems'; root.mkdir()
            old=root/'family.json'; outside=self.root/'outside.json'; outside.write_bytes(b'{}')
            nested=root/'domain'; nested.mkdir(); link=nested/old.name; link.symlink_to(outside)
            with self.assertRaisesRegex(SystemExit,'invalid catalogue source candidate'):
                resolve_catalogue_source(old,sha(b'{}'),root)
            link.unlink()
            with self.assertRaisesRegex(SystemExit,'missing or ambiguous catalogue source'):
                resolve_catalogue_source(old,sha(b'{}'),root)

        def test_axiom_log_requires_complete_output_lines(self):
            name='MobilityMatters.Test.theorem'
            valid=f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            self.assertEqual(parse_axiom_audit_log(valid)[name],
                             {'propext','Classical.choice','Quot.sound'})
            self.assertEqual(parse_axiom_audit_log(f"'{name}' does not depend on any axioms\n")[name],set())
            for text in (f"error: '{name}' does not depend on any axioms\n",
                         f"'{name}' does not depend on any axioms but failed\n",
                         f"'{name}' depends on axioms: [propext] extra\n",
                         f"'{name}' depends on axioms: [propext,, Quot.sound]\n",
                         f"'{name}' depends on axioms: []\n",
                         f"'{name}' depends on axioms: [ \n ]\n"):
                self.assertNotIn(name,parse_axiom_audit_log(text))
            with self.assertRaisesRegex(SystemExit,'duplicate source-result axiom audit output'):
                parse_axiom_audit_log(valid+valid)

        def test_valid_chain_and_shared_components(self):
            self.second()  # Same contract/model can support genuinely distinct results.
            result=self.validate()
            self.assertEqual(result['reviewed_ownership']['report-result']['resolved_aliases'][
                'MobilityMatters.Test.older'],'MobilityMatters.Test.corollary')
            self.assertNotIn('MobilityMatters.Test.model',result['endpoint_owners'])
            self.assertEqual(result['stale_ownership_evidence'],[])

        def test_qualified_ownership_name_format(self):
            o=self.entry['ownership']
            # Exercise every role, including alias targets and shared components.
            for role in ('canonical_theorem','exports','alternative_proofs','components','alias','target'):
                for bad in ('MobilityMatters.Test..name', 'MobilityMatters.Test.name.',
                            'MobilityMatters.Test.1name', 'MobilityMatters.Test.«name»',
                            'MobilityMatters.Test.name#', 'MobilityMatters.Test.é'):
                    with self.subTest(role=role,bad=bad):
                        original=copy.deepcopy(o)
                        if role=='canonical_theorem': o[role]=bad
                        elif role in ('exports','alternative_proofs','components'): o[role]=[bad]
                        elif role=='alias': o['aliases']={bad:'MobilityMatters.Test.canonical'}
                        else: o['aliases']={'MobilityMatters.Test.old':bad}
                        self.rejects('invalid/duplicate ownership')
                        o.clear(); o.update(original)
            o['exports']=["MobilityMatters.Test._valid_name2'"]
            o['aliases']={'MobilityMatters.Test.old':"MobilityMatters.Test._valid_name2'"}
            result=self.validate()
            self.assertEqual(result['reviewed_ownership']['report-result']['resolved_aliases']
                             ['MobilityMatters.Test.old'],"MobilityMatters.Test._valid_name2'")

        def test_duplicate_result_contract(self):
            self.doc['entries'].append(copy.deepcopy(self.entry))
            self.rejects('duplicate source-result result_id')

        def test_duplicate_canonical_owner(self):
            self.second()['ownership']['canonical_theorem']=self.entry['ownership']['canonical_theorem']
            self.rejects('endpoint belongs to multiple canonical result groups')

        def test_export_cannot_be_another_canonical(self):
            self.second()['ownership']['canonical_theorem']='MobilityMatters.Test.corollary'
            self.rejects('endpoint belongs to multiple canonical result groups')

        def test_alternative_cannot_receive_canonical_credit(self):
            self.second()['ownership']['canonical_theorem']='MobilityMatters.Test.certificate'
            self.rejects('endpoint belongs to multiple canonical result groups')

        def test_alias_cannot_receive_canonical_credit(self):
            self.second()['ownership']['canonical_theorem']='MobilityMatters.Test.old'
            self.rejects('endpoint belongs to multiple canonical result groups')

        def test_duplicate_role(self):
            self.entry['ownership']['alternative_proofs']=['MobilityMatters.Test.canonical']
            self.rejects('duplicate ownership endpoint/role')

        def test_multiple_canonical_endpoints_rejected(self):
            self.entry['ownership']['canonical_theorem']=['MobilityMatters.Test.a','MobilityMatters.Test.b']
            self.rejects('invalid/duplicate ownership canonical theorem')

        def test_dangling_alias(self):
            self.entry['ownership']['aliases']['MobilityMatters.Test.old']='MobilityMatters.Test.missing'
            self.rejects('dangling ownership alias')

        def test_cross_owner_alias(self):
            self.second()
            self.entry['ownership']['aliases']['MobilityMatters.Test.old']='MobilityMatters.Other.canonical'
            self.rejects('dangling ownership alias')

        def test_alternative_is_not_a_same_type_alias_target(self):
            self.entry['ownership']['aliases']['MobilityMatters.Test.old']='MobilityMatters.Test.certificate'
            self.rejects('dangling ownership alias')

        def test_alias_cycle(self):
            self.entry['ownership']['aliases']['MobilityMatters.Test.old']='MobilityMatters.Test.older'
            self.rejects('ownership alias cycle')

        def test_self_alias_cycle(self):
            self.entry['ownership']['aliases']['MobilityMatters.Test.old']='MobilityMatters.Test.old'
            self.rejects('ownership alias cycle')

        def test_dangling_dependency(self):
            self.entry['ownership']['dependencies']=['missing']
            self.rejects('dangling ownership dependency')

        def test_dependency_cycle(self):
            e=self.second(); e['ownership']['dependencies']=['report-result']
            self.entry['ownership']['dependencies']=['other-result']
            self.rejects('ownership dependency cycle')

        def test_acyclic_dependency(self):
            self.second()['ownership']['dependencies']=['report-result']
            self.validate()

        def test_duplicate_source_owner(self):
            e=self.second()
            for entry in (e,self.entry):
                entry.update(status='VERIFIED',source_ids=['s1'])
            self.rejects('source_id belongs to multiple canonical result groups')

        def test_different_results_from_same_paper(self):
            self.second().update(status='VERIFIED',source_ids=['s2'])
            self.entry.update(status='VERIFIED',source_ids=['s1'])
            self.assertEqual(len(self.validate()['reviewed_ownership']),2)

        def test_legacy_entries_remain_unreviewed(self):
            self.entry.pop('ownership'); self.entry.update(status='VERIFIED',source_ids=['s1'])
            result=self.validate()
            self.assertEqual(result['unreviewed_result_ids'],['report-result'])
            self.assertEqual(result['endpoint_owners'],{})

        def test_ownership_only_is_not_a_source_certificate(self):
            for kind in ('report-extension','formal-model-result','algorithm-counterexample'):
                self.entry['kind']=kind
                self.assertEqual(self.validate()['reviewed_ownership']['report-result']['proof_certification'],
                                 'NONE_FROM_OWNERSHIP')
                with patch.object(Path,'read_text',return_value=json.dumps(self.doc)):
                    self.assertEqual(validate_source_result_bridges([],self.cat,{},[]),({},[],0))

        def test_algorithm_counterexample_rejects_status_and_source_promotion(self):
            self.entry['kind']='algorithm-counterexample'
            for status in ('VERIFIED','PROVED','STATED ONLY','',None):
                for sids in ([],['s1']):
                    with self.subTest(status=status,source_ids=sids):
                        self.entry.update(status=status,source_ids=sids)
                        self.rejects('algorithm-counterexample requires OWNERSHIP_ONLY status')
            self.entry.update(status='OWNERSHIP_ONLY',source_ids=['s1'])
            self.rejects('source-free ownership metadata')
            self.entry['source_ids']=[]
            for field in ('exports','checked_sources','checks','audit','certification','proof_status','source_status'):
                with self.subTest(field=field):
                    self.entry[field]='VERIFIED'
                    self.rejects('source-free ownership metadata')
                    del self.entry[field]

        def test_formal_model_rejects_source_claim_and_malformed_metadata(self):
            self.entry['kind']='formal-model-result'
            for key,value in [('source_ids',['s1']),('exports',['MobilityMatters.Test.claim']),
                              ('checked_sources',{}),('checks',[]),('audit',{}),
                              ('generated_declarations',{}),('completed_frontier_tasks',[]),
                              ('certification','verified'),('unexpected',True),('scope','')]:
                with self.subTest(key=key):
                    original=copy.deepcopy(self.entry)
                    self.entry[key]=value
                    with self.assertRaises(SystemExit): self.validate()
                    self.entry.clear(); self.entry.update(original)
            self.entry['kind']='other'
            self.rejects('source-free ownership metadata')

        def test_readonly_cli_and_stale_exit(self):
            import io
            def read_input(path, *args, **kwargs):
                if path==CAT: return json.dumps(self.cat)
                if path==SOURCE_RESULT_VALIDATION: return json.dumps(self.doc)
                raise AssertionError('CLI read outside its local inputs: '+str(path))
            for stale in (False,True):
                if stale: (self.root/'endpoint.lean').write_text('-- changed\n')
                with self.subTest(stale=stale), patch('sys.argv',['registry','--check-ownership']), \
                        patch.object(Path,'read_text',read_input), \
                        patch.object(Path,'write_text',side_effect=AssertionError('read-only CLI wrote a file')), \
                        patch('sys.stdout',new_callable=io.StringIO) as output:
                    if stale:
                        with self.assertRaisesRegex(SystemExit,'stale ownership evidence'): main()
                    else: main()
                    self.assertIn('NONE_FROM_OWNERSHIP',output.getvalue())

        def test_unreviewed_helper_exports_do_not_imply_ownership(self):
            self.doc['entries'].append({'result_id':'unreviewed-source-result','source_ids':['s1'],
                'status':'VERIFIED','exports':['MobilityMatters.Test.canonical']})
            result=self.validate()
            self.assertEqual(result['unreviewed_result_ids'],['unreviewed-source-result'])
            self.assertEqual(result['endpoint_owners']['MobilityMatters.Test.canonical'],'report-result')

        def test_report_extension_cannot_claim_source_ownership(self):
            self.entry['source_ids']=['s1']
            self.rejects('source-free ownership metadata')

        def test_unknown_source_rejected(self):
            self.entry['source_ids']=['missing']
            self.rejects('invalid ownership source_ids')

        def test_excluded_source_rejected(self):
            self.cat['records'][0]['excluded_family']=True
            self.entry.update(status='VERIFIED',source_ids=['s1'])
            self.rejects('invalid ownership source_ids')

        def test_stale_evidence_reserves_names_without_certification(self):
            self.entry['ownership']['evidence_files']={str(self.root/'missing'):'0'*64}
            result=self.validate()
            self.assertEqual(result['stale_ownership_evidence'],['report-result'])
            self.assertIn('MobilityMatters.Test.canonical',result['endpoint_owners'])
            self.assertEqual(result['reviewed_ownership']['report-result']['proof_certification'],'NONE_FROM_OWNERSHIP')

        def test_changed_evidence_is_stale(self):
            (self.root/'endpoint.lean').write_text('-- changed\n')
            self.assertEqual(self.validate()['stale_ownership_evidence'],['report-result'])

        def test_malformed_metadata(self):
            for key,value in [('aliases',[]),('aliases',{'MobilityMatters.Test.a':None}),
                              ('dependencies',['x','x']),('evidence_files',{}),
                              ('evidence_files',{'x':'not-a-sha256'}),('contract_id',''),
                              ('review_status','UNREVIEWED'),('exports',['bad name'])]:
                with self.subTest(key=key,value=value):
                    original=copy.deepcopy(self.entry['ownership'])
                    self.entry['ownership'][key]=value
                    with self.assertRaises(SystemExit): self.validate()
                    self.entry['ownership']=original

        def test_retired_marker_and_retired_bridge_is_stale(self):
            # 18 Nov 2026: retirement after hub task 139; never a certificate.
            good={'date':'2026-11-18','reason':'evidence retired'}
            self.assertIsNone(retirement({},'x'))
            self.assertEqual(retirement({'retired':good},'x'),good)
            for bad in ('yes',{},{'date':'18 Nov','reason':'r'},{'date':'2026-11-18','reason':' '},
                        {'date':'2026-11-18','reason':'r','status':'DONE'}):
                with self.subTest(bad=bad), self.assertRaisesRegex(SystemExit,'invalid retired marker'):
                    retirement({'retired':bad},'x')
            bridge={'result_id':'b','source_ids':['s1'],'status':'VERIFIED','retired':good}
            self.doc['entries'].append(bridge)
            with patch.object(Path,'exists',return_value=True), \
                    patch.object(Path,'read_text',return_value=json.dumps(self.doc)):
                self.assertEqual(validate_source_result_bridges([{'source_id':'s1','excluded_family':False}],
                                 self.cat,{},[]),({},['b'],0))

    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OwnershipTests)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        raise SystemExit(1)


if __name__=='__main__':main()
