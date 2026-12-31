#!/usr/bin/env python3
"""Build the exact generated-claim remainder inventory and ranked work queue.

Status attribution copies site/build_progress.py's family_counts table-row rules.
Missing exact table matches remain UNTRACKED; aggregate Lean-applied fallback is
reported only as an aggregate because it has no exact-ID attribution.
"""
import glob, json, os, re
from collections import Counter, defaultdict
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLAIMS=os.path.join(ROOT,'MobilityMatters/Formalization/Claims.lean')
REPORT=os.path.join(ROOT,'docs/remaining-tasks-2026-10-25.md')
OUT=os.path.join(ROOT,'data/remaining-tasks-2026-10-25.json')
words=[('NEGATION PROVED','refuted'),('WEAKENED','weakened'),('VACUOUS','vacuous'),('PROVED','proved'),('PARTIAL','partial'),('STATED ONLY','stated')]
excluded={'exploration-recolourable','map-construction'}
# Match site/build_progress.py initialization before family_counts.
WEAK=set()
import sys; sys.path.insert(0,os.path.join(ROOT,'scripts')); import claims_source
_claim_text=claims_source.claims_text(ROOT); pending=False
for _line in _claim_text.splitlines():
    if 'could not be read off' in _line: pending=True
    _m=re.match(r'def (obligation_\w+)',_line)
    if _m:
        if pending: WEAK.add(_m.group(1))
        pending=False
# Exact generated definitions with enclosing family namespace and variant section.
records=[]; family=None; variant=''
for line in _claim_text.splitlines(True):
    m=re.match(r'namespace (\w+)',line)
    if m and m.group(1)!='Claims': family=m.group(1).replace('_','-'); variant=''
    m=re.match(r'section (\w+)',line)
    if m: variant=m.group(1).replace('_','-')
    m=re.match(r'def ((?:obligation|open)_\w+) \(M : Model\)',line)
    if m and family:
        key='Claims.'+family.replace('-','_')+'.'+m.group(1)
        records.append({'key':key,'id':m.group(1),'namespace':'Claims.'+family.replace('-','_'),'family':family,'variant':variant,'open_question':m.group(1).startswith('open_')})
    if re.match(r'end section\b',line): variant=''
# Survey family names for longest-owner file selection, exactly as site script.
families=sorted({r['family'] for r in records})
# Read generated IDs per family and match table rows: first valid ID per row, later row overrides.
import sys as _sys
_sys.path.insert(0,os.path.join(ROOT,'site'))
import build_progress as _bp
_bp.WEAK=_bp.weakened_obligations()
status_by_key={}
for fam in families:
    ns=fam.replace('-','_'); famrows=[r for r in records if r['family']==fam]
    claim_ids={r['id'] for r in famrows}
    files=[]
    for path in sorted(glob.glob(os.path.join(ROOT,'verify/survey',fam+'*.md'))):
        stem=os.path.basename(path)[:-3]
        owner=max((n for n in families if stem==n or stem.startswith(n+'-')),key=len,default=None)
        if owner==fam: files.append(path)
    # the status of each row is the dashboard's own (`site/build_progress.py`, `family_rows`):
    # one classifier, so the two can never disagree; its class `restricted` is this file's
    # `weakened`
    rows_seen={k:{'restricted':'weakened'}.get(c,c) for k,c in _bp.family_rows(fam).items()}
    for r in famrows:r['status']=rows_seen.get(r['id'],'UNTRACKED')
# Selected source-inspected bridge groups have explicit tiers. Others have coverage-based estimates.
# Tier is 1 (smallest) through 5 (largest); bridge proximity breaks ties.
overrides=[
 ('mutual-visibility','lights-ssync-nonrigid',1,1,'Small–medium','The Shrink counterexample is algorithm-specific; its native program/view/finite-trace agreement remains. Other algorithms in this variant are separate targets.','Encode the admitted non-rigid Shrink trace and collision endpoint; do not count it as an existential impossibility.'),
 ('oblivious-exploration','ring-exclusive-perpetual',2,2,'Medium','The periodic full-view obstruction is proved and exported. Other Blin source cases and positive algorithms require separate fixed scopes, safety and execution proofs.','Repair the remaining Blin source-specific scopes, then construct actual full-view hard executions; keep unconditional impossibility separate from resource bounds.'),
 ('gathering','lights-ssync',3,3,'Medium–large','The exact one-colour lower bound and global three-colour nonvacuity witness are complete. The remaining two-colour upper bound requires its own algorithm proof.','Formalize Terai2023Gathering Theorem 5 with its two-colour native program and convergence proof; then combine both bounds.'),
 ('exploration-luminous','ring-fsync-stop',3,4,'Medium–large','These are fault-free ring statements. The crash-terminating report is a separate task requiring a faithful terminating crash model.','Bridge the fault-free ring rule and fair executions, including the designated start, and audit the exact lower/upper bounds.'),
 ('exploration-luminous','ring-fsync-perpetual',4,5,'Large','Fault-free luminous-ring bounds require native rule/execution agreement. Ring-start characterization is a separate question, not these resource statements.','Audit and bridge the native perpetual ring program and its lower bounds.'),
 ('dispersion','ring',4,6,'Large','Restricted sweep programs do not supply all ring memory/time claims. Invisible termination is a separate model-sensitive question.','Match the published ring algorithm observations, orientation, identifiers and memory cost before attempting its obligation.'),
 ('exploration-luminous','grid-fsync-stop',4,7,'Large','The three-robot/two-colour report concerns no chirality and arbitrary grid dimensions. Bounded grid checks do not close it.','Prove dimension-independent phase invariants, then transport the native views, start and rule table.'),
 ('dynamic-exploration','ring',4,8,'Large model work','The static engine cannot express changing ports and rejected moves; a dynamic engine and solver witness are needed.','Add a minimal dynamic-ring transition relation, blocked-edge adversary and nonvacuous solver witness.'),
 ('exploration-luminous','torus-fsync-perpetual',5,9,'Very large','The structural report chain remains conditional; parity and referee work are separate from the published three-colour upper bound.','Identify the exact published bound versus report extension, then close its mathematical and operational proof separately.'),
 ('exploration','known-n',5,10,'Very large','The logarithmic memory lower bound is complete. The finite universal-word solver establishes solvability without a logarithmic upper bound.','Formalize the universal exploration sequence construction with explicit O(log n) memory and implement the agent.'),
]

ord={}
for line in open(os.path.join(ROOT,'verify/survey/ORDER.md')):
 m=re.match(r'\|\s*(\d+)\s*\|\s*([\w-]+)\s*\|',line)
 if m:ord[m.group(2)]=int(m.group(1))
groups=defaultdict(list)
for r in records:
 r['excluded']=r['family'] in excluded
 r['textual_question_task']=not r['excluded'] and r['open_question'] and r['status'] not in ('proved','refuted')
 r['unresolved']=not r['excluded'] and not r['open_question'] and r['status'] not in ('proved','refuted')
 if r['unresolved']:groups[(r['family'],r['variant'])].append(r)
overmap={(f,v):(tier,prox,diff,evidence,nxt) for f,v,tier,prox,diff,evidence,nxt in overrides}
priority=[k for k in groups if k in overmap]
priority.sort(key=lambda k:(overmap[k][0],overmap[k][1]))
# Resolve actual generated model declarations and case-insensitive module paths.
# A family Models.lean can exist while a particular variant still has no model.
model_keys=set()
# (13 Nov 2026) a family's models are its `Models.lean` umbrella, the per-variant files
# `Models/<Variant>.lean` and their checks files `Models/Assumptions/<Variant>.lean`: read them all
for model_path in glob.glob(os.path.join(ROOT,'MobilityMatters/Survey/*/Models.lean')):
    model_dir=model_path[:-len('.lean')]
    model_text='\n'.join(open(p,encoding='utf8').read() for p in [model_path]+sorted(
        glob.glob(os.path.join(model_dir,'*.lean'))+glob.glob(os.path.join(model_dir,'Assumptions','*.lean'))))
    model_fams=set(re.findall(r'Claims\.(\w+)\.assumptions_',model_text))
    model_ids=set(re.findall(r'^(?:noncomputable\s+)?def model_(\w+)',model_text,re.M))
    for model_fam in model_fams:
        model_keys.update((model_fam.replace('_','-'),v.replace('_','-')) for v in model_ids)
variant_modules={os.path.relpath(p,ROOT).casefold() for p in glob.glob(os.path.join(ROOT,'MobilityMatters/Variants/*/*.lean'))}
def coverage(k):
    f,v=k;camel=lambda x: ''.join(z.title() for z in x.split('-'))
    path=f'MobilityMatters/Variants/{camel(f)}/{camel(v)}.lean'
    return k in model_keys,path.casefold() in variant_modules
def provisional_tier(k):
    f,v=k;has_model,has_variant=coverage(k)
    random=('random' in f or 'random' in v or 'stochastic' in v)
    return 5 if random or not has_model else 3 if has_variant else 4
backlog=sorted((k for k in groups if k not in overmap),key=lambda k:(provisional_tier(k),12,ord.get(k[0],999),k[0],k[1]))
work=[]
for ix,k in enumerate(priority,1):
 f,v=k;tier,prox,diff,evidence,nxt=overmap[k]
 work.append({'global_rank':ix,'audit_rank':None,'difficulty_tier':tier,'bridge_proximity':prox,'family':f,'variant':v,'obligation_keys':[r['key'] for r in groups[k]],'readiness':'INSPECTED','difficulty':diff,'evidence':evidence,'next_task':nxt})
for ai,k in enumerate(backlog,1):
 f,v=k;st=Counter(r['status'] for r in groups[k]);
 has_model,has_variant=coverage(k)
 randomized=('random' in f or 'random' in v or 'stochastic' in v)
 tier=5 if randomized or not has_model else 3 if has_variant else 4
 why='model missing' if not has_model else 'variant module exists' if has_variant else 'model exists; variant module missing'
 readiness='UNAUDITED estimate from model/module coverage'
 work.append({'global_rank':None,'audit_rank':ai,'difficulty_tier':tier,'bridge_proximity':12,'family':f,'variant':v,'obligation_keys':[r['key'] for r in groups[k]],'readiness':readiness,'difficulty':f'Provisional tier {tier}; {why}.','evidence':f'{why}; exact generated status counts: '+', '.join(f'{n} {s}' for s,n in sorted(st.items()))+'. Open-question placeholders need statement audit.','next_task':'Inspect each generated statement and source row; for open_* entries first recover the actual question from survey text. Then verify model fidelity and existing variant proof before changing tier or attempting discharge.'})
for rank,g in enumerate(sorted(work,key=lambda g:(g['difficulty_tier'],g['bridge_proximity'],g.get('audit_rank') or 0)),1):
 g['overall_rank']=rank
for g in work:
 for r in groups[(g['family'],g['variant'])]:r.update(overall_rank=g['overall_rank'],global_rank=g['global_rank'],audit_rank=g['audit_rank'],difficulty_tier=g['difficulty_tier'],bridge_proximity=g['bridge_proximity'],readiness=g['readiness'],difficulty=g['difficulty'],evidence=g['evidence'],next_task=g['next_task'])
# aggregate status totals mirror exact table-row extraction; site additionally lifts applied unmatched obligations into aggregate stated count.
counts=Counter(r['status'] for r in records)
open_tasks=[{'key':r['key'],'family':r['family'],'variant':r['variant'],'task':'Audit the exact question and replace True if present; then assign the mathematical proof task.'} for r in records if r['textual_question_task']]
obj={'textual_question_tasks':open_tasks,'source':'Generated Claims.lean definitions, with exact table status join reproducing site/build_progress.py family_counts row ownership, status classification, first valid identifier per row, and later-row-wins. Applied-status fallback remains aggregate-only; weakened bound IDs are read from generated comments exactly as in the site script.','generated_total':len(records),'exact_table_status_totals':dict(counts),'actionable_unresolved_total':sum(r['unresolved'] for r in records),'excluded_total':sum(r['excluded'] for r in records),'records':records,'work_groups':work,'ranked_work_group_count':len(priority),'unaudited_backlog_group_count':len(backlog)}
assert len(records) == obj['actionable_unresolved_total'] + len(open_tasks) + obj['excluded_total'] + sum(not r['excluded'] and r['status'] in ('proved','refuted') for r in records)
json.dump(obj,open(OUT,'w'),indent=2)
# cohesive report, exact table statuses and selected numeric tiers plus unaudited backlog.
lines=['# Remaining survey formalization inventory (25 October 2026)\n','## Scope and status method\n',f"The inventory contains **{len(records)}** exact generated definitions from `MobilityMatters/Formalization/Claims.lean`, including `open_*` questions. Keys use the full `Claims.<family>.<identifier>` namespace. Status attribution copies `site/build_progress.py`'s `family_counts`: longest matching family owns each report file; a table row contributes its first valid exact generated identifier; a later row overrides an earlier row. Restricted/sub-family/conditional labels are classified as weakened, and vacuous labels stay vacuous. No summary prose is propagated to multiple IDs. Unmatched identifiers remain **UNTRACKED**.\n",f"Exact row-matched totals: **{json.dumps(dict(counts),sort_keys=True)}**. `build_progress.py` also raises aggregate stated counts using Lean-applied obligations; this inventory does not invent exact IDs for that aggregate fallback. The {counts['proved']} tracker-proved labels agree with the dashboard; this is not independent model-fidelity certification. The `STATUS.md` total 1,076 is stale; the generated matcher finds {len(records)}.\n",'\n## Inspected priority queue\n','This legacy order is coverage metadata, not a proof-difficulty ranking. Use data/work-registry.json and reviewed-proof-frontier.json for source-audited dependencies. Historical numeric tiers run 1 through 5; proximity breaks ties. Inspected priority overrides are ranked by numeric tier then bridge proximity. All groups also receive an overall rank by tier and bridge proximity; this ranking is provisional for unaudited groups. Remaining groups receive provisional tiers from existing family model and variant-module coverage; this is an estimate, not a proof audit. A counterexample to a particular algorithm is not treated as an existential survey result.\n','| Rank | Tier | Proximity | Family / variant | Exact obligation IDs | Evidence / blocker | Next bounded task |\n|---:|---:|---:|---|---|---|---|']
for g in work[:len(priority)]:
 lines.append(f"| {g['global_rank']} | {g['difficulty_tier']} | {g['bridge_proximity']} | `{g['family']}` / `{g['variant']}` | {', '.join('`'+k+'`' for k in g['obligation_keys'])} | {g['evidence']} | {g['next_task']} |")
lines += ['\n## Unaudited backlog\n',f"The following **{len(backlog)}** groups have provisional tier estimates and `UNAUDITED` readiness. `audit_rank` gives stable family-order/variant ordering within this estimate backlog; it is separate from the inspected global priority ranks. For `open_*`, first recover the actual question before treating the placeholder as a proof target. Every unresolved generated ID is included.\n",'| Overall rank | Audit rank | Tier | Family / variant | Exact IDs | Current tracker evidence | Next bounded task |','|---:|---:|---:|---|---|---|---|']
for g in work[len(priority):]:
 lines.append(f"| {g['overall_rank']} | {g['audit_rank']} | {g['difficulty_tier']} | `{g['family']}` / `{g['variant']}` ({len(g['obligation_keys'])}) | {', '.join('`'+k+'`' for k in g['obligation_keys'])} | {g['evidence']} | {g['next_task']} |")
lines += ['\n## Open-question text recovery (not proof results)\n',f"There are **{len(open_tasks)}** nonexcluded `open_*` definitions. Each needs its exact question and statement audited; a textual placeholder is not a proof result or proof-ready obligation. Recover and restate the actual survey question; these IDs are excluded from proof readiness.\n",'| Family / variant | Exact generated open-question IDs | Task |','|---|---|---|']
open_groups=defaultdict(list)
for task in open_tasks:open_groups[(task['family'],task['variant'])].append(task['key'])
for (f,v),ids in sorted(open_groups.items(),key=lambda z:(ord.get(z[0][0],999),z[0])):
 lines.append(f"| `{f}` / `{v}` | {', '.join('`'+i+'`' for i in ids)} | Recover and state actual question. |")
lines += ['\n## Excluded families\n','| Family | Exact generated IDs | Disposition |','|---|---|---|']
for f in sorted(excluded):
 ids=[r['key'] for r in records if r['family']==f]
 lines.append(f"| `{f}` | {', '.join('`'+i+'`' for i in ids)} | EXCLUDED by standing instruction; not actionable. |")
lines += ['\n## Counts and caveats\n',f"Generated definitions: **{len(records)}**. Unresolved proof obligations: **{obj['actionable_unresolved_total']}**. Textual open-question tasks: **{len(open_tasks)}** (not proof-ready). Excluded: **{obj['excluded_total']}**. Open questions: **{sum(r['open_question'] for r in records)}** total. Inspected ranked groups: **{len(priority)}**; unaudited backlog groups: **{len(backlog)}**.\n",'The JSON is the row-level source of truth for exact IDs, status, disposition, and group ranking. Tracker labels are not independent proof or model-fidelity audits. In particular, the one-colour SSYNC lower bound is complete with a global nonvacuity witness; its two-colour upper bound remains. Dynamic-ring is in `dynamic-exploration`.\n']
# Self-check status extraction against the running site's own initialized logic.
import sys
sys.path.insert(0,os.path.join(ROOT,'site'))
import build_progress as bp
bp.WEAK=bp.weakened_obligations()
site_tot=Counter()
for _fam,*_ in bp.tracker():
    _c,_files=bp.family_counts(_fam)
    site_tot.update(_c)
for _k in ('proved','refuted','weakened','vacuous','partial','pending'):
    _sk={'weakened':'restricted'}.get(_k,_k)
    assert counts[_k]==site_tot[_sk], (_k,counts[_k],site_tot[_sk])
open(REPORT,'w').write('\n'.join(lines))
print('defs',len(records),'exact status totals',dict(counts),'actionable',obj['actionable_unresolved_total'],'excluded',obj['excluded_total'],'groups',len(groups),'inspected',len(priority),'backlog',len(backlog))
