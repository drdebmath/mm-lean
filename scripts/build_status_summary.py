#!/usr/bin/env python3
"""Generate the current survey status summary while retaining its dated snapshot."""
import argparse, json, re
from collections import Counter, defaultdict
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
CAT=ROOT/'data/statement-catalogue.json'
TRACKER=ROOT/'data/remaining-tasks-2026-10-25.json'
MODELS=ROOT/'verify/survey/00-models.md'
OUT=ROOT/'verify/survey/STATUS.md'
HIST='## The 26 new settings of version 2026-10-22 (read 23 October 2026, models added 24 October)'
HIST_NEW='## Historical snapshot: 26 new settings of version 2026-10-22 (read 23 October 2026, models added 24 October)'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    cat=json.loads(CAT.read_text()); tracker=json.loads(TRACKER.read_text())
    old=OUT.read_text()
    marker=HIST_NEW if HIST_NEW in old else HIST
    if marker not in old: raise SystemExit('dated historical section not found; refusing to discard it')
    historic=old[old.index(marker):]
    historic=historic.replace(HIST,'## Historical snapshot: 26 new settings of version 2026-10-22 (read 23 October 2026, models added 24 October)',1)
    historic=historic.replace('The totals above are the live ones (survey data: 313 variants; generated `Claims.lean`: 1076 obligations).',
                              'Historical snapshot note: at that time, the totals above were reported as 313 variants and 1,076 generated `Claims.lean` obligations. They are retained as dated detail, not current counts.')
    model_text=MODELS.read_text()
    # Parse only the family table under section 1; assembler subtotals/helpers are excluded.
    sec=model_text.split('## 1. The counts',1)[1].split('Per assembler:',1)[0]
    models={}
    for line in sec.splitlines():
        m=re.match(r'^\| `([^`]+)` \| [^|]+ \| (\d+) \| (\d+) \|$',line.strip())
        if m: models[m.group(1)]=(int(m.group(2)),int(m.group(3)))
    total_match=re.search(r'\*\*total\*\* \|\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*(\d+)\*\*',sec)
    if not total_match or sum(x[1] for x in models.values()) != int(total_match.group(2)):
        raise SystemExit('model family rows do not reconcile to the declared model subtotal')
    reported_model_variants=int(total_match.group(1)); reported_models=int(total_match.group(2))
    if sum(x[0] for x in models.values())!=reported_model_variants:
        raise SystemExit('model variant rows do not reconcile to the declared variant subtotal')
    fams=defaultdict(lambda:{'variants':set(),'ids':set(),'records':0,'excluded':False})
    for r in cat['records']:
        x=fams[r['family']];x['variants'].add(r['variant']);x['records']+=1
        x['ids'].update(r['generated_declarations']);x['excluded'] |= r['excluded_family']
    # Include source families with no statements and variants that have no result records.
    for src in cat['source_files']:
        d=json.loads(Path(src['path']).read_text());x=fams[d['id']]
        x['variants'].update(v['id'] for v in d.get('variants',[]))
        x['excluded'] |= d['id'] in cat['counts']['excluded_families']
    byid=defaultdict(list)
    for r in tracker['records']: byid[r['family']].append(r)
    header=('# Formalising the survey: status\n\n'
      'Goal: state survey claims over reviewed concrete models and prove or refute them; resolve open questions afterward. '
      'This live table is an inventory, not a certification: model-count entries report generated base variant models from `verify/survey/00-models.md`; they do not certify model fidelity. Tracker statuses are exact metadata from `data/remaining-tasks-2026-10-25.json`. Excluded families are skipped.\n\n'
      '| family | variants | generated definitions | status | file |\n|---|---:|---:|---|---|\n')
    lines=[]; sums=Counter(); all_ids=set(); all_variants=set()
    for family in sorted(fams):
        x=fams[family]; trs=byid.get(family,[])
        ids=x['ids']; all_ids.update(ids); all_variants.update((family,v) for v in x['variants'])
        if x['excluded']:
            st=Counter(r['status'] for r in trs)
            status=f'SKIPPED (excluded; no proof work); models generated: 0; tracker-marked proved: {st["proved"]} (metadata only)'
        else:
            m=models.get(family,(0,0))[1]
            st=Counter(r['status'] for r in trs)
            sums.update(st)
            status=f'models generated: {m} (fidelity unreviewed); tracker-marked proved: {st["proved"]}; '
            status+=', '.join(f'{k}: {st[k]}' for k in ('stated','UNTRACKED','weakened','vacuous') if st[k])
        file=next((p.name for p in sorted((ROOT/'verify/survey').glob(family+'*.md'))),None)
        lines.append(f'| {family} | {len(x["variants"])} | {len(ids)} | {status} | {file or ""} |')
    active_models=sum(n for family,(v,n) in models.items() if family in fams and not fams[family]['excluded'])
    active_model_variants=sum(v for family,(v,n) in models.items() if family in fams and not fams[family]['excluded'])
    model_families=sum(1 for family in models if family in fams and not fams[family]['excluded'])
    if len(all_variants)!=sum(len(x['variants']) for x in fams.values()): raise SystemExit('variant accounting mismatch')
    if all_ids != {d for r in cat['records'] for d in r['generated_declarations']}: raise SystemExit('definition accounting mismatch')
    if set(models)-set(fams): raise SystemExit('model report has families absent from source catalogue')
    if set(models)&{f for f,x in fams.items() if x['excluded']}: raise SystemExit('excluded family appears in served model table')
    if {r['key'] for r in tracker['records']} != all_ids: raise SystemExit('exact tracker/generated-definition coverage mismatch')
    total=f'| **total** | {len(all_variants)} | {len(all_ids)} | models generated: {active_models} across {model_families} families; {active_model_variants} served variants in model report ({reported_model_variants} across all assemblers); fidelity unreviewed; tracker-marked proved: {sum(r["status"]=="proved" for r in tracker["records"])} (metadata only) |  |'
    current=header+'\n'.join(lines)+'\n'+total+'\n\n## Live inventory accounting\n\n'
    current+=f'- Source families retained: {len(fams)}; excluded families: {", ".join(cat["counts"]["excluded_families"])}.\n'
    current+=f'- Raw source variants: {len(all_variants)}; generated definitions linked by the catalogue: {len(all_ids)}.\n'
    current+=f'- Base variant models parsed from `00-models.md`: {active_models} across {model_families} active families; the model report accounts for {reported_models} models over {reported_model_variants} served variants across all assemblers.\n'
    current+='- Tracker-marked statuses are historical metadata, not proof or model-fidelity certification.\n\n'
    output=current+historic
    if args.check:
        if OUT.read_text()!=output: raise SystemExit('STATUS.md is stale; run scripts/build_status_summary.py')
        print(f'OK: {len(fams)} families, {len(all_variants)} variants, {len(all_ids)} definitions, {active_models} models.')
    else:
        OUT.write_text(output)
        print(f'Wrote STATUS.md: {len(fams)} families, {len(all_variants)} variants, {len(all_ids)} definitions, {active_models} models.')

if __name__=='__main__':main()
