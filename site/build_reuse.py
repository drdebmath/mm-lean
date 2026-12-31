"""Build the theorem reference audit from the same Lean dump as the graph."""
from collections import defaultdict
from datetime import date
from pathlib import Path
import json
import layout

HERE = Path(__file__).resolve().parent


def audit(source):
    with source.open() as f:
        expected = int(next(f).split()[0])
        rows = [line.rstrip('\n').split('\t') for line in f if line.strip()]
    if len(rows) != expected:
        raise ValueError('Incomplete declaration dump')
    modules = {n: m for n, m, k, _ in rows if k == 'theorem'}
    names = sorted(modules)
    ids = {n: i for i, n in enumerate(names)}
    files = sorted(set(modules.values()))
    file_id = {m: i for i, m in enumerate(files)}
    uses = defaultdict(set)
    users = defaultdict(set)
    for name, _, kind, deps in rows:
        if kind == 'theorem':
            for dep in deps.split():
                if dep in ids and dep != name:
                    uses[name].add(ids[dep])
                    users[dep].add(ids[name])
    data = []
    for n in names:
        other = {modules[names[i]] for i in users[n]} - {modules[n]}
        data.append([n, file_id[modules[n]], sorted(uses[n]), sorted(users[n]), len(other)])
    return files, data


def main():
    src = HERE / 'deps_src/decls.tsv'
    files, data = audit(src)
    stamp = date.fromtimestamp(src.stat().st_mtime)
    groups = [sum(r[4] > 0 for r in data), sum(bool(r[3]) and not r[4] for r in data),
              sum(not r[3] for r in data)]
    print(stamp, len(data), groups, sum(len(r[2]) for r in data), 'edges')
    for r in sorted(data, key=lambda r: -r[4])[:6]:
        print(r[0], r[4], len(r[3]))
    bars = ''.join(f'<div><strong>{count:,}</strong>{label}<progress max="{len(data)}" value="{count}" aria-label="{label}"></progress></div>'
                   for count, label in zip(groups, ['Used across files', 'Used only locally', 'No theorem users']))
    body = f"""<nav class="crumbs"><a href="../index.html">Home</a> / <a href="index.html">Dependency graph</a></nav>
<header><p class="eyebrow">Lean snapshot · {stamp}</p><h1>Proof reuse</h1>
<p class="lede">Explore {len(data):,} theorems in {len(files):,} modules. Start with a widely used lemma or trace a proof back to its assumptions.</p></header>
<div class="reuse-bars">{bars}</div>
<p>Each edge records a direct reference in a theorem statement or proof, folding in Lean’s auxiliary declarations. Counts exclude definitions, external libraries and indirect uses. A theorem with no users may be a final result. Lean also records some structure projections as theorems, so a high count can reflect a widely used assumption.</p>
<details class="card"><summary>Reuse opportunity · one port-count bound in three dispersion solvers</summary>
<p>All three proofs bound the sum of port degrees by twice the edge count. They unfold <code>instanceEdges</code> and apply the handshaking lemma. The first uses degree equality, while the other two use an inequality.</p>
<ul>{''.join(f'<li><a href="index.html#find=MobilityMatters.Survey.Dispersion.{file}">{file}</a> · <code>{lemma}</code></li>' for file, lemma in [('IDDFSSolver','sum_degree_le'),('GroupDFSRows','sum_degree_le'),('CrashGroupDFSSolver','cg_sum_degree_le')])}</ul>
<p>Before extracting a shared lemma, check that the edge definitions agree and that the common module can be imported without a cycle. The weaker degree inequality suffices for the bound.</p></details>
<div class="reuse-tools"><input type="search" id="filter" aria-label="Search theorem or module" placeholder="Find a theorem or module…">
<select id="group" aria-label="Usage"><option value="all">All theorems</option><option value="cross">Across files</option><option value="local">Local only</option><option value="none">No theorem users</option></select></div>
<p id="count" role="status"></p><div id="matches"></div>
<button class="btn" id="more">Show more</button>
<script src="reuse-data.js"></script><script src="reuse.js"></script>"""
    out = HERE / 'graph'
    (out / 'reuse-data.js').write_text('const [modules,proofs]='+json.dumps([files, data],separators=(',',':'))+';')
    (out / 'reuse.html').write_text(layout.page('Proof reuse', body, root='../', active='graph'))


if __name__ == '__main__':
    main()
