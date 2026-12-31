"""The dependency graph page (``graph/index.html``): start from one result, see what it rests on.

Two datasets:

* results: a theorem is a *result* when no theorem uses it, or when theorems of other files use
  it; lemmas used only inside their own file are not shown, and an edge joins two results when
  one uses the other, directly or through such lemmas;
* files: one node per Lean file, an edge when a file imports another.

The page has three states, all reachable by a link:

* the start (``#results`` or ``#files``): a search over every result (or file), the research
  results to start from, and the parts of the library as a grid of cards with their counts;
* a part (``#results/<part>``): the list of its results, those that nothing uses first;
* a focus (``#results/<part>/<full name>``, or ``#find=<full name>``, which looks the name up in
  both datasets): the result as a box, what it uses in layers below it and what uses it in
  layers above it, about forty boxes at first.  A box's ``+N`` button shows its next neighbours,
  a click on a box centres the drawing on it, its arrow opens its Lean source on GitHub; the side
  panel lists every direct use and user.

The engine is written in Rust and compiled to WebAssembly (``tools/graph-viewer``): it holds the
index, loads a part's adjacency file only when a box of that part is drawn, chooses the boxes,
places them by levels and drops the edges implied by longer paths.  The page draws the result as
SVG, in the visual language of the results graph (``results_graph.py``) and with the colour
tokens of ``style.css``, so it follows the light and dark themes.

``python3 site/build_graph.py`` writes the page only.  ``--data`` first refreshes the data: it
dumps the declarations' dependencies with Lean (``scripts/dump_decl_deps.lean``, about
5 CPU-minutes), builds the data files (``build-views``, under a second) and rebuilds the engine.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import layout

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CRATE = ROOT / "tools" / "graph-viewer"
OUT = HERE / "graph"


def refresh_data() -> None:
    (HERE / "deps_src").mkdir(exist_ok=True)
    with open(HERE / "deps_src" / "decls.tsv", "w") as f:
        subprocess.run(["lake", "env", "lean", "-j1", "scripts/dump_decl_deps.lean"], cwd=ROOT, stdout=f, check=True)
    subprocess.run(["cargo", "build", "--release", "--bin", "build-views"], cwd=CRATE, check=True)
    subprocess.run(["cargo", "build", "--release", "--lib", "--target", "wasm32-unknown-unknown"], cwd=CRATE, check=True)
    subprocess.run([str(CRATE / "target/release/build-views"), str(ROOT), str(OUT)], check=True)
    subprocess.run(["wasm-bindgen", "--target", "web", "--no-typescript", "--out-dir", str(OUT),
                    "--out-name", "viewer",
                    str(CRATE / "target/wasm32-unknown-unknown/release/graph_viewer.wasm")], check=True)


CSS = """<style>
.dg{--a-theorems:var(--lean);--a-survey:var(--accent);--a-papers:var(--tight);--a-formalization:var(--near);--a-other:var(--gray)}
.dg-top{display:flex;flex-wrap:wrap;gap:10px 16px;align-items:center;margin:18px 0 6px}
.dg-seg{display:inline-flex;border:1px solid var(--line-strong);border-radius:var(--radius);overflow:hidden;flex:none}
.dg-seg button{font:inherit;font-size:.88rem;padding:7px 14px;border:0;background:var(--bg-elev);color:var(--fg);cursor:pointer}
.dg-seg button+button{border-left:1px solid var(--line-strong)}
.dg-seg button[aria-pressed=true]{background:var(--fg);color:var(--bg)}
.dg-find{position:relative;flex:1 1 320px;min-width:0;max-width:640px}
.dg-find input{width:100%;box-sizing:border-box;font:inherit;font-size:1rem;padding:10px 14px 10px 38px;border:1.5px solid var(--line-strong);border-radius:var(--radius);background:var(--bg-elev);color:var(--fg)}
.dg-find input:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px var(--accent-soft)}
.dg-find svg{position:absolute;left:12px;top:50%;transform:translateY(-50%);width:16px;height:16px;stroke:var(--muted);fill:none;stroke-width:2;pointer-events:none}
.dg-hits{position:absolute;left:0;right:0;top:calc(100% + 4px);z-index:20;max-height:min(60vh,460px);overflow:auto;background:var(--bg-elev);border:1px solid var(--line-strong);border-radius:var(--radius);box-shadow:0 10px 30px rgba(0,0,0,.16)}
.dg-hits[hidden]{display:none}
.dg-hit{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:2px 12px;width:100%;text-align:left;border:0;border-bottom:1px solid var(--line);padding:8px 12px;background:none;color:var(--fg);cursor:pointer;font:inherit}
.dg-hit:last-child{border-bottom:0}
.dg-hit b{font:600 .88rem/1.35 var(--mono);overflow-wrap:anywhere}
.dg-hit small{grid-column:1;color:var(--muted);font:.76rem/1.3 var(--mono);overflow-wrap:anywhere}
.dg-hit i{grid-row:1/span 2;grid-column:2;align-self:center;font-style:normal;font-size:.75rem;color:var(--muted);white-space:nowrap}
.dg-hit[aria-selected=true],.dg-hit:hover{background:var(--accent-soft)}
.dg-hits p{margin:0;padding:10px 12px;color:var(--muted);font-size:.88rem}
.dg-crumbs{display:flex;flex-wrap:wrap;gap:4px 8px;align-items:baseline;margin:16px 0 4px;font-size:.92rem;color:var(--muted)}
.dg-crumbs a{cursor:pointer}
.dg-crumbs b{color:var(--fg);font-weight:600;font-family:var(--mono);overflow-wrap:anywhere}
.dg h2.dg-h{font:var(--label);color:var(--fg-soft);margin:30px 0 10px;padding-top:12px;border-top:1px solid var(--line)}
.dg-note{color:var(--muted);font-size:.9rem;margin:0 0 12px;max-width:var(--prose)}
.dg-cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,260px),1fr));gap:10px}
.dg-card{display:block;text-align:left;font:inherit;color:var(--fg);background:var(--bg-elev);border:1px solid var(--line);border-radius:var(--radius);padding:10px 12px;cursor:pointer;min-width:0}
.dg-card:hover,.dg-card:focus-visible{border-color:var(--fg);border-left-color:var(--c,var(--fg));outline:none}
.dg-card b{display:block;font:600 .9rem/1.35 var(--mono);overflow-wrap:anywhere}
.dg-card small{display:block;color:var(--muted);font-size:.78rem;margin-top:3px;overflow-wrap:anywhere}
.dg-card .n{font-family:var(--mono);color:var(--fg-soft)}
.dg-area{margin:18px 0 0}
.dg-area h3{display:flex;gap:10px;align-items:baseline;font-size:.98rem;margin:0 0 8px}
.dg-area h3 .sw{width:10px;height:10px;border-radius:2px;background:var(--c);flex:none;transform:translateY(1px)}
.dg-area h3 span.muted{font-weight:400;font-size:.84rem}
.dg-parts{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,210px),1fr));gap:8px}
.dg-part{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:4px 8px;text-align:left;font:inherit;color:var(--fg);background:var(--bg-elev);border:1px solid var(--line);border-radius:var(--radius);padding:9px 11px 8px;cursor:pointer}
.dg-part:hover,.dg-part:focus-visible{border-color:var(--fg);outline:none}
.dg-part b{font-weight:600;font-size:.9rem;overflow-wrap:anywhere}
.dg-part .n{font:.8rem var(--mono);color:var(--muted);align-self:baseline}
.dg-part .bar{grid-column:1/-1;height:4px;background:var(--bg-sunken);border-radius:2px;overflow:hidden}
.dg-part .bar i{display:block;height:100%;background:var(--c)}
.dg-filter{display:flex;flex-wrap:wrap;gap:8px 16px;align-items:center;margin:8px 0 6px}
.dg-filter input{font:inherit;font-size:.92rem;padding:7px 10px;border:1px solid var(--line-strong);border-radius:var(--radius);background:var(--bg-elev);color:var(--fg);width:min(100%,320px);box-sizing:border-box}
.dg-list{list-style:none;margin:0;padding:0;border-top:1px solid var(--line-strong)}
.dg-list li{border-bottom:1px solid var(--line)}
.dg-list button{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:2px 14px;width:100%;text-align:left;border:0;background:none;color:var(--fg);font:inherit;padding:7px 4px;cursor:pointer}
.dg-list button:hover{background:var(--stripe)}
.dg-list b{font:600 .86rem/1.35 var(--mono);overflow-wrap:anywhere}
.dg-list small{grid-column:1;color:var(--muted);font:.74rem/1.3 var(--mono);overflow-wrap:anywhere}
.dg-list i{grid-row:1/span 2;grid-column:2;align-self:center;font-style:normal;font:.78rem var(--mono);color:var(--muted);white-space:nowrap;text-align:right}
.dg-more{font:inherit;font-size:.86rem;margin:10px 0;padding:6px 12px;border:1px solid var(--line-strong);background:transparent;color:var(--fg);border-radius:var(--radius);cursor:pointer}
.dg-focus{display:grid;grid-template-columns:minmax(0,1fr) 330px;gap:14px;margin-top:8px}
@media (max-width:920px){.dg-focus{grid-template-columns:minmax(0,1fr)}}
.dg-stage{position:relative;min-width:0;border:1px solid var(--line-strong);background:var(--bg);border-radius:var(--radius)}
.dg-tools{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center;justify-content:space-between;padding:7px 10px;border-bottom:1px solid var(--line);font-size:.8rem;color:var(--muted)}
.dg-tools .keys{display:flex;flex-wrap:wrap;gap:4px 12px;align-items:center}
.dg-tools .keys span{display:inline-flex;gap:5px;align-items:center}
.dg-tools .keys .kt{font-style:normal}
.dg-tools .keys i{display:inline-block;width:4px;height:12px;background:var(--c)}
.dg-zoom{display:inline-flex;gap:4px}
.dg-zoom button{font:600 .85rem var(--mono);min-width:30px;height:28px;border:1px solid var(--line-strong);background:var(--bg-elev);color:var(--fg);border-radius:var(--radius);cursor:pointer}
.dg-scroll{overflow:auto;height:min(74vh,820px);min-height:360px;-webkit-overflow-scrolling:touch;cursor:grab;overscroll-behavior:contain}
.dg-scroll.drag{cursor:grabbing;user-select:none}
.dg-svg{display:block;margin:0 auto;font-family:var(--sans);max-width:none!important;height:auto}
.dg-svg text{fill:var(--fg)}
.dg-band{font:600 10px var(--mono);letter-spacing:.1em;fill:var(--muted)!important;text-transform:uppercase}
.dg-e path.l{fill:none;stroke:var(--line-strong);stroke-width:1.3}
.dg-e path.h{fill:var(--line-strong)}
.dg-n{cursor:pointer}
.dg-n .bx{fill:var(--bg-elev);stroke:var(--line-strong);stroke-width:1}
.dg-n .br{fill:var(--c,var(--gray))}
.dg-n .ey{font:500 10.5px var(--mono);fill:var(--muted)}
.dg-n .tt{font:600 12.5px var(--mono);fill:var(--fg)}
.dg-n .ft{font:400 11px var(--sans);fill:var(--muted)}
.dg-n .src{font:600 13px var(--sans);fill:var(--muted)}
.dg-n a:hover .src{fill:var(--accent)}
.dg-n:hover .bx,.dg-n:focus-visible .bx{stroke:var(--accent);stroke-width:2}
.dg-n:focus{outline:none}
.dg-n.c .bx{fill:var(--accent-soft);stroke:var(--accent);stroke-width:2.5}
.dg-n.c .tt{fill:var(--accent)}
.dg-x{cursor:pointer}
.dg-x rect{fill:var(--bg-elev);stroke:var(--accent-line);stroke-width:1}
.dg-x text{font:600 10.5px var(--mono);fill:var(--accent)!important}
.dg-x:hover rect,.dg-x:focus-visible rect{fill:var(--accent-soft);stroke:var(--accent)}
.dg-x:focus{outline:none}
.dg-svg .dg-n,.dg-svg .dg-e{transition:opacity .12s ease}
.dg-svg.hov .dg-n:not(.hl),.dg-svg.hov .dg-e:not(.hl){opacity:.25}
.dg-svg.hov .dg-e.hl path.l{stroke:var(--accent);stroke-width:1.8}
.dg-svg.hov .dg-e.hl path.h{fill:var(--accent)}
.dg-status{padding:6px 10px;border-top:1px solid var(--line);font:.76rem/1.4 var(--mono);color:var(--muted)}
.dg-side{border:1px solid var(--line);background:var(--bg-elev);border-radius:var(--radius);padding:14px 16px;font-size:.9rem;min-width:0;align-self:start;max-height:calc(min(74vh,820px) + 84px);overflow:auto}
.dg-side .ey{font:var(--label);color:var(--muted)}
.dg-side .ey a{color:inherit;cursor:pointer}
.dg-side h2{font:600 1.02rem/1.35 var(--mono);margin:4px 0 4px;overflow-wrap:anywhere;color:var(--fg)}
.dg-side .full{font:.78rem/1.4 var(--mono);color:var(--muted);overflow-wrap:anywhere;margin:0 0 8px}
.dg-side .src{font-size:.86rem;margin:0 0 10px}
.dg-side .src code{display:inline-block;margin-top:4px;font-size:.78rem;overflow-wrap:anywhere}
.dg-side .stats{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin:6px 0 4px}
.dg-side .stats div{border:1px solid var(--line);border-radius:var(--radius);padding:6px 8px}
.dg-side .stats b{display:block;font:600 1.1rem var(--mono)}
.dg-side .stats span{font-size:.76rem;color:var(--muted)}
.dg-side h3{font:var(--label);color:var(--fg-soft);margin:16px 0 4px}
.dg-side ul{list-style:none;margin:0;padding:0}
.dg-side li button{display:block;width:100%;text-align:left;border:0;border-bottom:1px solid var(--line);background:none;color:var(--fg);padding:5px 2px;cursor:pointer;font:inherit}
.dg-side li button:hover{background:var(--stripe)}
.dg-side li b{display:block;font:500 .8rem/1.35 var(--mono);overflow-wrap:anywhere;color:var(--accent)}
.dg-side li small{display:block;font:.7rem/1.3 var(--mono);color:var(--muted);overflow-wrap:anywhere}
.dg-side li.on b::after{content:" \25CF";font-size:.62em;vertical-align:.25em;color:var(--muted)}
.dg-side p{margin:6px 0}
.dg-empty{color:var(--muted);font-size:.85rem}
@media (max-width:600px){.dg-scroll{height:min(68vh,620px)}.dg-find{flex-basis:100%}.dg-hit i{grid-row:auto;grid-column:1;white-space:normal}}
</style>"""

SCRIPT = r"""<script type="module">
import init, { Engine } from './viewer.js';
const REPO = 'https://github.com/drdebmath/mm-lean/blob/main/';
const CAP = 40;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const srcLink = mod => REPO + mod.replace(/\./g, '/') + '.lean';
const fmt = n => n.toLocaleString('en');
const pretty = s => s.replace(/([a-z])([A-Z])/g, '$1 $2');
const W = { results: { one: 'result', many: 'results', uses: 'uses', usedBy: 'used by', Uses: 'Uses', UsedBy: 'Used by', above: 'what uses it', below: 'what it uses' },
            files: { one: 'file', many: 'files', uses: 'imports', usedBy: 'imported by', Uses: 'Imports', UsedBy: 'Imported by', above: 'what imports it', below: 'what it imports' } };
const disp = m => m.replace(/^MobilityMatters\./, '');
const AREA_ORDER = ['Theorems', 'Papers', 'Survey', 'Variants', 'Formalization', 'Assemble'];
const AREA_NOTE = {
  Theorems: 'research results of this project, each settling a question the survey leaves open',
  Papers: 'models and theorems of the papers the survey cites',
  Survey: "the survey's claims, one part per problem family",
  Variants: "the variants of the survey's problems",
  Formalization: "how the survey's claims are stated",
  Assemble: "how each variant's model is built",
};
const areaVar = a => ({ Theorems: '--a-theorems', Survey: '--a-survey', Papers: '--a-papers', Formalization: '--a-formalization' }[a] || '--a-other');
const areaColour = a => `var(${areaVar(a)})`;

const engines = {}, metas = {}, loaded = {};
let ds = 'results', state = null, view = null, zoom = 1;

async function fetchBytes(path) {
  const r = await fetch(path);
  if (!r.ok) throw new Error(path + ': HTTP ' + r.status);
  return new Uint8Array(await r.arrayBuffer());
}
async function engine(d) {
  if (!engines[d]) {
    engines[d] = fetchBytes(`${d}/index.bin`).then(b => { const e = new Engine(b); metas[d] = JSON.parse(e.meta()); return e; });
  }
  return engines[d];
}
async function loadParts(d, slugs) {
  const e = await engine(d);
  await Promise.all(slugs.map(s => {
    const key = d + '/' + s;
    if (!loaded[key]) loaded[key] = fetchBytes(`${d}/${s}.bin`).then(b => e.load_part(b));
    return loaded[key];
  }));
}
async function ask(d, f) {           // repeat a question until no part is missing
  for (let k = 0; k < 30; k++) {
    const r = JSON.parse(f());
    if (!r.missing) return r;
    await loadParts(d, r.missing);
  }
  throw new Error('parts keep missing');
}
const partOf = (d, slug) => metas[d].parts.find(p => p.slug === slug);

// ---------- routing ----------
function hashOf(s) {
  if (s.view === 'focus') return `#${s.ds}/${s.part}/${encodeURIComponent(s.name)}`;
  if (s.view === 'part') return `#${s.ds}/${s.part}`;
  return s.ds === 'results' ? '#' : '#files';
}
function go(s, push = true) {
  const h = hashOf(s);
  if (location.hash !== h && !(h === '#' && !location.hash)) (push ? history.pushState : history.replaceState).call(history, s, '', h === '#' ? location.pathname : h);
  render(s);
}
async function parse() {
  const h = decodeURIComponent(location.hash.slice(1));
  if (h.startsWith('find=')) {
    const name = h.slice(5).trim();
    for (const d of ['results', 'files']) {
      const e = await engine(d), i = e.find(name);
      if (i >= 0) return { ds: d, view: 'focus', part: e.part_slug(i), name, replace: true };
    }
    return { ds: 'results', view: 'home', notFound: name, replace: true };
  }
  const m = location.hash.match(/^#(results|files)(?:\/([^/]+))?(?:\/(.+))?$/);
  if (!m) return { ds: 'results', view: 'home' };
  if (m[3]) return { ds: m[1], view: 'focus', part: m[2], name: decodeURIComponent(m[3]) };
  if (m[2]) return { ds: m[1], view: 'part', part: m[2] };
  return { ds: m[1], view: 'home' };
}
window.addEventListener('popstate', async () => render(await parse()));

// ---------- the dataset switch and the search ----------
function setDs(d) {
  ds = d;
  for (const b of document.querySelectorAll('.dg-seg button')) b.setAttribute('aria-pressed', b.dataset.ds === d);
  $('dg-q').placeholder = d === 'results' ? 'Search 11,707 results by name, e.g. q4_solves' : 'Search the Lean files by name, e.g. TorusQ4Every';
  if (metas[d]) $('dg-q').placeholder = `Search ${fmt(metas[d].n)} ${W[d].many} by name, e.g. ${d === 'results' ? 'q4_solves' : 'TorusQ4Every'}`;
}
document.querySelector('.dg-seg').addEventListener('click', e => {
  const b = e.target.closest('button'); if (!b || b.dataset.ds === ds) return;
  setDs(b.dataset.ds); go({ ds: b.dataset.ds, view: 'home' });
  if ($('dg-q').value.trim()) runSearch();
});
let hitSel = -1;
async function runSearch() {
  const q = $('dg-q').value.trim(), box = $('dg-hits');
  if (!q) { box.hidden = true; return; }
  const d = ds, e = await engine(d);
  const r = JSON.parse(e.search(q, 40));
  if (q !== $('dg-q').value.trim()) return;
  hitSel = r.items.length ? 0 : -1;
  const other = d === 'results' ? 'files' : 'results';
  box.innerHTML = r.items.map(([i, name, short, mod, u, b, part], k) =>
    `<button type="button" class="dg-hit" role="option" aria-selected="${k === 0}" data-ds="${d}" data-part="${esc(part)}" data-name="${esc(name)}"><b>${esc(short)}</b><small>${esc(disp(name))}</small><i>${esc(pretty(partOf(d, part).title))}</i></button>`).join('') +
    (r.total > r.items.length ? `<p>${fmt(r.total - r.items.length)} more match: add a word to narrow the search.</p>` : '') +
    (r.total ? '' : `<p>No ${W[d].one} matches. <a href="#" data-switch="${other}">Search the ${W[other].many} instead</a>.</p>`);
  box.hidden = false;
}
$('dg-q').addEventListener('input', runSearch);
$('dg-q').addEventListener('focus', () => { if ($('dg-q').value.trim()) runSearch(); });
$('dg-q').addEventListener('keydown', e => {
  const items = [...$('dg-hits').querySelectorAll('.dg-hit')];
  if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
    if (!items.length) return; e.preventDefault();
    hitSel = (hitSel + (e.key === 'ArrowDown' ? 1 : items.length - 1)) % items.length;
    items.forEach((b, k) => b.setAttribute('aria-selected', k === hitSel)); items[hitSel].scrollIntoView({ block: 'nearest' });
  } else if (e.key === 'Enter') { if (items[hitSel]) items[hitSel].click(); }
  else if (e.key === 'Escape') { $('dg-hits').hidden = true; }
});
$('dg-hits').addEventListener('click', e => {
  const sw = e.target.closest('[data-switch]');
  if (sw) { e.preventDefault(); setDs(sw.dataset.switch); runSearch(); $('dg-q').focus(); return; }
  const b = e.target.closest('.dg-hit'); if (!b) return;
  $('dg-hits').hidden = true; $('dg-q').value = ''; $('dg-q').blur();
  go({ ds: b.dataset.ds, view: 'focus', part: b.dataset.part, name: b.dataset.name });
});
document.addEventListener('click', e => { if (!e.target.closest('.dg-find')) $('dg-hits').hidden = true; });

// ---------- the start ----------
function card(d, row, extra) {
  const [i, name, short, mod, u, b, part] = row, w = W[d];
  return `<button type="button" class="dg-card" style="--c:${areaColour(partOf(d, part).area)}" data-go="focus" data-ds="${d}" data-part="${esc(part)}" data-name="${esc(name)}"><b>${esc(short)}</b><small>${esc(disp(mod))}</small><small><span class="n">${fmt(u)}</span> ${w.uses}${extra || ''}</small></button>`;
}
async function renderHome(s) {
  const d = s.ds, e = await engine(d), meta = metas[d], w = W[d];
  const main = $('dg-main');
  let html = '';
  if (s.notFound) html += `<p class="dg-note"><b>No result or file is named</b> <code>${esc(s.notFound)}</code>. The closest names are in the search box above.</p>`;
  if (d === 'results') {
    const th = meta.parts.findIndex(p => p.area === 'Theorems');
    const rows = th >= 0 ? JSON.parse(e.members(th)).filter(r => r[5] === 0).slice(0, 12) : [];
    html += `<h2 class="dg-h">Start from a research result</h2>
      <p class="dg-note">The main theorems of this project: nothing else in the library uses them. Each opens as a
      drawing of what it rests on.</p><div class="dg-cards">${rows.map(r => card(d, r)).join('')}</div>`;
    const sv = meta.parts.map((p, k) => [p, k]).filter(([p]) => p.area === 'Survey' && p.slug !== 'survey')
      .sort((a, b) => b[0].count - a[0].count).slice(0, 6);
    const picks = sv.map(([p, k]) => JSON.parse(e.members(k)).find(r => r[5] === 0)).filter(Boolean);
    if (picks.length) html += `<h2 class="dg-h">Or from a claim of the survey</h2>
      <p class="dg-note">The richest final result of each of the six largest problem families.</p>
      <div class="dg-cards">${picks.map(r => card(d, r)).join('')}</div>`;
  } else {
    const rows = [];
    meta.parts.forEach((p, k) => { if (p.area === 'Theorems') rows.push(...JSON.parse(e.members(k)).filter(r => r[5] === 0)); });
    rows.sort((a, b) => b[4] - a[4]);
    html += `<h2 class="dg-h">Start from a file</h2><p class="dg-note">The research results' files that no other file imports, the most imports first.</p>
      <div class="dg-cards">${rows.slice(0, 12).map(r => card(d, r)).join('')}</div>`;
  }
  const areas = {};
  meta.parts.forEach((p, k) => (areas[p.area] = areas[p.area] || []).push([p, k]));
  const names = Object.keys(areas).sort((a, b) => {
    const ia = AREA_ORDER.indexOf(a), ib = AREA_ORDER.indexOf(b);
    return (ia < 0 ? 99 : ia) - (ib < 0 ? 99 : ib) || a.localeCompare(b);
  });
  const big = Math.max(...meta.parts.map(p => p.count));
  html += `<h2 class="dg-h">Browse the library by part</h2>
    <p class="dg-note">${fmt(meta.n)} ${w.many} in ${meta.parts.length} parts. A bar shows the part's size; open a part for the list of its ${w.many}.</p>`;
  const partCard = (a, p) => `<button type="button" class="dg-part" style="--c:${areaColour(a)}" data-go="part" data-ds="${d}" data-part="${esc(p.slug)}"><b>${esc(pretty(p.title.replace(a + ' · ', '')))}</b><span class="n">${fmt(p.count)}</span><span class="bar"><i style="width:${Math.max(2, 100 * Math.sqrt(p.count / big)).toFixed(1)}%"></i></span></button>`;
  const small = names.filter(a => areas[a].length === 1 && !AREA_ORDER.includes(a));
  for (const a of names) {
    if (small.includes(a)) continue;
    const ps = areas[a].sort((x, y) => y[0].count - x[0].count), tot = ps.reduce((t, [p]) => t + p.count, 0);
    html += `<section class="dg-area" style="--c:${areaColour(a)}"><h3><span class="sw"></span>${esc(pretty(a))} <span class="muted">${fmt(tot)} ${w.many}${AREA_NOTE[a] ? ' · ' + AREA_NOTE[a] : ''}</span></h3><div class="dg-parts">` +
      ps.map(([p]) => partCard(a, p)).join('') + `</div></section>`;
  }
  if (small.length) {
    const tot = small.reduce((t, a) => t + areas[a][0][0].count, 0);
    html += `<section class="dg-area" style="--c:${areaColour('')}"><h3><span class="sw"></span>Foundations <span class="muted">${fmt(tot)} ${w.many} · shared definitions: graphs, the plane, programmable matter and more</span></h3><div class="dg-parts">` +
      small.map(a => partCard(a, areas[a][0][0])).join('') + `</div></section>`;
  }
  main.innerHTML = html;
}

// ---------- a part ----------
async function renderPart(s) {
  const d = s.ds, e = await engine(d), k = e.part_index(s.part), w = W[d];
  if (k < 0) return go({ ds: d, view: 'home' }, false);
  const p = metas[d].parts[k], rows = JSON.parse(e.members(k));
  $('dg-main').innerHTML = `<nav class="dg-crumbs"><a data-go="home" data-ds="${d}">All parts</a><span>›</span><b>${esc(pretty(p.title))}</b></nav>
    <p class="dg-note">${fmt(p.count)} ${w.many}; ${fmt(p.finals)} of them ${d === 'results' ? 'are used by no other result' : 'are imported by no other file'}, and are listed first.
    Select one to see what it rests on.</p>
    <div class="dg-filter"><input type="search" id="dg-pf" placeholder="Filter this part" aria-label="Filter this part"><span class="muted" id="dg-pc"></span></div>
    <ul class="dg-list" id="dg-pl"></ul><div id="dg-pm"></div>`;
  let limit = 200;
  const draw = () => {
    const q = $('dg-pf').value.trim().toLowerCase();
    const f = q ? rows.filter(r => r[1].toLowerCase().includes(q)) : rows;
    $('dg-pc').textContent = q ? `${fmt(f.length)} of ${fmt(rows.length)}` : '';
    $('dg-pl').innerHTML = f.slice(0, limit).map(([i, name, short, mod, u, b, part]) =>
      `<li><button type="button" data-go="focus" data-ds="${d}" data-part="${esc(part)}" data-name="${esc(name)}"><b>${esc(short)}</b><small>${esc(disp(name))}</small><i>${w.uses} ${fmt(u)}<br>${b ? w.usedBy + ' ' + fmt(b) : 'final'}</i></button></li>`).join('');
    $('dg-pm').innerHTML = f.length > limit ? `<button type="button" class="dg-more" id="dg-pmore">Show ${fmt(Math.min(500, f.length - limit))} more of ${fmt(f.length - limit)}</button>` : '';
  };
  $('dg-pf').addEventListener('input', () => { limit = 200; draw(); });
  $('dg-pm').addEventListener('click', () => { limit += 500; draw(); });
  draw();
}

// ---------- a focus ----------
function boxSize() {
  const width = $('dg-main').clientWidth;
  return width < 640 ? 176 : 232;
}
async function renderFocus(s) {
  const d = s.ds, e = await engine(d);
  let id = e.find(s.name);
  if (id < 0) return go({ ds: d, view: 'home', notFound: s.name }, false);
  const part = e.part_slug(id);
  const p = partOf(d, part), w = W[d];
  if (!s.exp) s.exp = {};
  if (!$('dg-svgwrap') || view?.ds !== d) {
    $('dg-main').innerHTML = `<nav class="dg-crumbs" id="dg-fc"></nav>
    <div class="dg-focus"><div class="dg-stage">
      <div class="dg-tools"><div class="keys"><em class="kt"><b>Above</b>: ${w.above}</em><em class="kt"><b>Below</b>: ${w.below}</em>
        <span><i style="--c:var(--a-theorems)"></i>research</span><span><i style="--c:var(--a-survey)"></i>survey</span><span><i style="--c:var(--a-papers)"></i>papers</span><span><i style="--c:var(--a-formalization)"></i>framework</span><span><i style="--c:var(--a-other)"></i>other</span></div>
        <div class="dg-zoom"><button type="button" data-z="out" aria-label="Zoom out">−</button><button type="button" data-z="fit" aria-label="Fit to the box">fit</button><button type="button" data-z="in" aria-label="Zoom in">+</button></div></div>
      <div class="dg-scroll" id="dg-scroll"><div id="dg-svgwrap"></div></div>
      <div class="dg-status" id="dg-status">loading…</div></div>
      <aside class="dg-side" id="dg-side" aria-live="polite"></aside></div>`;
    zoom = $('dg-main').clientWidth < 640 ? 0.9 : 0.88;
    panHandlers();
  }
  $('dg-fc').innerHTML = `<a data-go="home" data-ds="${d}">All parts</a><span>›</span><a data-go="part" data-ds="${d}" data-part="${esc(part)}">${esc(pretty(p.title))}</a><span>›</span><b>${esc(s.name.split('.').pop())}</b>`;
  view = { ds: d, id, s };
  const expStr = Object.entries(s.exp).map(([k, v]) => `${k}:${v}`).join(',');
  const sc = $('dg-scroll');
  const r = await ask(d, () => e.focus(id, expStr, CAP, boxSize(), Math.max(380, sc.clientWidth - 52)));
  const info = await ask(d, () => e.info(id));
  if (view.id !== id) return;
  drawFocus(d, r, s);
  side(d, info, r);
}
function drawFocus(d, r, s) {
  const w = W[d], ids = new Set(r.nodes.map(n => n.id));
  const nodes = r.nodes.map(n => {
    const c = n.id === r.center;
    const title = n.title.map((t, k) => `<text class="tt" x="13" y="${(10 + 15 + 16.5 * k + 12).toFixed(1)}">${esc(t)}</text>`).join('');
    const foot = d === 'results' ? `uses ${fmt(n.uses)} · used by ${fmt(n.used_by)}` : `imports ${fmt(n.uses)} · by ${fmt(n.used_by)}`;
    let pills = '';
    const pill = (dir, k, x, y, long) => {
      const label = long ? `${dir === 'down' ? '▾' : '▴'} ${fmt(k)} more ${dir === 'down' ? 'below' : 'above'}` : `+${fmt(k)} ${dir === 'down' ? '▾' : '▴'}`;
      const pw = 12 + label.length * 6.3, px = x === 'right' ? n.w - 8 - pw : x;
      pills += `<g class="dg-x" tabindex="0" role="button" data-exp="${n.id}" aria-label="Show ${fmt(k)} more: ${dir === 'down' ? w.below : w.above}"><rect x="${px.toFixed(1)}" y="${y}" width="${pw.toFixed(1)}" height="18" rx="9"/><text x="${(px + pw / 2).toFixed(1)}" y="${y + 12.5}" text-anchor="middle">${esc(label)}</text></g>`;
      return px + pw;
    };
    if (c) {
      const x = n.more_up ? pill('up', n.more_up, 12, n.h - 26, true) + 6 : 12;
      if (n.more_down) pill('down', n.more_down, x, n.h - 26, true);
    } else if (n.more_down) pill('down', n.more_down, 'right', n.h - 24, false);
    else if (n.more_up) pill('up', n.more_up, 'right', n.h - 24, false);
    const footY = c && (n.more_up || n.more_down) ? n.h - 34 : n.h - 10;
    return `<g class="dg-n${c ? ' c' : ''}" data-id="${n.id}" data-name="${esc(n.name)}" data-part="${esc(n.part)}" tabindex="0" role="link" aria-label="${esc(n.name)}" style="--c:${areaColour(n.area)}" transform="translate(${n.x},${n.y})">
      <title>${esc(n.name)}\n${esc(n.module)}</title><rect class="bx" width="${n.w}" height="${n.h}" rx="3"/><rect class="br" width="4" height="${n.h}" rx="1"/>
      <text class="ey" x="13" y="${10 + 10.5}">${esc(n.sub)}</text>
      <a href="${srcLink(n.module)}" target="_blank" rel="noopener" aria-label="Lean source of ${esc(n.name)}"><rect x="${n.w - 26}" y="4" width="22" height="20" fill="transparent"/><text class="src" x="${n.w - 19}" y="19">↗</text></a>
      ${title}<text class="ft" x="13" y="${footY.toFixed(1)}">${esc(foot)}</text>${pills}</g>`;
  }).join('');
  const edges = r.edges.map(e => `<g class="dg-e" data-a="${e.a}" data-b="${e.b}"><path class="l" d="${e.d}"/><path class="h" d="${e.head}"/></g>`).join('');
  $('dg-svgwrap').innerHTML = `<svg class="dg-svg" id="dg-svg" viewBox="0 0 ${r.width} ${r.height}" width="${r.width * zoom}" height="${r.height * zoom}" data-w="${r.width}" data-h="${r.height}" role="group" aria-label="Dependency drawing"><g>${edges}</g><g>${nodes}</g></svg>`;
  const drawn = r.nodes.length, hidden = r.nodes.reduce((t, n) => t + n.more_down + n.more_up, 0);
  $('dg-status').textContent = `${drawn} boxes · ${r.edges.length} edges drawn` + (r.implied ? ` · ${r.implied} implied by longer paths, not drawn` : '') + (hidden ? ` · +N buttons show more` : '');
  const svg = $('dg-svg');
  svg.addEventListener('mouseover', ev => {
    const g = ev.target.closest('.dg-n'); if (!g) return;
    const i = g.dataset.id; svg.classList.add('hov');
    svg.querySelectorAll('.dg-e').forEach(x => x.classList.toggle('hl', x.dataset.a === i || x.dataset.b === i));
    const near = new Set([i]); svg.querySelectorAll('.dg-e.hl').forEach(x => { near.add(x.dataset.a); near.add(x.dataset.b); });
    svg.querySelectorAll('.dg-n').forEach(x => x.classList.toggle('hl', near.has(x.dataset.id)));
  });
  svg.addEventListener('mouseleave', () => svg.classList.remove('hov'));
  svg.addEventListener('mouseout', ev => { if (!ev.relatedTarget || !ev.relatedTarget.closest || !ev.relatedTarget.closest('.dg-n')) svg.classList.remove('hov'); });
  const act = ev => {
    if (ev.target.closest('a')) return;
    const x = ev.target.closest('.dg-x');
    if (x) { ev.preventDefault(); s.exp[x.dataset.exp] = (s.exp[x.dataset.exp] || 0) + 1; history.replaceState(s, '', location.hash); render(s, true); return; }
    const g = ev.target.closest('.dg-n');
    if (g && +g.dataset.id !== r.center) go({ ds: d, view: 'focus', part: g.dataset.part, name: g.dataset.name });
  };
  svg.addEventListener('click', ev => { if (!panMoved) act(ev); });
  svg.addEventListener('keydown', ev => { if (ev.key === 'Enter' || ev.key === ' ') act(ev); });
  // bring the centre into view
  const c = r.nodes.find(n => n.id === r.center), sc = $('dg-scroll');
  if (c && !s.keepScroll) {
    const left = svg.getBoundingClientRect().left - sc.getBoundingClientRect().left + sc.scrollLeft;
    sc.scrollLeft = left + (c.x + c.w / 2) * zoom - sc.clientWidth / 2;
    sc.scrollTop = (c.y + c.h / 2) * zoom - sc.clientHeight * 0.42;
  }
  s.keepScroll = false;
}
function side(d, info, r) {
  const w = W[d], [i, name, short, mod, u, b, part] = info.node, p = partOf(d, part);
  const drawn = new Set(r.nodes.map(n => n.id));
  const list = (rows, head) => {
    if (!rows.length) return `<h3>${head} (0)</h3><p class="dg-empty">none</p>`;
    const max = 60, more = rows.length - max;
    return `<h3>${head} (${fmt(rows.length)})</h3><ul>` + rows.slice(0, max).map(([j, nm, sh, md, uu, bb, pt]) =>
      `<li class="${drawn.has(j) ? 'on' : ''}"><button type="button" data-go="focus" data-ds="${d}" data-part="${esc(pt)}" data-name="${esc(nm)}"><b>${esc(sh)}</b><small>${esc(disp(md))}</small></button></li>`).join('') + '</ul>' +
      (more > 0 ? `<button type="button" class="dg-more" data-all="${head}">Show all ${fmt(rows.length)}</button>` : '');
  };
  const html = (all) => `<div class="ey"><a data-go="part" data-ds="${d}" data-part="${esc(part)}">${esc(pretty(p.title))}</a></div>
    <h2>${esc(short)}</h2><p class="full">${esc(name)}</p>
    <p class="src"><a href="${srcLink(mod)}" target="_blank" rel="noopener">Lean source ↗</a><br><code>${esc(disp(mod))}</code></p>
    <div class="stats"><div><b>${fmt(u)}</b><span>${d === 'results' ? 'results it uses' : 'files it imports'}</span></div><div><b>${fmt(b)}</b><span>${d === 'results' ? 'results that use it' : 'files that import it'}</span></div></div>
    ${all(info.uses, w.Uses)}${all(info.used_by, w.UsedBy)}
    <p class="dg-empty" style="margin-top:14px">● on the drawing. Direct links only${d === 'results' ? '; a link may pass through lemmas used only inside one file, which are not shown' : ''}.</p>`;
  $('dg-side').innerHTML = html(list);
  $('dg-side').onclick = ev => {
    const m = ev.target.closest('[data-all]'); if (!m) return;
    const fullList = (rows, head) => {
      if (head !== m.dataset.all) return list(rows, head);
      return `<h3>${head} (${fmt(rows.length)})</h3><ul>` + rows.map(([j, nm, sh, md, uu, bb, pt]) => `<li class="${drawn.has(j) ? 'on' : ''}"><button type="button" data-go="focus" data-ds="${d}" data-part="${esc(pt)}" data-name="${esc(nm)}"><b>${esc(sh)}</b><small>${esc(disp(md))}</small></button></li>`).join('') + '</ul>';
    };
    $('dg-side').innerHTML = html(fullList);
  };
}
let panMoved = false, drag = null;
window.addEventListener('pointermove', e => {
  const sc = $('dg-scroll');
  if (!drag || !sc) return;
  const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
  if (!panMoved && Math.abs(dx) + Math.abs(dy) < 4) return;
  panMoved = true; sc.classList.add('drag');
  sc.scrollLeft = drag.l - dx; sc.scrollTop = drag.t - dy;
});
window.addEventListener('pointerup', () => { drag = null; $('dg-scroll')?.classList.remove('drag'); setTimeout(() => (panMoved = false), 0); });
function panHandlers() {
  const sc = $('dg-scroll');
  sc.addEventListener('pointerdown', e => {
    if (e.pointerType !== 'mouse' || e.button !== 0) return;
    drag = { x: e.clientX, y: e.clientY, l: sc.scrollLeft, t: sc.scrollTop }; panMoved = false;
  });
  sc.parentElement.querySelector('.dg-zoom').addEventListener('click', e => {
    const b = e.target.closest('button'); const svg = $('dg-svg'); if (!b || !svg) return;
    const W0 = +svg.dataset.w, H0 = +svg.dataset.h;
    const cx = (sc.scrollLeft + sc.clientWidth / 2) / zoom, cy = (sc.scrollTop + sc.clientHeight / 2) / zoom;
    zoom = b.dataset.z === 'in' ? Math.min(2, zoom * 1.25) : b.dataset.z === 'out' ? Math.max(0.2, zoom / 1.25)
      : Math.min(1, (sc.clientWidth - 8) / W0, (sc.clientHeight - 8) / H0);
    svg.setAttribute('width', W0 * zoom); svg.setAttribute('height', H0 * zoom);
    sc.scrollLeft = cx * zoom - sc.clientWidth / 2; sc.scrollTop = cy * zoom - sc.clientHeight / 2;
  });
}

// ---------- links inside the page ----------
document.addEventListener('click', e => {
  const t = e.target.closest('[data-go]');
  if (!t || t.closest('.dg-svg')) return;
  e.preventDefault();
  go({ ds: t.dataset.ds, view: t.dataset.go, part: t.dataset.part, name: t.dataset.name });
});

async function render(s, keep) {
  state = s; setDs(s.ds);
  try {
    if (s.view === 'focus') { if (keep) s.keepScroll = true; else s.exp = s.exp || {}; await renderFocus(s); }
    else { view = null; if (s.view === 'part') await renderPart(s); else await renderHome(s); }
    if (s.view === 'home' && s.notFound) { $('dg-q').value = s.notFound.split('.').pop(); runSearch(); }
    if (!keep) { const t = $('dg-top').getBoundingClientRect().top + window.scrollY - 8; window.scrollTo({ top: s.view === 'focus' ? t : Math.min(window.scrollY, t) }); }
  } catch (err) {
    $('dg-main').innerHTML = `<p class="dg-note">The graph could not be loaded: ${esc(err.message || err)}.</p>`;
    console.error(err);
  }
}

let resizeT = 0, lastW = 0;
new ResizeObserver(() => {
  const wdt = $('dg-main').clientWidth; if (Math.abs(wdt - lastW) < 40) return; lastW = wdt;
  clearTimeout(resizeT); resizeT = setTimeout(() => { if (state && state.view === 'focus') render(state, true); }, 200);
}).observe($('dg-main'));

await init();
const first = await parse();
if (first.replace) go(first, false); else render(first);
engine('results').then(() => setDs(ds));
</script>"""


def page() -> str:
    body = """<nav class="crumbs"><a href="../index.html">Home</a><span>/</span><span>Dependency graph</span></nav>
<header><div class="eyebrow">Mobility Matters · Lean</div><h1>Dependency graph</h1>
<p class="lede">Pick a result of the Lean library and see what it rests on: the results it uses sit
below it, the results that use it above it. Click a box to move to it, its <b>+N</b> button to show
more, its arrow to read its Lean source.</p><p><a href="reuse.html">Audit proof reuse and expand individual theorem dependencies →</a></p></header>
<div class="dg">
<div class="dg-top" id="dg-top">
  <div class="dg-seg" role="group" aria-label="Graph"><button type="button" data-ds="results" aria-pressed="true">Results</button><button type="button" data-ds="files" aria-pressed="false">Lean files</button></div>
  <div class="dg-find"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="M20 20l-4-4"/></svg>
    <input type="search" id="dg-q" autocomplete="off" spellcheck="false" placeholder="Search the results by name" aria-label="Search by name" role="combobox" aria-controls="dg-hits" aria-expanded="false">
    <div class="dg-hits" id="dg-hits" role="listbox" hidden></div></div>
</div>
<div id="dg-main"><p class="dg-note">Loading the graph…</p></div>
</div>
<noscript><p>The graph needs JavaScript and WebAssembly.</p></noscript>
<p class="dg-note" style="margin-top:28px">A theorem counts as a result when no other theorem uses it, or when theorems of
other files use it; lemmas used only inside their own file are not shown, and a link passes through them.
The engine that chooses and places the boxes is written in Rust and runs as WebAssembly
(<code>tools/graph-viewer</code>).</p>"""
    return layout.page("Dependency graph", body, root="../", head_extra=CSS + SCRIPT, active="graph")


def main() -> None:
    if "--data" in sys.argv:
        refresh_data()
    OUT.mkdir(exist_ok=True)
    missing = [f for f in ("viewer.js", "viewer_bg.wasm", "results/index.bin", "files/index.bin") if not (OUT / f).exists()]
    if missing:
        print("graph data missing (" + ", ".join(missing) + "): run python3 site/build_graph.py --data")
    (OUT / "index.html").write_text(page())
    if (HERE / "deps_src/decls.tsv").exists():
        import build_reuse
        build_reuse.main()
    elif not all((OUT / name).exists() for name in ("reuse.html", "reuse-data.js")):
        raise FileNotFoundError("Missing proof audit data. Run build_graph.py --data")
    print("graph/index.html")


if __name__ == "__main__":
    main()
