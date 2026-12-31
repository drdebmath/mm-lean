#!/usr/bin/env python3
"""Build the assumption index and one Lean explainer page per assumption.

Output: site/index.html (home), site/assumptions/index.html and site/assumptions/a/<model-or-problem>--<axis>--<value>.html.

All explanatory text about the atlas comes from the Mobility Matters data (model
descriptions, axis origins, assumption labels and definitions, problem statements,
primers and glossaries); the Lean code comes from MobilityMatters/. The only text
written here explains Lean notation.

    python3 Lean/site/build_assumptions.py
"""
import glob
import html
import json
import functools
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
ATLAS = os.path.join(os.path.dirname(LEAN), "MobilityMatters", "data")
OUT = os.path.join(HERE, "assumptions")
SURVEY = "https://debasishpattanayak.com/mobility-matters/"
HUB = "https://example.invalid"
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(LEAN, "scripts"))

if __name__ == "__main__":
    # The home page imports the builders of the reports and of the Lean pages, and those
    # import this module: this registration makes them find this copy, and not a second
    # one, with its own copy of the data.
    sys.modules.setdefault("build_assumptions", sys.modules["__main__"])

import assumption_index  # noqa: E402
import catalogue  # noqa: E402
import layout  # noqa: E402
from lean_syntax import CSS as SYNTAX_CSS, syntax_box  # noqa: E402
from representatives import axes_of, level0  # noqa: E402
# The shared helpers and the atlas live in library modules (24 Nov 2026); they are
# imported here, and so still importable from this module.
from sitelib import md, mdi, esc, KW, highlight, problem_link  # noqa: E402,F401
from sitelib import INTERNAL_SLUG_RE  # noqa: E402,F401
import atlas  # noqa: E402
from atlas import *  # noqa: E402,F401,F403
from atlas import _decl_block  # noqa: E402,F401


# ---------------------------------------------------------------- assumption pages


def assumption_page(owner, axis, val, siblings):
    key = f"{owner}/{axis['id']}/{val['id']}"
    is_model = owner in models
    model = models[owner] if is_model else models[problems[owner]["model"]]
    entry = assumption_entries()[key]
    canon = entry["canonical"]
    lean_name = "MobilityMatters." + canon["decl"] if canon else None
    found = find_decl(lean_name, canon["file"]) if canon else None
    code = found[2] if found else ""
    order = catalogue.ORDER.get(f"{owner}/{axis['id']}", "")
    order_names = ["MobilityMatters." + x.strip().split(" (")[0] for x in order.split(",") if x.strip()]
    order_code = "\n".join(find_decl(n)[2] for n in order_names if find_decl(n))
    settings = settings_for(owner, axis["id"], val["id"])
    title = val.get("label", val["id"])
    title_plain = re.sub(r"\$([^$]*)\$", r"\1", title)

    b = []
    b.append(f"<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../../index.html\">Home</a><span>›</span><a href=\"../index.html\">Index of assumptions</a>"
             f"<span>›</span><span>{esc(model['name'] if is_model else problems[owner]['name'])}</span>"
             f"<span>›</span><span>{esc(axis['name'])}</span></nav>")
    b.append(f"<header class=\"page-head\"><div class=\"eyebrow\">Assumption · level {val.get('level', 0)} of the axis "
             f"<i>{esc(axis['name'])}</i></div><h1>{mdi(title)}</h1>"
             f"<p class=\"lede\">{mdi(val.get('definition', ''))}</p>"
             + (f"<p><a href=\"../../examples/{slug(owner, axis['id'], val['id'])}.html\">Worked example: this assumption in a small Lean file, "
                "with the output Lean prints →</a></p>" if REPRESENTATIVES.get(key, {}).get("lean") else
                "<p class=\"muted\">No worked example yet: the Lean project has no representative for this assumption.</p>")
             + "</header>")

    # 1. basics: the survey and the model
    b.append("<section class=\"doc-section\"><header><div class=\"step\">1 · Basics</div><h2>Mobility Matters</h2></header>"
             f"<div class=\"prose\">{BASIC_SURVEY}{BASIC_DAG}</div></section>")
    b.append(f"<section class=\"doc-section\"><header><div class=\"step\">2 · The model</div><h2>{esc(model['name'])}</h2></header>"
             f"<div class=\"prose\"><p>{mdi(model['summary'])}</p>{md(model['description'])}</div>"
             f"<p class=\"muted\">From the survey's page on the model: <a href=\"{SURVEY}#/model/{model['id']}\">{esc(model['name'])}</a>.</p></section>")
    if not is_model:
        pr = problems[owner]
        primer = (pr.get("primer") or {}).get("intro", "")
        b.append(f"<section class=\"doc-section\"><header><div class=\"step\">2a · The problem</div><h2>{esc(pr['name'])}</h2></header>"
                 f"<div class=\"prose\">{md(pr['statement'])}"
                 + (f"<h3>A first look</h3>{md(primer)}" if primer else "")
                 + f"</div><p class=\"muted\">This axis belongs to this problem only. "
                 f"<a href=\"{problem_link(owner)}\">The problem in the survey</a>.</p></section>")

    # 3. the axis
    rows = []
    for v in siblings:
        cur = " class=\"current\"" if v["id"] == val["id"] else ""
        rows.append(f"<tr{cur}><td class=\"lvl\">{v.get('level', 0)}</td>"
                    f"<td><a href=\"{slug(owner, axis['id'], v['id'])}.html\">{mdi(v.get('label', v['id']))}</a></td>"
                    f"<td>{mdi(v.get('definition', ''))}</td></tr>")
    b.append(f"<section class=\"doc-section\"><header><div class=\"step\">3 · The axis</div><h2>{esc(axis['name'])}</h2></header>"
             f"<div class=\"prose\">{md(axis.get('origin', ''))}</div>"
             f"{how_axes(model) if is_model else ''}"
             "<div class=\"table-wrap\"><table><thead><tr><th>Level</th><th>Assumption</th><th>Definition</th></tr></thead>"
             f"<tbody>{''.join(rows)}</tbody></table></div></section>")

    # 4. reading Lean
    all_code = code + "\n" + order_code
    if found and entry["status"] == "mapped":
        where = ("No Lean declaration carries the tag of this assumption (<code>-- atlas: " + esc(key) + "</code>); "
                 "the reviewed index of the assumptions names the declaration below, in the engine that implements it.")
    elif found:
        where = "This assumption is written as a Lean definition, in the file named below."
    elif entry["status"] == "missing":
        where = ("The Lean library does not state this assumption yet (see section 5), so this page shows no "
                 "definition of it; the Lean on this page, if any, is about its axis.")
    else:
        where = ("No Lean definition carries the tag of this assumption yet (<code>-- atlas: " + esc(key) + "</code>), "
                 "so this page shows none; the Lean on this page, if any, is about its axis.")
    b.append("<section class=\"doc-section\"><header><div class=\"step\">4 · Reading Lean</div><h2>How the formal definition is written</h2></header>"
             "<div class=\"prose\"><p><b>Lean</b> is a programming language in which definitions and proofs are "
             f"checked by the computer. {where} A definition reads</p>"
             "<pre><code>/-- explanation -/\ndef Name (inputs) : Prop :=\n  statement</code></pre>"
             "<p>The text between <code>/--</code> and <code>-/</code> explains the definition in words. "
             "<code>Name</code> is the name used in Lean. The <i>inputs</i> are the objects the assumption talks "
             "about (a graph, the positions of the agents, a schedule). <code>Prop</code> says that the definition "
             "is a statement, true or false for each choice of inputs: a situation either satisfies the assumption "
             "or it does not. The <i>statement</i> after <code>:=</code> is the assumption itself. "
             "These are the symbols that occur in the code on this page:</p></div>"
             f"{symbol_table(all_code)}</section>")

    # 5. the Lean definition, its alternatives, or why there is none
    alts = [a for a in entry["alternatives"] if find_decl("MobilityMatters." + a["decl"], a["file"])]
    alt_html = ""
    if alts:
        alt_html = ("<h3>Other declarations of this assumption</h3><div class=\"prose\"><p>Specialised engines and bridges "
                    "that implement the same assumption, or theorems tagged with it. They are not the definition this page "
                    "follows; their meaning can differ in detail (see each note).</p></div>"
                    + "".join(f"<details><summary><code>{esc('MobilityMatters.' + a['decl'])}</code>"
                              + (f" · {esc(a['note'])}" if a.get("note") else "") + "</summary>"
                              + lean_block("MobilityMatters." + a["decl"], rel=a["file"]) + "</details>" for a in alts))
    if found:
        rel, line, _, doc = found
        note = canon.get("note") if entry["status"] in ("mapped", "chosen") else ""
        b.append(f"<section class=\"doc-section\"><header><div class=\"step\">5 · The formal definition</div><h2>The assumption in Lean</h2></header>"
                 f"<div class=\"prose\"><p>The survey's definition: {mdi(val.get('definition', ''))}</p>"
                 f"<p>Its Lean definition, <code>{esc(lean_name)}</code>, follows"
                 + (f" ({esc(note)})" if note else "") + ". Its explanation in the code reads: "
                 f"<i>{mdi(doc) if doc else '(no explanation)'}</i></p></div>"
                 f"{lean_block(lean_name, rel=canon['file'])}{alt_html}</section>")
    elif entry["status"] == "missing":
        miss = entry["missing"]
        b.append("<section class=\"doc-section\"><header><div class=\"step\">5 · The formal definition</div><h2>Not yet in Lean</h2></header>"
                 f"<div class=\"prose\"><p>The survey's definition: {mdi(val.get('definition', ''))}</p>"
                 f"<p><b>Missing.</b> {esc(miss['reason'])}"
                 + (f" <span class=\"muted\">(evidence: <code>{esc(miss['evidence'])}</code>)</span>" if miss.get("evidence") else "")
                 + "</p>"
                 + (f"<p>Hub tasks that would supply the model or engine: {task_links(miss['tasks'])}.</p>" if miss.get("tasks") else
                    "<p class=\"muted\">No hub task supplies it yet.</p>")
                 + f"</div>{alt_html}</section>")
    elif alt_html:
        b.append("<section class=\"doc-section\"><header><div class=\"step\">5 · The formal definition</div><h2>Related declarations</h2></header>"
                 f"{alt_html}</section>")

    # 6. relations on the axis
    if order_names:
        blocks = "".join(lean_block(n) for n in order_names if find_decl(n))
        b.append("<section class=\"doc-section\"><header><div class=\"step\">6 · What Lean proves about this axis</div>"
                 "<h2>Relations between the assumptions of this axis</h2></header>"
                 "<div class=\"prose\"><p>The survey orders the assumptions of an axis by level: an algorithm for weaker "
                 "assumptions works under stronger ones, and a lower bound for stronger assumptions holds under weaker "
                 "ones. The theorems below check this order against the formal definitions. Each <code>theorem</code> "
                 "states a fact and proves it after <code>:= by</code>; Lean accepts the file only if every proof is "
                 "complete.</p></div>" + blocks + "</section>")

    # 7. problems
    pblocks = []
    for pid in sorted(settings, key=lambda p: problems[p]["name"]):
        pr = problems[pid]
        tags = "".join(
            f"<a class=\"badge{' proved' if stated else ''}\" href=\"{problem_link(pid, var['id'])}\">"
            f"{mdi(var.get('title', var['id']))}{' · standard' if var.get('standard') else ''}</a>"
            for var, stated in settings[pid])
        spec = problem_tags.get(pid, [])
        spec_html = (f"<details><summary>Lean specification of the problem: <code>{esc('MobilityMatters.' + spec[0][0])}</code></summary>"
                     f"{lean_block('MobilityMatters.' + spec[0][0])}</details>") if spec else ""
        pblocks.append(f"<div class=\"card\"><h3><a href=\"{problem_link(pid)}\">{esc(pr['name'])}</a></h3>"
                       f"<div class=\"prose\">{md(pr['statement'].split(chr(10)+chr(10))[0])}</div>"
                       f"<div class=\"row\">{tags}</div>{spec_html}</div>")
    lvl0 = val.get("level", 0) == 0
    b.append("<section class=\"doc-section\"><header><div class=\"step\">7 · Problems</div><h2>Problems with a setting that makes this assumption</h2></header>"
             "<div class=\"prose\"><p>Each tag is a catalogued setting of the problem. "
             + ("Settings that state the assumption are highlighted; the others make it because it is the level-0 value of the axis, which a setting assumes whenever it states nothing on the axis. " if lvl0 else
                "Every setting listed states this assumption. ")
             + "Each problem's own Lean specification (what the entities must achieve) is shown on request.</p></div>"
             + ("".join(pblocks) if pblocks else "<p class=\"muted\">No catalogued setting makes this assumption yet.</p>")
             + "</section>")

    # 8. glossary
    texts = [model["description"], axis.get("origin", ""), val.get("definition", "")] + \
            [problems[p]["statement"] for p in settings]
    gl = glossary_for(texts)
    if gl:
        b.append("<section class=\"doc-section\"><header><div class=\"step\">8 · Terms</div><h2>Terms used on this page</h2></header>"
                 "<p class=\"muted\">Definitions from the glossaries of the survey's problems.</p>" + gl + "</section>")
    return layout.page(f"{title_plain} · Lean", "\n".join(b), root="../../",
                       active="assumptions", head_extra=page_head())


# ---------------------------------------------------------------- index

def index_page(pages):
    b = ["<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"../index.html\">Home</a><span>›</span><span>Assumptions</span></nav>"]
    b.append("<header class=\"page-head\"><div class=\"eyebrow\">Mobility Matters · assumptions in Lean</div>"
             "<h1>Index of assumptions</h1>"
             f"<p class=\"lede\">{esc(index_meta['subtitle'])}. {esc(index_meta['tagline'])}</p>"
             "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a>"
             + "".join(f"<a href=\"#m-{m}\">{esc(models[m]['name'])}</a>" for m in MODEL_ORDER)
             + "<a href=\"#problem-axes\">Problem-specific axes</a></nav></header>")
    b.append("<section class=\"doc-section\" id=\"basics\"><header><div class=\"step\">Basics</div><h2>Mobility Matters</h2></header>"
             f"<div class=\"prose\">{BASIC_SURVEY}{BASIC_DAG}</div>"
             "<h3>The models</h3><div class=\"prose\">"
             + "".join(f"<p><b>{esc(models[m]['name'])}.</b> {mdi(models[m]['summary'])}</p>" for m in MODEL_ORDER)
             + f"</div><h3>How the axes work</h3><div class=\"prose\">{how_axes(models[MODEL_ORDER[0]])}</div>"
             "<div class=\"prose\"><h3>This index</h3><p>Every assumption of every axis is listed below with the problems "
             "that have a catalogued setting making it. Each assumption links to a page that starts from these basics and "
             "explains its Lean definition, the theorems that check the order of its axis, and the Lean specification of "
             "each problem.</p></div></section>")
    b.append("<div class=\"controls\"><label for=\"q\" class=\"eyebrow\">Filter</label>"
             "<input id=\"q\" type=\"search\" placeholder=\"Filter by assumption, axis or problem\"></div>")

    def axis_block(owner, axis):
        rows = []
        for v in sorted(axis["values"], key=lambda v: v.get("level", 0)):
            st = settings_for(owner, axis["id"], v["id"])
            plist = ", ".join(
                f"<a href=\"{problem_link(pid)}\">{esc(problems[pid]['name'])}</a> "
                f"<span class=\"muted\">({len(st[pid])})</span>" for pid in sorted(st, key=lambda p: problems[p]["name"]))
            rows.append(f"<tr data-text=\"{esc((axis['name'] + ' ' + v.get('label', '') + ' ' + ' '.join(problems[p]['name'] for p in st)).lower())}\">"
                        f"<td class=\"lvl\">{v.get('level', 0)}</td>"
                        f"<td><a href=\"a/{slug(owner, axis['id'], v['id'])}.html\">{mdi(v.get('label', v['id']))}</a>"
                        + (" <span class=\"muted\">· not yet in Lean</span>"
                           if assumption_entries()[f"{owner}/{axis['id']}/{v['id']}"]["status"] in ("missing", "unreviewed") else "")
                        + "</td>"
                        f"<td class=\"plist\">{plist or '<span class=muted>no catalogued setting yet</span>'}</td></tr>")
        return (f"<div class=\"idx-axis\"><h3>{esc(axis['name'])}</h3><div class=\"table-wrap\"><table><thead><tr><th>Level</th>"
                "<th>Assumption</th><th>Problems (number of catalogued settings)</th></tr></thead>"
                f"<tbody>{''.join(rows)}</tbody></table></div></div>")

    for m in MODEL_ORDER:
        b.append(f"<section class=\"doc-section\" id=\"m-{m}\"><header><div class=\"step\">Model</div><h2>{esc(models[m]['name'])}</h2></header>"
                 f"<p class=\"prose\">{mdi(models[m]['summary'])}</p>"
                 + "".join(axis_block(m, a) for a in models[m]["axes"]) + "</section>")
    b.append("<section class=\"doc-section\" id=\"problem-axes\"><header><div class=\"step\">Problem-specific axes</div>"
             "<h2>Axes that belong to one problem</h2></header>")
    for pid, pr in sorted(problems.items(), key=lambda x: x[1]["name"]):
        if pr.get("axes"):
            b.append(f"<h3 style=\"margin-top:10px\"><a href=\"{problem_link(pid)}\">{esc(pr['name'])}</a> "
                     f"<span class=\"muted\">· {esc(models[pr['model']]['name'])}</span></h3>"
                     + "".join(axis_block(pid, a) for a in pr["axes"]))
    b.append("</section>")
    b.append("""<script>
(function(){var q=document.getElementById('q');q.addEventListener('input',function(){
var w=q.value.trim().toLowerCase().split(/\\s+/).filter(Boolean);
document.querySelectorAll('tr[data-text]').forEach(function(tr){var t=tr.getAttribute('data-text');
tr.hidden=!w.every(function(x){return t.indexOf(x)>=0;});});
document.querySelectorAll('.idx-axis').forEach(function(d){var any=d.querySelector('tr[data-text]:not([hidden])');
var name=d.querySelector('h3').textContent.toLowerCase();d.hidden=!any&&!w.every(function(x){return name.indexOf(x)>=0;});});});})();
</script>""")
    return layout.page("Index of assumptions", "\n".join(b), root="../",
                       active="assumptions", head_extra=page_head())


# ---------------------------------------------------------------- home page (site/index.html)

#: The rules the home page needs on top of the shared stylesheet: the hero, the entry
#: cards, the latest results and the chips of the two indexes.
HOME_CSS = """
.hero{padding-block:52px 44px;display:grid;grid-template-columns:minmax(0,1.15fr) minmax(0,1fr);gap:40px 56px;align-items:start}
.hero-text{display:grid;gap:18px}
.hero h1{font-size:clamp(2.6rem,1.5rem + 4.6vw,4.6rem);line-height:.98;letter-spacing:-.035em;margin:0}
.hero h1 em{font-style:italic;color:var(--accent)}
.hero .lede{max-width:54ch;margin:0}
.hero .eyebrow{margin:0}
.actions{display:flex;flex-wrap:wrap;gap:10px;margin-top:8px}
.ledger{border:1px solid var(--line);background:var(--bg-elev);padding:22px 24px 18px;display:grid;gap:14px;border-radius:var(--radius)}
.ledger p{margin:0}
.lg-title{font:var(--label);color:var(--muted)}
.lg-figure{display:flex;align-items:flex-end;gap:14px}
.lg-figure b{font:500 clamp(3.4rem,2.4rem + 3vw,5rem)/.85 var(--serif);letter-spacing:-.04em;font-variant-numeric:tabular-nums;color:var(--tight)}
.lg-figure span{font-size:.92rem;line-height:1.35;color:var(--fg-soft);padding-bottom:4px}
.lg-bar{display:flex;gap:2px;height:14px}
.lg-bar span{min-width:2px}
.lg-proved{background:var(--tight)}.lg-restricted{background:var(--near)}.lg-refuted{background:var(--open)}
.lg-vacuous{background:var(--line-strong)}.lg-stated{background:var(--bg-sunken);box-shadow:inset 0 0 0 1px var(--line-strong)}
.lg-legend{list-style:none;padding:0;margin:0;display:grid;gap:3px;font-size:.84rem;color:var(--fg-soft)}
.lg-legend li{margin:0;display:flex;align-items:baseline;gap:8px}
.lg-legend i{flex:none;width:10px;height:10px;transform:translateY(1px)}
.lg-legend b{font-variant-numeric:tabular-nums;min-width:2.6em;text-align:right;color:var(--fg)}
.lg-models{font-size:.84rem;border-top:1px solid var(--line);margin-top:2px}
.lg-models th,.lg-models td{padding:8px 12px 8px 0;border-bottom:1px solid var(--line);vertical-align:middle}
.lg-models tr:last-child th,.lg-models tr:last-child td{border-bottom:0}
.lg-models th{font-weight:500;width:46%}
.lg-models .lg-bar{height:8px}
.lg-models .lg-n{text-align:right;white-space:nowrap;font-variant-numeric:tabular-nums;font-weight:600;padding-right:0;width:1%}
.lg-models .lg-n span{font-weight:400;color:var(--muted)}
.lg-models tbody tr:hover{background:none}
.hero-side{display:grid;gap:22px;align-content:start;min-width:0}
.au-accepted{background:var(--accent)}.au-submitted{background:var(--accent-line)}.au-progress{background:var(--near)}
.au-queued{background:var(--accent-soft);box-shadow:inset 0 0 0 1px var(--accent-line)}.au-none{background:var(--bg-sunken);box-shadow:inset 0 0 0 1px var(--line-strong)}
.audit .lg-figure b{color:var(--accent)}
.lg-foot{font:500 .8rem/1.4 var(--sans)}
@media (max-width:900px){.hero{grid-template-columns:minmax(0,1fr);padding-block:32px 28px}.ledger{box-shadow:none}}
.home-section{margin-top:56px}
.home-section>header{display:flex;flex-wrap:wrap;align-items:baseline;justify-content:space-between;gap:4px 16px;margin-bottom:16px;border-top:1px solid var(--line);padding-top:12px}
.home-section>header h2{margin:0}
.home-section>header a{font-size:.9rem}
.entry .count{font:var(--label);color:var(--muted);}
.entry p{color:var(--muted)}
.results{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(340px,100%),1fr));gap:0;border-top:1px solid var(--line-strong);border-left:1px solid var(--line-strong)}
.result .row{gap:6px}
.result h3{font-size:1.02rem;line-height:1.35}
.result p{font-size:.9rem;color:var(--muted)}
.result .fam{font-size:.78rem;color:var(--muted);font-family:var(--mono)}
ul.pagelist{list-style:none;padding:0;margin:0;display:grid;grid-template-columns:repeat(auto-fill,minmax(min(340px,100%),1fr));gap:4px 28px}
ul.pagelist li{padding:10px 0;border-top:1px solid var(--line);margin:0}
ul.pagelist a{font-weight:600;text-decoration:none}
ul.pagelist a:hover{text-decoration:underline}
ul.pagelist p{font-size:.9rem;color:var(--muted);margin:2px 0 0}
#lean td:first-child{white-space:nowrap}
.idx-axis .badge{font-size:.8rem}
.idx-axis h4{font-family:var(--sans);font-size:.95rem}
.catalogue>h3{margin-top:1.6em}
.catalogue .cards{align-items:start}
.hero-stats{grid-template-columns:repeat(2,minmax(0,1fr));margin:18px 0 0}
.hero-stats .stat:nth-child(odd){border-left:0;padding-left:0}
.hero-stats .stat:nth-child(n+3){border-top:1px solid var(--line-strong)}
.hero-stats .stat b{font-size:2rem}
.ledger abbr{text-decoration:underline dotted var(--line-strong);text-underline-offset:3px;cursor:help}
.lg-def{color:inherit}
.lg-cov{font-weight:400;color:var(--fg-soft)}
.defs{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(300px,100%),1fr));gap:0 28px;margin:0}
.defs>div{padding:10px 0;border-top:1px solid var(--line)}
.defs dt{font-weight:600;font-size:.92rem}
.defs dd{margin:2px 0 0;font-size:.88rem;color:var(--fg-soft)}
.ref-note{font-size:.9rem;color:var(--fg-soft);max-width:80ch;margin:0 0 16px}
.doors .entry h3{margin-bottom:4px}
.more-links{margin-top:14px;font-size:.92rem;color:var(--muted)}
ul.latest{list-style:none;padding:0;margin:0;display:grid;grid-template-columns:repeat(auto-fill,minmax(min(420px,100%),1fr));gap:0 28px}
ul.latest li{margin:0;padding:10px 0;border-top:1px solid var(--line);display:grid;gap:4px}
ul.latest .row{gap:6px}
ul.latest .fam{font-size:.78rem;color:var(--muted);font-family:var(--mono)}
ul.latest a{font-weight:600;text-decoration:none}
ul.latest a:hover{text-decoration:underline}
details.fold>summary{padding:10px 0;border-top:1px solid var(--line);border-bottom:1px solid var(--line)}
.status-head{padding-block:28px 8px}
.lg-figure b{white-space:nowrap;flex:none}
@media (max-width:600px){.lg-figure{flex-wrap:wrap;gap:6px 14px}.hero-stats .stat b{font-size:1.6rem}.hero-stats .stat{border-left:0;padding-left:0}}
"""

#: The pages the home page offers, in the order it offers them.
HOME_PAGES = [
    ("reports.html", "The reports",
     "The open questions of the survey, answered: one report per problem, with the model, the literature, "
     "the proof and the computer checks, each read by a second agent."),
    ("lean.html", "Lean formalisations",
     "Every theorem of the reports is also a Lean theorem: the file, the statements it makes and what they prove."),
    ("assumptions/index.html", "Index of assumptions",
     "Every assumption of every axis, with the problems that have a catalogued setting making it."),
    ("lean-intro.html", "How the assumptions are built in Lean",
     "A basic introduction: what Lean is, and how an assumption, its levels, a problem and their pairing "
     "become Lean code."),
    ("verification.html", "Verification",
     "How the Lean development is checked: the build, the kernel, and the scripts that keep the site and "
     "the sources in step."),
    ("examples/index.html", "Worked examples",
     "One page per assumption with one problem: every line of Lean code, what Lean prints, and what to expect."),
    ("new-result.html", "New: three robots without lights cannot keep exploring a ring",
     "A question the survey lists as open, answered and proved in Lean: three oblivious robots with visibility "
     "one cannot explore a ring perpetually under SSYNC or ASYNC, so two colours are necessary. For rings of 9 "
     "or more nodes this follows from Theorem 14 of [Ooshita2022Ring]."),
    ("human-proof.html", "The same result, proved by hand",
     "A short proof without a computer for rings of 7 or more nodes: six shapes, six lemmas, and the robots "
     "trapped on 6 nodes. Ends with what was already known."),
    ("hand-lean.html", "The proof by hand, checked by Lean",
     "The same proof written in Lean, lemma by lemma, so that a computer checks every round of every case. "
     "Explained from the basics."),
    ("crash-colours.html", "New: crash-tolerant exploration needs colours",
     "With up to f crashes, f + 2 robots without lights cannot explore a ring forever, so the optimal number of "
     "robots needs at least two colours. Proof by hand, with figures."),
    ("crash-lean.html", "Crash-tolerant exploration, checked by Lean",
     "The same proof written in Lean, for every f: an empty arc of nine nodes, the adversary, and a kernel check "
     "of the invariant over 81 decision tables. Explained from the basics."),
    ("report-torus-two-colours-status.html", "New: two colours on a torus, and why three are needed",
     "Three robots with two colours explore a torus perpetually if and only if 3 does not divide both sides. The "
     "hard half is proved, without a search: two colours force a rigid pair and a frozen third robot, and the "
     "sweep line then advances by three nodes per cycle. Seven reports and a map, with seven corrections found "
     "on the way."),
    ("crash-terminating-lean.html", "Crash-tolerant terminating exploration, checked by Lean",
     "With up to f crashes, f + 2 robots cannot explore a ring terminating, so the extra robot of the known upper "
     "bound is necessary, for every f. The proof written in Lean, step by step. Explained from the basics."),
    ("proof.html", "Two robots never meet",
     "The Lean proof that two robots under SSYNC cannot solve gathering, explained step by step."),
]

#: The reports that answer a survey question, in the order the home page shows them.
HOME_REPORTS = ("dispersion-ring", "dispersion-promise", "torus-two-colours", "grid-two-robots",
                "exploration-known-n", "crash-terminating", "trees-known-n", "crash-terminating-colours",
                "grid-one-colour", "dispersion-promise-mid", "torus-two-colours-status",
                "trees-known-n-every-n")

#: The abbreviations that end with a full stop but do not end a sentence.
ABBREVIATIONS = ("e.g", "i.e", "cf", "Fig", "Thm", "Sect", "vs", "resp", "al", "St")


def first_sentence(text):
    """The first sentence of a text, with its Markdown marks left as they are.

    The sentence ends at the first full stop that ends one: the full stop of an initial
    ("J. Comput.") or of an abbreviation does not end it.
    """
    t = " ".join(str(text).split())
    for m in re.finditer(r"[.!?](?=\s|$)", t):
        before = t[:m.start()]
        last = re.search(r"[A-Za-z.]+$", before)
        last = last.group(0) if last else ""
        word = re.search(r"[A-Za-z]+$", before)
        word = word.group(0) if word else ""
        if last in ABBREVIATIONS or (len(word) == 1 and word.isupper()):
            continue
        if re.search(r"\b[A-Z]\.\s+[A-Z][A-Za-z]*\.$", t[:m.end()]):
            continue
        return t[:m.end()].strip()
    return t


def lean_formalisations():
    """The Lean formalisations: one entry per top-level file of `MobilityMatters/Theorems`.

    Each entry is the name of the file, the title of the module (the first heading of its
    docstring) and the first sentence of that docstring.
    """
    import leanindex
    out = []
    for m in leanindex.modules():
        doc = m.module_doc.strip()
        lines = doc.split("\n")
        title, prose = m.title, doc
        if lines and lines[0].startswith("# "):
            title = lines[0][2:].strip()
            prose = "\n".join(lines[1:]).strip()
        para = ""
        for chunk in re.split(r"\n\s*\n", prose):
            if chunk.strip():
                para = chunk.strip()
                break
        out.append((m.stem, title, first_sentence(para)))
    return out


def home_status_class(status):
    """The badge of a status on the home page: proved, partial or open."""
    import reportsdata as build_reports
    s = status.lower()
    if s.startswith("not proved") or s.startswith("not settled"):
        return "open"
    return build_reports.status_class(status)


@functools.lru_cache(maxsize=None)
def home_counts():
    """The live numbers of the home page, read from the repository at build time."""
    import progressdata as P
    import reportsdata as build_reports
    out = {}
    proof = os.path.join(LEAN, "proof")
    names = [n for n in os.listdir(proof) if n.endswith(".md")] if os.path.isdir(proof) else []
    # working notes (plans, designs, audits, queues) are not research reports: the same rule as the
    # reports page, so the two numbers agree
    names = [n for n in names
             if not build_reports.INTERNAL_SLUG_RE.match(re.sub(r"-review$", "", n[:-3]))]
    out["reports"] = sum(1 for n in names if not n.endswith("-review.md"))
    out["reviews"] = sum(1 for n in names if n.endswith("-review.md"))
    nres = P.new_results()
    out["results"] = len(nres)
    out["solved"] = sum(1 for r in nres if r[3] == "SOLVED")
    out["in_lean"] = sum(1 for r in nres if r[4] in ("FORMALISED", "PARTLY"))
    try:
        out["lean"] = len(lean_formalisations())
    except Exception:                                    # the Lean index is optional here
        out["lean"] = 0
    P.WEAK = P.weakened_obligations()
    rows = P.tracker()
    out["obligations"] = sum(r[2] for r in rows)
    out["variants"] = sum(r[1] for r in rows)
    done = 0
    for fam, *_ in rows:
        c, _ = P.family_counts(fam)
        done += c["proved"] + c["refuted"]
    out["settled"] = done
    out["models"] = P.variant_model_counts()[1]
    out["assumptions"] = sum(len(a["values"]) for _, a in axes_index())
    # the assumptions whose page shows a Lean definition: the index's canonical declaration resolves
    # in its file (a tag, a reviewed choice among several tags, or a reviewed untagged declaration)
    out["defined"] = sum(1 for e in assumption_entries().values()
                         if e["canonical"] and find_decl("MobilityMatters." + e["canonical"]["decl"], e["canonical"]["file"]))
    out["groups"] = len(glob.glob(os.path.join(HERE, "results_src", "*.md")))
    out["problems"] = len(problems)
    return out


def latest_results(n=6):
    """The last rows of verify/survey/NEW-RESULTS.md: (slug, title, summary, family, status, lean)."""
    path = os.path.join(LEAN, "verify", "survey", "NEW-RESULTS.md")
    rows = []
    if not os.path.isfile(path):
        return rows
    for line in open(path, encoding="utf-8"):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 5:
            continue
        m = re.match(r"`proof/([\w.-]+)\.md`", cells[2])
        if not m or not os.path.isfile(os.path.join(HERE, f"report-{m.group(1)}.html")):
            continue
        rows.append((m.group(1), cells[0], cells[1], cells[3], cells[4]))
    out = []
    for slug, text, fam, status, lean in reversed(rows[-n:]):
        with open(os.path.join(LEAN, "proof", slug + ".md"), encoding="utf-8") as f:
            title = re.sub(r"^#\s*", "", f.readline()).strip() or slug
        text = re.sub(r"\s*[;—-]+\s*(not |under )?referee(d|ing)\b.*$", "", text).strip()
        if len(text) > 260:
            cut = text[:260]
            text = cut[:cut.rfind(" ")].rstrip(" ,;:—(") + " …"
        out.append((slug, title, text, fam, status, lean))
    return out


#: The classes of the ledger's bar: (label, CSS class, keys of build_progress.CLASS_KEYS and extras,
#: one plain sentence that says what the class counts; it is the tooltip and the definitions list).
LEDGER_CLASSES = [
    ("proved in the generated model", "lg-proved", ("proved",),
     "Lean proves the obligation exactly as it was generated from the survey, with no sorry."),
    ("proved in a restricted or weakened form", "lg-restricted", ("restricted", "pending", "partial"),
     "Lean proves something weaker than the obligation: fewer instances, stronger robots, another model "
     "or a weaker bound, or a proof that still lacks a witness that some algorithm meets the goal. "
     "Not counted as proved."),
    ("survey rows refuted in Lean", "lg-refuted", ("refuted",),
     "Lean proves the negation of the obligation: the survey row, as recorded, is false in its model."),
    ("true only vacuously", "lg-vacuous", ("vacuous",),
     "The statement holds only because no algorithm of the model can meet the goal at all, so it says "
     "nothing about the survey's claim. Not counted."),
    ("stated only, or not yet tracked", "lg-stated", ("stated", "untracked", "excluded"),
     "The obligation is written in Lean, but nothing is proved about it yet (this includes the two "
     "families other people work on)."),
]


def ledger_bar(tot, label):
    """One stacked bar over the obligations of `tot` (a dictionary of build_progress.totals)."""
    n = tot["obligations"]
    cells = []
    for lab, cls, keys, _ in LEDGER_CLASSES:
        v = sum(tot.get(k, 0) for k in keys)
        if v and n:
            cells.append(f"<span class=\"{cls}\" style=\"flex:{v} 0 0\" title=\"{v} {esc(lab)}\"></span>")
    return f"<div class=\"lg-bar\" role=\"img\" aria-label=\"{esc(label)}\">{''.join(cells)}</div>"


def coverage_note():
    """One plain sentence on how the survey's entries relate to the generated obligations."""
    import progressdata as P
    c = P.coverage_summary()
    entries, without, defs = c["entries"], c["without_definition"], c["definitions"]
    return (f"The survey records {entries} entries (results, lower bounds, optimality claims and open "
            f"questions). {entries - without} of them are stated in Lean as {defs} obligations, since one "
            f"entry can give two (a time bound and a moves bound, say); the other {without} have no "
            "obligation yet.")


def home_ledger():
    """The panel of the hero: how many of the survey's generated obligations are proved, as one
    number, one bar, its legend and one row per model of the survey."""
    import progressdata as P
    P.WEAK = P.weakened_obligations()
    records = P.family_records()
    tot = P.totals(records)
    # Results and bounds only; the survey's open questions are reported apart (user, 28 Nov 2026).
    done, n = P.results_figure(tot)
    nopen, open_done = tot["open"], tot["open_proved"]
    b = ["<aside class=\"ledger\" aria-label=\"Progress of the formalisation\">"
         "<p class=\"lg-title\">The ledger</p>"
         f"<p class=\"lg-figure\"><b>{done}</b><span>of {n} results and bounds "
         "<a class=\"lg-def\" href=\"#how-to-read\">generated from the survey</a><br>"
         f"proved in Lean ({100.0 * done / n:.1f}%)</span></p>"
         f"<p class=\"lg-foot lg-open\">Reported separately: the survey's <b>{P.survey_open_questions()}</b> open "
         f"questions. {nopen} of them are stated in Lean ({open_done} settled); the others name no measure "
         f"the models can state and are kept as text.</p>"
         + f'<p class="lg-foot lg-cov">{esc(coverage_note())} <a href="progress.html">Coverage →</a></p>'
         + ledger_bar(tot, f"{done} of {n} results and bounds proved; open questions apart")
         + "<ul class=\"lg-legend\">"]
    for lab, cls, keys, why in LEDGER_CLASSES:
        v = sum(tot.get(k, 0) for k in keys)
        if v:
            # the refuted rows are listed, with the other results found false, on false-results.html
            lab_html = (f"<a href=\"false-results.html\" title=\"{esc(why)}\">{esc(lab)}</a>"
                        if cls == "lg-refuted" else f"<abbr title=\"{esc(why)}\">{esc(lab)}</abbr>")
            b.append(f"<li><i class=\"{cls}\"></i><b>{v}</b> {lab_html}</li>")
    b.append("</ul><table class=\"lg-models\"><tbody>")
    names = P.survey_models()
    for m in P.MODEL_ORDER:
        recs = [r for r in records if r["model"] == m]
        if not recs:
            continue
        t = P.totals(recs)
        name = (names.get(m) or {}).get("name", m)
        b.append(f"<tr><th scope=\"row\">{esc(name)}</th>"
                 f"<td>{ledger_bar(t, name)}</td>"
                 f"<td class=\"lg-n\">{P.results_figure(t)[0]}<span> / {P.results_figure(t)[1]}</span></td></tr>")
    b.append("</tbody></table><p class=\"lg-foot\"><a href=\"progress.html\">Family by family →</a> · "
             "<a href=\"#how-to-read\">How to read these numbers</a></p></aside>")
    return "".join(b)


#: The audit panel: survey records checked against their sources (audit_progress.py, from the hub).
def audit_bar(tot, label):
    import audit_progress as A
    n = tot["records"]
    cells = [f"<span class=\"{cls}\" style=\"flex:{tot[k]} 0 0\" title=\"{tot[k]} {esc(lab)}\"></span>"
             for k, lab, cls in A.STATES if tot.get(k) and n]
    return f"<div class=\"lg-bar\" role=\"img\" aria-label=\"{esc(label)}\">{''.join(cells)}</div>"


def home_audit():
    """A second panel beside the ledger: how many survey records have been audited against their
    source (statement, model and assumptions). An audit does not prove rows; it makes the ledger's rows
    faithful or withdraws them (NOT STATED), so it is counted here, not in the ledger."""
    import audit_progress as A
    import progressdata as P
    recs = A.records()
    if not recs:
        return ""
    tot = A.totals(recs)
    n, done = tot["records"], tot.get("accepted", 0)
    b = ["<aside class=\"ledger audit\" aria-label=\"Audit of the survey records against their sources\">"
         "<p class=\"lg-title\">The audit</p>"
         f"<p class=\"lg-figure\"><b>{done}</b><span>of {n} survey records<br>checked against their source "
         f"({100.0 * done / n:.1f}%)</span></p>"
         "<p class=\"lg-foot\">An audit compares each record's statement, model and assumptions with the paper. "
         "It does not prove rows: it makes the ledger's rows faithful, or withdraws them as not stated.</p>"
         + audit_bar(tot, f"{done} of {n} survey records audited") + "<ul class=\"lg-legend\">"]
    for k, lab, cls in A.STATES:
        if tot.get(k):
            b.append(f"<li><i class=\"{cls}\"></i><b>{tot[k]}</b> {esc(lab)}</li>")
    b.append("</ul><table class=\"lg-models\"><tbody>")
    model = {r["fam"]: r["model"] for r in P.family_records()}
    names = P.survey_models()
    for m in P.MODEL_ORDER:
        sub = [r for r in recs if model.get(r[0]) == m]
        if not sub:
            continue
        t = A.totals(sub)
        name = (names.get(m) or {}).get("name", m)
        b.append(f"<tr><th scope=\"row\">{esc(name)}</th><td>{audit_bar(t, name)}</td>"
                 f"<td class=\"lg-n\">{t.get('accepted', 0)}<span> / {t['records']}</span></td></tr>")
    b.append("</tbody></table><p class=\"lg-foot\"><a href=\"https://example.invalid/board/tasks\">"
             "Audit tasks on the board →</a></p></aside>")
    return "".join(b)


#: The entry points of the home page: (href, title, text, key of the count).
HOME_DOORS = [
    ("results/index.html", "Results", "Every written-up result with its final theorem, and its proof in "
     "prose and Lean side by side ({groups} result groups), as a graph of what each rests on.", ""),
    ("reports.html", "Reports", "The survey's open questions, answered: the model, the literature, "
     "the proof and the computer checks, each read by a referee.", "reports"),
    ("lean.html", "Lean", "The theorems of the reports, proved in Lean 4: each file, its statements "
     "and what they prove.", "lean"),
    ("assumptions/index.html", "Assumptions", "Every assumption of every axis of the survey, with its "
     "Lean definition where there is one, and the problems that make it.", "assumptions"),
    ("graph/index.html", "Dependency graph", "The Lean library as a graph: which file imports which, "
     "and what each proof rests on.", ""),
    ("explainers/index.html", "Explainers", "Proofs explained for a reader who is new to them: the "
     "refutations, and the results proved in Lean.", ""),
    ("status.html", "Where the work stands", "The open problems attacked so far with their answers, the "
     "essays and walkthroughs, every Lean formalisation, and the catalogue of assumptions and problems.", ""),
    ("progress.html", "Progress", "How far the formalisation of the whole survey has got, family by "
     "family.", "obligations"),
]


def how_to_read(n_records=None):
    """The definitions behind the ledger and the audit, one plain line each."""
    rows = [("Survey entry", "One claim the survey records for a variant: a result, a lower bound, an "
             "optimality claim or an open question."),
            ("Obligation", "The Lean statement generated from one survey entry, over the generated model "
             "of its variant. It says what must be proved for the entry to count as checked.")]
    rows += [(lab[:1].upper() + lab[1:], why) for lab, _, _, why in LEDGER_CLASSES]
    rows += [("Survey record (the audit)", "A survey entry compared by hand with the paper it cites: "
              "statement, model and assumptions. An audit proves nothing; it makes the obligations "
              "faithful, or withdraws them as not stated.")]
    dl = "".join(f"<div><dt>{esc(t)}</dt><dd>{esc(d)}</dd></div>" for t, d in rows)
    return ("<section class=\"home-section\" id=\"how-to-read\"><header><h2>How to read these numbers</h2>"
            "<a href=\"progress.html\">The full ledger →</a></header>"
            "<p class=\"muted\">Only “proved in the generated model” counts as proved. The ledger counts "
            "survey rows; the refutation articles below count published claims, which is why their two "
            "numbers differ.</p>"
            f"<dl class=\"defs\">{dl}</dl></section>")


#: Three reading paths from the home page: (reader, why, [(label, href, what it gives)]).
START_PATHS = [
    ("You work on mobile robots or agents",
     "See which results of the survey are machine-checked, and which published claims did not hold.",
     [("Results", "results/index.html", "the survey's results in Lean, family by family"),
      ("Refutations", "false-results.html", "published claims found false, each with an article"),
      ("Reports", "reports.html", "open questions of the survey, answered and refereed")]),
    ("You use Lean",
     "See how a survey claim becomes a Lean statement, and how the library is put together.",
     [("Statements side by side", "statements/index.html", "each claim next to its Lean statement"),
      ("Dependency graph", "graph/index.html", "what each result rests on"),
      ("Library", "library.html", "the design of the library and how it is checked")]),
    ("You are new to both",
     "Start with a guided proof, then see how an assumption and a problem are written in Lean.",
     [("Explainers", "explainers/index.html", "proofs read slowly, for a first reader"),
      ("Lean intro", "lean-intro.html", "an assumption, a problem and a model as Lean code"),
      ("Worked examples", "examples/index.html", "small models you can read in full")]),
]


def start_here():
    """Three short reading paths, one per kind of reader."""
    cards = []
    for who, why, steps in START_PATHS:
        items = "".join(f"<li><a href=\"{h}\">{esc(l)}</a><span class=\"muted\"> — {esc(t)}</span></li>"
                        for l, h, t in steps)
        cards.append(f"<div class=\"card\"><h3>{esc(who)}</h3><p>{esc(why)}</p>"
                     f"<ol class=\"path-steps\">{items}</ol></div>")
    return ("<section class=\"home-section\" id=\"start\"><header><h2>Where to start</h2></header>"
            "<div class=\"cards\">" + "".join(cards) + "</div></section>")


DASHBOARD_CSS = """
.mm-intro{display:grid;grid-template-columns:1.1fr 1fr;gap:5%;align-items:center;padding:clamp(36px,5vw,72px) 0}
.mm-intro h1{font:500 clamp(3.3rem,5.4vw,5rem)/1 var(--serif);letter-spacing:-.045em;margin:22px 0 16px}
.mm-intro h1 em{display:block;color:var(--accent)}
.mm-kicker{font:var(--label);color:var(--muted);margin:0}
.mm-intro .lede{font:400 1.08rem/1.6 var(--sans);max-width:46ch;margin-bottom:24px}
.mm-intro .actions{margin:0;gap:10px}
.mm-intro .btn{border-radius:var(--radius-sm);padding:11px 18px}
.mm-panel{background:var(--ink);color:var(--ink-fg);border-radius:var(--radius-lg);padding:clamp(20px,2.5vw,36px);position:relative;isolation:isolate;overflow:hidden}
.mm-panel:before{content:"";position:absolute;inset:0;z-index:-1;background:radial-gradient(#a3bcff35 .9px,transparent 1px) 0 0/15px 15px;mask-image:linear-gradient(110deg,black,transparent 75%)}
.mm-panel .mm-kicker{color:var(--ink-muted)}
.mm-panel a{color:#fff;text-decoration-color:#91b0e3}
.mm-gauge{display:grid;grid-template-columns:44% 1fr;align-items:center;gap:6%;padding:24px 0}
.mm-ring{display:grid;place-items:center;font:500 clamp(1.8rem,3.1vw,3rem)/1 var(--serif);letter-spacing:-.04em}
.mm-ring>*{grid-area:1/1}
.mm-ring svg{width:100%;display:block}
.mm-amount{font:400 .97rem/1.45 var(--sans);color:var(--ink-muted)}
.mm-amount strong{display:block;color:white;font:500 clamp(3rem,5vw,5rem)/1 var(--serif);letter-spacing:-.04em}
.mm-goal{border-top:1px solid #ffffff42;display:flex;justify-content:space-between;flex-wrap:wrap;gap:6px;padding-top:16px;font-size:.9rem}
.mm-goal b{color:var(--ink-accent)}
.mm-models{border-block:1px solid var(--line-strong);padding:23px 0;display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:28px}
.mm-models a{display:grid;gap:10px;color:var(--fg);text-decoration:none;font-size:.9rem;font-weight:600;align-content:space-between}
.mm-models a:hover{color:var(--accent);text-decoration:underline}
.mm-models .mm-track{background:var(--line);height:6px;border-radius:var(--radius-sm);overflow:hidden}
.mm-track i{display:block;height:100%;background:var(--accent)}
.mm-models small{display:flex;justify-content:space-between;color:var(--muted);font:500 .8rem var(--mono)}
.mm-models small b{color:var(--fg)}
.mm-note{font-size:.88rem;color:var(--muted);margin:16px 0 20px}
.mm-more{border-bottom:1px solid var(--line);padding:14px 0}
.mm-more summary{cursor:pointer;font-weight:600;color:var(--accent)}
.mm-more .ledger{margin:18px 0;border:0;border-radius:var(--radius);box-shadow:none}
.mm-more .lg-models{width:100%}
.mm-links{display:flex;gap:10px 24px;flex-wrap:wrap;font-size:.9rem;margin:20px 0}
.mm-detail{display:grid;grid-template-columns:1fr 1fr;gap:24px;align-items:start}
#start .card{border-radius:var(--radius);box-shadow:none;padding:22px}
#start h3{font-size:1.36rem}
@media(max-width:960px){.mm-models,.mm-detail{grid-template-columns:1fr 1fr}.mm-detail{display:block}.mm-intro{gap:24px;grid-template-columns:1fr 1fr}.mm-intro h1{font-size:3.1rem}}
@media(max-width:740px){.mm-intro{grid-template-columns:1fr;padding:30px 0}.mm-intro h1{font-size:clamp(2.65rem,10vw,4rem);margin:14px 0}.mm-intro h1 em{display:inline}.mm-models{gap:20px}.mm-gauge{grid-template-columns:minmax(110px,40%) 1fr}.mm-panel{padding:20px}.mm-ring{font-size:clamp(1.5rem,6vw,2.2rem)}.mm-more .ledger{padding:12px}.mm-more .lg-models{font-size:.76rem}.mm-models a{font-size:.84rem}.mm-models small{font-size:.73rem}}
"""


def coverage_dashboard():
    """Use the same result denominator for the dial, target and per-model links."""
    import progressdata as P
    P.WEAK = P.weakened_obligations()
    records = P.family_records()
    totals = P.totals(records)
    done, total = P.results_figure(totals)
    pct = 100 * done / total if total else 0
    gap = max(0, (3 * total + 4) // 5 - done)
    goal = f"{gap} more to reach 60%" if gap else "60% target reached"
    models = []
    names = P.survey_models()
    for mid in P.MODEL_ORDER + ["unassigned"]:
        group = [r for r in records if r["model"] == mid]
        if not group:
            continue
        a, n = P.results_figure(P.totals(group))
        if not n:
            continue
        label = esc((names.get(mid) or {}).get("name", mid))
        ratio = 100 * a / n
        models.append(f'<a href="progress.html#model-{esc(mid)}">{label}'
                      f'<span class="mm-track"><i style="width:{ratio:.3f}%"></i></span>'
                      f'<small><b>{a} / {n}</b> {ratio:.1f}%</small></a>')
    return f"""
<section class="mm-intro" id="top">
  <div>
    <p class="mm-kicker">Distributed computing &nbsp; / &nbsp; Lean 4</p>
    <h1>Mobility Matters <em>in Lean</em></h1>
    <p class="lede">Explore formal proofs about mobile robots, agents and particles. Follow a result from the <a href="{SURVEY}">survey</a> to its exact assumptions and Lean source.</p>
    <form action="search.html" class="proof-search" role="search"><input name="q" type="search" aria-label="Search the library" placeholder="Search results, models, proofs…"><button>Search</button></form>
    <div class="actions"><a href="results/index.html">Browse results ↗</a><a href="lean.html">Lean source ↗</a></div>
  </div>
  <a class="constellation" href="graph/index.html" aria-label="Explore the dependency graph">
    <svg viewBox="0 0 480 290" aria-hidden="true" fill="none">
      <defs><pattern id="dots" width="20" height="20" patternUnits="userSpaceOnUse"><circle cx="10" cy="10" r="1" fill="#94c7df" opacity=".34"/></pattern>
      <g id="agent"><circle r="10" fill="#102c40" stroke="#8ce9db" stroke-width="2"/><circle r="4" fill="#8ce9db"/></g></defs>
      <rect width="480" height="290" fill="url(#dots)"/>
      <g transform="rotate(-17 240 148)" stroke="#6798af" stroke-dasharray="4 6">
      <ellipse cx="240" cy="148" rx="217" ry="88"/><ellipse cx="240" cy="148" rx="155" ry="65"/></g>
      <path stroke="#78cfc8" stroke-width="1.6" d="M53 173 135 88 235 141 326 61 416 121 337 207 235 141 156 236 53 173M135 88 156 236M326 61 337 207M235 141 416 121"/>
      <path stroke="#ffb670" stroke-width="3" d="M53 173 135 88 235 141 337 207"/>
      <use href="#agent" x="53" y="173"/><use href="#agent" x="135" y="88"/><use href="#agent" x="156" y="236"/><use href="#agent" x="326" y="61"/><use href="#agent" x="416" y="121"/><use href="#agent" x="337" y="207"/>
      <circle cx="235" cy="141" r="29" fill="#ffb670" opacity=".16"/><circle cx="235" cy="141" r="15" fill="#ffb670" stroke="#102c40" stroke-width="4"/>
    </svg>
    <span>Explore the dependency graph <b>↗</b></span>
  </a>
</section>
<nav class="proof-paths" aria-label="Proof tools"><a href="graph/reuse.html">Proof reuse <small>Find shared lemmas →</small></a><a href="assumptions/index.html">Assumptions <small>Compare model settings →</small></a><a href="open-problems.html">Open questions <small>Explore {totals['open']} questions →</small></a></nav>
<section class="coverage-head"><h2>Proof coverage</h2><span><b>{done:,}</b> of {total:,} results and bounds · {pct:.1f}%</span><a href="progress.html">{goal} →</a></section>
<nav class="mm-models" aria-label="Proof coverage by model">{''.join(models)}</nav>
<p class="mm-note">Only proofs of the full statement in its survey model count. We track weakened statements and <a href="open-problems.html">{totals['open']} open questions</a> separately. <a href="#how-to-read">How we count</a></p>
"""


def home_page():
    """Site home: what this is, the ledger and the audit, how to read their numbers, the
    refutations, the entry points and the latest results.  The long lists (where the work
    stands, the essays, the Lean files, the catalogue) are on status.html."""
    import reportsdata as build_reports
    n = home_counts()
    b = []

    b.append(coverage_dashboard())
    b.append('<div class="mm-detail"><details class="mm-more"><summary>Proof counts and definitions</summary>'
             + home_ledger() + '</details><details class="mm-more"><summary>Source audit by model</summary>'
             + home_audit() + '</details></div>')
    b.append(f'<nav class="mm-links" aria-label="Research and contributions">'
             f'<a href="reports.html">{n["reports"]} research reports</a>'
             f'<a href="#latest">{n["solved"]} open questions solved</a>'
             f'<a href="lean.html">{n["lean"]} Lean theorem files</a>'
             f'<a href="{HUB}/guide">Contributor guide</a><a href="{HUB}/board">Live task board</a></nav>')

    b.append(start_here())
    b.append(how_to_read())

    # ---------------------------------------------------------------- the refutations
    import refutations
    ref = refutations.section("")
    note = ("<p class=\"ref-note\">These count <em>published claims</em> shown false, each with an article. "
            "They are not the ledger's “survey rows refuted in Lean”: a row is one generated obligation, "
            "and one published claim can underlie several rows, one row or none. "
            "<a href=\"false-results.html\">Both lists →</a></p>")
    if "<div class=\"ref-grid\">" in ref:
        ref = ref.replace("<div class=\"ref-grid\">", note + "<div class=\"ref-grid\">", 1)
    b.append(ref)

    # ---------------------------------------------------------------- the entry points
    counts = {"reports": f"{n['reports']} reports", "lean": f"{n['lean']} files",
              "obligations": f"{n['obligations']} obligations",
              "assumptions": f"{n['assumptions']} assumptions"}
    b.append("<section class=\"home-section\" id=\"sections\"><header><h2>Explore</h2>"
             "<a href=\"status.html\">Where the work stands →</a></header><div class=\"cards doors\">")
    for href, title, text, key in HOME_DOORS:
        cnt = f"<span class=\"count\">{counts[key]}</span>" if key in counts else ""
        b.append(f"<div class=\"card link-card entry\">{cnt}<h3><a href=\"{href}\">{esc(title)}</a></h3>"
                 f"<p>{text.replace('{groups}', str(n['groups']))}</p></div>")
    b.append("</div><p class=\"more-links\">Also: <a href=\"lean-intro.html\">Lean intro</a> · "
             "<a href=\"examples/index.html\">Worked examples</a> · "
             "<a href=\"verification.html\">Verification</a> · <a href=\"library.html\">Library</a> · "
             "<a href=\"contributing.html\">Contribute</a> · "
             f"<a href=\"{SURVEY}\">The survey</a></p></section>")

    # ---------------------------------------------------------------- the latest results
    latest = latest_results(4)
    if latest:
        b.append("<section class=\"home-section\" id=\"latest\"><header><h2>Latest results</h2>"
                 "<a href=\"reports.html\">All reports →</a></header><ul class=\"latest\">")
        for rslug, title, text, fam, status, lean in latest:
            cls = {"SOLVED": "proved", "PARTLY": "partial", "WITHDRAWN": "withdrawn"}.get(
                status.split(" ")[0], build_reports.status_class(status))
            lb = build_reports.lean_badge(lean) if lean in ("FORMALISED", "PARTLY") else ""
            b.append(f"<li><div class=\"row\">"
                     f"<span class=\"badge {cls}\">{esc(status.title() if status.isupper() else status)}</span>"
                     f"{lb}<span class=\"fam\">{esc(fam)}</span></div>"
                     f"<a href=\"report-{rslug}.html\">{mdi(title)}</a></li>")
        b.append("</ul></section>")

    # ---------------------------------------------------------------- where the work stands (moved)
    # the footer and older pages link to index.html#results and index.html#problems: both anchors
    # stay here and point to their new place on status.html
    b.append("<section class=\"home-section\" id=\"results\"><header><h2>Where the work stands</h2></header>"
             "<p>The problems attacked with their answers, the essays and walkthroughs, every Lean "
             "formalisation, and the survey's catalogue of assumptions and "
             "<span id=\"problems\">problems</span> are on their own page.</p>"
             "<div class=\"actions\"><a class=\"btn primary\" href=\"status.html\">Where the work stands</a>"
             "<a class=\"btn\" href=\"status.html#problems\">All problems</a>"
             "<a class=\"btn\" href=\"status.html#lean\">Lean formalisations</a></div></section>")
    return layout.page("Home", "\n".join(b), root="", active="home",
                       head_extra="<style>" + HOME_CSS + DASHBOARD_CSS + "</style>")


def status_page():
    """status.html, Where the work stands: the problems attacked with their answers, the essays
    and walkthroughs, the Lean formalisations, and the catalogue (every assumption page and every
    problem, with the assumption pages its catalogued settings state).  These were on the home
    page until 24 Nov 2026."""
    import reportsdata as build_reports
    pre = "assumptions/"
    chip = lambda owner, axis, v: (f"<a class=\"badge\" href=\"{pre}a/{slug(owner, axis['id'], v['id'])}.html\">"
                                   f"{mdi(v.get('label', v['id']))}</a>")
    n = home_counts()
    b = ["<nav class=\"crumbs\" aria-label=\"Breadcrumb\"><a href=\"index.html\">Home</a><span>›</span>"
         "<span>Where the work stands</span></nav>",
         "<header class=\"status-head\"><p class=\"eyebrow\">Mobility Matters in Lean</p>"
         "<h1>Where the work stands</h1>"
         "<p class=\"lede\">The open problems attacked so far and their answers, the pages written for one "
         "result, every Lean formalisation, and the survey's catalogue of assumptions and problems. "
         "The live numbers are on the <a href=\"index.html\">home page</a> and in "
         "<a href=\"progress.html\">Progress</a>.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#results\">Problems attacked</a>"
         "<a href=\"#pages\">Essays and walkthroughs</a><a href=\"#lean\">Lean formalisations</a>"
         "<a href=\"#catalogue\">Catalogue</a><a href=\"#problems\">All problems</a></nav></header>"]

    # ---------------------------------------------------------------- where the work stands
    verdicts = {r[0]: r for r in build_reports.REPORTS}
    b.append("<section class=\"home-section\" id=\"results\"><header><h2>The problems attacked</h2>"
             "<a href=\"reports.html\">All reports →</a></header>"
             "<p class=\"muted\">The first open problems attacked, with the report that answers each one.</p>"
             "<div class=\"table-wrap\"><table><thead><tr><th>Problem</th><th>Answer</th><th>Status</th>"
             "<th>Report</th></tr></thead><tbody>")
    for rslug in HOME_REPORTS:
        row = verdicts.get(rslug)
        if not row:
            continue
        _, title, problem, variant, verdict, status = row
        b.append(f"<tr><td><a href=\"{problem_link(problem, variant)}\">{mdi(title)}</a></td>"
                 f"<td>{mdi(verdict)}</td>"
                 f"<td><span class=\"badge {home_status_class(status)}\">{esc(status)}</span></td>"
                 f"<td><a href=\"report-{rslug}.html\">report</a></td></tr>")
    b.append("</tbody></table></div></section>")

    # ---------------------------------------------------------------- the other pages
    b.append("<section class=\"home-section\" id=\"pages\"><header><h2>Essays and walkthroughs</h2></header>"
             "<p class=\"muted\">Pages written for one result: the proof by hand, its Lean version explained "
             "from the basics, and the first results of the project.</p><ul class=\"pagelist\">")
    for href, title, text in HOME_PAGES:
        b.append(f"<li><a href=\"{href}\">{esc(title)}</a><p>{text}</p></li>")
    b.append(f"<li><a href=\"{SURVEY}\">Mobility Matters survey</a><p>The survey whose models, axes, "
             "assumptions and problems these pages formalise.</p></li></ul></section>")

    # ---------------------------------------------------------------- the Lean formalisations
    lean = lean_formalisations()
    b.append("<section class=\"home-section\" id=\"lean\"><header><h2>Lean formalisations</h2>"
             "<a href=\"lean.html\">The index of every file →</a></header>"
             "<p class=\"muted\">The library builds with no <code>sorry</code>. Each formalisation is a Lean "
             "file; its page states what it proves and links to the report it formalises.</p>"
             f"<details class=\"fold\"><summary>All {len(lean)} files, with what each proves</summary>"
             "<div class=\"table-wrap\"><table><thead><tr><th>File</th><th>What it proves</th></tr></thead><tbody>")
    for name, title, sentence in lean:
        b.append(f"<tr><td><a href=\"lean-{esc(name)}.html\"><code>{esc(name)}</code></a></td>"
                 f"<td><b>{mdi(title)}.</b> {mdi(sentence)}</td></tr>")
    b.append("</tbody></table></div></details></section>")

    # ---------------------------------------------------------------- the catalogue
    b.append("<section class=\"home-section catalogue\" id=\"catalogue\"><header><h2>The survey's catalogue</h2>"
             "<a href=\"assumptions/index.html\">Index of assumptions →</a></header>"
             "<p class=\"muted\">Every assumption page and every problem of the survey. Type to filter.</p>"
             "<div class=\"controls\"><label for=\"q\" class=\"visually-hidden\">Filter</label>"
             "<input id=\"q\" type=\"search\" placeholder=\"Filter by assumption, axis or problem\">"
             "<nav class=\"toc\" aria-label=\"Catalogue\"><a href=\"#assumptions\">Assumptions</a>"
             "<a href=\"#problems\">Problems</a></nav></div>")
    b.append(f"<div id=\"assumptions\"><h3>{n['assumptions']} assumption pages</h3></div>")
    for m in MODEL_ORDER:
        b.append(f"<h4 id=\"am-{m}\">{esc(models[m]['name'])}</h4><div class=\"cards\">")
        for a in models[m]["axes"]:
            vals = sorted(a["values"], key=lambda v: v.get("level", 0))
            data = (a["name"] + " " + " ".join(v.get("label", "") for v in vals)).lower()
            b.append(f"<div class=\"card idx-axis\" data-text=\"{esc(data)}\">"
                     f"<h4>{esc(a['name'])}</h4>"
                     f"<div class=\"row\">{''.join(chip(m, a, v) for v in vals)}</div></div>")
        b.append("</div>")
    b.append("<h4>Problem-specific axes</h4><div class=\"cards\">")
    for pid, pr in sorted(problems.items(), key=lambda x: x[1]["name"]):
        for a in pr.get("axes") or []:
            vals = sorted(a["values"], key=lambda v: v.get("level", 0))
            data = (pr["name"] + " " + a["name"] + " " + " ".join(v.get("label", "") for v in vals)).lower()
            b.append(f"<div class=\"card idx-axis\" data-text=\"{esc(data)}\">"
                     f"<h4>{esc(pr['name'])} · {esc(a['name'])}</h4>"
                     f"<div class=\"row\">{''.join(chip(pid, a, v) for v in vals)}</div></div>")
    b.append("</div>")

    # ---------------------------------------------------------------- every problem
    b.append(f"<div id=\"problems\"><h3>{len(problems)} problems</h3>"
             "<p class=\"muted\">Each problem links to the survey; the chips link to the assumption pages that "
             "its catalogued settings state.</p></div>")
    for m in MODEL_ORDER:
        b.append(f"<h4>{esc(models[m]['name'])}</h4><div class=\"cards\">")
        for pid, pr in sorted(((k, v) for k, v in problems.items() if v["model"] == m), key=lambda x: x[1]["name"]):
            axes = {a["id"]: a for a in axes_of(pr, models)}
            stated = []
            for var in pr["variants"]:
                for ax, val in (var.get("assumptions") or {}).items():
                    if ax in axes and (ax, val) not in stated:
                        stated.append((ax, val))
            chips = []
            for ax, val in stated:
                a = axes[ax]
                owner = m if any(x["id"] == ax for x in models[m]["axes"]) else pid
                v = next((v for v in a["values"] if v["id"] == val), None)
                if v:
                    chips.append(chip(owner, a, v))
            specs = ", ".join(f"<code>{esc(n_)}</code>" for n_, _ in problem_tags.get(pid, []))
            data = (pr["name"] + " " + " ".join(axes[x]["name"] for x, _ in stated)).lower()
            b.append(f"<div class=\"card idx-axis\" data-text=\"{esc(data)}\">"
                     f"<h4><a href=\"{problem_link(pid)}\">{esc(pr['name'])}</a></h4>"
                     + (f"<p class=\"muted\">Lean specification: {specs}</p>" if specs else "")
                     + f"<div class=\"row\">{''.join(chips) or '<span class=\"muted\">no stated assumptions</span>'}</div>"
                     "</div>")
        b.append("</div>")
    b.append("</section>")

    # ---------------------------------------------------------------- the filter
    b.append("""<script>
(function(){var q=document.getElementById('q');q.addEventListener('input',function(){
var w=q.value.trim().toLowerCase().split(/\\s+/).filter(Boolean);
document.querySelectorAll('.idx-axis[data-text]').forEach(function(d){var t=d.getAttribute('data-text');
d.hidden=!w.every(function(x){return t.indexOf(x)>=0;});});});})();
</script>""")
    return layout.page("Where the work stands", "\n".join(b), root="", active="",
                       head_extra="<style>" + HOME_CSS + "</style>")


def write_home():
    """Write site/index.html and site/status.html (each computed before its file is opened: a
    failure must not leave an empty page, 18 Nov 2026)."""
    home, status = home_page(), status_page()
    with open(os.path.join(HERE, "index.html"), "w", encoding="utf-8") as f:
        f.write(home)
    with open(os.path.join(HERE, "status.html"), "w", encoding="utf-8") as f:
        f.write(status)


def main():
    import progressdata
    progressdata.freeze()               # each tracker and the claims are parsed once
    os.makedirs(os.path.join(OUT, "a"), exist_ok=True)
    pages = []
    # An assumption page is rendered again only when its inputs changed (pagecache.py): the atlas
    # and the Lean sources (shared by every page), its own axis and value, and whatever files its
    # rendering reads.  A change to the trackers or the hub (the home page) renders none of them.
    import pagecache
    cache = pagecache.PageCache("build_assumptions", shared=atlas.digest())
    for owner, axis in axes_index():
        sib = sorted(axis["values"], key=lambda v: v.get("level", 0))
        for v in sib:
            name = slug(owner, axis["id"], v["id"]) + ".html"
            cache.page(os.path.join(OUT, "a", name), [owner, axis, v, sib],
                       lambda: assumption_page(owner, axis, v, sib))
            pages.append(name)
    cache.save()
    with open(os.path.join(OUT, "index.html"), "w", encoding="utf-8") as f:
        f.write(index_page(pages))
    write_home()
    print(len(pages), "assumption pages and index.html in", OUT, "; home page", os.path.join(HERE, "index.html"),
          "and", os.path.join(HERE, "status.html"))


if __name__ == "__main__":
    main()
