#!/usr/bin/env python3
"""Build site/progress.html: how far the formalisation of the whole survey has got.

It reads, at build time:
* `verify/survey/STATUS.md` (the tracker: families, variants, obligations);
* `verify/survey/<family>.md` (each family's table of obligations, with a status per row);
* the Lean files of the hierarchy planned in `DESIGN.md` (does the file exist, is it imported
  by `MobilityMatters.lean`, how many theorems does it prove);
* the opencode workers running on this machine (from `ps` and the scratch logs).

Re-run it to refresh the page:

    python3 Lean/site/build_progress.py
"""
import datetime  # noqa: F401
import hashlib  # noqa: F401
import json  # noqa: F401
import glob  # noqa: F401
import html  # noqa: F401
import os
import re  # noqa: F401
import subprocess  # noqa: F401
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(HERE, "progress.html")
sys.path.insert(0, HERE)
import layout  # noqa: E402,F401
import progress_plan  # noqa: E402,F401

# The data of the ledger is in progressdata.py since 24 Nov 2026.  This module re-exports it, and
# assigning one of its names here (`build_progress.WEAK = ...`, as lean-hub/proof_tasks.py,
# scripts/rank_*.py and build_parallels.py do) assigns it there, where the functions read it.
import progressdata  # noqa: E402
from progressdata import *  # noqa: E402,F401,F403
from progressdata import md_inline, short  # noqa: E402,F401


class _Forwarding(types.ModuleType):
    def __setattr__(self, name, value):
        if hasattr(progressdata, name):
            setattr(progressdata, name, value)
        super().__setattr__(name, value)

    def __getattr__(self, name):                       # the private names (`_IMPORTED`, ...)
        return getattr(progressdata, name)


if isinstance(sys.modules.get(__name__), types.ModuleType) and type(sys.modules[__name__]) is types.ModuleType:
    sys.modules[__name__].__class__ = _Forwarding


def segments(tot):
    return ([(k, lab, col, note, tot[k]) for k, lab, col, note in CLASSES] +
            [(k, lab, col, note, tot[k]) for k, lab, col, note in EXTRA_SEGMENTS])


def segbar(tot, small=False):
    n = tot["obligations"]
    cells = "".join(f'<div class="pg-seg pg-seg-{col}" style="width:{100.0 * v / n:.2f}%" '
                    f'title="{esc(lab)}: {v}"></div>'
                    for k, lab, col, note, v in segments(tot) if v and n)
    return f'<div class="pg-segbar{" pg-segbar-sm" if small else ""}" role="img" ' \
           f'aria-label="{tot["proved"]} of {n} proved in the generated model">{cells}</div>'


KIND_BADGE = {"done": ("done", "done"), "partly": ("partly done", "wip"),
              "wip": ("in progress", "wip"), "open": ("open", "todo")}


def kind_badge(kind):
    text, cls = KIND_BADGE.get(kind, (kind, "todo"))
    return badge(text, cls)


def plan_panel(records):
    """The current model's plan: defects, phases, what is next, the latest log entry."""
    plan_text = read(os.path.join(ROOT, progress_plan.PLAN_FILE))
    plan = progress_plan.parse_plan(plan_text)
    log = progress_plan.latest_log_entry(read(os.path.join(ROOT, "docs/canonical-formalization-plan.md")))
    model = survey_models().get(FOCUS_MODEL, {})
    recs = [r for r in records if r["model"] == FOCUS_MODEL]
    tot = totals(recs)

    defects = "".join(
        f'<li><span class="pg-code">{esc(d["id"])}</span><div><b>{md_inline(d["title"])}</b> '
        f'{kind_badge(d["kind"])}'
        + (f'<div>{md_inline(d["note"])}</div>' if d["note"] else '')
        + (f'<div class="muted">{md_inline(short(d["fix"], 220))}</div>' if d.get("fix") and d["kind"] != "done" else '')
        + '</div></li>'
        for d in plan["defects"])
    phases = []
    for ph in plan["phases"]:
        steps = "".join(
            f'<li><span class="pg-code">{esc(st["code"] if st.get("defect") else str(st["n"]))}</span>'
            f'<div>{md_inline(short(st["text"], 170))} {kind_badge(st["kind"])}</div></li>'
            for st in ph["steps"])
        phases.append(f'<div class="pg-phase"><div class="pg-phase-head"><b>Phase {esc(ph["letter"])}</b> '
                      f'{md_inline(ph["title"])} {kind_badge(ph["kind"])}</div>'
                      f'<ul class="pg-check">{steps}</ul></div>')
    nxt = [f'<li>{esc(d["id"])}: {md_inline(d["title"])}'
           + (f' <span class="muted">({md_inline(d["note"])})</span>' if d["note"] else '') + '</li>'
           for d in plan["defects"] if d["kind"] != "done"]
    for ph in plan["phases"]:
        todo = [st for st in ph["steps"] if st["kind"] != "done" and not st.get("defect")]
        for st in todo[:2]:
            nxt.append(f'<li>Phase {esc(ph["letter"])}, step {st["n"]}: {md_inline(short(st["text"], 140))}</li>')
    parsed_note = ('' if plan["parsed"] else
                   '<p class="pg-warn">The plan file could not be parsed; the defects below are '
                   'the hand-kept fallback in <code>site/progress_plan.py</code>.</p>')

    # the lower-bound rows of the families the phases target
    targets = []
    for ph in plan["phases"]:
        for r in recs:
            if re.search(r"(?<![\w-])" + re.escape(r["fam"]) + r"(?![\w-])", ph["title"].lower()):
                targets.append((ph["letter"], r))
    target_rows = "".join(
        f'<tr><td>Phase {esc(letter)}</td><td>{esc(r["fam"])}</td><td>{r["lb_total"]}</td>'
        f'<td>{r["lb_counts"]["proved"]}</td><td>{r["lb_counts"]["restricted"]}</td>'
        f'<td>{r["lb_counts"]["pending"]}</td>'
        f'<td>{r["lb_counts"]["vacuous"]}</td><td>{r["lb_counts"]["stated"]}</td>'
        f'<td>{r["lb_total"] - sum(r["lb_counts"].values())}</td></tr>'
        for letter, r in targets)
    target_table = ('<div class="pg-table"><table><thead><tr><th>phase</th><th>family</th>'
                    '<th>lower-bound rows</th><th>proved (generated)</th><th>sub-family / relaxation</th>'
                    '<th>non-vacuity pending</th>'
                    '<th>vacuous</th><th>stated only</th><th>untracked</th></tr></thead><tbody>'
                    + target_rows + '</tbody></table></div>') if target_rows else ''

    return (f'<section id="focus" class="pg-focus">'
            '<div class="eyebrow">Current focus · since 1 November 2026</div>'
            f'<h2>{esc(model.get("name", FOCUS_MODEL))}</h2>'
            '<p>The work proceeds model by model. For this model: repair the generated model first, '
            'then the building blocks of the engine, then the survey\'s dispersion and exploration '
            f'lower bounds. Plan: <code>{esc(progress_plan.PLAN_FILE)}</code>.</p>'
            + parsed_note +
            '<div class="pg-stats">'
            f'<div><b>{tot["proved"]}</b><span>rows PROVED in the generated model</span></div>'
            f'<div><b>{tot["restricted"]}</b><span>proved only in a sub-family, relaxation or other model</span></div>'
            f'<div><b>{tot["pending"]}</b><span>proved, non-vacuity pending (not counted as proved)</span></div>'
            f'<div><b>{tot["stated"]}</b><span>STATED ONLY</span></div>'
            f'<div><b>{tot["obligations"] - tot["excluded"]}</b><span>generated obligations '
            f'({tot["excluded"]} more in excluded families)</span></div></div>'
            + segbar(tot) +
            '<div class="pg-grid">'
            f'<div class="pg-card"><h3>Defects of the generated model</h3><ul class="pg-check">{defects}</ul></div>'
            f'<div class="pg-card"><h3>Phases</h3>{"".join(phases)}</div>'
            '</div>'
            '<div class="pg-grid">'
            f'<div class="pg-card"><h3>Next</h3><p class="muted">Open defects first, then the first '
            f'open steps of each phase, in the plan\'s order.</p><ul>{"".join(nxt)}</ul></div>'
            '<div class="pg-card"><h3>Lower bounds targeted by the phases</h3>'
            '<p class="muted">Rows named <code>obligation_lb_…</code> in <code>Claims.lean</code>, '
            'classified from the tracker table.</p>' + target_table + '</div>'
            '</div>'
            + (f'<p class="muted">Latest entry of the progress log '
               f'(<code>docs/canonical-formalization-plan.md</code>): {md_inline(log)}.</p>' if log else '')
            + '</section>')


def family_table(recs, targets=()):
    head = ('<div class="pg-table"><table class="pg-fam"><thead><tr><th>family</th><th>assembler</th>'
            '<th>variants</th><th>obligations</th><th>proved (generated)</th>'
            '<th>sub-family / relaxation</th><th>non-vacuity pending</th><th>vacuous</th>'
            '<th>stated only</th><th>untracked</th><th>tracker</th></tr></thead><tbody>')
    rows = []
    for r in recs:
        c = r["counts"]
        note = ""
        if r["fam"] in targets:
            note += " " + badge("plan target", "focus")
        if r["excluded"]:
            note += " " + badge("excluded", "skip")
        elif not r["obligations"]:
            note += " " + badge("no generated obligations yet", "todo")
        bar = segbar(dict(c, untracked=r["untracked"], excluded=r["excluded_n"],
                          obligations=r["obligations"]), small=True) if r["obligations"] else ""
        files = " ".join(f'<code>{esc(os.path.basename(p))}</code>' for p in r["files"])
        extra = ""
        if c["refuted"] or c["partial"]:
            extra = f'<div class="muted">refuted {c["refuted"]} · partial {c["partial"]}</div>'
        cells = "".join(f'<td class="num">{c[k] or ""}</td>'
                        for k in ("proved", "restricted", "pending", "vacuous", "stated"))
        rows.append(f'<tr><td><b>{esc(r["fam"])}</b>{note}<div class="muted">{esc(r["name"])}</div>{bar}{extra}</td>'
                    f'<td>{esc(r["assembler"]) or "—"}</td><td class="num">{r["variants"]}</td>'
                    f'<td class="num">{r["obligations"]}</td>{cells}'
                    f'<td class="num">{r["untracked"] or ""}</td><td>{files}</td></tr>')
    return head + "".join(rows) + '</tbody></table></div>'


def new_results_table(rows):
    out = ['<div class="pg-table"><table><thead><tr><th>result</th><th>family</th><th>status</th>'
           '<th>Lean</th></tr></thead><tbody>']
    for res, fam, rep, st, ln, files in rows:
        sb = badge("solved", "done") if st == "SOLVED" else badge("partly", "wip")
        lb = (badge("formalised", "done") if ln == "FORMALISED" else
              badge("partly", "wip") if ln == "PARTLY" else badge("not yet", "todo"))
        fl = (" " + esc(files.replace("`", ""))) if files else ""
        out.append(f'<tr><td>{md_inline(res)}<br><span class="muted">{esc(rep.replace("`", ""))}'
                   f'</span></td><td>{esc(fam)}</td><td>{sb}</td><td>{lb}'
                   f'<span class="muted">{fl}</span></td></tr>')
    out.append('</tbody></table></div>')
    return "".join(out)


def model_section(model_id, recs, nres, targets=()):
    m = survey_models().get(model_id, {})
    name = m.get("name") or ("Families without a model" if model_id == "unassigned" else model_id)
    tot = totals(recs)
    order = {f: i for i, f in enumerate(targets)}
    recs = sorted(recs, key=lambda r: (r["fam"] not in order, order.get(r["fam"], 0),
                                        r["excluded"], -r["obligations"], r["fam"]))
    mine = [r for r in nres if model_of_family(r[1], family_assembler(r[1])) == model_id]
    solved = sum(1 for r in mine if r[3] == "SOLVED")
    focus = model_id == FOCUS_MODEL
    out = [f'<section id="model-{esc(model_id)}" class="pg-model{" pg-model-focus" if focus else ""}">'
           f'<h2>{esc(name)}{" " + badge("current focus", "focus") if focus else ""}</h2>']
    if m.get("summary"):
        out.append(f'<p class="muted">{esc(m["summary"])}</p>')
    out.append(f'<p><b>{tot["proved"]}</b> of <b>{tot["obligations"]}</b> generated obligations PROVED in '
               f'the generated model; {tot["restricted"]} proved only in a restricted form, '
               f'{tot["pending"]} proved with non-vacuity pending, '
               f'{tot["vacuous"]} vacuous, {tot["stated"]} stated only, {tot["untracked"]} untracked'
               + (f', {tot["excluded"]} in excluded families' if tot["excluded"] else '') +
               f'. Without the {tot["open"]} open questions stated in Lean, reported separately: '
               f'{tot["proved"] - tot["open_proved"]} of {tot["obligations"] - tot["open"]} results and bounds proved' +
               f'. {tot["families"]} families, {tot["variants"]} variants.</p>')
    out.append(segbar(tot))
    out.append(family_table(recs, targets))
    if mine:
        out.append(f'<details><summary>New results on this model\'s open questions: {len(mine)} '
                   f'({solved} marked solved)</summary>' + new_results_table(mine) + '</details>')
    out.append('</section>')
    return "".join(out)


def build():
    global WEAK
    WEAK = progressdata.WEAK = weakened_obligations()
    progressdata.freeze()
    imported = imported_modules()
    records = family_records()
    tot = totals(records)
    nres = new_results()
    n_obl = tot["obligations"]

    body = ['<nav class="crumbs"><a href="index.html">Home</a><span>/</span><span>Progress</span></nav>',
            '<header><div class="eyebrow">Mobility Matters · progress</div>',
            '<h1>Formalising the survey, model by model</h1>',
            '<p class="lede">Generated claims are Lean obligations over a '
            'model assembled from its variant\'s assumptions. This page counts how many are proved '
            'there, and follows the current model\'s plan.</p></header>',
            '<nav class="pg-toc" aria-label="On this page"><a href="#headline">Where we stand</a>'
            '<a href="#focus">Current focus</a>'
            + "".join(f'<a href="#model-{m}">{esc(survey_models().get(m, {}).get("name", m))}</a>'
                      for m in MODEL_ORDER) +
            '<a href="#more">Infrastructure and history</a></nav>']

    # ---- headline
    legend = "".join(f'<li><span class="pg-key pg-seg-{col}"></span><b>{v}</b> {esc(lab)}. '
                     f'<span class="muted">{esc(note)}</span></li>'
                     for k, lab, col, note, v in segments(tot))
    per_model = []
    for mid in MODEL_ORDER + ["unassigned"]:
        recs = [r for r in records if r["model"] == mid]
        if not recs:
            continue
        t = totals(recs)
        name = survey_models().get(mid, {}).get("name", mid)
        per_model.append(f'<tr><td><a href="#model-{esc(mid)}">{esc(name)}</a>'
                         f'{" " + badge("focus", "focus") if mid == FOCUS_MODEL else ""}</td>'
                         f'<td class="num">{t["families"]}</td><td class="num">{t["obligations"]}</td>'
                         f'<td class="num"><b>{t["proved"]}</b></td><td class="num">{t["restricted"]}</td>'
                         f'<td class="num">{t["pending"]}</td>'
                         f'<td class="num">{t["vacuous"]}</td><td class="num">{t["stated"]}</td>'
                         f'<td class="num">{t["untracked"]}</td><td class="num">{t["excluded"] or ""}</td></tr>')
    proved, possible = results_figure(tot)
    pct = 100 * proved / possible if possible else 0
    gap = max(0, (3 * possible + 4) // 5 - proved)
    goal = f"{gap} more to reach 60%" if gap else "60% target reached"
    body.append(
        '<section id="headline"><h2>Proof coverage</h2>'
        f'<div class="pg-coverage"><strong>{pct:.1f}%</strong><div><b>{proved:,} of {possible:,}</b> results and bounds proved in Lean'
        f'<div class="pg-meter"><span style="width:{pct:.4f}%"></span></div>{goal}</div></div>'
        f'<p>The totals below include {tot["open"]} open questions stated in Lean. The coverage figure above excludes them.</p>'
        f'<div class="pg-headline"><b>{tot["proved"]}</b> of the survey\'s <b>{n_obl}</b> generated '
        'obligations have proofs in the generated model. '
        + coverage_sentence() + ' '

        f'<b>{tot["restricted"]}</b> more are proved only in a sub-family, a relaxation, a paper or '
        'library model, or a weakened form, and '
        f'<b>{tot["pending"]}</b> {"is" if tot["pending"] == 1 else "are"} proved with '
        'non-vacuity still pending (not counted as proved).</div>'
        + segbar(tot) + f'<ul class="pg-legend">{legend}</ul>'
        '<p>The counts are rows, not independent results: '
        f'{tot["optimal"]} of the {tot["proved"]} are optimality rows derived from an upper and a '
        'lower bound, and one proof often discharges several rows through backend exports. '
        'A row counts only when its exact generated identifier (in '
        '<code>MobilityMatters/Formalization/Claims.lean</code>) has a status in '
        '<code>verify/survey/&lt;family&gt;.md</code>; a status label is not an audit of model '
        'fidelity. A PROVED row counts as generated only when its status carries no qualifier '
        '(or the qualifier <i>generated</i>); any other qualifier puts it in the restricted class. '
        'The refutation audit of 24 October withdrew six labels with scope or placeholder '
        'problems; no exact survey refutation remains certified by those entries.</p>'
        '<div class="pg-table"><table><thead><tr><th>model</th><th>families</th><th>obligations</th>'
        '<th>proved (generated)</th><th>sub-family / relaxation</th><th>non-vacuity pending</th>'
        '<th>vacuous</th><th>stated only</th><th>untracked</th><th>excluded</th></tr></thead><tbody>'
        + "".join(per_model) + '</tbody></table></div></section>')

    # ---- the current model's plan
    body.append(plan_panel(records))

    # ---- workers
    ws = workers()
    if ws:
        body.append('<section id="running"><h2>Running now</h2><div class="pg-table"><table><thead><tr>'
                    '<th>worker</th><th>running for</th><th>task</th></tr></thead><tbody>' + "".join(
                        f'<tr><td><code>{esc(n)}</code></td><td>{esc(e)}</td><td>{esc(b)}</td></tr>'
                        for n, e, b in ws) + '</tbody></table></div></section>')

    # ---- one section per model, the focus model first
    plan = progress_plan.parse_plan(read(os.path.join(ROOT, progress_plan.PLAN_FILE)))
    targets = []
    for ph in plan["phases"]:
        for r in records:
            if r["model"] == FOCUS_MODEL and r["fam"] not in targets and re.search(
                    r"(?<![\w-])" + re.escape(r["fam"]) + r"(?![\w-])", ph["title"].lower()):
                targets.append(r["fam"])
    for mid in MODEL_ORDER + ["unassigned"]:
        recs = [r for r in records if r["model"] == mid]
        if recs:
            body.append(model_section(mid, recs, nres, targets if mid == FOCUS_MODEL else ()))

    # ---- further down: infrastructure and history
    body.append('<section id="more"><h2>Infrastructure and history</h2>'
                '<p class="muted">The shared layers, the pipeline, the assumption inventory and the '
                'dated checkpoints of earlier rounds. Kept for reference; the counts above are the '
                'current ones.</p>')
    blk = [l[2:].strip() for l in read(os.path.join(ROOT, "verify/blockers.md")).splitlines() if l.startswith("- ")]
    if blk:
        items = ""
        for l in blk:
            m = re.match(r"\*\*(.+?)\*\*:\s*(.*)", l)
            _c = lambda t: re.sub(r"`([^`]+)`", r"<code>\1</code>", esc(t))
            items += (f'<li><b>{esc(m.group(1))}</b>: {_c(m.group(2))}</li>' if m else f'<li>{_c(l)}</li>')
        body.append('<details id="blockers"><summary>What blocks more claims, across models '
                    f'(<code>verify/blockers.md</code>, {len(blk)} items)</summary><ul>{items}</ul></details>')
    body.append(pipeline_details(imported, records, nres))
    body.append(infrastructure_details(imported))
    body.append(history_details())
    body.append('</section>')
    body.append('<p class="muted">Built ' +
                datetime.datetime.now().strftime("%d %B %Y, %H:%M") +
                ' from <code>verify/survey/</code>, the survey data, the plan file, the Lean files '
                'and the running workers. Re-run <code>site/build_progress.py</code> to refresh.</p>')

    out = layout.page("Progress", "\n".join(body), head_extra=CSS, active="progress")
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(out)
    print("wrote", OUT)


def stage(label, total, light, dark, light_txt, dark_txt):
    pl = 100.0 * light / total if total else 0
    pd = 100.0 * dark / total if total else 0
    return (f'<div class="pg-stage"><div class="pg-stage-label">{esc(label)}</div>'
            f'<div class="pg-bar"><div class="pg-bar-touched" style="width:{pl:.2f}%"></div>'
            f'<div class="pg-bar-done" style="width:{pd:.2f}%"></div></div>'
            '<div class="pg-stage-num">' +
            (f'<b>{dark}</b> {esc(dark_txt)} · ' if dark_txt else '') +
            f'{light} {esc(light_txt)} · of {total}</div></div>')


def pipeline_details(imported, records, nres):
    """The stages of the work, from the assumptions to the new results (the former
    "Pipeline (technical)" section)."""
    tot = totals(records)
    arows = assumption_rows()
    n_ax = len(arows)
    n_def = sum(1 for r in arows if r[4])
    n_shared = sum(1 for r in arows if any(f.startswith("Common/") for f in r[4]))
    planned = [rel for _, files in LAYERS for rel, _ in files]
    lay_in = sum(1 for rel in planned if module_of(rel) in imported)
    lay_wip = sum(1 for rel in planned if os.path.isfile(os.path.join(ROOT, "MobilityMatters", rel)))
    spec_tags = set()
    for path in glob.glob(os.path.join(ROOT, "MobilityMatters", "**", "*.lean"), recursive=True):
        spec_tags.update(re.findall(r"^\s*-- problem: ([\w-]+)", read(path), re.M))
    fams = [r["fam"] for r in records]
    goal_in = sum(1 for f in fams if "MobilityMatters.Survey." + camel(f) + ".Goal" in imported)
    goal_wip = sum(1 for f in fams if os.path.isfile(
        os.path.join(ROOT, "MobilityMatters", "Survey", camel(f), "Goal.lean")))
    n_spec = sum(1 for f in fams if f in spec_tags)
    n_var = tot["variants"]
    n_models, n_models_in = variant_model_counts(imported)
    arows_asm = assembler_rows(imported)
    asm_done = sum(r[6] for r in arows_asm if r[2] == "done")
    asm_wip = sum(r[6] for r in arows_asm if r[2] in ("done", "wip"))
    n_solved = sum(1 for r in nres if r[3] == "SOLVED")
    n_lean = sum(1 for r in nres if r[4] == "FORMALISED")
    n_lean_part = sum(1 for r in nres if r[4] in ("FORMALISED", "PARTLY"))
    n_obl = tot["obligations"]
    touched = sum(tot[k] for k in CLASS_KEYS)
    return ('<details id="pipeline"><summary>Pipeline: the stages of the work</summary>'
            '<p class="muted">Dark: done. Light: started. Each stage builds on the one above it. '
            'Stage 6 counts as done only the rows PROVED in the generated model.</p>'
            '<div class="pg-stages">' +
            stage("1. Assumptions", n_ax, n_def, n_shared, "defined in Lean", "shared in Common/") +
            stage("2. Shared layers (Common, domains)", len(planned), lay_wip, lay_in,
                  "files written", "in the library") +
            stage("3. Problem definitions", len(fams), max(n_spec, goal_wip), goal_in,
                  "with a spec or goal file", "goal in the library") +
            stage("4. Assemblers (variants they can generate)", n_var, asm_wip, asm_done,
                  "variants with an assembler being written", "with an assembler in the library") +
            stage("5. Variant models", n_var, n_models, n_models_in,
                  "concrete models written", "in the library") +
            stage("6. Obligations", n_obl, touched, tot["proved"],
                  "with a tracker status", "proved in the generated model") +
            stage("7. New results (open questions)", open_questions(), len(nres), n_solved,
                  "attacked", "solved") +
            stage("8. New results in Lean", len(nres), n_lean_part, n_lean,
                  "with some Lean", "formalised") +
            '</div></details>')


def infrastructure_details(imported):
    out = ['<details id="infrastructure"><summary>Shared layers, assemblers, variant modules and '
           'assumptions</summary>']
    for title, files in LAYERS:
        out.append(f'<h3>{esc(title)}</h3><div class="pg-table"><table><thead><tr><th>file</th><th>what</th>'
                   '<th>status</th><th>theorems</th></tr></thead><tbody>')
        for rel, what in files:
            text = read(os.path.join(ROOT, "MobilityMatters", rel))
            if not text:
                st, th = badge("to do", "todo"), ""
            elif module_of(rel) in imported:
                st, th = badge("in the library", "done"), str(count_theorems(text))
            else:
                st, th = badge("being written", "wip"), str(count_theorems(text))
            out.append(f'<tr><td><code>{esc(rel)}</code></td><td>{esc(what)}</td>'
                       f'<td>{st}</td><td>{th}</td></tr>')
        out.append('</tbody></table></div>')
    out.append('<h3>Assemblers</h3><p>A variant is a combination of assumption values plus its '
               'family\'s goal. Each layer has one assembler that turns a list of axis values into '
               'a model; <code>scripts/formalize.py</code> generates every variant\'s model with it. '
               'An axis counts as covered when the assembler marks it <code>-- assembles: axis</code>.'
               '</p><div class="pg-table"><table><thead><tr><th>assembler</th><th>for</th><th>status</th>'
               '<th>axes covered</th><th>families</th><th>variants</th></tr></thead><tbody>')
    for rel, what, st, cov, nax, nf, nv in assembler_rows(imported):
        b = {"done": badge("in the library", "done"), "wip": badge("being written", "wip"),
             "todo": badge("to do", "todo")}[st]
        out.append(f'<tr><td><code>{esc(rel)}</code></td><td>{esc(what)}</td><td>{b}</td>'
                   f'<td>{cov} / {nax}</td><td>{nf}</td><td>{nv}</td></tr>')
    out.append('</tbody></table></div>')
    vrows = variant_modules()
    out.append('<h3>Variant modules (<code>Variants/&lt;Family&gt;/&lt;Variant&gt;.lean</code>)</h3>'
               f'<p>{len([r for r in vrows if not r[0].endswith("Model.lean")])} modules, '
               f'{sum(r[1] for r in vrows)} theorem declarations including drafts; many are '
               'warm-ups, not the survey\'s headline bounds. Their status rows are the modules\' own '
               'and are not the tracker counts above. Work list: <code>verify/variants.md</code>.</p>'
               '<div class="pg-table"><table><thead><tr><th>module</th><th>theorems</th><th>proved</th>'
               '<th>cond./partial</th><th>stated only</th><th>state</th></tr></thead><tbody>')
    for rel, th, pr, cd, stt, imp in vrows:
        st = badge("in the library", "done") if imp else badge("not in root imports", "wip")
        out.append(f'<tr><td><code>{esc(rel.replace("MobilityMatters/Variants/", ""))}</code></td>'
                   f'<td>{th}</td><td>{pr}</td><td>{cd}</td><td>{stt}</td><td>{st}</td></tr>')
    out.append('</tbody></table></div>')
    arows = assumption_rows()
    n_def = sum(1 for r in arows if r[4])
    n_shared = sum(1 for r in arows if any(f.startswith("Common/") for f in r[4]))
    out.append(f'<h3>Assumptions</h3><p>{len(arows)} assumption values in the survey; <b>{n_def}</b> have a Lean '
               f'definition (tagged <code>-- atlas: scope/axis/value</code>), <b>{n_shared}</b> of '
               'them in the shared layer <code>Common/</code>. A tag is a definition, not a '
               'restriction of the assembled model (see defect list above).</p>'
               '<div class="pg-table"><table><thead><tr><th>axis</th><th>value</th><th>scopes</th>'
               '<th>variants using it</th><th>Lean definition</th><th>status</th></tr>'
               '</thead><tbody>')
    for axis, value, label, scopes, files, nuse in arows:
        if any(f.startswith("Common/") for f in files):
            st = badge("shared", "done")
        elif len(files) > 1:
            st = badge("defined " + str(len(files)) + " times", "wip")
        elif files:
            st = badge("defined", "done") if len(scopes) == 1 else badge("not shared yet", "wip")
        else:
            st = badge("to do", "todo")
        out.append(f'<tr><td>{esc(axis)}</td><td>{esc(value)}</td>'
                   f'<td>{esc(", ".join(scopes))}</td><td>{nuse or ""}</td>'
                   f'<td>{"<br>".join("<code>" + esc(f) + "</code>" for f in files)}</td>'
                   f'<td>{st}</td></tr>')
    out.append('</tbody></table></div></details>')
    return "".join(out)


def history_details():
    """The dated checkpoints and queues of the rounds before the model-by-model replan."""
    out = ['<details id="history"><summary>Earlier checkpoints, bridges and queues '
           '(before the 1 November replan)</summary>'
           '<p class="muted">Dated snapshots, kept as they were recorded. Their counts are not '
           'the live counts of this page.</p>']
    out.append(formalization_checkpoint())
    out.append(ring_formalization_progress())
    out.append(bridge_progress())
    dependency_view = dependency_queues()
    if dependency_view:
        out.append(dependency_view)
    else:
        out.append(bridge_queue())
        out.append(remaining_tasks())
    batches = glob.glob(os.path.join(ROOT, "data", "formalization-batch-*.json"))
    batches.sort(key=lambda path: json.loads(read(path)).get("batch_number", 1), reverse=True)
    if batches:
        out.append('<details id="supporting-proof-batches"><summary>Checked supporting statements</summary>'
                   '<p>These proof batches feed the bridges. Their declaration counts do not '
                   'increase the number of discharged survey claims above.</p>')
        out.extend(batch_progress(path) for path in batches)
        out.append('</details>')
    order = attack_order()
    if order:
        items = "".join(f'<li>{esc(f)}</li>' for f, _ in sorted(order.items(), key=lambda x: x[1]))
        out.append('<details id="attack-order"><summary>Former attack order of the families '
                   '(<code>verify/survey/ORDER.md</code>), superseded by the model-by-model plan'
                   f'</summary><ol class="pg-cols">{items}</ol></details>')
    out.append('</details>')
    return "".join(out)


CSS = """<meta http-equiv="refresh" content="120"><style>
.pg-toc{display:flex;flex-wrap:wrap;gap:6px 14px;margin:.4em 0 1.4em;font-size:.92em}
.pg-stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(150px,100%),1fr));gap:12px;margin:1.2em 0}
.pg-stats div{border:1px solid var(--line);border-radius:var(--radius-lg);padding:12px 14px;background:var(--bg-elev);box-shadow:var(--shadow)}
.pg-stats b{display:block;font-size:1.7em;line-height:1.15;letter-spacing:-.02em;font-variant-numeric:tabular-nums}
.pg-stats span{color:var(--muted);font-size:.86em;line-height:1.35;display:block}
.pg-bar{position:relative;height:12px;border-radius:999px;background:var(--bg-sunken);box-shadow:inset 0 0 0 1px var(--line);overflow:hidden}
.pg-bar div{position:absolute;left:0;top:0;bottom:0;border-radius:999px}
.pg-stages{margin:1.2em 0 .4em;display:grid;gap:4px;background:var(--bg-elev);border:1px solid var(--line);border-radius:var(--radius-lg);padding:10px 18px;box-shadow:var(--shadow)}
.pg-stage{display:grid;grid-template-columns:250px 1fr 320px;gap:6px 16px;align-items:center;padding:8px 0;border-bottom:1px solid var(--line)}
.pg-stage:last-child{border-bottom:0}
.pg-stage-label{font-weight:600;font-size:.95rem}.pg-stage-num{font-size:.86em;color:var(--muted);line-height:1.4}
@media (max-width:860px){.pg-stage{grid-template-columns:1fr}}
.pg-coverage{display:flex;flex-wrap:wrap;align-items:center;gap:12px 36px;padding:24px;background:var(--ink);color:#fff;border-radius:var(--radius-lg);margin:18px 0}.pg-coverage strong{font:500 clamp(3rem,6vw,5rem)/1 var(--serif);color:var(--ink-accent)}.pg-coverage>div{flex:1 1 240px}.pg-meter{height:8px;background:var(--ink-line);border-radius:var(--radius-sm);margin:12px 0;position:relative}.pg-meter span{display:block;height:100%;border-radius:var(--radius-sm);background:var(--ink-accent)}.pg-meter:after{content:"";position:absolute;left:60%;top:-4px;height:16px;border-left:2px solid white}
.pg-headline{font-size:1.15em;line-height:1.5;margin:.6em 0 .8em}.pg-headline b{font-size:1.35em}
.pg-segbar{display:flex;height:16px;border-radius:999px;overflow:hidden;background:var(--bg-sunken);box-shadow:inset 0 0 0 1px var(--line);margin:.4em 0 .8em}
.pg-segbar-sm{height:6px;margin:.35em 0 0;min-width:120px}
.pg-seg-tight{background:var(--tight)}.pg-seg-near{background:var(--near)}.pg-seg-gray{background:var(--gray-line)}.pg-seg-line{background:var(--accent-line)}.pg-seg-sunk{background:var(--bg-sunken)}
.pg-seg-open{background:var(--open)}.pg-seg-pend{background:repeating-linear-gradient(45deg,var(--tight-line) 0 4px,var(--near-line) 4px 8px)}.pg-seg-lean{background:var(--lean-line)}
.pg-seg-excl{background:repeating-linear-gradient(45deg,var(--gray-soft) 0 4px,var(--gray-line) 4px 6px)}
.pg-legend{list-style:none;padding:0;margin:.2em 0 1em}.pg-legend li{margin:.3em 0;line-height:1.45}
.pg-key{display:inline-block;width:12px;height:12px;border-radius:var(--radius-sm);margin-right:8px;vertical-align:-1px;box-shadow:inset 0 0 0 1px var(--line)}
.pg-bar-touched{background:var(--accent-line)}.pg-bar-done{background:var(--tight)}
.pg-badge{display:inline-block;padding:1px 9px;border-radius:999px;font-size:.8em;font-weight:600;white-space:nowrap;border:1px solid transparent;vertical-align:1px}
.pg-done{background:var(--tight-soft);color:var(--tight);border-color:var(--tight-line)}
.pg-wip{background:var(--near-soft);color:var(--near);border-color:var(--near-line)}
.pg-todo{background:var(--gray-soft);color:var(--gray);border-color:var(--gray-line)}
.pg-skip{background:var(--open-soft);color:var(--open);border-color:var(--open-line)}
.pg-focus .pg-badge.pg-focus,.pg-badge.pg-focus{background:var(--accent-soft);color:var(--accent);border-color:var(--accent-line)}
section.pg-focus{border:1px solid var(--accent-line);border-radius:var(--radius-lg);background:var(--bg-elev);box-shadow:var(--shadow);padding:6px 20px 12px;margin:1.6em 0}
section.pg-focus h2{margin-top:.2em}
.pg-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(340px,100%),1fr));gap:14px;margin:1em 0}
.pg-card{border:1px solid var(--line);border-radius:var(--radius);background:var(--bg);padding:10px 16px;min-width:0}
.pg-card h3{margin:.3em 0 .5em;font-size:1.02rem}
.pg-check{list-style:none;padding:0;margin:.2em 0 .6em}
.pg-check li{display:grid;grid-template-columns:2.6em 1fr;gap:8px;margin:.45em 0;line-height:1.45}
.pg-code{font-family:var(--mono);font-size:.85em;font-weight:600;color:var(--muted)}
.pg-phase{border-top:1px solid var(--line);padding-top:.5em;margin-top:.5em}.pg-phase:first-of-type{border-top:0;margin-top:0;padding-top:0}
.pg-phase-head{line-height:1.5}
.pg-warn{color:var(--open)}
section.pg-model{margin:2.2em 0}
.pg-table{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid var(--line);border-radius:var(--radius);background:var(--bg-elev);margin-bottom:1.4rem}
.pg-table table{margin:0;border:0;min-width:100%}
main .pg-table table{display:table;overflow:visible}
td.num,th.num{text-align:right;font-variant-numeric:tabular-nums}
.pg-fam td:first-child{min-width:190px}
.pg-cols{columns:3 14em;font-size:.92em}
main table{max-width:100%;display:block;overflow-x:auto;border:1px solid var(--line);border-radius:var(--radius);background:var(--bg-elev);margin-bottom:1.4rem}
main code{overflow-wrap:anywhere}
</style>"""


if __name__ == "__main__":
    build()
