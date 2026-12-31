#!/usr/bin/env python3
"""Build the pages of the reports in Lean/proof: one page per report, and an index of them.

Every page is generated from the Markdown of the report, so the page never drifts from the
report.  The index says, for every report, which survey question it answers and what the
answer is.

The pages use the shared shell of `site/layout.py`: the header, the navigation and the footer
come from there, and the stylesheet is `site/style.css`.  Only the two rules that the report
pages need and the shared stylesheet does not have (the chips of the table of contents, and a
scroll bar for wide display maths) are added here, in `head_extra`.

Output: site/reports.html and site/report-<slug>.html.

    cd site && python3 build_reports.py
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import md  # noqa: E402
import layout  # noqa: E402
from sitelib import ATLAS, LEAN, SURVEY, esc, mdi, problem_link  # noqa: E402
from reportsdata import REPORTS, REVIEWS, LEAN_OF, LEAN_PAGE, status_class, normalise_status, lean_badge  # noqa: E402,F401

PROOF = os.path.join(LEAN, "proof")

# ---------------------------------------------------------------- the shared shell

# The only rules that these pages need on top of site/style.css: the grouped index, the
# collapsible contents, and the referee call-out.
PAGE_CSS = """
.report-title{display:block;font-weight:600;color:var(--fg);text-decoration:none;line-height:1.35}
.report-title:hover{color:var(--accent);text-decoration:underline}
.report-meta{display:block;margin-top:4px;font-size:.8rem;color:var(--muted)}
.report-meta a{color:var(--muted)}
[hidden]{display:none!important}
.gtoc-d{margin:22px 0 6px}
.gtoc-d>summary{font-size:.9rem;margin-bottom:8px}
.gtoc-d .n{color:var(--muted);font-weight:400}
.gtoc{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.gtoc a{font:500 .84rem/1.5 var(--sans);border:1px solid var(--line);border-radius:999px;padding:3px 11px;
 background:var(--bg-elev);color:var(--fg-soft);text-decoration:none}
.gtoc a:hover{border-color:var(--accent-line);color:var(--accent);background:var(--accent-soft)}
.gtoc a .n,.gcount,.contents summary .n{color:var(--muted);font-weight:400;font-variant-numeric:tabular-nums}
.gtoc .n{margin-left:2px}
.rfilters{position:sticky;top:0;z-index:5;background:var(--bg);padding-block:10px;margin-bottom:4px}
.rgroup{margin:26px 0 0;scroll-margin-top:120px}
.ghead{border-bottom:1px solid var(--line-strong);padding-bottom:8px;margin-bottom:4px}
.ghead h2{margin:0;font-size:1.3rem}
.gcount{font-size:.95rem;margin-left:4px}
.gsub{margin:4px 0 0;font-size:.85rem;color:var(--muted)}
.gsub a{color:var(--muted)}
.sgh{font:var(--label);margin:18px 0 2px;color:var(--muted)}
.replist{list-style:none;margin:0;padding:0}
.replist li.rep{padding:12px 0;border-bottom:1px solid var(--line);margin:0}
.rep-badges{display:flex;flex-wrap:wrap;gap:6px;margin-top:6px}
.rep-badges .badge{margin:0;white-space:normal;max-width:100%}
a.badge.ref{color:var(--accent);background:var(--accent-soft);border-color:var(--accent-line)}
.rep-verdict{margin:6px 0 0;font-size:.92rem;color:var(--fg-soft);max-width:78ch;overflow-wrap:anywhere}
.rep-verdict mjx-container{max-width:100%;overflow-x:auto}
.rep-links{overflow-wrap:anywhere;min-width:0}
.rep-links a{color:inherit}
.report-meta{overflow-wrap:anywhere}
.ref-callout{display:flex;flex-wrap:wrap;align-items:center;gap:6px 10px;margin:14px 0 0;padding:10px 14px;
 border:1px solid var(--accent-line);border-radius:var(--radius-sm);background:var(--accent-soft)}
.ref-callout .ref-k{font:var(--label);color:var(--accent)}
.ref-callout a{font-weight:600}
.ref-callout .muted{font-size:.85rem;flex-basis:100%}
.ref-callout .badge{margin:0}
details.contents{margin:14px 0 0;border:1px solid var(--line);border-radius:var(--radius-sm);background:var(--bg-elev);padding:8px 12px}
details.contents>summary{font-size:.9rem}
details.contents[open]>summary{margin-bottom:8px}
@media (max-width:700px){
.rfilters{position:static}
.stat b{font-size:1.35rem}
.gtoc a{font-size:.8rem;padding:2px 9px}
details.contents .toc{display:block}
details.contents .toc a{display:block;border:0;border-radius:0;background:none;padding:5px 0;
 border-top:1px solid var(--line);font-size:.88rem}
.ref-callout{padding:8px 12px}
}
"""

HEAD_EXTRA = f"<style>{PAGE_CSS}</style>"


# ---------------------------------------------------------------- repository links

#: The public repository; a report's source is linked there, never as a local path.
REPO_BLOB = "https://github.com/drdebmath/mm-lean/blob/main/"


def repo_link(path, label=None):
    """A link to a file of the public repository (a leading `Lean/` is dropped)."""
    path = re.sub(r"^(?:\./)?(?:Lean/)+", "", path.strip())
    return f"<a href=\"{REPO_BLOB}{esc(path)}\">{esc(label or path)}</a>"


# ---------------------------------------------------------------- grouping and status

#: Process notes (plans, designs, audits, queues, dated notes), by slug: `sitelib.INTERNAL_SLUG_RE`,
#: the rule `publish.py` applies to the pages (INTERNAL_REPORT_RE).  They go into the last group,
#: "Working notes", which the public copy leaves out.
from sitelib import INTERNAL_SLUG_RE  # noqa: E402

FORMAL = "formalisation"
NOTES = "working-notes"

#: The survey family of a report that neither the curated list nor NEW-RESULTS.md places,
#: by the prefix of its slug (first match wins).
FAMILY_PREFIX = [
    ("tree-dispersion-", "dispersion"), ("dispersion-", "dispersion"), ("italiano2022-", "dispersion"),
    ("amoebot-", "leader-election-amoebots"),
    ("bhs-", "black-hole-search"), ("black-hole-", "black-hole-search"),
    ("dobrev-", "black-hole-search"),
    ("cicerone2025-", "gathering-oblivious-graphs"), ("gatherring-", "gathering-oblivious-graphs"),
    ("navarra2025-", "gathering-oblivious-graphs"),
    ("collision-free-", "collision-free-exploration"),
    ("datta2013-", "oblivious-exploration"), ("ring-exclusive-", "oblivious-exploration"),
    ("ring-odd-", "oblivious-exploration"), ("ring-probabilistic-", "oblivious-exploration"),
    ("human-proof", "oblivious-exploration"),
    ("disk-", "evacuation"), ("evacuation-", "evacuation"), ("triangle-", "evacuation"),
    ("near-majority-", "evacuation"),
    ("dynamic-ring-", "dynamic-exploration"),
    ("gathering-", "gathering"), ("rendezvous-", "gathering"), ("plane-unit-distance", "gathering"),
    ("grid-", "exploration-luminous"), ("torus-", "exploration-luminous"),
    ("crash-", "exploration-luminous"), ("ring-async-stop-", "exploration-luminous"),
    ("ring-one-colour-", "exploration-luminous"), ("ring-starts", "exploration-luminous"),
    ("ring-ssync-", "exploration-luminous"), ("luminous-", "exploration-luminous"),
    ("ring-deployment-", "ring-deployment"),
    ("linear-search", "linear-search"), ("moving-target", "moving-target-search"),
    ("patrolling-", "patrolling"),
    ("uniform-deployment-", "uniform-deployment-graphs"),
    ("trees-", "exploration"), ("tree-", "exploration"), ("silent-tree", "exploration"),
    ("exploration-", "exploration"),
    ("k-async-", "convergence"), ("mutual-visibility", "mutual-visibility"),
    ("search-commok", FORMAL), ("g7-", FORMAL), ("plane-", FORMAL), ("unreachable-", FORMAL),
]

#: The status of the reports that neither the curated list nor NEW-RESULTS.md gives, read
#: from the status line or Section 0 of each report: slug -> (label, badge class).
STATUS_NOTES = {
    "bhs-goal-repair": ("Model repair, completed: a survivor must stop with a covering walk", ""),
    "bhs-ignorance-repair": ("Published protocol found defective; the repaired protocol is proved in Lean", "proved"),
    "bhs-time-lower-bound": ("Proved in Lean, for each degree class", "proved"),
    "black-hole-map-log-moves": ("Upper bound of O(n log n) moves proved in Lean", "proved"),
    "cicerone2025-hypercube-findings": ("Note to the authors", ""),
    "datta2013-dense-in-large": ("Proof on paper, since checked in Lean", "proved"),
    "datta2013-local-notes": ("Reading notes", ""),
    "disk-sender-receiver-row": ("Evacuation in time π + 2 proved in Lean", "proved"),
    "disk-sender-speed": ("Speed bound proved in Lean; the time bound is in a later report", "proved"),
    "dispersion-dynamics": ("Progress note", ""),
    "dispersion-linear-time-blocker": ("Superseded: the O(k)-round bounds are now proved in Lean", "withdrawn"),
    "dispersion-next-rows": ("Progress note", ""),
    "dobrev-partition-lemma": ("Proved, in Lean", "proved"),
    "evacuation-remaining-rows": ("Progress log", ""),
    "evacuation-restored-rows": ("Several bounds proved in Lean, others not attempted", "partial"),
    "g7-real-parameters": ("Model repair, completed: real parameters in the search problems", ""),
    "gathering-fcom-alg2": ("Proved in Lean: six colours suffice with rigid moves", "proved"),
    "gathering-fcom-alg5": ("Proved in Lean: three colours suffice", "proved"),
    "gathering-fcom-row41": ("Proved in Lean: two colours do not suffice", "proved"),
    "gathering-fcom-sequential-one-lower": ("Proved in Lean: one colour does not suffice", "proved"),
    "gathering-fcom-sequential-two": ("Proved in Lean: two colours suffice", "proved"),
    "gathering-lights-async": ("Nine colours proved in Lean; three colours only for three robots", "partial"),
    "gatherring-lemma-v1": ("Partly proved; the claim as worded is false", "partial"),
    "grid-terminating-two-one-colour": ("Proved, in Lean", "proved"),
    "grid-two-chirality-port": ("Proved in Lean: two robots with three colours explore and stop", "proved"),
    "grid-two-colour-chirality-lower": ("Published bound refuted on paper; the Lean proof is in a later report", "proved"),
    "grid-two-colour-literature": ("Literature check", ""),
    "italiano2022-directed-findings": ("Note to the authors", ""),
    "linear-search-rows": ("Progress log", ""),
    "moving-target-strategies": ("Most strategies proved in Lean; some bounds are not proved", "partial"),
    "navarra2025-findings": ("Note to the authors", ""),
    "navarra2025-five-ring-k4": ("Note to the authors", ""),
    "near-majority-line-crash": ("Proved in Lean: ratio 7.438 for three robots, one crash", "proved"),
    "patrolling-rows": ("Progress log", ""),
    "plane-fcom-keep-terminate": ("Model repair, completed: a robot may keep its colour and terminate", ""),
    "plane-unit-distance-fix": ("Model repair, completed: a fixed unit of distance", ""),
    "ring-async-stop-general-proof": ("Proved in Lean, for every number of robots", "proved"),
    "ring-async-stop-k4-proof": ("Proved in Lean, for four robots", "proved"),
    "ring-async-stop-one-colour": ("Superseded: the gap is closed by the general proof", "withdrawn"),
    "ring-async-stop-search-results": ("Computer search: four robots ruled out, since proved in Lean", "proved"),
    "ring-one-colour-literature": ("Literature check", ""),
    "search-commok-repair": ("Model repair, completed: the communication condition", ""),
    "tree-silent-count-blind-adversary": ("Proved in Lean, for count-blind programs", "proved"),
    "triangle-lemma33-repair": ("Repair of a published lemma, since checked in Lean", "proved"),
    "triangle-two-f2f-lower-port": ("Proved in Lean: the lower bound 1 + 2/√3", "proved"),
    "uniform-deployment-move-certificate": ("Proved in Lean: O(kn) moves, for at least two agents", "proved"),
    "uniform-deployment-move-lower": ("Proved in Lean: Ω(kn) moves, for teams in a stated range", "proved"),
}

#: Families with many reports are split by the network they explore: family -> [(slug
#: prefixes, heading)]; the last entry, with no prefix, takes the rest.
SUBGROUPS = {
    "exploration-luminous": [(("torus-",), "Torus"), (("grid-",), "Grid"),
                             (("crash-",), "Ring, with crash faults"), ((), "Ring")],
}

#: The order of the survey's areas, for the order of the groups.
AREA_ORDER = ["exploration", "pattern-formation", "symmetry-breaking", "search-evacuation",
              "programmable-matter", "agent-computing"]


def _survey_problems():
    """problem id -> (name, area), from the survey's data (empty if it is not there)."""
    out = {}
    base = os.path.join(ATLAS, "problems")
    if not os.path.isdir(base):
        return out
    for area in sorted(os.listdir(base)):
        d = os.path.join(base, area)
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if f.endswith(".json"):
                try:
                    with open(os.path.join(d, f), encoding="utf-8") as fh:
                        p = json.load(fh)
                    out[p.get("id", f[:-5])] = (p.get("name") or f[:-5], area)
                except (OSError, ValueError):
                    pass
    return out


PROBLEMS = _survey_problems()


def family_of(slug, family):
    """The group of a report: its working-notes status first, then its family."""
    if INTERNAL_SLUG_RE.match(slug):
        return NOTES
    if family:
        return family
    for prefix, fam in FAMILY_PREFIX:
        if slug.startswith(prefix):
            return fam
    return "other"


def group_name(fam):
    if fam == NOTES:
        return "Working notes"
    if fam == FORMAL:
        return "The formalisation: model and generator repairs"
    if fam == "other":
        return "Other reports"
    return PROBLEMS.get(fam, (fam, ""))[0]


def group_key(fam, size):
    if fam == NOTES:
        return (3, 0, "")
    if fam in (FORMAL, "other"):
        return (2, 0 if fam == FORMAL else 1, fam)
    area = PROBLEMS.get(fam, ("", ""))[1]
    rank = AREA_ORDER.index(area) if area in AREA_ORDER else len(AREA_ORDER)
    return (1, rank, -size, fam)


def read(slug):
    with open(os.path.join(PROOF, slug + ".md"), encoding="utf-8") as f:
        return f.read()


def title_html(t):
    """Render a report title with its inline code and mathematics."""
    return mdi(t)


def plain_title(t):
    return t.replace("`", "")


def first_title(slug):
    text = read(slug)
    return re.sub(r"^#\s*", "", text.split("\n")[0]).strip() or slug


def toc(text):
    """The table of contents of a report: a collapsible list, open on wide screens."""
    items = md.sections(text)
    if not items:
        return ""
    n = len(items)
    return ("<details class=\"contents\" open><summary>Contents "
            f"<span class=\"n\">{n} section{'s' if n != 1 else ''}</span></summary>"
            "<nav class=\"toc\" aria-label=\"Contents\">"
            + "".join(f"<a href=\"#{i}\">{title_html(t)}</a>" for i, t in items)
            + "</nav></details>"
            "<script>(function(){var d=document.currentScript.previousElementSibling;"
            "if(window.matchMedia&&window.matchMedia('(max-width:700px)').matches)"
            "d.removeAttribute('open');})();</script>")


#: The buckets of the status filter of the index: (key, label).
BUCKETS = (("proved", "Solved or proved"), ("partial", "Partly solved or open"),
           ("withdrawn", "Withdrawn or superseded"), ("other", "Notes and parts of proofs"))


def bucket_of(cls):
    if cls == "open":
        return "partial"
    return cls or "other"


_LEAN_STATUS = None


def lean_status():
    """slug -> "FORMALISED" or "PARTLY", from the `lean` column of NEW-RESULTS.md."""
    global _LEAN_STATUS
    if _LEAN_STATUS is not None:
        return _LEAN_STATUS
    path = os.path.join(LEAN, "verify", "survey", "NEW-RESULTS.md")
    out = {}
    if os.path.isfile(path):
        for line in open(path, encoding="utf-8"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) >= 5:
                m = re.match(r"`proof/([\w.-]+)\.md`", cells[2])
                if m and cells[4] in ("FORMALISED", "PARTLY"):
                    out[m.group(1)] = cells[4]
    for slug in LEAN_OF:
        out.setdefault(slug, "FORMALISED")
    _LEAN_STATUS = out
    return out


def status_label(slug, status):
    """(label, badge class) of a report."""
    if slug in STATUS_NOTES and status == "see the report":
        return STATUS_NOTES[slug]
    if status == "see the report":
        if INTERNAL_SLUG_RE.match(slug):
            return ("Working note", "")
        return ("Status in the report", "")
    label = normalise_status(status)
    if label.lower().startswith("withdrawn"):
        return (label, "withdrawn")
    return (label, status_class(label))


def _survey_link(problem, variant):
    if not problem or problem in (FORMAL, NOTES, "other"):
        return ""
    return (f"<a href=\"{problem_link(problem, variant)}\">{esc(problem)}"
            + (f"/{esc(variant)}" if variant else "") + "</a>")


def report_page(slug, title, lead, problem, variant, status, review=None, lean=None):
    text = read(slug)
    _, body = md.convert(text)
    label, cls = status_label(slug, status)
    fam = family_of(slug, problem)
    meta = []
    survey = _survey_link(problem or (fam if fam in PROBLEMS else ""), variant)
    if survey:
        meta.append(f"survey: {survey}")
    meta.append(repo_link(f"proof/{slug}.md", "source"))
    if lean:
        meta.append("Lean: " + repo_link(lean))
    if slug in LEAN_PAGE:
        meta.append(f"<a href=\"{LEAN_PAGE[slug]}\">the proof, in Lean</a>")
    referee = ""
    if review:
        referee = ("<p class=\"ref-callout\"><span class=\"ref-k\">Refereed</span>"
                   f"<a href=\"report-{review}.html\">Read the referee report</a>"
                   f"<span class=\"muted\">{title_html(first_title(review))}</span></p>")
    group = group_name(fam)
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span>"
         f"<a href=\"reports.html\">Reports</a><span>/</span>"
         f"<a href=\"reports.html#g-{esc(fam)}\">{esc(group)}</a><span>/</span>"
         f"<span>{title_html(title)}</span></nav>",
         "<header class=\"rep-head\">",
         "<div class=\"eyebrow\">Mobility Matters · report</div>",
         f"<h1>{title_html(title)}</h1>",
         f"<p class=\"lede\">{mdi(lead)}</p>" if lead else "",
         "<div class=\"row\">",
         f"<span class=\"badge {cls}\">{mdi(label)}</span>",
         lean_badge(lean_status().get(slug, "")),
         f"<span class=\"muted rep-links\">{' · '.join(meta)}</span>",
         "</div>",
         referee,
         toc(text),
         "</header>",
         "<section id=\"report\"><div class=\"prose\">",
         body,
         "</div></section>",
         "<p class=\"muted\"><a href=\"reports.html\">← All reports</a> · "
         + (f"<a href=\"report-{review}.html\">referee report</a> · " if review else "")
         + f"<a href=\"{SURVEY}\">Mobility Matters survey</a> · "
         + repo_link(f"proof/{slug}.md", "source") + "</p>"]
    return layout.page(plain_title(title), "\n".join(x for x in b if x), head_extra=HEAD_EXTRA,
                       active="reports")


def review_page(slug, parent=None, parent_title=None, parent_status=None):
    text = read(slug)
    title = first_title(slug)
    _, body = md.convert(text)
    back = ""
    if parent:
        badge = ""
        if parent_status:
            label, cls = parent_status
            badge = f"<span class=\"badge {cls}\">{mdi(label)}</span>"
        back = ("<p class=\"ref-callout\"><span class=\"ref-k\">Referee report on</span>"
                f"<a href=\"report-{parent}.html\">{title_html(parent_title or parent)}</a>{badge}</p>")
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span>"
         f"<a href=\"reports.html\">Reports</a><span>/</span>"
         + (f"<a href=\"report-{parent}.html\">{title_html(parent_title or parent)}</a><span>/</span>"
            if parent else "")
         + "<span>Referee report</span></nav>",
         "<header class=\"rep-head\">",
         "<div class=\"eyebrow\">Mobility Matters · referee report</div>",
         f"<h1>{title_html(title)}</h1>",
         back,
         "<div class=\"row\"><span class=\"muted rep-links\">"
         + repo_link(f"proof/{slug}.md", "source") + "</span></div>",
         toc(text),
         "</header>",
         "<section id=\"report\"><div class=\"prose\">", body, "</div></section>",
         "<p class=\"muted\"><a href=\"reports.html\">← All reports</a> · "
         + (f"<a href=\"report-{parent}.html\">← the report</a> · " if parent else "")
         + repo_link(f"proof/{slug}.md", "source") + "</p>"]
    return layout.page(plain_title(title), "\n".join(x for x in b if x), head_extra=HEAD_EXTRA,
                       active="reports")


def _entry(slug, title, problem, variant, verdict, status, review, lean):
    label, cls = status_label(slug, status)
    badges = [f"<span class=\"badge {cls}\">{mdi(label)}</span>"]
    if lean:
        badges.append(lean_badge(lean))
    if review:
        badges.append(f"<a class=\"badge ref\" href=\"report-{review}.html\">Referee report</a>")
    meta = []
    survey = _survey_link(problem, variant)
    if survey:
        meta.append(f"survey: {survey}")
    meta.append(repo_link(f"proof/{slug}.md", "source"))
    text = " ".join([title, verdict or "", label, problem or "", slug]).lower()
    return (f"<li class=\"rep\" data-status=\"{bucket_of(cls)}\" data-lean=\"{'yes' if lean else 'no'}\" "
            f"data-text=\"{esc(text)}\"><a class=\"report-title\" href=\"report-{slug}.html\">{title_html(title)}</a>"
            f"<div class=\"rep-badges\">{''.join(badges)}</div>"
            + (f"<p class=\"rep-verdict\">{mdi(verdict)}</p>" if verdict else "")
            + f"<span class=\"report-meta\">{' · '.join(meta)}</span></li>")


def index_page(entries):
    """entries: (slug, title, problem, variant, verdict, status, review) in display order."""
    leans = lean_status()
    groups = {}
    for e in entries:
        groups.setdefault(family_of(e[0], e[2]), []).append(e)
    order = sorted(groups, key=lambda f: group_key(f, len(groups[f])))
    public = [e for f in order if f != NOTES for e in groups[f]]
    counts = {}
    for e in public:
        k = bucket_of(status_label(e[0], e[5])[1])
        counts[k] = counts.get(k, 0) + 1
    n_lean = sum(1 for e in public if leans.get(e[0]))
    n_ref = sum(1 for e in public if e[6])
    chips = [f"<button type=\"button\" class=\"chip\" data-f=\"status\" data-v=\"\" aria-pressed=\"true\">"
             f"All</button>"]
    for key, label in BUCKETS:
        if counts.get(key):
            chips.append(f"<button type=\"button\" class=\"chip\" data-f=\"status\" data-v=\"{key}\" "
                         f"aria-pressed=\"false\">{esc(label)}</button>")
    chips.append("<button type=\"button\" class=\"chip\" data-f=\"lean\" data-v=\"yes\" "
                 "aria-pressed=\"false\">With Lean</button>")
    chips.append("<button type=\"button\" class=\"chip\" data-f=\"ref\" data-v=\"yes\" "
                 "aria-pressed=\"false\">Refereed</button>")
    toc_links, sections = [], []
    for fam in order:
        items = groups[fam]
        internal = " data-internal=\"working-notes\"" if fam == NOTES else ""
        name = group_name(fam)
        toc_links.append(f"<a href=\"#g-{esc(fam)}\"{internal}>{esc(name)} "
                         f"<span class=\"n\">{len(items)}</span></a>")
        sub = ""
        if fam in PROBLEMS:
            sub = (f"<p class=\"gsub\">Survey problem <a href=\"{problem_link(fam)}\">{esc(fam)}</a>"
                   f" · {esc(PROBLEMS[fam][1].replace('-', ' '))}</p>")
        elif fam == NOTES:
            sub = ("<p class=\"gsub\">Plans, designs, audits, queues and dated session notes of the "
                   "formalisation. Kept in the repository; not research results.</p>")
        elif fam == FORMAL:
            sub = ("<p class=\"gsub\">Repairs of the generated models and of the assembler that "
                   "span several survey families.</p>")
        if fam in SUBGROUPS:
            parts = []
            rest = list(items)
            for prefixes, heading in SUBGROUPS[fam]:
                mine = [e for e in rest if not prefixes or e[0].startswith(prefixes)]
                rest = [e for e in rest if e not in mine]
                if mine:
                    parts.append(f"<div class=\"sg\"><h3 class=\"sgh\">{esc(heading)}</h3>"
                                 "<ul class=\"replist\">"
                                 + "".join(_entry(*e, leans.get(e[0], "")) for e in mine)
                                 + "</ul></div>")
            inner = "".join(parts)
        else:
            inner = ("<ul class=\"replist\">"
                     + "".join(_entry(*e, leans.get(e[0], "")) for e in items) + "</ul>")
        sections.append(
            f"<section class=\"rgroup\" id=\"g-{esc(fam)}\"{internal}>"
            f"<header class=\"ghead\"><h2>{esc(name)} <span class=\"gcount\">{len(items)}</span></h2>"
            f"{sub}</header>{inner}</section>")
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span>"
         "<span>Reports</span></nav>",
         "<header>",
         "<div class=\"eyebrow\">Mobility Matters · reports</div>",
         "<h1>The reports</h1>",
         "<p class=\"lede\">The survey lists open problems. These reports answer them: each one "
         "states the model, checks the literature, and gives a proof or a precise status. They are "
         "grouped by the survey problem they address; a refereed report links to its referee "
         "report, written by a second agent.</p>",
         "<div class=\"stats\">"
         f"<div class=\"stat tone-accent\"><b>{len(public)}</b><span>reports</span></div>"
         f"<div class=\"stat tone-proved\"><b>{counts.get('proved', 0)}</b><span>solved or proved</span></div>"
         f"<div class=\"stat tone-partial\"><b>{counts.get('partial', 0)}</b><span>partly solved or open</span></div>"
         f"<div class=\"stat tone-lean\"><b>{n_lean}</b><span>with a Lean formalisation</span></div>"
         f"<div class=\"stat\"><b>{n_ref}</b><span>with a referee report</span></div>"
         "</div>",
         "</header>",
         "<details class=\"gtoc-d\" id=\"groups\" open><summary>Survey problems "
         f"<span class=\"n\">{len([f for f in order if f != NOTES])} groups</span></summary>"
         "<nav class=\"gtoc\" aria-label=\"Survey problems\">" + "".join(toc_links) + "</nav></details>"
         "<script>(function(){var d=document.currentScript.previousElementSibling;"
         "if(window.matchMedia&&window.matchMedia('(max-width:700px)').matches)"
         "d.removeAttribute('open');})();</script>",
         "<div class=\"filters rfilters\" role=\"search\">"
         "<label class=\"visually-hidden\" for=\"rq\">Filter the reports</label>"
         "<input id=\"rq\" type=\"search\" placeholder=\"Filter by title, answer or status\">"
         f"<div class=\"chips\" role=\"group\" aria-label=\"Status\">{''.join(chips)}</div>"
         f"<span class=\"filter-count\" id=\"rc\" aria-live=\"polite\"></span></div>",
         "<p class=\"muted\" id=\"rnone\" hidden>No report matches these filters.</p>",
         *sections,
         "<p class=\"muted\"><a href=\"index.html\">← Home</a> · "
         f"<a href=\"{SURVEY}\">Mobility Matters survey</a></p>"]
    b.append("""<script>
(function(){
var q=document.getElementById('rq'),c=document.getElementById('rc'),none=document.getElementById('rnone'),
    groups=[].slice.call(document.querySelectorAll('.rgroup')),
    chips=[].slice.call(document.querySelectorAll('.rfilters .chip')),st='',lean=false,ref=false;
function tocOf(g){return document.querySelector('.gtoc a[href="#'+g.id+'"]');}
// a group with no entry (the working notes on the public copy) is not shown at all
groups=groups.filter(function(g){if(g.querySelector('li.rep'))return true;
  g.hidden=true;var t=tocOf(g);if(t)t.hidden=true;return false;});
function run(){var w=q.value.trim().toLowerCase().split(/\\s+/).filter(Boolean),n=0;
groups.forEach(function(g){var k=0;[].slice.call(g.querySelectorAll('li.rep')).forEach(function(r){
var t=r.getAttribute('data-text');
var ok=(!st||r.getAttribute('data-status')===st)&&(!lean||r.getAttribute('data-lean')==='yes')
&&(!ref||!!r.querySelector('a.ref'))&&w.every(function(x){return t.indexOf(x)>=0;});
r.hidden=!ok;if(ok)k++;});
[].slice.call(g.querySelectorAll('.sg')).forEach(function(d){
d.hidden=!d.querySelector('li.rep:not([hidden])');});
g.hidden=k===0;g.querySelector('.gcount').textContent=k;var t=tocOf(g);
if(t){t.hidden=k===0;t.querySelector('.n').textContent=k;}n+=k;});
c.textContent=n+(n===1?' report':' reports');none.hidden=n>0;}
chips.forEach(function(b){b.addEventListener('click',function(){var f=b.getAttribute('data-f');
if(f==='lean'){lean=!lean;b.setAttribute('aria-pressed',lean);}
else if(f==='ref'){ref=!ref;b.setAttribute('aria-pressed',ref);}
else{st=b.getAttribute('data-v');chips.forEach(function(x){if(x.getAttribute('data-f')==='status')
x.setAttribute('aria-pressed',x===b);});}run();});});
q.addEventListener('input',run);run();
})();
</script>""")
    return layout.page("Reports", "\n".join(b), head_extra=HEAD_EXTRA, active="reports")


def _results_rows():
    """The rows of verify/survey/NEW-RESULTS.md, by the report they point to:
    slug -> (verdict, family, status)."""
    path = os.path.join(LEAN, "verify", "survey", "NEW-RESULTS.md")
    rows = {}
    if not os.path.isfile(path):
        return rows
    for line in open(path, encoding="utf-8"):
        m = re.match(r"\|\s*(.+?)\s*\|\s*([\w-]+)\s*\|\s*`proof/([\w.-]+)\.md`\s*\|\s*([^|]*?)\s*\|",
                     line)
        if m:
            verdict, family, slug, status = m.groups()
            verdict = re.sub(r"\s+—\s+(not refereed|under refereeing|refereed[^|]*)$", "", verdict)
            rows[slug] = (verdict, family, status or "see the report")
    return rows


def _discover():
    """Every report in proof/ that the curated list does not cover (reviews excluded), and
    every referee report whose parent exists.  The reports with a row in NEW-RESULTS.md come
    first, then the others by slug."""
    known = {r[0] for r in REPORTS}
    rows = _results_rows()
    extra = []
    for name in sorted(os.listdir(PROOF)):
        if not name.endswith(".md") or name.endswith("-review.md"):
            continue
        slug = name[:-3]
        if slug in known:
            continue
        title = first_title(slug)
        verdict, family, status = rows.get(slug, ("", "", "see the report"))
        extra.append((slug, title, family, None, verdict, status))
    extra.sort(key=lambda e: (e[0] not in rows, e[0]))
    reviews = list(REVIEWS)
    have = {r for r, _ in reviews}
    parents = known | {e[0] for e in extra}
    for name in sorted(os.listdir(PROOF)):
        if name.endswith("-review.md"):
            slug = name[:-3]
            parent = slug[:-len("-review")]
            if slug not in have and parent in parents:
                reviews.append((slug, parent))
    return extra, reviews


def main():
    extra, reviews = _discover()
    REPORTS.extend(extra)
    REVIEWS[:] = reviews
    review_of = {p: r for r, p in REVIEWS}
    titles = {r[0]: r[1] for r in REPORTS}
    statuses = {r[0]: status_label(r[0], r[5]) for r in REPORTS}
    entries = []
    # A report page is rendered again only when its report (or its referee report), its line in
    # the lists above or the shared data changed (pagecache.py).
    import pagecache
    cache = pagecache.PageCache("build_reports", shared=[PROBLEMS, lean_status()])
    for slug, title, problem, variant, verdict, status in REPORTS:
        review = review_of.get(slug)
        entries.append((slug, title, problem, variant, verdict, status, review))
        out = os.path.join(HERE, f"report-{slug}.html")
        args = (slug, title, verdict, problem, variant, status, review, LEAN_OF.get(slug))
        cache.page(out, ["report", args], lambda: report_page(*args))
        print("wrote", os.path.relpath(out, HERE))
    for slug, parent in REVIEWS:
        out = os.path.join(HERE, f"report-{slug}.html")
        args = (slug, parent, titles.get(parent), statuses.get(parent))
        cache.page(out, ["review", args], lambda: review_page(*args))
        print("wrote", os.path.relpath(out, HERE))
    cache.save()
    out = os.path.join(HERE, "reports.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(index_page(entries))
    print("wrote", os.path.relpath(out, HERE))


if __name__ == "__main__":
    main()
