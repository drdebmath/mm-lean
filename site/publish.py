#!/usr/bin/env python3
"""Make the public copy of the site, ready for GitHub Pages.

    python3 site/publish.py            # writes Lean/public/
    python3 site/publish.py --serve    # and serves it on http://localhost:8771/mm-lean/

The pages in ``site/`` are the working site (served on :8770 for the project).  This script
copies the pages and assets into ``public/`` and, on the way:

* leaves out the build scripts, their sources and caches, and a few internal pages;
* removes the paths of the local machine (``/Users/...``), mentions of the private paper
  folder, and links to the private hub (Tailscale), and links repository paths to GitHub;
* adds to every page a description, a "why this page" line, a canonical URL, Open Graph
  and Twitter tags, JSON-LD and a favicon;
* keeps the shared layout's KaTeX assets and strips redundant whitespace;
* writes ``robots.txt``, ``sitemap.xml``, ``llms.txt``, ``llms-full.txt``, ``404.html``,
  ``favicon.svg`` and ``.nojekyll``;
* checks the result: no broken internal link, no local path, no private host.  It exits
  with status 1 if a check fails.

Standard library only, so that the GitHub Actions workflow can run it as is.
"""
from __future__ import annotations

import datetime
import html
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(HERE)
OUT = os.path.join(REPO_DIR, "public")

SITE_NAME = "Mobility Matters in Lean"
BASE = "https://debasishpattanayak.com/mm-lean/"       # GitHub Pages of drdebmath/mm-lean (custom domain)
REPO = "https://github.com/drdebmath/mm-lean"
SURVEY = "https://debasishpattanayak.com/mobility-matters/"
TODAY = datetime.date.today().isoformat()
AUTHOR = {"@type": "Person", "name": "Debasish Pattanayak"}
LICENSE_TEXT = "https://creativecommons.org/licenses/by/4.0/"   # text; the code is MIT

SITE_SUMMARY = (
    "A Lean 4 formalisation of the survey Mobility Matters on mobile robots, mobile agents and "
    "programmable matter: the survey's models, assumptions and claims stated in Lean, the proofs "
    "that are machine-checked, and research reports, each with a referee report, on the survey's "
    "open problems.")

# Pages that are internal planning notes (agent quotas, lane assignments): not published.
EXCLUDE_PAGES = {
    "template.html",                       # an unlinked copy of proof.html
    "contributing.html",                   # the private hub's task workflow
    "report-replan-2026-11-06.html",
    "report-replan-2026-11-10.html",
}
# Reports that are process notes rather than research (plans, designs, audits, queues,
# prototypes, progress logs, dated working notes, the assumption-split engineering notes, the
# hub audit), with their referee reports: kept in the repository, not on the public site.
sys.path.insert(0, HERE)
from sitelib import INTERNAL_REPORT_RE  # noqa: E402  (one rule, shared with build_reports)
ASSET_EXT = {".css", ".js", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".ico", ".woff2", ".pdf",
             ".wasm", ".bin"}
SKIP_DIRS = {"__pycache__", "explainers_src", "results_src", "deps_src"}

# --------------------------------------------------------------------------- descriptions

#: Hand-written (description, why this page) for the main pages.
CURATED = {
    "graph/index.html": (
        "The dependency graph of the Lean library: every theorem joined to the theorems its proof "
        "uses, and every Lean file to the files it imports, in an interactive viewer.",
        "It shows what each result rests on and what rests on it, so you can see how far a "
        "change or an error would reach and which parts of the library depend on each other."),
    "changes.html": (
        "What changed in Mobility Matters in Lean, by date: the pieces of work that entered the "
        "Lean library, with what each one proves and the problem family it belongs to.",
        "It lets a returning reader see what is new since a given date, and gives a citation of "
        "the library a history to refer to."),
    "search.html": (
        "Search Mobility Matters in Lean: the pages, the survey's entries and the Lean "
        "declarations of the site, by word or by part of a Lean name.",
        "It finds a result, a report or a Lean declaration from a few words, without knowing "
        "which section of the site holds it."),
    "cite.html": (
        "How to cite Mobility Matters in Lean: the reference text and BibTeX for the library and "
        "for the survey it formalises, and its licence (text CC BY 4.0, code MIT).",
        "Use it when you cite the library or reuse its text or code: it gives the exact reference, "
        "the BibTeX entries and the terms of reuse."),
    "acknowledgements.html": (
        "Who made Mobility Matters in Lean: the author, the people who contributed AI tokens "
        "to it, the use of AI agents, and the papers and software it builds on.",
        "It credits the author and the token contributors and says how AI agents were used, so "
        "that readers know who did what and what the Lean kernel checks."),
    "index.html": (
        "Mobility Matters in Lean: the survey's models of mobile robots, agents and programmable "
        "matter stated in Lean 4, what is machine-checked, and research reports on its open problems.",
        "Start here: it shows where the formalisation stands, the newest results, and the way into "
        "the results, the reports, the Lean files and the assumptions."),
    "results/index.html": (
        "The results of the Mobility Matters survey, family by family: how many of each family's "
        "results are proved in Lean, with a page per family and the written-up results.",
        "Use it to find a family's results, their Lean status, and the results written up with "
        "their final theorem and proof."),
    "reports.html": (
        "Research reports answering open problems of the Mobility Matters survey: the model, the "
        "literature, a proof or precise status, computer checks, and a referee report for each.",
        "It is the list of new mathematics on the site: every answer to an open problem, with its "
        "status and its referee report, filterable by family and by Lean status."),
    "lean.html": (
        "The Lean 4 formalisations of the research reports: each file, the report it formalises, its "
        "main theorem and the axioms it uses, all checked by the Lean kernel.",
        "Read it to see which results do not rest on prose alone: these theorems are machine-checked."),
    "assumptions/index.html": (
        "Index of the assumptions of the Mobility Matters survey (scheduler, visibility, lights, "
        "chirality, faults, knowledge, …), each with its definition and its Lean form.",
        "Results on mobile robots differ mostly in their assumptions; this index pins each one down "
        "so results stated under different models can be compared."),
    "examples/index.html": (
        "One worked Lean example per assumption of the survey: the assumption, a problem that uses "
        "it, a small Lean file, and what Lean prints when it runs.",
        "The quickest way to see an assumption at work in Lean, with real output, before reading the "
        "library itself."),
    "progress.html": (
        "Progress of the formalisation of the Mobility Matters survey, model by model: how many of "
        "the generated claims are proved, vacuous or only stated.",
        "It measures how much of the survey is machine-checked today and what is left."),
    "lean-intro.html": (
        "How the survey's assumptions, problems and models become Lean code, explained from zero; "
        "no prior knowledge of Lean is needed.",
        "Read it first if you have never used Lean: it explains how to read every other Lean page."),
    "verification.html": (
        "How the code of the Mobility Matters Lean library was verified: the build, the kernel "
        "checks, the axiom audit and the review of each group of files.",
        "It says what exactly has been checked and how, so you know how much to trust each claim."),
    "library.html": (
        "The design of the Mobility Matters Lean library: each assumption defined once in a common "
        "base, each variant a combination of them, and the migration toward that layout.",
        "For contributors and Lean users: how the library is organised and why."),
    "false-results.html": (
        "Claims from the Mobility Matters survey and its papers that formalisation showed to be "
        "false, kept apart from artefacts of the formal model and from our own retracted claims.",
        "It is the list of errors found by formalising, with the evidence, so that nobody builds on "
        "them."),
    "explainers/index.html": (
        "Guided explanations of established results on mobile robots and agents: the source "
        "statement, its exact scope, and the Lean declarations read from the library.",
        "Read these to understand a proof's idea before the formal details."),
    "proof.html": (
        "Two robots never meet: a complete Lean proof, explained line by line next to the "
        "mathematics, as an introduction to proofs about mobile robots in Lean.",
        "A gentle first example of a full machine-checked impossibility proof."),
}

#: The "why this page" line by kind of page.
WHY_BY_KIND = {
    "review": "A referee's check of the matching report: what was verified, what was corrected and "
              "what is still in doubt. Read it before relying on the result.",
    "report": "It records one piece of research on the survey's open problems or on its "
              "formalisation — the model, the argument and the status — so each claim can be "
              "checked, cited and refereed.",
    "lean": "It shows the Lean 4 statement and proof of one result next to its explanation; the "
            "Lean kernel has checked it, so it does not rest on the prose alone.",
    "assumption": "It pins down exactly what this assumption means, in the survey and in Lean, and "
                  "lists the problems and results that rely on it, so results under different "
                  "models can be compared.",
    "example": "A short Lean file that uses this assumption, with what Lean actually prints, and a "
               "deliberately wrong version that Lean rejects: the quickest way to see the "
               "definition at work.",
    "result": "The survey's result with its final theorem: the proof in prose next to the Lean code "
              "that checks it.",
    "refutation": "It shows exactly which published claim is false and under which model, gives the "
                  "smallest counterexample, and separates what Lean checks from what is argued by hand, "
                  "so that nobody builds on the claim.",
    "explainer": "A walkthrough of one proof, step by step, for readers who want the idea before "
                 "the formal details.",
    "page": "Part of Mobility Matters in Lean, the machine-checked companion to the Mobility "
            "Matters survey.",
}


def kind_of(rel: str) -> str:
    base = os.path.basename(rel)
    if rel.startswith("assumptions/a/"):
        return "assumption"
    if rel.startswith("examples/") and base != "index.html":
        return "example"
    if rel.startswith("results/") and base not in ("index.html", "library-work.html") \
            and not base.startswith("family-"):
        return "result"
    if rel.startswith("explainers/refutation-") or rel == "explainers/grid-two-colours-theorem3.html":
        return "refutation"
    if rel.startswith("explainers/") and base != "index.html":
        return "explainer"
    if base.startswith("report-"):
        return "review" if base.endswith("-review.html") else "report"
    if base.startswith("lean-") or base.endswith("-lean.html"):
        return "lean"
    return "page"


def text_of(fragment: str) -> str:
    t = re.sub(r"<(script|style|svg|pre)\b.*?</\1>", " ", fragment, flags=re.S | re.I)
    t = re.sub(r"<[^>]+>", " ", t)
    t = html.unescape(t)
    t = re.sub(r"\$+([^$]*)\$+", r"\1", t)              # inline TeX: keep the text
    t = re.sub(r"\\(mathrm|mathit|text|operatorname)\{([^}]*)\}", r"\2", t)
    t = t.replace("\\", "").replace("`", "")
    return re.sub(r"\s+", " ", t).strip()


def clip(t: str, n: int = 158) -> str:
    if len(t) <= n:
        return t
    cut = t[:n].rsplit(" ", 1)[0].rstrip(",;:—–- ")
    return cut + "…"


def first_sentence_block(main: str) -> str:
    lm = re.search(r'<p class="lede"[^>]*>(.*?)</p>', main, re.S)
    if lm and len(text_of(lm.group(1))) >= 20 and "→" not in text_of(lm.group(1)):
        return text_of(lm.group(1))
    after_h1 = main.split("</h1>", 1)[1] if "</h1>" in main else main
    for p in re.findall(r"<p\b[^>]*>(.*?)</p>", after_h1, re.S):
        t = text_of(p)
        if (len(t) >= 60 and "→" not in t
                and not t.lower().startswith(("home ›", "survey:", "worked example"))):
            return t
    return ""


def describe(rel: str, doc: str, title: str, h1: str) -> tuple[str, str]:
    if rel in CURATED:
        return CURATED[rel]
    kind = kind_of(rel)
    m = re.search(r"<main\b.*?</main>", doc, re.S)
    lede = first_sentence_block(m.group(0) if m else doc)
    head = h1 or title
    prefix = {
        "review": "Referee report: ",
        "report": "Research report: ",
        "lean": "Lean formalisation: ",
        "assumption": "Assumption: ",
        "example": "Worked Lean example: ",
        "result": "Result: ",
        "explainer": "Explainer: ",
        "refutation": "Refutation: ",
    }.get(kind, "")
    if kind == "assumption":
        crumbs = re.findall(r"<span>([^<]+)</span>", (re.search(r'<nav class="crumbs".*?</nav>', doc, re.S)
                                                       or re.match("", "")).group(0))
        crumbs = [c for c in crumbs if c != "›"]
        if len(crumbs) >= 2:
            head = f"{head} (axis {crumbs[-1]}, {crumbs[-2]})"
    desc = prefix + head.rstrip(".") + ". " + lede if lede else prefix + head
    return clip(desc), WHY_BY_KIND[kind]


# --------------------------------------------------------------------------- cleaning

def tracked_files() -> set[str]:
    try:
        out = subprocess.run(["git", "ls-files"], cwd=REPO_DIR, capture_output=True, text=True,
                             check=True).stdout
        return set(out.split("\n")) - {""}
    except Exception:
        return set()


TRACKED: set[str] = set()


def link_repo_paths(doc: str) -> str:
    """Wrap ``<code>path</code>`` in a GitHub link when the path is a file of the repository."""
    out, last = [], 0
    for m in re.finditer(r"<code>([A-Za-z0-9_./-]+?)(:\d+)?</code>", doc):
        path = m.group(1).lstrip("./")
        if path.startswith("Lean/"):
            path = path[len("Lean/"):]
        if path not in TRACKED:
            continue
        before = doc[:m.start()]
        if before.rfind("<a ") > before.rfind("</a>"):
            continue                                   # already inside a link
        url = f"{REPO}/blob/main/{urllib.parse.quote(path)}"
        if m.group(2):
            url += "#L" + m.group(2)[1:]
        out.append(doc[last:m.start()])
        out.append(f'<a class="repo-link" href="{url}">{m.group(0)}</a>')
        last = m.end()
    out.append(doc[last:])
    return "".join(out)


def clean(doc: str, root: str) -> str:
    # The private hub (Tailscale) is not part of the public site: the contributor guide, the task
    # board and the contributing page are removed; a link to one board task keeps its words.
    doc = re.sub(r'<section class="home-section"[^>]*>\s*<header><h2>Contribute to the library</h2>'
                 r'.*?</section>\s*', "", doc, flags=re.S)
    doc = re.sub(r'<p class="lg-foot">(?:(?!</p>).)*\.ts\.net.*?</p>', "", doc, flags=re.S)
    doc = re.sub(r'<a\b[^>]*href="https://[^"]*\.ts\.net[^"]*/board/task/\d+"[^>]*>(.*?)</a>',
                 r"<span>\1</span>", doc, flags=re.S)
    doc = re.sub(r'<a\b[^>]*href="https://[^"]*\.ts\.net[^"]*"[^>]*>.*?</a>', "", doc, flags=re.S)
    doc = re.sub(r'<a\b[^>]*href="[^"]*contributing\.html"[^>]*>.*?</a>', "", doc, flags=re.S)
    doc = doc.replace(" audit task on the board, not started", " audit tasks not started")
    # The private paper folder.
    doc = re.sub(r"<code>/Users/[^<]*?/MobilityMatters/papers/([^<]+?)\.pdf</code>",
                 r"the paper <em>\1</em> (PDF not distributed)", doc)
    doc = re.sub(r"<code>/Users/[^<]*?/MobilityMatters/papers/?</code>",
                 "a local collection of the papers (not distributed)", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/MobilityMatters/papers/([^\s<\"']+?)\.pdf",
                 r"\1 (paper, not distributed)", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/MobilityMatters/papers/?", "the local paper collection ", doc)
    doc = re.sub(r"<code>(?:\.\./)*MobilityMatters/papers/([^<]+?)\.pdf</code>",
                 r"the paper <em>\1</em> (PDF not distributed)", doc)
    doc = re.sub(r"(?:\.\./)*MobilityMatters/papers/([^\s<\"')]+?)\.pdf", r"\1 (paper, not distributed)", doc)
    doc = re.sub(r"(?:\.\./)*MobilityMatters/papers/?", "the local paper collection", doc)
    # Text links to the hub, e.g. Markdown left in a page: keep the words only.
    doc = re.sub(r"\[([^\]]+)\]\(https://[^)]*\.ts\.net[^)]*\)", r"\1 (private)", doc)
    doc = re.sub(r"https://[A-Za-z0-9.-]+\.ts\.net(:\d+)?[^\s<\"')]*", "(private hub)", doc)
    # The survey data lives in the survey repository.
    doc = re.sub(r"/Users/[^\s<\"']*?/MobilityMatters/data/", "survey data/", doc)
    # The local machine.
    doc = re.sub(r"/Users/[^\s<\"']*?/Research/Lean/\.venv/bin/python3?", "python", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/Research/Lean/\.venv", "the project's Python virtual environment", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/Research/Lean/", "", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/Research/Lean\b", "the repository", doc)
    doc = re.sub(r"/Users/[^\s<\"']*?/Research/MobilityMatters/", "MobilityMatters/", doc)
    doc = re.sub(r"/Users/[A-Za-z0-9_.-]+/", "~/", doc)
    # Rows and links that point at pages left out.
    doc = re.sub(r'<(section|li|a|div|nav)\b[^>]*\bdata-internal\b[^>]*>.*?</\1>\s*', "", doc, flags=re.S)
    if EXCLUDED_ALT:
        # rows (table rows and list items) that point at a page left out are dropped; other
        # links to such a page keep their text
        doc = re.sub(r'<tr\b[^>]*>(?:(?!</tr>).)*href="[^"]*(?:' + EXCLUDED_ALT + r')(?:#[^"]*)?".*?</tr>\s*', "",
                     doc, flags=re.S)
        doc = re.sub(r'<li\b[^>]*>\s*<a\b[^>]*href="[^"]*(?:' + EXCLUDED_ALT + r')(?:#[^"]*)?"(?:(?!</li>).)*</li>\s*', "",
                     doc, flags=re.S)
        doc = re.sub(r'<a\b[^>]*href="[^"]*(?:' + EXCLUDED_ALT + r')(?:#[^"]*)?"[^>]*>(.*?)</a>', r"\1", doc,
                     flags=re.S)
    # github.io addresses redirect to the custom domain; use the final address.
    doc = doc.replace("https://drdebmath.github.io/", "https://debasishpattanayak.com/")
    # The footer names the public source.
    doc = doc.replace(
        "<span>Generated from the repository by <code>site/build_all.py</code></span>",
        f'<span>Source and Lean code: <a href="{REPO}">github.com/drdebmath/mm-lean</a></span>')
    return link_repo_paths(doc)


# --------------------------------------------------------------------------- head and body

FAVICON = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 28 28">'
    '<circle cx="14" cy="14" r="10" fill="none" stroke="#5b6b8c" stroke-width="2"/>'
    '<circle cx="14" cy="4" r="3.4" fill="#c2410c"/><circle cx="22.7" cy="19" r="3.4" fill="#1d4ed8"/>'
    '<circle cx="5.3" cy="19" r="3.4" fill="#15803d"/></svg>')

WHY_CSS = (".page-why{margin:0;padding:2px 0 2px 12px;border-left:2px solid var(--accent,#1d4ed8);"
           "color:var(--muted,#666);font:400 .9rem/1.5 var(--sans,system-ui);max-width:66ch}"
           ".page-why b{font-weight:600;color:var(--fg-soft,inherit)}"
           "main > .page-why{margin:0 0 24px}")


def json_ld(rel: str, url: str, title: str, desc: str, kind: str) -> str:
    site = {"@type": "WebSite", "name": SITE_NAME, "url": BASE}
    if rel == "index.html":
        data = {"@context": "https://schema.org", **site, "description": SITE_SUMMARY,
                "inLanguage": "en", "about": ["mobile robots", "mobile agents",
                                              "programmable matter", "distributed computing",
                                              "Lean 4 formalisation"],
                "isBasedOn": SURVEY, "codeRepository": REPO, "author": AUTHOR,
                "license": LICENSE_TEXT, "copyrightHolder": AUTHOR}
    else:
        typ = {"report": "ScholarlyArticle", "review": "Review", "lean": "TechArticle",
               "result": "ScholarlyArticle", "explainer": "TechArticle",
               "refutation": "ScholarlyArticle"}.get(kind, "WebPage")
        data = {"@context": "https://schema.org", "@type": typ, "headline": title[:110],
                "name": title, "description": desc, "url": url, "inLanguage": "en",
                "dateModified": TODAY, "isPartOf": site, "author": AUTHOR,
                "license": LICENSE_TEXT}
    return ('<script type="application/ld+json">' + json.dumps(data, ensure_ascii=False)
            .replace("</", "<\\/") + "</script>")


def head_tags(rel: str, title: str, desc: str, root: str, kind: str) -> str:
    url = BASE + (rel[:-len("index.html")] if rel.endswith("index.html") else rel)
    e = lambda s: html.escape(s, quote=True)
    otype = "website" if rel == "index.html" else "article"
    return "\n".join([
        f'<meta name="description" content="{e(desc)}">',
        f'<link rel="canonical" href="{e(url)}">',
        f'<link rel="icon" href="{root}favicon.svg" type="image/svg+xml">',
        f'<link rel="alternate" type="text/plain" title="LLM summary" href="{root}llms.txt">',
        f'<meta property="og:site_name" content="{SITE_NAME}">',
        f'<meta property="og:type" content="{otype}">',
        f'<meta property="og:title" content="{e(title)}">',
        f'<meta property="og:description" content="{e(desc)}">',
        f'<meta property="og:url" content="{e(url)}">',
        '<meta name="twitter:card" content="summary">',
        f'<meta name="twitter:title" content="{e(title)}">',
        f'<meta name="twitter:description" content="{e(desc)}">',
        json_ld(rel, url, title, desc, kind),
    ])


def minify(doc: str) -> str:
    keep = []

    def stash(m):
        keep.append(m.group(0))
        return f"\x00{len(keep) - 1}\x00"

    doc = re.sub(r"<(pre|textarea|script|style)\b.*?</\1>", stash, doc, flags=re.S | re.I)
    doc = re.sub(r"<!--(?!\[).*?-->", "", doc, flags=re.S)
    doc = re.sub(r"[ \t]*\n[ \t\n]*", "\n", doc)
    doc = re.sub(r"[ \t]{2,}", " ", doc)
    return re.sub(r"\x00(\d+)\x00", lambda m: keep[int(m.group(1))], doc)


def process_page(rel: str, doc: str) -> tuple[str, dict]:
    root = "../" * rel.count("/")
    doc = clean(doc, root)
    tm = re.search(r"<title>(.*?)</title>", doc, re.S)
    full_title = html.unescape(tm.group(1)).strip() if tm else SITE_NAME
    title = full_title.split(" · ")[0].strip() or SITE_NAME
    hm = re.search(r"<h1\b[^>]*>(.*?)</h1>", doc, re.S)
    h1 = text_of(hm.group(1)) if hm else ""
    kind = kind_of(rel)
    desc, why = describe(rel, doc, title, h1)
    # the visible note only on the main and index pages; every page keeps it as metadata
    if hm and (rel in CURATED or rel.endswith("index.html")):
        why_html = f'<p class="page-why"><b>Why this page.</b> {html.escape(why)}</p>'
        # after the page header (title, lede, badges) when there is one, else after the title
        at = hm.end()
        hd = doc.rfind("<header", 0, hm.start())
        if hd != -1 and doc.find("</header>", hd) > hm.end() and "site-header" not in doc[hd:hd + 40]:
            end = doc.find("</header>", hm.end())
            at = end
        else:
            lm = re.compile(r'\s*<p class="lede"[^>]*>.*?</p>', re.S).match(doc, hm.end())
            if lm:
                at = lm.end()
        doc = doc[:at] + "\n" + why_html + doc[at:]
    doc = re.sub(r'<meta name="description"[^>]*>\s*', "", doc)
    doc = doc.replace("</head>", head_tags(rel, full_title, desc, root, kind) + "\n</head>", 1)
    doc = minify(doc)
    return doc, {"rel": rel, "title": title, "desc": desc, "why": why, "kind": kind,
                 "text": text_of(re.search(r"<main\b.*?</main>", doc, re.S).group(0))
                 if "<main" in doc else text_of(doc)}


# --------------------------------------------------------------------------- extra files

def page_404() -> str:
    sys.path.insert(0, HERE)
    import layout                                       # the shared shell of the site
    body = ('<h1>Page not found</h1><p>This page does not exist, or it moved when the site was '
            'rebuilt.</p><p><a href="/mm-lean/index.html">Home</a> · '
            '<a href="/mm-lean/reports.html">Reports</a> · '
            '<a href="/mm-lean/results/index.html">Results</a></p>')
    doc = layout.page("Page not found", body, root="/mm-lean/", active="")
    return minify(clean(doc, "/mm-lean/").replace(
        "</head>", '<meta name="robots" content="noindex">\n'
        '<link rel="icon" href="/mm-lean/favicon.svg" type="image/svg+xml">\n</head>', 1))


def url_of(rel: str) -> str:
    return BASE + (rel[:-len("index.html")] if rel.endswith("index.html") else rel)


def llms_txt(pages: dict) -> str:
    def line(rel):
        p = pages[rel]
        return f"- [{p['title']}]({url_of(rel)}): {p['desc']}"

    top = [r for r in CURATED if r in pages]
    res = sorted(r for r in pages if pages[r]["kind"] == "result")
    lean = sorted(r for r in pages if pages[r]["kind"] == "lean")
    reports = sorted(r for r in pages if pages[r]["kind"] == "report")
    reviews = sorted(r for r in pages if pages[r]["kind"] == "review")
    expl = sorted(r for r in pages if pages[r]["kind"] == "explainer")
    refs = sorted(r for r in pages if pages[r]["kind"] == "refutation")
    out = [f"# {SITE_NAME}", "", f"> {SITE_SUMMARY}", "",
           "Terminology follows the survey: robot, agent, node, ring, grid, torus, scheduler "
           "(FSYNC, SSYNC, ASYNC), visibility φ, lights/colours, chirality, view. A claim marked "
           "*proved* is checked by the Lean 4 kernel; *vacuous* means the model admits no "
           "smaller value; *stated only* means the statement exists without a proof. Every "
           "research report has a separate referee report.", "",
           f"Source code: {REPO}  ",
           f"The survey itself: {SURVEY}  ",
           f"Full text of the main pages and reports: {BASE}llms-full.txt", "",
           "## How to cite",
           "Debasish Pattanayak. Mobility Matters in Lean: A Lean 4 Formalisation of the Mobility "
           f"Matters Survey. {TODAY[:4]}. {BASE} (BibTeX: {BASE}cite.html; {REPO}/blob/main/CITATION.cff). "
           "For a result of the survey, cite the paper the survey gives for it.",
           "Licence: text CC BY 4.0, code MIT. Contributors and AI use: "
           f"{BASE}acknowledgements.html", "",
           "## Start here", *map(line, top), "",
           "## Refutations: published claims shown false", *map(line, refs), "",
           "## Results with Lean proofs", *map(line, res), "",
           "## Explainers", *map(line, expl), "",
           "## Research reports", *map(line, reports), "",
           "## Lean formalisations", *map(line, lean), "",
           "## Optional", *map(line, reviews),
           f"- [Assumption pages]({BASE}assumptions/): one page per assumption of the survey.",
           f"- [Worked examples]({BASE}examples/): one Lean example per assumption.", ""]
    return "\n".join(out)


def llms_full(pages: dict) -> str:
    keep = [r for r in CURATED if r in pages and r not in ("results/index.html",)]
    keep += sorted(r for r in pages if pages[r]["kind"] in ("refutation", "report", "result", "explainer"))
    out = [f"# {SITE_NAME} — full text", "", SITE_SUMMARY, ""]
    for r in keep:
        p = pages[r]
        out += [f"## {p['title']}", f"URL: {url_of(r)}", f"Summary: {p['desc']}", "", p["text"], ""]
    return "\n".join(out)


def sitemap(pages: dict) -> str:
    rows = []
    for rel in sorted(pages):
        pr = "1.0" if rel == "index.html" else "0.8" if rel in CURATED else (
            "0.7" if pages[rel]["kind"] in ("report", "lean", "result", "explainer", "refutation") else "0.4")
        rows.append(f"<url><loc>{html.escape(url_of(rel))}</loc><lastmod>{TODAY}</lastmod>"
                    f"<priority>{pr}</priority></url>")
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
            + "\n".join(rows) + "\n</urlset>\n")


ROBOTS = f"""# Mobility Matters in Lean: every page may be crawled, by search engines and AI assistants alike.
User-agent: *
Allow: /

Sitemap: {BASE}sitemap.xml
# A summary for language models: {BASE}llms.txt
"""

# --------------------------------------------------------------------------- checks

def check(out: str) -> list[str]:
    problems = []
    for dp, _, fs in os.walk(out):
        for f in fs:
            if not f.endswith((".html", ".txt", ".xml")):
                continue
            p = os.path.join(dp, f)
            s = open(p, encoding="utf-8", errors="ignore").read()
            rel = os.path.relpath(p, out)
            for bad in ("/Users/", ".ts.net", "MobilityMatters/papers/"):
                if bad in s:
                    problems.append(f"{rel}: contains {bad!r}")
            if not f.endswith(".html") or f == "404.html":
                continue
            for h in re.findall(r'(?:href|src)="([^"]+)"', s):
                if re.match(r"(https?:|mailto:|#|data:|javascript:)", h) or "${" in h or h.startswith("'+"):
                    continue
                t = urllib.parse.unquote(h.split("#")[0].split("?")[0])
                if not t:
                    continue
                q = os.path.normpath(os.path.join(dp, t))
                if os.path.isdir(q):
                    q = os.path.join(q, "index.html")
                if not os.path.exists(q):
                    problems.append(f"{rel}: broken link {h}")
    return problems


# --------------------------------------------------------------------------- main

EXCLUDED: set[str] = set()
EXCLUDED_ALT = ""


def main() -> int:
    global TRACKED, EXCLUDED, EXCLUDED_ALT
    TRACKED = tracked_files()
    EXCLUDED = set(EXCLUDE_PAGES) | {f for f in os.listdir(HERE) if INTERNAL_REPORT_RE.match(f)}
    EXCLUDED_ALT = "|".join(re.escape(p) for p in sorted(EXCLUDED, key=len, reverse=True))
    print(f"{len(EXCLUDED)} pages left out (internal notes)")
    if os.path.isdir(OUT):
        shutil.rmtree(OUT)
    os.makedirs(OUT)
    pages, raw_bytes, out_bytes = {}, 0, 0
    for dp, dirs, fs in os.walk(HERE):
        dirs[:] = [d for d in dirs if d not in SKIP_DIRS and not d.startswith(".")]
        for f in fs:
            src = os.path.join(dp, f)
            rel = os.path.relpath(src, HERE).replace(os.sep, "/")
            ext = os.path.splitext(f)[1].lower()
            dst = os.path.join(OUT, rel)
            if ext == ".html":
                if rel in EXCLUDED:
                    continue
                doc = open(src, encoding="utf-8").read()
                raw_bytes += len(doc.encode())
                new, info = process_page(rel, doc)
                pages[rel] = info
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                open(dst, "w", encoding="utf-8").write(new)
                out_bytes += len(new.encode())
            elif ext in ASSET_EXT or (ext == ".json" and rel.startswith("explainers/anim/")):
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.copy2(src, dst)
    extra = {
        "404.html": page_404(),
        "favicon.svg": FAVICON,
        "robots.txt": ROBOTS,
        "sitemap.xml": sitemap(pages),
        "llms.txt": llms_txt(pages),
        "llms-full.txt": llms_full(pages),
        ".nojekyll": "",
    }
    css = os.path.join(OUT, "style.css")
    if os.path.exists(css):
        open(css, "a", encoding="utf-8").write("\n/* publish.py */\n" + WHY_CSS + "\n")
    for name, content in extra.items():
        open(os.path.join(OUT, name), "w", encoding="utf-8").write(content)
    import build_search
    print(f"search index: {build_search.build(OUT)} entries")
    problems = check(OUT)
    print(f"{len(pages)} pages -> {OUT}")
    print(f"HTML: {raw_bytes / 1e6:.1f} MB -> {out_bytes / 1e6:.1f} MB")
    print(f"llms.txt {len(extra['llms.txt']) / 1e3:.0f} kB, llms-full.txt "
          f"{len(extra['llms-full.txt']) / 1e6:.1f} MB")
    if problems:
        print(f"{len(problems)} problem(s):")
        for p in problems[:40]:
            print("  " + p)
        return 1
    print("checks passed: no broken internal link, no local path, no private host")
    if "--serve" in sys.argv:
        serve()
    return 0


def serve(port: int = 8771) -> None:
    """Serve public/ under /mm-lean/, as GitHub Pages will."""
    import functools
    import http.server

    class H(http.server.SimpleHTTPRequestHandler):
        def translate_path(self, path):
            p = urllib.parse.urlsplit(path).path
            if not p.startswith("/mm-lean/"):
                return os.path.join(OUT, "__none__")
            return super().translate_path(path[len("/mm-lean"):])

        def send_error(self, code, message=None, explain=None):
            if code == 404:
                body = open(os.path.join(OUT, "404.html"), "rb").read()
                self.send_response(404)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return
            super().send_error(code, message, explain)

    handler = functools.partial(H, directory=OUT)
    print(f"serving http://localhost:{port}/mm-lean/")
    http.server.ThreadingHTTPServer(("127.0.0.1", port), handler).serve_forever()


if __name__ == "__main__":
    sys.exit(main())
