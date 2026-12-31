"""The refutation articles: published claims that the library shows to be false.

Each article is an explainer (``explainers_src/<slug>.md``, built by ``build_explainers.py``)
listed in :data:`ARTICLES` with the source it refutes.  Only articles that are also in
``explainers_published.json`` are shown.  :func:`section` gives the highlighted block used on
the home page, on the explainers index and on the page of results found false.
"""
from __future__ import annotations

import html
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent

#: (slug, source refuted, the claim, kind) in the order they are shown.
#: kind: "paper" (a statement of the paper is false), "conjecture" (a published conjecture is
#: false), "survey" (the survey's record is false; the paper may be right).
ARTICLES = (
    ("grid-two-colours-theorem3", "Bramas, Lafourcade, Devismes (TCS 2023), Theorem 3",
     "two robots need three colours to explore a grid", "paper"),
    ("refutation-four-probabilistic-robots-trap", "Devismes, Petit, Tixeuil (TCS 2013), Lemma 7",
     "four probabilistic robots always terminate under SSYNC", "paper"),
    ("refutation-two-colour-gathering-local-awareness", "Terai, Wada, Katayama (2023), Lemma 12",
     "Algorithm 1 gathers the robots with two colours", "reading"),
    ("refutation-ooshita-theorem-7", "Ooshita and Tixeuil (2022), Theorem 7",
     "Algorithm 1 explores from every solvable configuration", "paper"),
    ("refutation-hypercube-decontamination-property-4", "Flocchini et al. (2008), Property 4",
     "each node of C_i (i > 1) has a small neighbour in C_i that leads to C_(i-1)", "paper"),
    ("refutation-deciding-agents-map-theorem-4-3", "Fraigniaud et al. (2017), Theorem 4.3",
     "MAD_1 with a map equals Δ_1", "paper"),
    ("refutation-exploration-odd-line-23", "Lamani, Potop-Butucaru, Tixeuil (2010), Exploration-odd",
     "the printed algorithm explores every odd ring n > 7", "pseudocode"),
    ("refutation-shrink-non-rigid-collision", "Di Luna et al., Shrink",
     "Shrink works unchanged in non-rigid SSYNC", "conjecture"),
    ("refutation-torus-four-oblivious-robots", "Darwich et al.",
     "five oblivious robots are necessary on the torus", "conjecture"),
    ("refutation-oblivious-grid-two-by-two", "the survey's record of Devismes et al. (2012)",
     "three oblivious robots explore every grid", "survey"),
)

KIND_LABEL = {"paper": "Statement false", "conjecture": "Conjecture false", "survey": "Survey record false",
              "reading": "False under one reading", "pseudocode": "Printed algorithm wrong"}


def _lede(slug: str) -> str:
    src = HERE / "explainers_src" / f"{slug}.md"
    if not src.exists():
        return ""
    paras = [p.strip() for p in src.read_text().split("\n\n")]
    text = next((p for p in paras if p and not p.startswith(("#", "```", "|", "-"))), "")
    # emphasis marks go; the underscore of a subscript (`C_i`) stays
    text = re.sub(r"[*`]|(?<!\w)_|_(?!\w)", "", re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", " ".join(text.split())))
    if len(text) > 230:
        text = text[:230].rsplit(" ", 1)[0].rstrip(".,;:") + "…"
    return text


def _title(slug: str) -> str:
    src = HERE / "explainers_src" / f"{slug}.md"
    for line in src.read_text().splitlines() if src.exists() else ():
        if line.startswith("# "):
            return line[2:].strip()
    return slug


def published() -> list[tuple]:
    try:
        approved = set(json.loads((HERE / "explainers_published.json").read_text()))
    except (OSError, ValueError):
        approved = set()
    return [a for a in ARTICLES if a[0] in approved and (HERE / "explainers_src" / f"{a[0]}.md").exists()]


CSS = """<style>
.refutations{margin-top:56px}
.refutations>header{display:flex;flex-wrap:wrap;align-items:baseline;justify-content:space-between;gap:4px 16px;margin-bottom:6px;}
.refutations>header h2{margin:0}
.refutations>p.intro{color:var(--fg-soft);max-width:72ch;margin:0 0 18px}
.ref-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,320px),1fr));gap:14px}
.ref-card{display:flex;flex-direction:column;gap:8px;padding:16px 18px;border:1px solid var(--line);background:var(--bg-elev);border-radius:var(--radius)}
.ref-card:hover{border-color:var(--line-strong)}
.ref-card .ref-kind{font:var(--label);color:var(--open)}
.ref-card h3{margin:0;font-size:1.04rem;line-height:1.35}
.ref-card h3 a{text-decoration:none}
.ref-card h3 a:hover{text-decoration:underline}
.ref-card .ref-src{font-size:.86rem;color:var(--muted);margin:0}
.ref-card .ref-claim{font-size:.9rem;margin:0}
.ref-card .ref-claim s{text-decoration-color:var(--open)}
.ref-card p.ref-anim{margin:auto 0 0;font-size:.9rem;font-weight:600}
.ref-card p.ref-lede{font-size:.92rem;color:var(--fg-soft);margin:0}
</style>"""


def section(root: str, *, heading: str = "Refutations", more: bool = True, intro: bool = True) -> str:
    """The highlighted block of refutation cards; ``root`` is the prefix back to ``site/``."""
    items = published()
    if not items:
        return ""
    cards = []
    for slug, source, claim, kind in items:
        href = f"{root}explainers/{slug}.html"
        cards.append(
            f'<article class="ref-card"><span class="ref-kind">{KIND_LABEL[kind]}</span>'
            f'<h3><a href="{href}">{html.escape(_title(slug))}</a></h3>'
            f'<p class="ref-src">{html.escape(source)}</p>'
            f'<p class="ref-claim">Claimed: <s>{html.escape(claim)}</s></p>'
            f'<p class="ref-lede">{html.escape(_lede(slug))}</p>'
            + (f'<p class="ref-anim"><a href="{href}#animation">▶ Watch it fail</a></p>'
               if (HERE / "explainers_src" / "anim" / f"{slug}.json").is_file() else "")
            + '</article>')
    link = (f'<a href="{root}false-results.html">Every result found false →</a>' if more else "")
    lead = (f'<p class="intro">Formalising the survey in Lean exposed {len(items)} published claims '
            'that are false as stated. Each article states the claim and its model exactly, shows '
            'the counterexample, and says what Lean checks and what is argued by hand.</p>'
            if intro else "")
    return (CSS + f'<section class="refutations" id="refutations"><header><h2>{heading}</h2>{link}'
            f'</header>{lead}<div class="ref-grid">{"".join(cards)}</div></section>')
