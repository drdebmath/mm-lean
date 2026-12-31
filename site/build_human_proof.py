#!/usr/bin/env python3
"""Build site/human-proof.html from Lean/proof/human-proof.md: the proof by hand, with a short
introduction from the basics and a picture of each shape.

The page uses the shared shell of `site/layout.py` (header, navigation, footer) and the shared
stylesheet `site/style.css`; only a few rules of its own are added, in `head_extra`.  This
module also holds that small kit, which the other builders of these pages import.

    python3 Lean/site/build_human_proof.py
"""
import os
import re

import layout  # noqa: F401
from sitelib import LEAN, SURVEY, esc, mdi  # noqa: F401
from lean_syntax import CSS as SYNTAX_CSS  # noqa: F401
# the page kit (shell, Markdown) is in proofrender.py since 24 Nov 2026; re-exported here
from proofrender import EXTRA_CSS, render, inline, lists, table, convert, convert_rest  # noqa: F401

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(LEAN, "proof", "human-proof.md")


# ---------------------------------------------------------------- pictures of the shapes

SHAPES = [
    ("I", "all apart", {1: 1, 3: 1, 5: 1}),
    ("P", "a pair and one apart", {1: 1, 2: 1, 5: 1}),
    ("L", "three in a line", {2: 1, 3: 1, 4: 1}),
    ("T2", "a tower and one apart", {2: 2, 5: 1}),
    ("T21", "a tower and a neighbour", {3: 2, 4: 1}),
    ("T3", "a tower of three", {3: 3}),
]


def shape_svg(cnt):
    w, h = 7 * 34 + 10, 92
    s = [f"<svg viewBox=\"0 0 {w} {h}\" width=\"{w}\" height=\"{h}\" role=\"img\">"]
    s.append(f"<line x1=\"8\" y1=\"74\" x2=\"{w - 8}\" y2=\"74\" stroke=\"var(--line-strong)\" stroke-width=\"2\" stroke-dasharray=\"4 4\"/>")
    for i in range(7):
        cx = 22 + i * 34
        s.append(f"<circle cx=\"{cx}\" cy=\"74\" r=\"7\" fill=\"var(--bg-elev)\" stroke=\"var(--muted)\" stroke-width=\"1.5\"/>")
        for k in range(cnt.get(i, 0)):
            s.append(f"<circle cx=\"{cx}\" cy=\"{54 - 18 * k}\" r=\"8\" fill=\"var(--accent)\"/>")
    s.append("</svg>")
    return "".join(s)


def page():
    title, body = convert(open(SRC, encoding="utf-8").read())
    pics = "".join(f"<figure style=\"margin:0\">{shape_svg(c)}<figcaption class=\"muted\"><b>{n}</b>: {esc(d)}</figcaption></figure>"
                   for n, d, c in SHAPES)
    basics = (
        "<section id=\"basics\"><header><div class=\"step\">Start</div><h2>The basics</h2></header>"
        "<div class=\"prose\">"
        "<p>Picture a circular track of <b>nodes</b> (a <b>ring</b>) and three identical <b>robots</b> standing on it. "
        "A robot sees only its own node and the two next to it (<b>visibility</b> φ = 1), counts how many robots are on each, "
        "and cannot tell left from right. It has no memory and no light: it decides what to do from what it sees right now "
        "(<b>oblivious</b>).</p>"
        "<p>An adversary, the <b>scheduler</b>, decides in each round which robots wake up (<b>SSYNC</b>); it must wake every "
        "robot again and again (<b>fair</b>). The robots' job is <b>perpetual exploration</b>: every node visited again and again, "
        "forever.</p>"
        "<p>The proof shows that the scheduler can always trap the robots on at most 6 nodes. It sorts every possible "
        "position into one of six <b>shapes</b> (below), and for each shape gives a short sequence of wake-ups that "
        "ends in a loop.</p>"
        f"<div style=\"display:flex;flex-wrap:wrap;gap:18px;margin:14px 0\">{pics}</div>"
        "<p class=\"muted\">Blue dots are robots, stacked when they share a node (a <b>tower</b>). The track continues on both sides.</p>"
        "</div></section>")
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span><a href=\"new-result.html\">The result</a>"
         "<span>/</span><span>Proof by hand</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · proof by hand</div>"
         f"<h1>{esc(title)}</h1>"
         "<p class=\"lede\">A short proof, without a computer, that three robots with no lights and visibility one cannot "
         "keep exploring a ring of at least 7 nodes under the SSYNC scheduler. It ends with what was already known: "
         "for rings of 9 or more nodes the result follows from a theorem of Ooshita and Tixeuil. "
         "<a href=\"hand-lean.html\">How this proof is checked by Lean</a>.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a><a href=\"#1-model\">Model</a>"
         "<a href=\"#2-views-and-decision-tables\">Views</a><a href=\"#3-shapes\">Shapes</a>"
         "<a href=\"#4-safe-configurations\">Lemmas</a><a href=\"#5-proof-of-the-theorem\">Proof</a>"
         "<a href=\"#6-the-proof-in-lean\">In Lean</a><a href=\"#7-what-was-known\">What was known</a></nav></header>",
         basics, body,
         f"<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
         f"<a href=\"hand-lean.html\">This proof in Lean</a> · <a href=\"new-result.html\">The result and its Lean proof</a> · "
         f"<a href=\"{SURVEY}\">Mobility Matters survey</a> · source: <code>Lean/proof/human-proof.md</code></p>"]
    return render(title, "".join(b))


if __name__ == "__main__":
    out = os.path.join(HERE, "human-proof.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", out)
