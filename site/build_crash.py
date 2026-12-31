#!/usr/bin/env python3
"""Build site/crash-colours.html from Lean/proof/crash-colours.md: crash-tolerant ring exploration
needs two colours with f + 2 robots. Adds a basics section and figures.

The page uses the shared shell of `site/layout.py` and the shared stylesheet `site/style.css`.

    python3 Lean/site/build_crash.py
"""
import math
import os

from sitelib import LEAN, SURVEY, esc, problem_link
from proofrender import convert, render
from crashfig import ROBOT, CRASH, NODE, LINE, MUTED, svg, robot, text, figure, nodes_row, mini  # noqa: F401

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(LEAN, "proof", "crash-colours.md")
VARIANT = problem_link("exploration-luminous", "ring-fsync-perpetual-crash")


def fig_ring():
    """Twelve nodes on a circle, three robots, one crashed."""
    n, cx, cy, R = 12, 150, 120, 85
    b = [f"<circle cx=\"{cx}\" cy=\"{cy}\" r=\"{R}\" fill=\"none\" stroke=\"{LINE}\" stroke-width=\"2\"/>"]
    pts = [(cx + R * math.cos(2 * math.pi * i / n - math.pi / 2), cy + R * math.sin(2 * math.pi * i / n - math.pi / 2)) for i in range(n)]
    for x, y in pts:
        b.append(f"<circle cx=\"{x:.1f}\" cy=\"{y:.1f}\" r=\"7\" fill=\"{NODE}\" stroke=\"{MUTED}\" stroke-width=\"1.5\"/>")
    for i, crashed in ((0, False), (1, False), (2, True)):
        x, y = pts[i]
        dx, dy = (x - cx) / R, (y - cy) / R
        b.append(robot(x + 22 * dx, y + 22 * dy, crashed))
    b.append(text(cx, cy - 4, "a ring of n nodes", 13))
    b.append(text(cx, cy + 14, "robots see only", 12))
    b.append(text(cx, cy + 30, "their neighbours", 12))
    legend = (robot(330, 70) + text(345, 74, "a correct robot", 13, "start", "var(--fg)")
              + robot(330, 105, True) + text(345, 109, "a crashed robot: it never moves again,", 13, "start", "var(--fg)")
              + text(345, 127, "but the others see it like any other robot", 13, "start", "var(--fg)"))
    return figure(svg(640, 240, "".join(b) + legend, "a ring with three robots, one crashed"),
                  "Three robots on a ring. One has crashed: it stays where it is forever, and the other robots cannot tell "
                  "it apart from a robot that is just choosing to stay.")


def fig_arc():
    """The longest empty arc with its depths; robots can only reach depth 4."""
    n, x0, gap, y = 15, 30, 40, 80
    # nodes 0 and 14 are occupied (crashed robots), 1..13 is the empty arc I (13 nodes)
    depth = [None] + [min(i, 14 - i) for i in range(1, 14)] + [None]
    b = nodes_row(n, y, x0, gap, labels=[("0" if d is None else d) for d in depth],
                  shade=lambda i: depth[i] is not None and depth[i] >= 5)
    b.append(robot(x0, y - 22, True)); b.append(robot(x0 + gap * 14, y - 22, True))
    b.append(robot(x0 + gap * 2, y - 22)); b.append(robot(x0 + gap * 3, y - 22))
    # bracket over I
    b.append(f"<path d=\"M{x0 + gap - 10} 30 V24 H{x0 + gap * 13 + 10} V30\" fill=\"none\" stroke=\"{MUTED}\"/>")
    b.append(text(x0 + gap * 7, 18, "I: the longest stretch that starts out empty (at least 9 nodes)", 12))
    b.append(text(x0 + gap * 7, y + 50, "numbers = depth (distance to the nearer end of I); shaded nodes are deeper than 4", 12))
    b.append(text(x0 + gap * 7, y + 68, "and are never visited", 12, color="var(--near)", weight="600"))
    return figure(svg(640, 160, "".join(b), "the empty stretch with depths"),
                  "The adversary crashes <i>f</i> robots at time 0 (crosses), which then never move. Between them lies the "
                  "longest stretch <i>I</i> that is empty at the start; the two correct robots (blue) are drawn a few rounds later. They never get more "
                  "than 4 nodes deep, so the middle of <i>I</i> is never visited.")


def fig_views():
    b = []
    b += mini(40, 90, [0, 1, 0], "1·0·0", "alone: symmetric")
    b += mini(250, 90, [0, 2, 0], "2·0·0", "both correct robots here")
    b += mini(460, 90, [1, 1, 0], "1·0·1", "the other robot next to me")
    return figure(svg(640, 160, "".join(b), "the three views deep inside the stretch"),
                  "Deeper than 1 node into <i>I</i>, a robot cannot see any crashed robot, so it can only see the other "
                  "correct robot. Its view (the dashed box marks its own node) is one of these three. The first two look "
                  "the same in both directions, so if the robot moves, the adversary picks the direction: always "
                  "shallower.")


def fig_push():
    n, x0, gap = 8, 40, 46
    b = []
    for row, (y, pos, title) in enumerate(((60, (3, 4), "before: depths d − 1 and d, next to each other"),
                                            (150, (2, 5), "after: depths d − 2 and d + 1, three apart"))):
        b += nodes_row(n, y, x0, gap, labels=[f"{i}" for i in range(n)] if row == 1 else None)
        for p in pos:
            b.append(robot(x0 + gap * p, y - 22))
        b.append(text(x0 + gap * n + 10, y + 4, title, 12, "start", "var(--fg)"))
    for a, c in ((3, 2), (4, 5)):
        b.append(f"<path d=\"M{x0 + gap * a} 70 Q{x0 + gap * (a + c) / 2} 100 {x0 + gap * c} 118\" fill=\"none\" "
                 f"stroke=\"var(--accent)\" stroke-width=\"1.5\" marker-end=\"url(#ah)\"/>")
    b.insert(0, "<defs><marker id=\"ah\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" "
                "orient=\"auto\"><path d=\"M0 0L10 5L0 10z\" fill=\"var(--accent)\"/></marker></defs>")
    b.append(text(x0 + gap * 3.5, 205, "depth into I (increasing to the right)", 12))
    return figure(svg(720, 215, "".join(b), "a push"),
                  "A <b>push</b>: when the decision on view 1·0·1 is A (\"move away from the robot next to you\"), the two "
                  "correct robots step apart. The deeper one gains one node of depth; the shallower one, if it does not "
                  "see a crashed robot, loses one. Afterwards they are three apart and cannot see each other.")


def fig_bound():
    """Depth over time for one run that reaches 4."""
    pts_a = [0, 1, 1, 2, 3, 4, 3, 4, 3, 4, 3, 4]
    pts_b = [0, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1]
    W, H, x0, y0, sx, sy = 640, 210, 60, 170, 46, 28
    b = []
    for d in range(6):
        y = y0 - sy * d
        dash = "" if d != 5 else " stroke-dasharray=\"5 4\""
        col = LINE if d != 5 else "var(--near)"
        b.append(f"<line x1=\"{x0}\" y1=\"{y}\" x2=\"{x0 + sx * 11}\" y2=\"{y}\" stroke=\"{col}\" stroke-width=\"1\"{dash}/>")
        b.append(text(x0 - 10, y + 4, str(d), 11, "end"))
    b.append(text(x0 + sx * 11 + 6, y0 - sy * 5 + 4, "depth 5: never reached", 12, "start", "var(--near)", "600"))
    for pts, col in ((pts_a, "var(--accent)"), (pts_b, MUTED)):
        path = " ".join(f"{'M' if i == 0 else 'L'}{x0 + sx * i} {y0 - sy * d}" for i, d in enumerate(pts))
        b.append(f"<path d=\"{path}\" fill=\"none\" stroke=\"{col}\" stroke-width=\"2.5\"/>")
        for i, d in enumerate(pts):
            b.append(f"<circle cx=\"{x0 + sx * i}\" cy=\"{y0 - sy * d}\" r=\"3.5\" fill=\"{col}\"/>")
    b.append(text(x0 + sx * 5.5, y0 + 30, "rounds →", 12))
    b.append(text(26, y0 - sy * 2.5, "depth", 12))
    return figure(svg(W + 120, H, "".join(b), "depth over time"),
                  "One run with decision A on view 1·0·1 (blue: the deeper robot; grey: the other). Each push moves the "
                  "deeper robot down by one, but only when the other robot is right behind it, and the other robot can "
                  "never get past depth 2 while the first is at depth 3 or more. So the deeper robot stops at 4.")


def fig_tradeoff():
    """Robots against colours, for general f, in units of f (schematic)."""
    W, H, x0, y0 = 700, 300, 70, 250
    sx, sy = 82, 52   # x: robots in multiples of f (1..7), y: colours (1, 2, ~log f, 3f+2 schematic)
    ylev = {1: 0, 2: 1, "log": 2, "2f": 3, "3f": 4}
    ylab = {1: "1", 2: "2", "log": "O(log f)", "2f": "2f + 2", "3f": "3f + 2"}
    b = [f"<line x1=\"{x0}\" y1=\"{y0}\" x2=\"{x0 + sx * 6.6}\" y2=\"{y0}\" stroke=\"{LINE}\"/>",
         f"<line x1=\"{x0}\" y1=\"{y0}\" x2=\"{x0}\" y2=\"{y0 - sy * 4.5}\" stroke=\"{LINE}\"/>"]
    for k, lab in ylab.items():
        y = y0 - sy * ylev[k]
        b.append(text(x0 - 8, y + 4, lab, 11, "end"))
        b.append(f"<line x1=\"{x0}\" y1=\"{y}\" x2=\"{x0 + sx * 6.6}\" y2=\"{y}\" stroke=\"var(--line)\" stroke-dasharray=\"2 4\"/>")
    xs = {"f+2": 1, "f+3": 1.12, "2f+2": 2, "4f+2": 4, "6f+3": 6}
    for lab, v in (("f + 2", 1), ("2f + 2", 2), ("4f + 2", 4), ("6f + 3", 6)):
        b.append(text(x0 + sx * v, y0 + 18, lab, 11))
    b.append(text(x0 + sx * 3.3, y0 + 38, "number of robots (schematic, large f)", 12))
    b.append(text(x0 - 8, y0 - sy * 4.5 - 8, "colours", 12, "end"))
    # impossible region: fewer than f + 2 robots
    b.append(f"<rect x=\"{x0}\" y=\"{y0 - sy * 4.5}\" width=\"{sx * 1 - 8}\" height=\"{sy * 4.5}\" fill=\"var(--bg-sunken)\"/>")
    b.append(text(x0 + sx * 0.45, y0 - sy * 4.1, "< f + 2:", 11, color="var(--fg)"))
    b.append(text(x0 + sx * 0.45, y0 - sy * 3.8, "impossible", 11, color="var(--fg)"))
    # known algorithms
    for (xv, yk, lab) in ((1, "3f", "[Ooshita 2024]"), (2, "2f", "trivial"), (2, "log", "[Ooshita 2025]"),
                          (4, 2, "[Ooshita 2025]"), (6, 1, "[Ooshita 2025]")):
        x, y = x0 + sx * xv, y0 - sy * ylev[yk]
        b.append(f"<circle cx=\"{x}\" cy=\"{y}\" r=\"7\" fill=\"var(--tight)\"/>")
        b.append(text(x + 10, y - 10, lab, 10, "start"))
    # new impossible point(s): (f+2, 1)
    x, y = x0 + sx * 1, y0
    b.append(f"<path d=\"M{x-7} {y-7}L{x+7} {y+7}M{x+7} {y-7}L{x-7} {y+7}\" stroke=\"var(--near)\" stroke-width=\"3\"/>")
    b.append(text(x + 12, y - 12, "new: impossible", 11, "start", "var(--near)", "600"))
    legend = (f"<circle cx=\"{x0 + sx * 4.2}\" cy=\"{y0 - sy * 4.3}\" r=\"6\" fill=\"var(--tight)\"/>"
              + text(x0 + sx * 4.2 + 12, y0 - sy * 4.3 + 4, "known algorithm (robots, colours)", 11, "start", "var(--fg)")
              + f"<path d=\"M{x0 + sx * 4.2 - 6} {y0 - sy * 3.9 - 6}l12 12m0 -12l-12 12\" stroke=\"var(--near)\" stroke-width=\"3\"/>"
              + text(x0 + sx * 4.2 + 12, y0 - sy * 3.9 + 4, "new: proved impossible", 11, "start", "var(--fg)"))
    return figure(svg(W, H + 20, "".join(b) + legend, "trade-off between robots and colours"),
                  "What is known for <i>f</i> crashes (FSYNC, visibility 1). Green: algorithms that work. Grey: fewer "
                  "than <i>f</i> + 2 robots never works. The new result (cross) rules out <i>f</i> + 2 robots with one "
                  "colour, so one colour needs at least <i>f</i> + 3 robots and <i>f</i> + 2 robots need at least 2 "
                  "colours. The axes are schematic.")


def insert_after(body, marker, html):
    assert marker in body, marker
    return body.replace(marker, marker + html, 1)


def insert_before(body, marker, html):
    assert marker in body, marker
    return body.replace(marker, html + marker, 1)


def page():
    title, body = convert(open(SRC, encoding="utf-8").read())
    body = insert_after(body, "Equivalently, robots without lights need at least <b>$f+3$ robots</b>.</li></ul>", fig_tradeoff())
    body = insert_before(body, "<p>We show that no correct robot ever reaches depth 5.", fig_arc())
    body = insert_before(body, "<p>Write $p$ for the decision on `1·0·1`.</p>".replace("`1·0·1`", "<code>1·0·1</code>"), fig_views())
    body = insert_before(body, "<p><b>Case $p = A$: the invariant (J).</b></p>", fig_push())
    body = insert_before(body, "<p>For $f = 1$ the bound $n \\ge 6$", fig_bound())
    basics = (
        "<section id=\"basics\"><header><div class=\"step\">Start</div><h2>The basics</h2></header><div class=\"prose\">"
        "<p>Picture a circular track of <b>nodes</b> (a <b>ring</b>) with a team of identical <b>robots</b> on it. Each "
        "robot sees only its own node and the two next to it (<b>visibility</b> φ = 1) and counts the robots there. It "
        "has no memory between steps, but it may carry a <b>light</b> that shows one of <i>c</i> <b>colours</b>; with "
        "one colour the light says nothing, so the robot is <b>oblivious</b>. All robots act at the same time in every "
        "round (<b>FSYNC</b>). Their job is <b>perpetual exploration</b>: every node visited again and again, forever.</p>"
        "<p>Now some robots may <b>crash</b>: up to <i>f</i> of them can stop for good, at any moment. A crashed robot "
        "stays visible, and the others cannot tell it from a robot that is simply standing still. The question is how "
        "many robots, and how many colours, are needed so that the survivors still explore the ring.</p>"
        f"{fig_ring()}"
        "<p>It was known that at least <i>f</i> + 2 robots are needed (two must survive), and that <i>f</i> + 2 robots "
        "with 3<i>f</i> + 2 colours suffice. Nothing was known about how few colours are possible. This page proves that "
        "<i>f</i> + 2 robots without lights are not enough, for every <i>f</i>.</p></div></section>")
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span><span>Crash-tolerant exploration</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · new result · proof by hand</div>"
         f"<h1>{esc(title)}</h1>"
         "<p class=\"lede\">With up to <i>f</i> crashes, <i>f</i> + 2 robots without lights cannot explore a ring "
         "perpetually under FSYNC with visibility one, so the optimal number of robots needs at least two colours. The "
         "survey lists the colour question as open (<a href=\"" + VARIANT + "\">Rings, FSYNC, perpetual, up to f "
         "crashes</a>). This page starts from the basics and gives the full proof by hand, with figures. The proof is "
         "also checked by Lean: see <a href=\"crash-lean.html\">the proof, checked by Lean</a>. The companion question, "
         "whether the extra <i>robot</i> of the known upper bound is needed for <i>terminating</i> exploration, is "
         "answered in <a href=\"report-crash-terminating.html\">the report</a> and checked by Lean in "
         "<a href=\"crash-terminating-lean.html\">crash-terminating-lean.html</a>.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a><a href=\"#theorem\">Theorem</a>"
         "<a href=\"#proof\">Proof</a><a href=\"#checks-by-computer-search\">Checks</a><a href=\"#four-robots-are-not-enough-either-f-1-one-colour\">Four robots</a><a href=\"#novelty\">Novelty</a>"
         "<a href=\"#what-is-next\">What is next</a></nav></header>",
         basics, body,
         f"<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
         f"<a href=\"crash-lean.html\">The proof, checked by Lean</a> · "
         f"<a href=\"crash-terminating-lean.html\">The terminating version, checked by Lean</a> · "
         f"<a href=\"{SURVEY}\">Mobility Matters survey</a> · source: <code>Lean/proof/crash-colours.md</code></p>"]
    return render("Crash-tolerant ring exploration needs colours", "".join(b))


if __name__ == "__main__":
    out = os.path.join(HERE, "crash-colours.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", out)
