#!/usr/bin/env python3
"""Build site/crash-lean.html: how the crash proof by hand (Lean/proof/crash-colours.md) is
written in Lean (Lean/MobilityMatters/Theorems/RingCrash.lean).

Every piece of Lean code on the page, and the table of steps, is read from the Lean source when
the page is built, so the page never drifts from the code.

The page uses the shared shell of `site/layout.py` and the shared stylesheet `site/style.css`.

    python3 Lean/site/build_crash_lean.py
"""
import math
import os
import re

from sitelib import LEAN, SURVEY, esc, highlight, problem_link, syntax_box
from crashfig import LINE, MUTED, NODE, figure, mini, nodes_row, robot, svg, text
from ringhand import model_source
from proofrender import p, render, sec, ul

HERE = os.path.dirname(os.path.abspath(__file__))
CRASH = "MobilityMatters/Theorems/RingCrash.lean"
MODEL = "MobilityMatters/Theorems/RingOblivious.lean"
CORE = "MobilityMatters/Theorems/RingOblivious/Core.lean"
SRC = {f: open(os.path.join(LEAN, f), encoding="utf-8").read().split("\n") for f in (CRASH, MODEL, CORE)}
VARIANT = problem_link("exploration-luminous", "ring-fsync-perpetual-crash")


def decl(name, f=CRASH):
    """The declaration `name` of file `f`, with its docstring and a preceding `variable … in`
    line: (line, code)."""
    lines = SRC[f]
    pat = re.compile(r"^(?:def|theorem|lemma|abbrev|structure|inductive)\s+"
                     + re.escape(name) + r"(?=[\s:(\[{]|$)")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if i > 0 and lines[i - 1].rstrip().endswith("-/"):
                start = i - 1
                while not lines[start].lstrip().startswith("/--"):
                    start -= 1
            if start > 0 and re.match(r"^variable\b.*\bin\s*$", lines[start - 1]):
                start -= 1
            end = i
            while end + 1 < len(lines) and lines[end + 1].strip():
                end += 1
            return start + 1, "\n".join(lines[start:end + 1])
    raise KeyError(name)


def block(name, cap, f=CRASH, only_statement=False):
    line, code = decl(name, f)
    if only_statement:
        code = re.split(r":= by|:=\n", code)[0].rstrip() + " := by\n  …"
    return (f"<div class=\"panel\"><div class=\"muted\">{cap} · <code>Lean/{f}</code>, line {line}</div>"
            f"<pre class=\"lean\"><code>{highlight(code)}</code></pre>{syntax_box(code)}</div>")


def inline(s):
    """A cell of the module docstring's Markdown table: `code` becomes <code>code</code>."""
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", esc(s))


def steps_table():
    """The table "The steps of the proof by hand" of the module docstring."""
    lines = SRC[CRASH]
    i = next(k for k, l in enumerate(lines) if l.startswith("## The steps of the proof by hand"))
    rows = []
    for l in lines[i + 1:]:
        if rows and not l.startswith("|"):
            break
        if l.startswith("|"):
            rows.append([c.strip() for c in l.strip().strip("|").split("|")])
    body = "".join(f"<tr><td>{inline(a)}</td><td>{inline(b)}</td></tr>" for a, b in rows[2:])
    return ("<div class=\"table-wrap\"><table><thead><tr><th>Proof by hand</th><th>Lean</th></tr></thead>"
            f"<tbody>{body}</tbody></table></div>")


# ---------------------------------------------------------------- figures

def fig_arc():
    """The empty arc a+1, …, a+9 with offsets and depths."""
    x0, gap, y = 110, 48, 80
    names = ["a"] + [f"a+{m}" for m in range(1, 10)] + ["a+10"]
    offs = [0] + list(range(1, 10)) + [0]
    deps = [0] + [min(m, 10 - m) for m in range(1, 10)] + [0]
    b = nodes_row(11, y, x0, gap, shade=lambda i: i == 5)
    b.append(robot(x0, y - 22, True))
    b.append(robot(x0 + gap * 10, y - 22))
    b.append(f"<path d=\"M{x0 + gap - 12} {y - 40} V{y - 46} H{x0 + gap * 9 + 12} V{y - 40}\" fill=\"none\" stroke=\"{MUTED}\"/>")
    b.append(text(x0 + gap * 5, y - 54, "the empty arc: no robot on these nine nodes at time 0", 12))
    for label, vals, yy in (("node", names, y + 30), ("offset (pos)", offs, y + 50), ("depth", deps, y + 70)):
        b.append(text(10, yy, label, 12, "start", "var(--fg)", "600"))
        for i, v in enumerate(vals):
            hot = label == "depth" and v == 5
            b.append(text(x0 + gap * i, yy, str(v), 12, color="var(--near)" if hot else MUTED, weight="600" if hot else "400"))
    b.append(text(x0 + gap * 5, y + 96, "the middle node a+5 has depth 5: it is never visited", 12,
                  color="var(--near)", weight="600"))
    return figure(svg(640, 190, "".join(b), "the empty arc with offsets and depths"),
                  "Nine consecutive nodes <code>a + 1</code>, …, <code>a + 9</code> hold no robot at time 0. Each node "
                  "gets an offset (0 outside the arc) and a depth, its distance to the nearer node outside the arc. The "
                  "crashed robots (crosses) are outside and never move; the correct robots (blue) start outside too. "
                  "The proof shows that no robot ever reaches depth 5.")


def fig_offsets():
    """The abstract model: the ten offsets on a circle, offset 0 standing for the outside."""
    cx, cy, R = 150, 140, 100
    b = [f"<circle cx=\"{cx}\" cy=\"{cy}\" r=\"{R}\" fill=\"none\" stroke=\"{LINE}\" stroke-width=\"2\"/>"]
    styles = {"edge": (NODE, MUTED), "deep": ("var(--accent-soft)", "var(--accent)"), "mid": ("var(--near-soft)", "var(--near)")}
    for m in range(10):
        ang = -math.pi / 2 + 2 * math.pi * m / 10
        x, y = cx + R * math.cos(ang), cy + R * math.sin(ang)
        if m == 0:
            b.append(f"<rect x=\"{x - 38:.1f}\" y=\"{y - 14:.1f}\" width=\"76\" height=\"28\" rx=\"8\" fill=\"var(--bg-sunken)\" "
                     f"stroke=\"{MUTED}\" stroke-width=\"1.5\"/>")
            b.append(text(round(x, 1), round(y + 4, 1), "0: outside", 11, color="var(--fg)", weight="600"))
            b.append(robot(round(x, 1), round(y - 26, 1), True))
            continue
        fill, stroke = styles["mid" if m == 5 else "deep" if 2 <= m <= 8 else "edge"]
        b.append(f"<circle cx=\"{x:.1f}\" cy=\"{y:.1f}\" r=\"13\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"1.5\"/>")
        b.append(text(round(x, 1), round(y + 4, 1), str(m), 12, color="var(--fg)", weight="600"))
    lx = 300
    for k, (style, l1, l2) in enumerate((("edge", "offsets 0, 1 and 9: any step", "(a robot here may see crashed robots)"),
                                         ("deep", "offsets 2 to 8: one move, computed from", "the two offsets and the table (adeep)"),
                                         ("mid", "offset 5 (depth 5): never reached", "(invariant J)"))):
        y = 84 + 54 * k
        fill, stroke = styles[style]
        b.append(f"<circle cx=\"{lx}\" cy=\"{y}\" r=\"9\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"1.5\"/>")
        b.append(text(lx + 18, y + 4, l1, 13, "start", "var(--fg)"))
        b.append(text(lx + 18, y + 22, l2, 12, "start"))
    return figure(svg(640, 266, "".join(b), "the ten offsets of the abstract model"),
                  "The abstract model. The ring is replaced by the ten offsets of the arc; offset 0 stands for every node "
                  "outside it, where the crashed robots are. The two correct robots are just two offsets <code>j</code> "
                  "and <code>k</code>, so there are only 10 × 10 = 100 situations.")


def fig_views():
    b = []
    for x0, cells, title, note in ((30, [0, 1, 0], "1·0·0", "alone"), (195, [0, 2, 0], "2·0·0", "a tower of two"),
                                   (360, [0, 1, 1], "1·1·0", "other robot on 1st"),
                                   (525, [1, 1, 0], "1·0·1", "other robot on 2nd")):
        b += mini(x0, 90, cells, title, note)
    return figure(svg(640, 160, "".join(b), "the four views deep in the arc"),
                  "The four views a robot can have deep in the arc, written own·first·second (its own node is in the "
                  "dashed box; here its first neighbour is drawn on its right). The first two look the same in both "
                  "directions, so if the robot moves, the adversary's choice of orientation decides where it goes.")


# ---------------------------------------------------------------- the page

def page():
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span><a href=\"crash-colours.html\">Crash-tolerant "
         "exploration</a><span>/</span><span>In Lean</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · Lean · the crash proof by hand, formalised</div>"
         "<h1>Crash-tolerant exploration, checked by Lean</h1>"
         "<p class=\"lede\">The <a href=\"crash-colours.html\">proof by hand</a> shows that, when up to <i>f</i> robots "
         "may <b>crash</b>, <i>f</i> + 2 <b>oblivious</b> robots with <b>visibility</b> φ = 1 cannot explore a "
         "<b>ring</b> <b>perpetually</b> under the <b>FSYNC</b> scheduler. This page shows how that proof is written in "
         "Lean, step by step, so that a computer checks every step, for every <i>f</i> ≥ 0 and every ring of at least "
         "10(<i>f</i> + 2) nodes. It starts from the basics.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a><a href=\"#model\">The model</a>"
         "<a href=\"#theorem\">The theorem</a><a href=\"#arc\">The empty arc</a><a href=\"#depth\">Depth</a>"
         "<a href=\"#adversary\">The adversary</a><a href=\"#abstract\">Offsets</a><a href=\"#invariant\">Invariant (J)</a>"
         "<a href=\"#missing\">The missing node</a><a href=\"#side\">Side by side</a><a href=\"#run\">Check it yourself</a>"
         "<a href=\"#limits\">Limits</a></nav>"
         "</header>"]

    b.append(sec("basics", "Start", "The basics",
        p("<b>Lean</b> is a programming language in which you can write mathematics: definitions, statements and "
          "proofs. Lean checks every step of a proof. If a step does not follow, Lean refuses the proof and says where "
          "it went wrong. Nothing has to be taken on trust except Lean itself.",
          "The question comes from the survey's problem <i>Exploration by luminous robots</i>, variant "
          f"<a href=\"{VARIANT}\">Rings, FSYNC, perpetual, up to f crashes</a>. A team of identical <b>robots</b> stands "
          "on the <b>nodes</b> of a <b>ring</b> of <i>n</i> nodes. Each robot sees only its own node and the two next to "
          "it (<b>visibility</b> φ = 1), and counts the robots there. Several robots may stand on one node (a "
          "<b>tower</b>). The robots have no memory between rounds and no lights, only one <b>colour</b>: they are "
          "<b>oblivious</b>. They cannot tell left from right, and they do not agree on a direction around the ring.",
          "The <b>scheduler</b> is <b>FSYNC</b>: in every round, every robot looks at what it sees and moves at the same "
          "time, by at most one node. Some robots may <b>crash</b>: up to <i>f</i> of them stop for good. A crashed "
          "robot stays where it is and is still seen, and the other robots cannot tell it from a robot that chooses to "
          "stay. The robots want <b>perpetual exploration</b>: every node visited again and again, forever, whatever "
          "the adversary does.",
          "The <a href=\"crash-colours.html\">proof by hand</a> shows that <i>f</i> + 2 robots are not enough, for "
          "every <i>f</i>: an adversary that chooses which robots crash and how each robot is turned can keep one node "
          "unvisited forever. At least <i>f</i> + 2 robots are needed anyway (two must survive), so with that optimal "
          "number of robots at least two colours are necessary. The Lean file <code>Lean/" + CRASH + "</code> states "
          "the same theorem and proves it in a form Lean can check.",
          "What exactly does Lean check? The theorem speaks about <i>every</i> number of crashes <i>f</i>, <i>every</i> "
          "ring of at least 10(<i>f</i> + 2) nodes, <i>every</i> algorithm and <i>every</i> starting configuration: "
          "infinitely many cases, which no computer could try one by one. Lean checks a proof that covers them all at "
          "once. One step of that proof is a finite computation (81 small checks, <a href=\"#invariant\">Step 7</a>), "
          "and there Lean's kernel, its small trusted core, does the computation itself.")))

    b.append(sec("model", "Step 1", "The model in Lean",
        p("The robots, the ring and the scheduler are defined at the top of the file. The shared actions and "
          "algorithms below also describe robots without crashes, so both proofs talk about the same algorithms."),
        block("Act", "What a robot can do", model_source("Act")),
        block("Algo", "An algorithm", model_source("Algo")),
        p("A robot's <b>view</b> is three numbers: the robots on its own node, on the neighbour it calls \"first\" and "
          "on the neighbour it calls \"second\", crashed robots included. The robot has no memory and no colour to look "
          "at, so its view is everything it knows. An algorithm turns a view into one of three actions: stay "
          "(<code>stay</code>), move to the first neighbour (<code>fst</code>) or move to the second one "
          "(<code>snd</code>). <code>ℕ → ℕ → ℕ → Act</code> means: give it three whole numbers, and it returns an action."),
        block("Config", "A configuration"),
        p("<code>ZMod n</code> is the set of numbers 0, 1, …, <i>n</i> − 1 with an addition that wraps around, as on a "
          "clock. So it is a ring of <i>n</i> nodes: the neighbours of node <code>x</code> are <code>x + 1</code> and "
          "<code>x - 1</code>. <code>Fin (f + 2)</code> is the set 0, 1, …, <i>f</i> + 1: the names of the robots. A "
          "configuration says on which node each robot stands. Two robots may be on the same node: towers are allowed."),
        block("cnt", "Counting the robots on a node"),
        p("<code>cnt c x</code> takes all robots (<code>Finset.univ</code>), keeps those on node <code>x</code> "
          "(<code>filter</code>) and counts them (<code>card</code>). Crashed robots are counted like the others, "
          "because they look the same."),
        block("target", "Where a robot goes"),
        p("The ring has no common orientation, so a robot does not know which neighbour is which. In Lean the "
          "adversary decides: <code>d = 1</code> means the robot calls <code>c i + 1</code> its first neighbour, and "
          "<code>d = -1</code> means it calls <code>c i - 1</code> its first neighbour. <code>target A c i d</code> is "
          "the node where robot <code>i</code> ends up: Lean computes its view in that orientation, asks the algorithm "
          "(<code>match</code> looks at the answer), and moves the robot or leaves it where it is."),
        block("Step", "One FSYNC round with crashed robots"),
        block("Execution", "An execution"),
        p("<code>Step A C c c'</code> is one round from configuration <code>c</code> to <code>c'</code> when the robots "
          "in the set <code>C</code> have crashed. Each crashed robot stays (<code>c' i = c i</code>). Each correct robot "
          "moves to its target, for an orientation <code>d</code> equal to 1 or −1 that the adversary picks, for each "
          "robot and each round. An <code>Execution</code> is an endless sequence of configurations <code>conf 0</code>, "
          "<code>conf 1</code>, … that starts at <code>c₀</code> and in which each configuration follows from the "
          "previous one by a round. Under FSYNC the scheduler has no choice about who moves, so the adversary's only "
          "choices are the crashed robots and the orientations."),
        block("ExploresPerpetually", "Perpetual exploration"),
        p("Read it as: for every node <code>x</code> and every time <code>t</code>, there is a later time "
          "<code>t' ≥ t</code> at which some robot <code>i</code> is on <code>x</code>. In other words, every node is "
          "visited again and again.",
          "Two choices in this model make the theorem stronger, not weaker:"),
        ul("Robots crash only at time 0. If the adversary could also crash robots later, it would have more executions "
           "to choose from, so it would win at least as easily.",
           "A node counts as visited even when the robot on it has crashed. This only makes exploring easier for the "
           "robots, so showing that they still fail says more.")))

    b.append(sec("theorem", "Step 2", "The theorem",
        p("This is the statement Lean proves. Read it as: for every <code>f</code>, every ring size <code>n</code> with "
          "<code>10 * (f + 2) ≤ n</code>, every algorithm <code>A</code> and every starting configuration "
          "<code>c₀</code>, there are a set <code>C</code> of at most <code>f</code> crashed robots "
          "(<code>C.card ≤ f</code>) and an execution <code>e</code> with those crashes that does <b>not</b> explore "
          "perpetually (<code>¬</code> means \"not\")."),
        block("no_perpetual_exploration", "The theorem"),
        p("The order matters. The algorithm and the starting configuration come first; only then does the adversary "
          "choose its crashes and its execution. So the algorithm may be designed for the given <i>n</i> and <i>f</i>, "
          "and the robots may start anywhere, towers included: it does not help them. (The line "
          "<code>variable (f) in</code> only says that <code>f</code> is written out when the theorem is used.)",
          "The proof takes three lines, because it uses a sharper theorem, proved below: some node <code>x</code> is "
          "never visited, at any time, by any robot. If the execution explored perpetually, <code>x</code> would be "
          "visited at some time after time 0 (<code>h x 0</code>), a contradiction."),
        block("exists_execution_missing_node", "The sharper theorem", only_statement=True),
        p("For <i>f</i> = 0 nothing crashes, and the theorem says that two oblivious robots cannot explore a ring of at "
          "least 20 nodes. That case was known: Ooshita and Tixeuil proved it for rings of at least 6 nodes. The proof "
          "by hand states the theorem for <i>f</i> ≥ 1; Lean covers <i>f</i> = 0 as well.")))

    b.append(sec("arc", "Step 3", "An empty arc of nine nodes",
        p("The proof by hand looks at a long stretch of the ring with no robot on it at time 0. Lean takes nine "
          "consecutive nodes <code>a + 1</code>, …, <code>a + 9</code>. Why do they exist? Each robot spoils only nine "
          "choices of <code>a</code>: the robot on node <code>c₀ i</code> lies in the stretch exactly when <code>a</code> "
          "is <code>c₀ i − 1</code>, <code>c₀ i − 2</code>, …, or <code>c₀ i − 9</code>. With <i>f</i> + 2 robots, at "
          "most 9(<i>f</i> + 2) choices are spoiled, and the ring has <i>n</i> ≥ 10(<i>f</i> + 2) nodes, more than "
          "that. So some <code>a</code> is not spoiled. This is the pigeonhole principle."),
        block("exists_empty_arc", "Nine empty nodes"),
        p("In the proof, <code>S</code> is the set of spoiled choices, and <code>hcard</code> shows that it has at "
          "most 9(<i>f</i> + 2) elements. Then <code>obtain ⟨a, ha⟩</code> picks an <code>a</code> outside "
          "<code>S</code>: if every node were in <code>S</code>, then <code>S</code> would have at least <i>n</i> "
          "elements, and <code>omega</code>, a tactic that solves inequalities between whole numbers, finds the "
          "contradiction.",
          "To talk about the arc, Lean gives each node an <b>offset</b>:"),
        block("pos", "The offset of a node in the arc"),
        p("<code>(x - a).val</code> is the number of steps forward from <code>a</code> to <code>x</code>, a whole "
          "number from 0 to <i>n</i> − 1. If it is between 1 and 9, the node is in the arc and that number is its "
          "offset. Otherwise the offset is 0, so offset 0 stands for every node outside the arc.",
          "A dozen small lemmas follow, such as \"one step forward from offset <code>m</code> gives offset "
          "<code>m + 1</code>\" (<code>pos_succ</code>) and \"a robot outside the arc that steps forward is still "
          "outside, or on offset 1\":"),
        block("pos_out_succ", "Entering the arc", only_statement=True),
        p("These lemmas assume that the ring has at least 11 nodes (<code>Fact (11 ≤ n)</code>), so that the numbers "
          "0 to 10 are different nodes of the ring (<code>val_cast</code>). The main theorem has "
          "<i>n</i> ≥ 10(<i>f</i> + 2) ≥ 20, so this always holds.")))

    b.append(sec("depth", "Step 4", "Depth",
        p("The <b>depth</b> of a node is its distance to the nearer node outside the arc. Offsets 1 and 9 have depth 1, "
          "offsets 2 and 8 depth 2, and so on, up to the middle offset 5, which has depth 5. Nodes outside the arc have "
          "depth 0."),
        block("dep", "The depth of an offset"),
        block("depth", "The depth of a node"),
        p("<code>min m (10 - m)</code> is the smaller of the distances to the two ends: back to node <code>a</code> "
          "(<code>m</code> steps) and forward to node <code>a + 10</code> (<code>10 - m</code> steps)."),
        fig_arc(),
        p("The whole proof shows one thing: no robot ever reaches depth 5. Then the middle node <code>a + 5</code> is "
          "never visited.")))

    b.append(sec("adversary", "Step 5", "The adversary",
        p("The adversary makes two kinds of choices. First, which robots crash: all robots except robots 0 and 1. "
          "That is <i>f</i> robots."),
        block("crashed", "The crashed robots"),
        block("card_crashed", "At most f of them"),
        p("<code>Finset.univ \\ {0, 1}</code> is the set of all robots minus robots 0 and 1. The robots are "
          "anonymous, so it does not matter which two survive. The crashed robots stay forever where they started, "
          "outside the arc.",
          "Second, how each correct robot is turned in each round: the orientation after which the robot ends up "
          "shallower in the arc (orientation 1 if both are equally deep)."),
        block("orient", "The orientation of each robot"),
        p("In the proof by hand the adversary uses this choice only for a <b>symmetric</b> view, one that looks the "
          "same in both directions, such as 1·0·0 (alone): if the robot decides to move, the adversary sends it one "
          "step shallower. Lean's adversary turns every correct robot this way. For a symmetric view this is exactly "
          "the rule of the proof by hand. For a view that is not symmetric, the robot sees two different views in its "
          "two orientations and the algorithm may decide differently in each; the adversary takes whichever outcome "
          "is shallower."),
        block("next", "One round played by the adversary"),
        block("run", "The whole execution"),
        p("<code>next</code> is one round played by the adversary, and <code>run A a c₀ t</code> is the configuration "
          "at time <code>t</code>: start at <code>c₀</code> and play <code>next</code> <code>t</code> times. The "
          "last definition checks that this really is an FSYNC execution with the robots of <code>crashed f</code> "
          "crashed: crashed robots stay, and every correct robot moves to its target for an orientation that is 1 or "
          "−1."),
        block("adversary", "It is a legal execution")))

    b.append(sec("abstract", "Step 6", "From nodes to offsets",
        p("Now the main idea. The crashed robots never move and start outside the arc, so they stay outside. A robot "
          "at depth 2 or more sees its own node and its two neighbours, all inside the arc, so the only robot it can "
          "see is the other correct robot (Fact 1 of the proof by hand). Its view, and so its move, depends only on "
          "where the two correct robots are in the arc.",
          "So Lean forgets the ring and keeps only the offsets <code>j</code> and <code>k</code> of the two correct "
          "robots, each from 0 to 9. This is the <b>abstract model</b>."),
        fig_offsets(),
        p("First, the number of correct robots on offset <code>m</code>:"),
        block("acnt", "Counting by offsets"),
        p("Inside the arc this is the true count, as long as the crashed robots are outside:"),
        block("cnt_eq", "Fact 1: inside the arc only the correct robots are seen", only_statement=True),
        p("Next, where a robot on offset <code>j</code> goes when the other correct robot is on offset <code>k</code>, "
          "in each of its two orientations, and the adversary's choice, the shallower of the two:"),
        block("tplus", "Orientation 1"),
        block("tminus", "Orientation −1"),
        block("adeep", "The adversary's choice"),
        fig_views(),
        p("Deep in the arc a robot's view is one of four (<code>deep_views</code>): 1·0·0 (alone), 2·0·0 (both correct "
          "robots on its node, nobody next to it), 1·1·0 (the other robot on its first neighbour) and 1·0·1 (the other "
          "robot on its second neighbour). So only four entries of the algorithm matter there. <code>look p q u v</code> "
          "is the algorithm that decides <code>p</code>, <code>q</code>, <code>u</code> and <code>v</code> on these four "
          "views, and <code>tableOf A</code> copies those four entries from <code>A</code>:"),
        block("look", "A table on the four views"),
        block("tableOf", "The table of an algorithm"),
        p("Each entry is one of three actions, so there are 3 × 3 × 3 × 3 = 81 tables. Lean proves that deep in the "
          "arc an algorithm and its table move a robot alike:"),
        block("adeep_tableOf", "Only the table matters", only_statement=True),
        p("A robot at depth 1, or outside the arc, may see crashed robots, and the abstract model does not know where "
          "they are. So there it allows <b>any</b> step: from offset 0 (outside) to 0, 1 or 9, from offset 1 to 0, 1 or "
          "2, and from offset 9 to 0, 8 or 9. Deep in the arc it allows exactly the move that <code>adeep</code> "
          "computes."),
        block("amoves", "The moves of the abstract model"),
        p("Allowing more moves than can really happen is safe: if the robots cannot reach depth 5 even with these "
          "extra moves, they cannot reach it with the real ones. The proof by hand does the same: robots at depth at "
          "most 1 move arbitrarily.",
          "The key lemma connects the real ring to the abstract model. In a round of the adversary, the new offset of "
          "a correct robot <code>r</code> is one of the moves that <code>amoves</code> allows (<code>s</code> is the "
          "other correct robot):"),
        block("next_sound", "Every real round is a round of the abstract model", only_statement=True),
        p("Its proof has four cases, marked by comments in the file: the robot is outside the arc, on the end "
          "<code>a + 1</code>, on the end <code>a + 9</code>, or deep in the arc. Only the last needs real work: there "
          "the robot's view is computed from the offsets (<code>c0</code>, <code>c1</code>, <code>c2</code>), and the "
          "orientation chosen by <code>orient</code> is shown to give the move <code>adeep</code>.")))

    b.append(sec("invariant", "Step 7", "Invariant (J) and the kernel check",
        p("An <b>invariant</b> is a property that holds at the start and that every round keeps. The invariant (J) of "
          "the proof by hand says: no correct robot is at depth 5, and at most one is at depth 3 or more. In Lean, for "
          "the offsets <code>j</code> and <code>k</code> of the two correct robots:"),
        block("J", "Invariant (J)"),
        p("<code>!=</code> means \"is different from\", <code>&amp;&amp;</code> means \"and\", <code>!</code> means "
          "\"not\", and <code>decide</code> turns a statement such as <code>3 ≤ dep j</code> into true or false. "
          "<code>J</code> is a <code>Bool</code>: a value, true or false, that a computer can compute.",
          "Now the check. For a table <code>g</code>, go through all 100 pairs of offsets; whenever (J) holds, try "
          "every allowed move of both robots and check that (J) still holds:"),
        block("check", "Is (J) preserved?"),
        p("Does the check pass for all 81 tables? Lean answers by computing:"),
        block("check_all", "The kernel check"),
        p("<code>cases p &lt;;&gt; cases q &lt;;&gt; cases u &lt;;&gt; cases v</code> splits into the 81 tables, and "
          "<code>decide +kernel</code> asks Lean's <b>kernel</b> to evaluate <code>check</code> on each of them and "
          "confirm that the answer is <code>true</code>. The kernel is the small core of Lean that checks every proof, "
          "so this computation is as trustworthy as any other step. It does not use <code>native_decide</code>, a "
          "shortcut that would trust compiled code instead.",
          "This one theorem replaces the case analysis of the proof by hand, which treats the decisions S, B and A on "
          "view 1·0·1 separately. Then <code>check_spec</code> turns a passed check into a fact that can be used: if (J) "
          "holds now and both robots make allowed moves, (J) holds afterwards."),
        block("check_spec", "What the check says", only_statement=True)))

    b.append(sec("missing", "Step 8", "The node nobody visits",
        p("Everything is in place. The invariant is proved by <b>induction</b> on time: it holds at time 0, and if it "
          "holds at time <code>t</code> it holds at time <code>t + 1</code>, so it holds at every time."),
        block("run_inv", "The invariant holds forever"),
        ul("<b>Time 0</b> (<code>zero</code>): every robot is outside the arc, at offset 0, and (J) holds for the pair "
           "(0, 0): <code>decide</code> computes it.",
           "<b>From <code>t</code> to <code>t + 1</code></b> (<code>succ</code>): the crashed robots have not moved, so "
           "they are outside the arc (<code>hout</code>). <code>next_sound</code> says that robots 0 and 1 make moves of "
           "the abstract model (<code>h0</code>, <code>h1</code>). Then <code>check_all</code>, for the table of "
           "<code>A</code>, gives (J) again through <code>check_spec</code>."),
        p("(J) says that no correct robot is at offset 5, and the crashed robots are outside the arc, so no robot is "
          "ever at depth 5:"),
        block("run_depth_le_four", "No robot reaches depth 5", only_statement=True),
        p("And the last step puts it together: the arc of <code>exists_empty_arc</code>, the crashed robots "
          "<code>crashed f</code>, the execution <code>adversary A a c₀</code>, and the node <code>a + 5</code>, of "
          "depth 5, which nobody ever visits."),
        block("exists_execution_missing_node", "The last step"),
        p("The line <code>have : Fact (11 ≤ n) := ⟨by omega⟩</code> notes that 10(<i>f</i> + 2) ≥ 11, so the lemmas "
          "about offsets apply.")))

    b.append(sec("side", "Step 9", "The proof by hand and Lean, side by side",
        p("The opening comment of the Lean file lists each step of the <a href=\"crash-colours.html\">proof by hand</a> "
          "next to its Lean lemma. This table is read from the Lean file when the page is built:"),
        steps_table(),
        p("The Lean proof follows the proof by hand, with these differences:"),
        ul("<b>81 tables instead of 12.</b> The proof by hand reads the decision on view 1·0·1 (the other robot next to "
           "me) as one of S (stay), A (move away from it) and B (move toward it), and the decisions on 1·0·0 and 2·0·0 "
           "as stay or move: 3 × 2 × 2 = 12 tables. In Lean, a robot with the other robot next to it sees 1·1·0 in one "
           "orientation and 1·0·1 in the other, and the algorithm may decide differently in the two. For example, "
           "\"move to my first neighbour\" in both means toward the other robot in one orientation and away from it in "
           "the other. The adversary then picks the shallower outcome. With three actions on each of the four views, "
           "this gives 81 tables. One invariant, (J), covers all of them. For S and B the proof by hand shows more "
           "(no robot gets deeper than 2), which Lean does not need.",
           "<b>Any nine empty nodes.</b> The proof by hand uses the longest empty arc. Lean uses any nine consecutive "
           "empty nodes, which the pigeonhole principle gives directly.",
           "<b>One check instead of two cases.</b> The cases <i>p</i> ∈ {S, B} and <i>p</i> = A of the proof by hand "
           "are not separate Lean lemmas: the kernel checks (J) for all tables at once (<code>check_all</code>: 81 "
           "small checks, each over the 10 × 10 pairs of offsets).",
           "<b>Two choices that make the theorem stronger.</b> Crashes happen only at time 0, and a crashed robot on a "
           "node counts as a visit (see <a href=\"#model\">Step 1</a>).",
           "<b>Which rings.</b> Lean proves the theorem for every <i>f</i> ≥ 0, <i>f</i> = 0 included, on rings of at "
           "least 10(<i>f</i> + 2) nodes. The bound of 6 nodes for <i>f</i> = 1 in the proof by hand comes from a "
           "computer search and is not part of the Lean proof.")))

    b.append(sec("run", "Step 10", "Check it yourself",
        p("In the folder <code>Lean</code>, run <code>lake build</code>. Lean checks the whole project, this file "
          "included, once Mathlib is downloaded. Then add these lines to a file that imports "
          "<code>MobilityMatters.Theorems.RingCrash</code>:"),
        "<pre class=\"lean\"><code>#print axioms MobilityMatters.Theorems.RingCrash.no_perpetual_exploration\n"
        "-- depends on axioms: [propext, Classical.choice, Quot.sound]</code></pre>",
        p("These three are the standard axioms of Lean's mathematics. There is no <code>sorry</code> (an unfinished "
          "proof) and no <code>native_decide</code>.",
          "To see that the kernel check really checks, weaken invariant (J): in <code>J</code>, change both "
          "<code>3 ≤</code> to <code>2 ≤</code>, so that it says \"at most one robot at depth 2 or more\". Lean "
          "rejects <code>check_all</code> for all 81 tables, with messages like this one:"),
        "<pre><code>Tactic `decide` proved that the proposition\n"
        "  check (look Act.stay Act.stay Act.stay Act.stay) = true\nis false</code></pre>",
        p("Indeed, the two robots can stand at depth 1 at the two ends of the arc and both step to depth 2 in the same "
          "round.",
          "Or claim too much: replace <code>j != 5 &amp;&amp; k != 5</code> by "
          "<code>decide (dep j ≤ 3) &amp;&amp; decide (dep k ≤ 3)</code>, so that (J) says no robot reaches depth 4. "
          "Now Lean rejects <code>check_all</code> for exactly 9 tables: those with <code>u = .snd</code> and "
          "<code>v = .fst</code>, which move a robot away from the other robot in both orientations. This is decision "
          "A of the proof by hand, and with it a push can take a robot from depth 3 to depth 4. (One later proof, "
          "<code>run_depth_le_four</code>, was written for the real (J) and stops too.)",
          "<code>python3 search/depth_abstract.py</code> runs the abstract model of the proof by hand in Python for its "
          "12 tables and reports the deepest depth reached: 4 with decision A on 1·0·1, and 2 otherwise.")))

    b.append(sec("limits", "Step 11", "What it does not say",
        ul("It covers rings of at least 10(<i>f</i> + 2) nodes. For <i>f</i> = 1, the computer search of the proof by "
           "hand covers every ring of 6 or more nodes; Lean does not.",
           "Visibility one only. With a larger visibility, a robot deep in the arc could see further, and the case "
           "analysis would have to be redone.",
           "One colour only. With two colours, two robots can explore a ring without crashes [Ooshita2022Ring], so the "
           "starting point of the proof fails.",
           "The proof uses the adversary's freedom to turn each robot as it likes in each round. With a common chirality "
           "(all robots agree on clockwise) that freedom is gone, and the proof does not apply.",
           "Robots that see less (weak multiplicity detection, or none) are covered as well: their algorithms are among "
           "the functions <code>Algo</code>.",
           "It has not been peer reviewed.")))

    b.append(f"<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
             f"<a href=\"crash-colours.html\">The proof by hand</a> · "
             f"<a href=\"hand-lean.html\">The other proof by hand in Lean (three robots)</a> · "
             f"<a href=\"{SURVEY}\">Mobility Matters survey</a></p>")
    return render("Crash-tolerant exploration, checked by Lean", "".join(b))


if __name__ == "__main__":
    out = os.path.join(HERE, "crash-lean.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", out)
