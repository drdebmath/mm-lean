#!/usr/bin/env python3
"""Build site/new-result.html: the answer to a question the survey lists as open, with its Lean proof.

The page uses the shared shell of `site/layout.py` and the shared stylesheet `site/style.css`.

    python3 Lean/site/build_new_result.py
"""
import os
import re

from sitelib import LEAN, SURVEY, esc, highlight, problem_link, syntax_box
from proofrender import render

HERE = os.path.dirname(os.path.abspath(__file__))
SRC_REL = "MobilityMatters/Theorems/RingOblivious.lean"
CORE_REL = "MobilityMatters/Theorems/RingOblivious/Core.lean"
SOURCES = {path: open(os.path.join(LEAN, path), encoding="utf-8").read().split("\n")
           for path in (CORE_REL, SRC_REL)}
VARIANT = problem_link("exploration-luminous", "ring-async-perpetual")
PARENT = problem_link("exploration-luminous")


def declaration(name):
    """Locate a unique declaration and return its path, line and text."""
    pat = re.compile(r"^(?:def|theorem|lemma|abbrev|structure|inductive)\s+" + re.escape(name) + r"(?=[\s:(\[{]|$)")
    matches = []
    for path, lines in SOURCES.items():
        for i, line in enumerate(lines):
            if pat.match(line):
                start = i
                if i > 0 and lines[i - 1].rstrip().endswith("-/"):
                    start = i - 1
                    while not lines[start].lstrip().startswith("/--"):
                        start -= 1
                end = i
                while end + 1 < len(lines) and lines[end + 1].strip():
                    end += 1
                matches.append((path, start + 1, "\n".join(lines[start:end + 1])))
    if not matches:
        raise KeyError(name)
    if len(matches) != 1:
        raise ValueError(f"expected one definition of {name}, found {len(matches)}")
    return matches[0]


def decl(name):
    _, line, code = declaration(name)
    return line, code


def statement(name):
    """Only the statement of a theorem: up to `:= by`."""
    line, code = decl(name)
    return line, code.split(":= by")[0].rstrip() + " := by\n  …"


def block(name, cap, only_statement=False):
    path, line, code = declaration(name)
    if only_statement:
        code = code.split(":= by")[0].rstrip() + " := by\n  …"
    return (f"<div class=\"panel\"><div class=\"muted\">{cap} · <code>Lean/{path}</code>, line {line}</div>"
            f"<pre class=\"lean\"><code>{highlight(code)}</code></pre>{syntax_box(code)}</div>")


def sec(id_, step, title, *parts):
    return (f"<section id=\"{id_}\"><header><div class=\"step\">{step}</div><h2>{title}</h2></header>"
            + "".join(parts) + "</section>")


def p(*xs):
    return "<div class=\"prose\">" + "".join(f"<p>{x}</p>" for x in xs) + "</div>"


VIEWS = [
    ("1 · 0 · 0", "alone", "I am alone and see nobody on either side."),
    ("1 · 0 · 1", "end of a pair", "I am alone on my node; one neighbour is empty, the other has one robot."),
    ("1 · 0 · 2", "next to a tower", "I am alone; one neighbour is empty, the other has a tower of two."),
    ("1 · 1 · 1", "middle of a line", "I am alone; each neighbour has one robot."),
    ("2 · 0 · 0", "tower of two, alone", "Two of us share my node; both neighbours are empty."),
    ("2 · 0 · 1", "tower next to a robot", "Two of us share my node; one neighbour is empty, the other has one robot."),
    ("3 · 0 · 0", "tower of three", "All three of us share my node."),
]


def page():
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span><span>The result</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · Lean · a question the survey lists as open</div>"
         "<h1>Three robots without lights cannot keep exploring a ring</h1>"
         "<p class=\"lede\">The survey lists this as an open question: can three <b>oblivious</b> robots "
         "with <b>visibility</b> φ = 1 explore a <b>ring</b> <b>perpetually</b> under the SSYNC or ASYNC "
         "scheduler, or are two <b>colours</b> necessary? The answer is <b>no, they cannot</b>, so two colours "
         "are necessary. For rings of 9 or more nodes this already follows from Theorem 14 of [Ooshita2022Ring], "
         "though that paper does not state it (see Step 7). This page explains the question from the start, the idea "
         "of the proof, and how Lean checks it. The canonical Lean result is the "
         "<a href=\"hand-lean.html\">proof by hand</a> for rings of 7 or more nodes; "
         "the certificate proof on this page is an alternative derivation, not a second result. "
         "Lean formalizes SSYNC here, not the transfer to a native ASYNC model.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">The basics</a><a href=\"#question\">The question</a>"
         "<a href=\"#answer\">The answer</a><a href=\"#idea\">Why</a><a href=\"#lean\">The Lean proof</a>"
         "<a href=\"#run\">Check it yourself</a><a href=\"#limits\">What it does not say</a></nav></header>"]

    b.append(sec("basics", "Step 1", "The basics",
        p("Imagine a circular race track divided into <i>n</i> squares, and three identical toy robots on it. "
          "The track is a <b>ring</b>: its squares are its <b>nodes</b>, and two squares side by side are "
          "<b>neighbours</b>. Several robots may stand on the same node; a node with two or more robots is a "
          "<b>tower</b>.",
          "Each robot repeats <b>Look–Compute–Move</b> cycles. <b>Look:</b> it takes a <b>snapshot</b> of what it "
          "can see. <b>Compute:</b> it decides, by a rule (the <b>algorithm</b>) that is the same for all robots. "
          "<b>Move:</b> it stays, or steps to one of its two neighbours.",
          "These robots are as weak as robots can be:"),
        "<div class=\"prose\"><ul>"
        "<li><b>Myopic</b> with <b>visibility</b> φ = 1: a robot sees only its own node and its two neighbours, "
        "and how many robots stand on each.</li>"
        "<li><b>Oblivious</b>: a robot forgets everything at the end of each cycle.</li>"
        "<li>No <b>light</b>: some robots carry a lamp that shows one of <i>c</i> <b>colours</b> and serves as a "
        "tiny memory and message. Ours have none, which the survey writes as <i>c</i> = 1 colour.</li>"
        "<li>No <b>chirality</b>: the robots do not agree on clockwise. When a robot's two neighbours look the "
        "same, it cannot tell them apart.</li></ul></div>",
        p("A <b>scheduler</b> decides which robots act when. Think of it as an <b>adversary</b> that tries to make "
          "the algorithm fail, but must be <b>fair</b>: every robot acts again and again, forever.",
          "<b>FSYNC</b> (fully synchronous): in every round all robots look at the same moment and then all move. "
          "<b>SSYNC</b> (semi-synchronous): in every round the adversary picks <i>some</i> of the robots; they "
          "look at the same moment and move. <b>ASYNC</b>: the robots' cycles can overlap in any way. Every SSYNC "
          "execution is also an ASYNC execution in the usual mathematical interpretation, so an SSYNC "
          "impossibility transfers to ASYNC when their models match. This Lean development does not formalize "
          "that model-specific transfer.",
          "<b>Perpetual exploration</b>: every node of the ring is visited by some robot again and again, "
          "forever.")))

    b.append(sec("question", "Step 2", "The question",
        p(f"The survey's problem <a href=\"{PARENT}\">Exploration by luminous robots</a> has a variant "
          f"<a href=\"{VARIANT}\">Rings, ASYNC, perpetual, φ = 1</a>. Its open question reads:"),
        "<div class=\"panel\"><p><i>Can three oblivious robots (c = 1) with φ = 1 explore a ring perpetually under "
        "SSYNC or ASYNC, or are two colours necessary?</i></p></div>",
        p("What was known around it:"),
        "<div class=\"table-wrap\"><table><thead><tr><th>Robots</th><th>Colours</th><th>Scheduler</th><th>Perpetual exploration of a ring, φ = 1</th></tr></thead><tbody>"
        "<tr><td>2</td><td>any</td><td>SSYNC</td><td>impossible [Ooshita2022Ring]</td></tr>"
        "<tr><td>3</td><td>2</td><td>ASYNC</td><td>possible [Ooshita2022Ring]</td></tr>"
        "<tr><td>3</td><td>1</td><td>FSYNC</td><td>possible (the case f = 0 of [Ooshita2025Colors])</td></tr>"
        "<tr><td>3</td><td>1</td><td>SSYNC or ASYNC</td><td>listed as <b>open</b> by the survey; for <i>n</i> ≥ 9 it follows "
        "from [Ooshita2022Ring, Theorem 14] (see Step 7)</td></tr></tbody></table></div>",
        p("A related result is not the same question: without lights, <i>terminating</i> exploration "
          "(visit every node, then stop) is impossible under SSYNC [Datta2013Local]. That proof is about "
          "stopping, so it says nothing about exploring forever.")))

    b.append(sec("answer", "Step 3", "The answer",
        "<div class=\"panel\"><p><b>Theorem.</b> Take any ring with <i>n</i> ≥ 10 nodes, any algorithm for "
        "oblivious robots with visibility φ = 1, and any starting configuration of three robots. The SSYNC "
        "adversary has a fair execution in which some node is <b>never</b> visited.</p></div>",
        p("So three oblivious robots cannot explore a ring perpetually under SSYNC, and therefore not under "
          "ASYNC either under the usual matching-model interpretation. The Lean theorem itself is SSYNC; "
          "the ASYNC transfer and the two-colour upper bound [Ooshita2022Ring] are not proved here.",
          "The theorem is strong in several ways. The algorithm may depend on <i>n</i>. It may choose any "
          "starting configuration, towers included. The robots count exactly how many robots stand on each "
          "visible node, which is the most they could see. And the adversary needs only to keep each robot "
          "within one step of where it started."),
        "<div class=\"table-wrap\"><table><thead><tr><th>Ring size <i>n</i></th><th>Result</th><th>How it is known</th></tr></thead><tbody>"
        "<tr><td>10 or more</td><td>impossible</td><td>Lean proof (this page)</td></tr>"
        "<tr><td>5 to 9</td><td>impossible</td><td>exhaustive computer search over all algorithms and starts "
        "(<code>Lean/search/ring3.py</code>), not checked by Lean</td></tr>"
        "<tr><td>4</td><td>possible</td><td>the same search finds algorithms that work</td></tr>"
        "</tbody></table></div>"))

    rows = "".join(f"<tr><td><code>{a}</code></td><td>{b_}</td><td>{c}</td></tr>" for a, b_, c in VIEWS)
    b.append(sec("idea", "Step 4", "Why: the idea of the proof",
        p("<b>A robot has only seven possible snapshots.</b> With three robots in all, what a robot sees is "
          "three numbers: robots on its own node, on the emptier neighbour, on the fuller neighbour."),
        f"<div class=\"table-wrap\"><table><thead><tr><th>Snapshot</th><th>Name</th><th>What the robot sees</th></tr></thead><tbody>{rows}</tbody></table></div>",
        p("For each snapshot the algorithm can say <i>stay</i>, <i>step towards the emptier side</i> or "
          "<i>step towards the fuller side</i>. When both sides look the same (rows 1, 4, 5 and 7) the robot "
          "can only say <i>stay</i> or <i>move</i>, and the adversary picks the direction. That makes "
          "3 × 3 × 3 × 2⁴ = 432 algorithms in all, and nothing else matters.",
          "<b>The adversary's plan:</b> keep every robot within one step of where it started. Then the robots "
          "only ever stand on at most 3 × 3 = 9 nodes. On a ring of 10 or more nodes, some node is never "
          "visited.",
          "<b>An example.</b> Here is the algorithm that works under FSYNC: <i>a robot next to a tower steps "
          "away from it; a tower next to a robot steps towards it; everybody else stays.</i> Start with a tower "
          "of two and one robot beside it. Under FSYNC all three move together, the little group keeps its "
          "shape, and it crawls around the ring forever. Under SSYNC the adversary wakes only the single robot. "
          "It steps away, and now the tower and the robot are two nodes apart and cannot see each other. Each "
          "sees an empty neighbourhood, so each stays. The adversary then wakes everybody, again and again: "
          "nobody ever moves, and the execution is fair.",
          "For other algorithms the adversary does other things. It can rock a robot back and forth between "
          "two nodes, or move a robot one way and then let a neighbour's move undo it. A computer found such a "
          "plan for every algorithm and every start. Because a plan is a finite list of moves that ends in a "
          "repeating loop, it is called a <b>certificate</b>: anyone can check it step by step.")))

    b.append(sec("lean", "Step 5", "How Lean checks it",
        p("The Lean proof has two halves. A computation checks all the certificates. A proof shows that a "
          "certificate that passes the check really is a fair execution on the ring.",
          "<b>The model.</b> First, the ring and the robots. A configuration says where each of the three "
          "robots (<code>Fin 3</code>) stands on the ring <code>ZMod n</code>, the numbers 0 to n − 1 with "
          "wrap-around. <code>cnt c x</code> counts the robots on node <code>x</code>."),
        block("Algo", "An algorithm"),
        block("cnt", "Counting robots"),
        block("target", "Where a robot goes"),
        p("The adversary chooses <code>d</code>, which neighbour the robot calls \"first\". Choosing "
          "<code>d</code> at every activation is how Lean says the robots have no chirality."),
        block("Step", "One SSYNC round"),
        block("Execution", "A fair execution"),
        block("ExploresPerpetually", "Perpetual exploration"),
        p("<b>The theorem.</b> Lean accepts it only because the proof below it is complete."),
        block("exists_fair_execution_missing_node", "The main theorem", only_statement=True),
        block("no_perpetual_exploration", "The answer to the question", only_statement=True),
        p("<b>The steps of the proof.</b>"),
        "<div class=\"prose\"><ol>"
        "<li><b>From a ring to a line.</b> While each robot stays within one step of home, two robots "
        "that start more than three nodes apart never see each other. So only the small distances between "
        "the starting nodes matter, and every start on a ring of 10 or more nodes looks like one of 95 "
        "<i>patterns</i> on a line (<code>exists_pattern</code>).</li>"
        "<li><b>From an algorithm to a table.</b> Any algorithm gives a table of seven decisions "
        "(<code>canon</code>), and every move the table allows can be produced by choosing the robot's "
        "orientation (<code>realize</code>).</li>"
        "<li><b>The certificates.</b> For each pattern, a <i>decision tree</i> asks about the table one "
        "snapshot at a time and ends in a certificate: a short list of rounds that returns to an earlier "
        "state and activates every robot inside the loop. There are 430 certificates in "
        "<code>RingOblivious/Certs.lean</code>, generated by <code>Lean/search/emit_lean.py</code>.</li>"
        "<li><b>The check.</b> <code>certs_ok</code> is proved by <code>decide +kernel</code>: Lean's own "
        "kernel runs the checker <code>checkTree</code> on every tree, in about four seconds. If one move "
        "were illegal, Lean would reject the proof.</li>"
        "<li><b>Back to the ring.</b> A checked loop, repeated forever, is a fair SSYNC execution on the "
        "ring (<code>execution_of_cert</code>). Counting robots on the ring gives the same numbers as on the "
        "line (<code>cnt_place</code>), so every round is legal there too (<code>step_of_stepOK</code>).</li>"
        "<li><b>The missing node.</b> Robots stay on the nine nodes next to their starts; with "
        "<i>n</i> ≥ 10 one node is left out.</li></ol></div>",
        p("The computer's role is limited to <i>finding</i> the certificates. Whether they are right is "
          "decided by Lean, which does not trust the program that produced them.")))

    b.append(sec("run", "Step 6", "Check it yourself",
        p("From the <code>Lean</code> folder:"),
        "<pre><code>lake build MobilityMatters.Theorems.RingOblivious</code></pre>",
        p("Then ask Lean which basic assumptions (axioms) the theorem rests on, in a file with "
          "<code>import MobilityMatters.Theorems.RingOblivious</code>:"),
        "<pre class=\"lean\"><code>#print axioms MobilityMatters.Theorems.RingOblivious.no_perpetual_exploration\n"
        "-- depends on axioms: [propext, Classical.choice, Quot.sound]</code></pre>",
        p("These three are the standard axioms of Lean's mathematics. There is no <code>sorry</code> (an "
          "unfinished proof) and no <code>native_decide</code> (a shortcut that trusts compiled code).",
          "To redo the search: <code>python3 search/ring3.py 9</code> checks every algorithm on a ring of 9 "
          "nodes, <code>python3 search/certs2.py</code> rebuilds the decision trees, and "
          "<code>python3 search/emit_lean.py</code> writes them as Lean.")))

    b.append(sec("limits", "Step 7", "What it does not say",
        "<div class=\"prose\"><ul>"
        "<li>The proof on this page covers rings of 10 or more nodes. The <a href=\"human-proof.html\">proof by hand</a>, "
        "<a href=\"hand-lean.html\">also checked by Lean</a>, covers 7 or more; 5 and 6 nodes are covered only by the "
        "computer search.</li>"
        "<li>It is about three robots. With more robots, or with visibility φ ≥ 2, the question is different.</li>"
        "<li>In the model the adversary picks a robot's orientation afresh at each activation, as the survey "
        "does for robots without chirality (\"its snapshot is symmetric and the adversary chooses its "
        "direction\").</li>"
        "<li><b>It is not entirely new.</b> [Ooshita2022Ring] proves (Theorem 14, Appendix B of the arXiv version) "
        "that with two colours and <i>n</i> ≥ 9, every configuration in which all robots have the same colour is "
        "unsolvable under SSYNC. An algorithm without lights is a two-colour algorithm whose robots never change "
        "colour, so for <i>n</i> ≥ 9 our theorem follows. The paper does not state this consequence, and the survey "
        "lists the question as open. New here: rings of 5 to 8 nodes, the explicit statement, an adversary that keeps "
        "every robot within one step of its start, and a machine-checked proof.</li>"
        "<li>It has not been peer reviewed.</li></ul></div>"))

    b.append(f"<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
             f"<a href=\"lean-intro.html\">How the assumptions are built in Lean</a> · "
             f"<a href=\"{SURVEY}\">Mobility Matters survey</a></p>")
    return render("Three robots without lights cannot keep exploring a ring", "".join(b))


if __name__ == "__main__":
    out = os.path.join(HERE, "new-result.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", out)
