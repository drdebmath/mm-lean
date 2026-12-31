#!/usr/bin/env python3
"""Build site/crash-terminating-lean.html: how the proof of Theorem A of
Lean/proof/crash-terminating.md is written in Lean
(Lean/MobilityMatters/Theorems/RingCrashTerminating.lean).

Every piece of Lean code on the page is read from the Lean source when the page is built, so the
page never drifts from the code.

The page uses the shared shell of `site/layout.py` and the shared stylesheet `site/style.css`.

    python3 Lean/site/build_crash_terminating_lean.py
"""
import os
import re

from sitelib import LEAN, SURVEY, esc, highlight, problem_link, syntax_box
from proofrender import p, render, sec, ul

HERE = os.path.dirname(os.path.abspath(__file__))
CRASH = "MobilityMatters/Theorems/RingCrashTerminating.lean"
SRC = open(os.path.join(LEAN, CRASH), encoding="utf-8").read().split("\n")
VARIANT = problem_link("exploration-luminous", "ring-fsync-perpetual-crash")


def decl(name):
    """The declaration `name`, with its docstring and a preceding `variable … in` line:
    (line, code)."""
    pat = re.compile(r"^(?:def|theorem|lemma|abbrev|structure|inductive)\s+"
                     + re.escape(name) + r"(?=[\s:(\[{]|$)")
    for i, line in enumerate(SRC):
        if pat.match(line):
            start = i
            if i > 0 and SRC[i - 1].rstrip().endswith("-/"):
                start = i - 1
                while not SRC[start].lstrip().startswith("/--"):
                    start -= 1
            if start > 0 and re.match(r"^variable\b.*\bin\s*$", SRC[start - 1]):
                start -= 1
            end = i
            while end + 1 < len(SRC) and SRC[end + 1].strip():
                end += 1
            return start + 1, "\n".join(SRC[start:end + 1])
    raise KeyError(name)


def block(name, cap, only_statement=False):
    """The declaration `name`, with its docstring, as a panel of Lean code."""
    line, code = decl(name)
    if only_statement:
        code = re.split(r":= by|:=\n", code)[0].rstrip() + " := by\n  …"
    return (f"<div class=\"panel\"><div class=\"muted\">{cap} · <code>Lean/{CRASH}</code>, line {line}</div>"
            f"<pre class=\"lean\"><code>{highlight(code)}</code></pre>{syntax_box(code)}</div>")


def docstring():
    """The module docstring, as prose."""
    i = next(k for k, l in enumerate(SRC) if l.startswith("/-!"))
    j = next(k for k in range(i + 1, len(SRC)) if SRC[k].strip() == "-/")
    out = []
    for line in SRC[i + 1:j]:
        line = re.sub(r"^> ?", "", line)
        if line.startswith("#"):
            out.append(f"<h3>{esc(line.lstrip('# '))}</h3>")
        elif line.startswith("* ") or line.startswith("- "):
            out.append(f"<p>{esc(line[2:])}</p>")
        elif line.strip():
            out.append(f"<p>{esc(line)}</p>")
    return "".join(out)


def axioms():
    """The `#print axioms` lines of the file, and the axioms they name."""
    out = []
    for line in SRC:
        if line.startswith("#print axioms"):
            out.append(line.strip())
    return out


def steps():
    """The numbered steps of the proof, from the comments in the source."""
    out = []
    for i, l in enumerate(SRC):
        m = re.match(r"^    -- (Step \d+.*|Fact \d+.*|Lemma C.*|The gap.*|Counting.*)$", l.strip())
        if m:
            out.append((i + 1, m.group(1)))
    return out


def page():
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span>"
         "<a href=\"reports.html\">Reports</a><span>/</span>"
         "<a href=\"report-crash-terminating.html\">Crash-tolerant terminating exploration</a>"
         "<span>/</span><span>In Lean</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · Lean · the terminating "
         "crash proof, formalised</div>",
         "<h1>Crash-tolerant terminating exploration, checked by Lean</h1>",
         "<p class=\"lede\">The <a href=\"report-crash-terminating.html\">report</a> shows that, when up to "
         "<i>f</i> robots may <b>crash</b>, <i>f</i> + 2 <b>robots</b> cannot explore a <b>ring</b> "
         "<b>terminating</b>: the extra robot of the known upper bound is necessary, for every <i>f</i>. "
         "This page shows how that proof is written in Lean, step by step, so that a computer checks "
         "every step, for every <i>f</i> and every number of colours. It starts from the basics.</p>",
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a><a href=\"#model\">The model</a>"
         "<a href=\"#theorem\">The theorem</a><a href=\"#fact1\">Fact 1</a><a href=\"#gap\">A gap</a>"
         "<a href=\"#lemma\">Lemma C</a><a href=\"#counting\">Counting</a><a href=\"#run\">Check it yourself</a>"
         "<a href=\"#limits\">Limits</a></nav>",
         "</header>"]

    b.append(sec("basics", "Start", "The basics",
        p("<b>Lean</b> is a programming language in which you can write mathematics: definitions, "
          "statements and proofs. Lean checks every step of a proof. If a step does not follow, Lean "
          "refuses the proof and says where it went wrong. Nothing has to be taken on trust except "
          "Lean itself.",
          "The question comes from the survey's problem <i>Exploration by luminous robots</i>, variant "
          f"<a href=\"{VARIANT}\">Rings, FSYNC, perpetual, up to f crashes</a>, and from the "
          "conclusion of Ooshita et al. (OPODIS 2024), which asks whether the one extra robot and the "
          "one extra colour of the known upper bound are really needed.",
          "A team of identical <b>robots</b> stands on the <b>nodes</b> of a <b>ring</b> of <i>n</i> "
          "nodes. Each robot sees the nodes at distance at most <b>visibility</b> φ, and it may carry a "
          "<b>light</b> with one of <i>c</i> <b>colours</b>. The <b>scheduler</b> is <b>FSYNC</b>: in "
          "every round every robot looks and moves at the same time. Up to <i>f</i> robots may "
          "<b>crash</b>: they stop for good, stay where they are, and the others cannot tell them "
          "from robots that merely choose to stay.",
          "<b>Terminating exploration</b> means that every node is visited, and that from some time on "
          "no correct robot moves or changes colour. The report proves that <i>f</i> + 2 robots cannot "
          "do this, whatever the colours, the visibility and the scheduler: so at least <i>f</i> + 3 "
          "robots are needed, for every <i>f</i>.")))

    b.append(sec("model", "Step 1", "The model in Lean",
        p("The file is <code>Lean/" + CRASH + "</code>. A robot is a node and a colour; an algorithm "
          "turns a view into a move and a new colour; a configuration says where every robot is."),
        block("Config", "A configuration"),
        block("Algo", "An algorithm"),
        block("Execution", "An execution, with crashes"),
        p("<code>Execution</code> is the whole game: a sequence of configurations that starts at the "
          "initial one, and in which every round either freezes the robots that have crashed "
          "(<code>i ∈ C ∧ T ≤ t</code>) or moves every other robot to the place its algorithm "
          "chooses, for an orientation the adversary picks. The set <code>C</code> of crashed robots "
          "and the time <code>T</code> they crash at are the adversary's choice, so the theorem "
          "quantifies over them.",
          "A <b>view</b> is the multiset of colours on each of the nodes the robot can see, in its own "
          "orientation. <code>view φ c i ε</code> puts, at offset <code>j</code>, the robots on the "
          "node <code>c i + ε j</code>: offset 0 is the robot's own node, offset 1 the neighbour it "
          "calls \"first\", offset −1 the one it calls \"second\". A robot that sees no other robot "
          "has the same view whichever way it is turned, and then the adversary chooses the "
          "direction. That is the only freedom the adversary has, and it is all the proof needs.")))

    b.append(sec("theorem", "Step 2", "The theorem",
        p("This is what Lean proves. Read it as: for every <code>f</code>, every visibility "
          "<code>φ</code>, every type of colours, every algorithm <code>A</code> for <code>f + 2</code> "
          "robots and every initial pattern <code>P</code>, there are a time <code>T</code> and a size "
          "<code>N₀</code> such that on every ring of <code>n ≥ N₀</code> nodes, one of two things "
          "happens: some fault-free execution is <b>not</b> a terminating exploration (it does not "
          "terminate, or it leaves a node unvisited), or there is a set <code>C</code> of at most "
          "<code>f</code> robots that crash at time <code>T</code> and an execution in which some node "
          "is never visited."),
        block("theoremA", "The theorem"),
        p("The corollary says the same thing without the two cases: no algorithm for <code>f + 2</code> "
          "robots solves crash-tolerant terminating exploration from a fixed pattern on all large "
          "rings, whatever the visibility and the colours."),
        block("not_solves", "The corollary"),
        p("The order of the quantifiers matters. The algorithm and the initial pattern come first, so "
          "the algorithm may be designed for the given <i>f</i> and <i>n</i>, and the robots may start "
          "anywhere: it does not help them. The adversary chooses its crashes and its execution only "
          "afterwards.")))

    b.append(sec("fact1", "Step 3", "Fact 1: the ring is the line, taken mod n",
        p("The proof works on the infinite line <b>ℤ</b>, where the robots cannot walk around each "
          "other unnoticed. On a ring of <i>n</i> nodes, two robots see each other \"around the ring\" "
          "only if their line positions differ by at least <i>n</i> − φ. So as long as no two robots "
          "are that far apart, a robot sees on the ring exactly what it sees on the line, and the ring "
          "execution is the line execution taken mod <i>n</i>.",
          "That is the content of <code>toRing</code>: it takes a run on the line and gives an execution "
          "on the ring, provided the hypothesis on the distances holds."),
        block("toRing", "From the line to the ring", only_statement=True),
        block("act_cast", "A robot acts the same way on the ring and on the line")))

    b.append(sec("gap", "Step 4", "A gap between the robots",
        p("The first thing the adversary tries is the fault-free run in which every symmetric view is "
          "resolved to the right. If the robots in that run never spread out, the run stays in a short "
          "arc of the line, and on a big ring some node is never visited: the algorithm fails without "
          "any crash at all. So the robots must spread out. At the first time <code>T</code> at which "
          "two of them are far apart, the <code>f + 2</code> robots leave a gap of at least "
          "<code>g = 3 φ + 3</code> empty nodes between two consecutive occupied nodes.",
          "<code>exists_gap</code> is that step: from <code>k</code> robots whose spread exceeds "
          "<code>(g − 1)(k − 1)</code> it finds a robot <code>a</code> with a gap of <code>g</code> on "
          "its right, and a robot beyond that gap."),
        block("exists_gap", "The gap", only_statement=True),
        p("The adversary now crashes every robot but one on each side of the gap: that is "
          "<code>k − 2 = f</code> crashes, all at the same instant. Two correct robots are left, one on "
          "each side, and they are kept apart by the adversary.")))

    b.append(sec("lemma", "Step 5", "Lemma C: a lone robot can be kept inside",
        p("A robot that is alone has a symmetric view, so the adversary chooses the way it moves; the "
          "adversary always sends it inwards, towards the group of crashed robots on its side. The "
          "robot then stays within <code>φ + 1</code> of that group, for ever.",
          "The two correct robots are kept on their own sides, and each of them stays out of the "
          "middle of the gap. So the middle of the gap is never visited, and the run fails to explore."),
        block("lemmaC_step", "Lemma C, one round"),
        p("<code>orient</code> is the adversary's rule: it picks the orientation whose target is nearer "
          "to the interval of crashed robots. <code>dist lo hi v</code> is the distance from a node to "
          "that interval. The hypothesis of the lemma says: if the robot is at distance <code>φ + 1</code> "
          "from the interval, then it sees no robot at all, so its view is symmetric and the adversary "
          "may choose the direction. The conclusion is that the robot is again within distance "
          "<code>φ + 1</code> after the round. An induction over the rounds keeps both robots on their "
          "own side.")))

    b.append(sec("counting", "Step 6", "Counting: a node is never visited",
        p("After the crash, all the robots stay in a short arc of the line: the crashed ones do not "
          "move, and the two correct ones are kept inside their regions. On a ring with more nodes "
          "than that arc has, some node is never visited."),
        block("exists_unvisited", "A node of the ring is never visited", only_statement=True),
        p("The number of nodes needed is <code>2 W + 3 φ + 4</code>, where <code>W</code> is the reach "
          "of the pattern <code>P</code> plus the time <code>T</code>. The theorem therefore says: for "
          "every <i>f</i>, every <i>φ</i>, every number of colours and every algorithm, there is a "
          "<code>N₀</code> such that the algorithm fails on every ring of at least <code>N₀</code> "
          "nodes.")))

    b.append(sec("run", "Run it", "Check it yourself",
        p("The last lines of the file ask Lean which axioms the two theorems use. The answer is "
          "<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>: the three "
          "axioms of Lean's standard library, and nothing else. In particular there is no "
          "<code>sorry</code>: the proof is complete."),
        "<div class=\"panel\"><div class=\"muted\">the last lines of <code>Lean/" + CRASH + "</code></div>"
        "<pre class=\"lean\"><code>" + highlight("\n".join(axioms())) + "</code></pre></div>",
        p("To run the check yourself, in the root of the repository:"),
        "<div class=\"panel\"><pre><code>lake build MobilityMatters.Theorems.RingCrashTerminating</code></pre></div>",
        p("The file is part of the library, so <code>lake build</code> checks it too. The companion "
          "file <code>Lean/MobilityMatters/Theorems/RingCrash.lean</code> is the <i>perpetual</i> "
          "version of the same argument, and has its own page: "
          "<a href=\"crash-lean.html\">crash-tolerant exploration, checked by Lean</a>.")))

    b.append(sec("limits", "Limits", "What the formalisation does and does not say",
        ul("The theorem speaks about a fixed initial pattern, the way the survey's setting is "
           "described. Remark A.3 of the report removes that restriction, but only on the side of the "
           "paper, not in Lean.",
           "The scheduler is FSYNC. The impossibility for the other schedulers follows from FSYNC, "
           "since an FSYNC run is also a legal run of the others.",
           "The Lean file is the <i>terminating</i> version of the argument. The perpetual version, "
           "with the empty arc of nine nodes and the depth invariant, is in "
           "<a href=\"crash-lean.html\">crash-lean.html</a>.",
           "The colours are arbitrary: the proof never uses how many there are, only that a robot "
           "sees the colours of the robots around it.")))

    b.append("<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
             "<a href=\"reports.html\">All reports</a> · "
             f"<a href=\"{SURVEY}\">Mobility Matters survey</a> · source: <code>Lean/{CRASH}</code></p>")
    return render("Crash-tolerant terminating exploration, checked by Lean", "\n".join(b))


def main():
    out = os.path.join(HERE, "crash-terminating-lean.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", os.path.relpath(out, HERE))


if __name__ == "__main__":
    main()
