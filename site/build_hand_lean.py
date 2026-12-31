#!/usr/bin/env python3
"""Build site/hand-lean.html: how the proof by hand is written in Lean
(Lean/MobilityMatters/Theorems/RingObliviousHand.lean).

The page uses the shared shell of `site/layout.py` and the shared stylesheet `site/style.css`.

    python3 Lean/site/build_hand_lean.py
"""
import os
import re

from sitelib import LEAN, SURVEY, esc, highlight, problem_link, syntax_box
from proofrender import render, sec, p, ul  # noqa: F401  (re-exported)
from ringhand import HAND, MODEL, CORE, SRC, decl, model_source  # noqa: F401

HERE = os.path.dirname(os.path.abspath(__file__))
VARIANT = problem_link("exploration-luminous", "ring-async-perpetual")


def block(name, cap, f=HAND, only_statement=False):
    line, code = decl(name, f)
    if only_statement:
        code = re.split(r":= by|:=\n", code)[0].rstrip() + " := by\n  …"
    return (f"<div class=\"panel\"><div class=\"muted\">{cap} · <code>Lean/{f}</code>, line {line}</div>"
            f"<pre class=\"lean\"><code>{highlight(code)}</code></pre>{syntax_box(code)}</div>")


LEMMAS = [
    ("Lemma 1", "I", "no two robots on the same or neighbouring nodes", "trapped_iso"),
    ("Lemma 2", "P", "a pair, and a third robot apart", "trapped_pair"),
    ("Lemma 3", "T2", "a tower, and a third robot apart", "trapped_tower2"),
    ("Lemma 4", "T21", "a tower, and a third robot next to it", "trapped_tower21"),
    ("Lemma 5", "L", "three robots in a row", "six_line"),
    ("Lemma 6", "T3", "all three robots on one node", "six_tower3"),
]


def page():
    b = ["<nav class=\"crumbs\"><a href=\"index.html\">Home</a><span>/</span><a href=\"human-proof.html\">Proof by hand</a>"
         "<span>/</span><span>In Lean</span></nav>",
         "<header><div class=\"eyebrow\">Mobility Matters · Lean · the proof by hand, formalised</div>"
         "<h1>The proof by hand, checked by Lean</h1>"
         "<p class=\"lede\">The <a href=\"human-proof.html\">proof by hand</a> shows that three <b>oblivious</b> robots "
         "with <b>visibility</b> φ = 1 cannot explore a <b>ring</b> of at least 7 nodes <b>perpetually</b> under the "
         "<b>SSYNC</b> scheduler. This page shows how that proof is written in Lean, lemma by lemma, so that a computer "
         "checks every step. It starts from the basics.</p>"
         "<nav class=\"toc\" aria-label=\"Contents\"><a href=\"#basics\">Basics</a><a href=\"#theorem\">The theorem</a>"
         "<a href=\"#traps\">Traps</a><a href=\"#rounds\">One round</a><a href=\"#lemmas\">The six lemmas</a>"
         "<a href=\"#shapes\">Every shape</a><a href=\"#run\">Check it yourself</a><a href=\"#limits\">Limits</a></nav>"
         "</header>"]

    b.append(sec("basics", "Start", "The basics",
        p("<b>Lean</b> is a programming language in which you can write mathematics: definitions, statements and "
          "proofs. Lean checks every step of a proof. If a step does not follow, Lean refuses the proof and says where "
          "it went wrong. Nothing has to be taken on trust except Lean itself.",
          "The question comes from the survey's problem <i>Exploration by luminous robots</i>, variant "
          f"<a href=\"{VARIANT}\">Rings, ASYNC, perpetual, φ = 1</a>. Three robots stand on the <b>nodes</b> of a "
          "ring. Each one sees only its own node and the two next to it, and counts the robots there. They have no "
          "memory and no lights (one <b>colour</b>), and they cannot tell left from right. In each round the "
          "<b>scheduler</b>, an adversary, wakes some of the robots, and it must wake every robot again and again "
          "(it is <b>fair</b>). The robots want every node to be visited again and again, forever.",
          "The proof by hand shows that the scheduler can always trap the robots on at most 6 nodes. The Lean file "
          "<code>Lean/" + HAND + "</code> says exactly the same thing, in the same order, in a form Lean can check.")))

    b.append(sec("theorem", "Step 1", "The theorem",
        p("This is the statement Lean proves. Read it as: for every ring size <code>n</code> of at least 7 "
          "(<code>7 ≤ n</code>), every algorithm <code>A</code> and every starting configuration <code>c₀</code>, "
          "there is a fair execution <code>e</code> that does <b>not</b> explore perpetually."),
        block("no_perpetual_exploration", "The theorem"),
        p("The shared definitions below make both Lean proofs talk about the same robots and the same scheduler. "
          "Here is what a fair SSYNC execution is:"),
        block("Step", "One round of the scheduler", model_source("Step")),
        block("Execution", "A fair execution", model_source("Execution")),
        p("<code>Step A c S c'</code> says: the scheduler wakes the robots in the set <code>S</code>. Each awake "
          "robot looks, and moves as the algorithm says, with an orientation <code>d = 1</code> or "
          "<code>d = -1</code> that the scheduler chooses. The others stay. An <code>Execution</code> is an endless "
          "sequence of such rounds in which every robot is woken again and again (<code>fair</code>).")))

    b.append(sec("traps", "Step 2", "Traps",
        p("The proof by hand calls a configuration <i>safe</i> when the scheduler can go round in a loop from it "
          "forever. In Lean this is <code>Trapped A c S</code>: there is a fair execution from <code>c</code> in "
          "which every robot stays on the nodes of the set <code>S</code>."),
        block("Trapped", "A trap"),
        p("Three facts build every trap in the proof:"),
        ul("<code>Trapped.cons</code>: one legal round first, then a trap, is again a trap.",
           "<code>Trapped.cycle</code>: a list of rounds that comes back to where it started and wakes every robot "
           "can be repeated forever. That gives a fair execution.",
           "<code>Trapped.frozen</code>: if nobody moves when everyone is woken, the loop has a single round."),
        block("Trapped.cycle", "Repeating a loop forever", only_statement=True)))

    b.append(sec("rounds", "Step 3", "Checking one round",
        p("A robot's <b>view</b> is three numbers: the robots on its node, on the emptier neighbour and on the "
          "fuller neighbour. The algorithm's decision on a view is <code>code A o a b</code>:",
          "<code>0</code> means stay. <code>1</code> means move towards the emptier side, or simply \"move\" when both "
          "sides look the same, in which case the scheduler chooses the direction. <code>2</code> means move towards "
          "the fuller side. In the proof by hand these are S, A (or M) and B."),
        block("step_of", "A round is legal if every woken robot's move is allowed"),
        p("To check a concrete round, the proof writes positions as <code>sm x k</code>, \"the node <code>k</code> "
          "steps from <code>x</code>\", and <code>fr x w k</code>, \"<code>k</code> steps from the third robot's "
          "node <code>x + w</code>\". On a ring of at least 7 nodes, two nodes at most 6 steps apart are equal only "
          "if the steps are equal. This is the one place where <code>7 ≤ n</code> is used:"),
        block("sm_inj", "Why the ring must have at least 7 nodes"),
        p("The tactic <code>rnd E</code> checks a round in which robot <i>r</i> moves by <code>E r</code>. For each "
          "woken robot it counts the robots on its node and its two neighbours, looks up the decision and checks "
          "the move."),
        block("rnd", "A shorthand for checking a round")))

    rows = "".join(f"<tr><td>{a}</td><td><b>{s}</b></td><td>{esc(d)}</td><td><code>{l}</code></td></tr>"
                   for a, s, d, l in LEMMAS)
    b.append(sec("lemmas", "Step 4", "The six lemmas",
        p("Each lemma of the proof by hand is a Lean theorem about one <b>shape</b> of configuration:"),
        "<div class=\"table-wrap\"><table><thead><tr><th>Proof by hand</th><th>Shape</th><th>Robots</th><th>Lean</th>"
        f"</tr></thead><tbody>{rows}</tbody></table></div>",
        p("<b>Lemma 1</b> in full. If no two robots are on the same or neighbouring nodes, every robot sees "
          "1·0·0. If the decision there is stay, nothing moves (<code>Trapped.frozen</code>). If it is move, the "
          "scheduler wakes everyone and moves all three one step the same way, then back "
          "(<code>Trapped.cycle</code> with two rounds). The six nodes are the robots' nodes and the nodes next "
          "to them in that direction."),
        block("trapped_iso", "Lemma 1"),
        p("<b>Lemma 2</b> in full. It splits on the decision <code>p</code> on 1·0·1 (an end of a pair) and "
          "<code>s₁</code> on 1·0·0. Each case lists its rounds, for example <code>rnd ![1, -1, 0]</code>: the pair "
          "swaps while the third robot stays. Lean checks every one of them."),
        block("trapped_pair", "Lemma 2"),
        p("Lemmas 3 to 6 are written the same way. Here are their statements:"),
        block("trapped_tower2", "Lemma 3", only_statement=True),
        block("trapped_tower21", "Lemma 4", only_statement=True),
        block("six_line", "Lemma 5", only_statement=True),
        block("six_tower3", "Lemma 6", only_statement=True)))

    b.append(sec("shapes", "Step 5", "Every configuration has one of the six shapes",
        p("The lemmas are stated with the robots in a fixed order, for example the pair as robots 0 and 1. The robots "
          "are anonymous, so renaming them changes nothing:"),
        block("six_perm", "Renaming the robots", only_statement=True),
        p("Then a case split finds the shape of any configuration. Are two robots on one node? Are two on "
          "neighbouring nodes? If neither, the shape is I."),
        block("six_any", "Every configuration", only_statement=True),
        p("Finally, at most 6 nodes are ever occupied and the ring has at least 7, so one node is never visited:"),
        block("exists_fair_execution_missing_node", "The last step")))

    b.append(sec("run", "Step 6", "Check it yourself",
        p("In the folder <code>Lean</code>, run <code>lake build</code>. Lean checks the whole project, this file "
          "included, in about half a minute once Mathlib is downloaded. Then add these lines to a file that "
          "imports <code>MobilityMatters.Theorems.RingObliviousHand</code>:"),
        "<pre class=\"lean\"><code>#print axioms MobilityMatters.Theorems.RingOblivious.Hand.no_perpetual_exploration\n"
        "-- depends on axioms: [propext, Classical.choice, Quot.sound]</code></pre>",
        p("These three are the standard axioms of Lean's mathematics. There is no <code>sorry</code> (an "
          "unfinished proof) and no <code>native_decide</code> (a shortcut that trusts compiled code).",
          "To see that Lean really checks the moves, change one of them. Replace <code>rnd ![1, -1, 0]</code> "
          "(the pair swaps) with <code>rnd ![1, 1, 0]</code> (both move the same way): Lean rejects the proof.",
          "<code>python3 search/human.py 7 12</code> runs the same adversary in Python against all 432 decision tables "
          "and every start, and reports at most 6 nodes occupied.")))

    b.append(sec("limits", "Step 7", "What it does not say",
        ul("Rings of 5 and 6 nodes are not covered by this proof; there, only the computer search "
           "(<code>search/ring3.py</code>) shows that the scheduler wins. On 4 nodes some algorithms do explore "
           "perpetually.",
           "For rings of 9 or more nodes the result already follows from Theorem 14 of [Ooshita2022Ring] "
           "(Ooshita and Tixeuil), though that paper does not state it. See the "
           "<a href=\"human-proof.html#7-what-was-known\">proof by hand, §7</a>.",
           "The proof uses the scheduler's freedom to choose the direction of a robot whose view is symmetric. "
           "With a common chirality that freedom is gone, and the proof does not apply.",
           "It has not been peer reviewed.")))

    b.append(f"<p class=\"muted\" style=\"padding-top:20px\"><a href=\"index.html\">← Home</a> · "
             f"<a href=\"human-proof.html\">The proof by hand</a> · <a href=\"new-result.html\">The result</a> · "
             f"<a href=\"{SURVEY}\">Mobility Matters survey</a></p>")
    return render("The proof by hand, checked by Lean", "".join(b))


if __name__ == "__main__":
    out = os.path.join(HERE, "hand-lean.html")
    with open(out, "w", encoding="utf-8") as f:
        f.write(page())
    print("wrote", out)
