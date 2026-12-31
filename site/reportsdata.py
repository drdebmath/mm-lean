"""The curated list of the reports and the badges of their statuses: what the home page and the
reports index both show.

Moved out of `build_reports.py` on 24 Nov 2026 (the home page, in `build_assumptions.py`, used to
import that builder for it).  Pure data: nothing is read at import.
"""
import re

from sitelib import INTERNAL_SLUG_RE  # noqa: F401

# slug, title, the survey problem, the variant, one line of verdict, the status
REPORTS = [
    ("dispersion-ring", "Terminating O(1)-bit dispersion of anonymous randomized agents on rings",
     "dispersion", "ring",
     "In the model of the papers that ask the question, a terminated agent cannot be told apart "
     "from an empty node, and then no uniform algorithm can terminate: the answer is no. With one "
     "extra bit of sensing, the answer is yes, trivially.",
     "Solved, both ways"),
    ("dispersion-promise", "Terminating dispersion on rings: the promise k = n, and the promise k = o(n)",
     "dispersion", "ring",
     "Under the promise k = n there is an O(1)-bit algorithm that succeeds with probability 1. "
     "With no promise the success probability tends to 0. With the promise k ≤ f(n) there is a "
     "dichotomy.",
     "Solved, three sub-questions"),
    ("torus-two-colours", "Three robots, two colours, phi = 1, perpetual torus exploration",
     "exploration-luminous", "torus-fsync-perpetual",
     "Two colours suffice to explore a C x R torus perpetually if and only if 3 does not divide "
     "both sides: the 'if' half by Algorithm B, the 'only if' half proved without a search in "
     "the reports below. So no single three-robot, two-colour algorithm explores every torus: "
     "the paper's conjecture holds in its uniform form and is false torus by torus.",
     "Solved"),
    ("grid-three-robots", "Terminating grid exploration: three robots suffice",
     "exploration-luminous", "grid-fsync-stop",
     "Three robots with three colours explore a grid and stop, with no common chirality, from a "
     "corner start, towers allowed. The follow-up report shows that two are impossible and that "
     "three suffice with two colours, so three is optimal.",
     "Superseded by the follow-up"),
    ("grid-two-robots", "Terminating grid exploration: two robots are impossible",
     "exploration-luminous", "grid-fsync-stop",
     "Two robots cannot explore a grid, with any number of colours, so three is optimal. Three "
     "robots with two colours suffice, which beats the five robots of the published algorithm.",
     "Solved"),
    ("exploration-known-n", "Is Omega(log n) memory necessary for exploration with stop when n is known?",
     "exploration", "known-n",
     "Yes: stopping alone forces the agent to count, and traps work at every fixed size of graph, "
     "so an agent that knows n needs at least n states. The survey records less than is known.",
     "Solved"),
    ("crash-terminating", "Crash-tolerant terminating ring exploration: the extra robot is necessary",
     "exploration-luminous", "ring-fsync-perpetual-crash",
     "With up to f crashes, f + 2 robots cannot terminate, for any number of colours, any "
     "visibility and any scheduler. So the extra robot of the OPODIS 2024 upper bound is "
     "necessary, for every f.",
     "Solved, the core question"),
    ("crash-colours", "Crash-tolerant ring exploration: f + 2 robots need two colours",
     "exploration-luminous", "ring-fsync-perpetual-crash",
     "With up to f crashes, f + 2 oblivious robots cannot explore a ring perpetually, so the "
     "optimal number of robots needs at least two colours. Proved by hand and checked by Lean.",
     "Solved, formalised in Lean"),
    ("trees-known-n", "Tree exploration with stop when n is known",
     "exploration", "trees-stop",
     "Exploration with return needs Theta(log n) bits whatever the robot knows. With stop, "
     "Omega(log log n) bits are necessary even on trees of maximum degree 3, which improves the "
     "published bound exponentially.",
     "Partly solved"),
    ("torus-two-colours-structural", "The torus with two colours: a structural analysis",
     "exploration-luminous", "torus-fsync-perpetual",
     "Without a search: a correct algorithm must keep two differently coloured robots glued into a "
     "rigid pair with a frozen third robot, and at every meeting the pair must turn with the roles "
     "rotating; the resulting pattern sweeps a line that advances by three nodes per cycle, which "
     "is where the factor 3 comes from.","Part of the proof of Statement S"),
    ("grid-one-colour", "Terminating grid exploration with one colour and towers",
     "exploration-luminous", "grid-fsync-stop",
     "The expectation is that three oblivious robots cannot explore a grid terminatively, even "
     "with towers, but it is not proved: the analysis shows that every interior view is "
     "mirror-symmetric, that a tower is invisible to three robots, and that the only viable "
     "configuration is a tower plus a lone robot confined to one line.",
     "Not proved, sharply narrowed"),
    ("crash-terminating-colours", "How many colours do the f + 3 robots need?",
     "exploration-luminous", "ring-fsync-perpetual-crash",
     "At least floor((f+2)/2) + 1 colours: two robots of the same colour are as immobile as "
     "one-colour robots, and the pigeonhole principle finds such a pair on the far side of the "
     "gap. So two colours do not suffice for any f >= 2.",
     "Solved, one small case open"),
    ("trees-known-n-every-n", "Tree exploration with stop when n is known: every n, not infinitely many",
     "exploration", "trees-stop",
     "The single-size machinery is now precise: a run that misses a node fails at every larger "
     "size. Under the hypothesis that the robot halts somewhere on a small deep tree this gives "
     "Omega(log log n) bits for every large n; the missing sentence is supplied by the closure "
     "report (trees-known-n-every-n-closure), refereed.",
     "Solved, by the closure report"),
    ("dispersion-promise-mid", "Dispersion under the promise k <= f(n): the middle regime",
     "dispersion", "ring",
     "The obstruction is sharpened and the natural constructions are killed, but the regime "
     "sqrt(n) <= f(n) <= alpha n is still open. The promise k >= 2 does not help, and neither "
     "does the promise n - k <= h.",
     "Partly solved"),
    ("torus-two-colours-status", "The torus with two colours: where the proof stands",
     "exploration-luminous", "torus-fsync-perpetual",
     "The map of the whole proof: five of the six open items of the structural report are "
     "closed, and Statement S is proved: on a torus with 3 | C and 3 | R, three robots with two "
     "colours cannot explore perpetually. The map also records the forty-one corrections found "
     "on the way and what the refereeing confirmed.",
     "The map: Statement S is proved"),
    ("torus-two-colours-cluster", "The torus with two colours: the cluster configurations",
     "exploration-luminous", "torus-fsync-perpetual",
     "Item (O1) of the structural report: the classification of the configurations of three "
     "robots, and the case analysis of the cluster shapes. From a cluster, the adversary "
     "reaches a fatal configuration or the travelling configuration within four rounds.","Part of the proof of Statement S"),
    ("torus-two-colours-meetings", "The torus with two colours: the meetings",
     "exploration-luminous", "torus-fsync-perpetual",
     "Items (O2), (O3a) and (O4): the exhaustive list of the cluster configurations, the "
     "analysis of the side meeting, and the spacing of the only surviving pattern, which is 3 "
     "for both choices of the turn direction.","Part of the proof of Statement S"),
    ("torus-two-colours-colours", "The torus with two colours: the colour-change bits",
     "exploration-luminous", "torus-fsync-perpetual",
     "Item (O3b): which rules may change the robot's colour. A parity obstruction shows that "
     "the rule for the lone robot must not, unless both sides of the torus are even.","Part of the proof of Statement S"),
    ("torus-two-colours-final", "The torus with two colours: the last two recursions",
     "exploration-luminous", "torus-fsync-perpetual",
     "The two recursions that the branches report left open, closed for every reading of the "
     "colour-change bits, with two further corrections to the branches report.",
     "Part of the proof of Statement S"),
    ("crash-terminating-colours-f1", "Crash-tolerant terminating rings: the case f = 1",
     "exploration-luminous", "ring-fsync-perpetual-crash",
     "The smallest open case of the OPODIS 2024 colour question: can four robots with two colours "
     "terminate a ring while tolerating one crash? This report's Theorem F is FALSE (see the erratum "
     "at its top): yes, two colours suffice, by crash-terminating-f1-two-colours (refereed).",
     "Withdrawn, superseded"),
    ("dispersion-terminating", "Explicit termination of dispersion on arbitrary graphs",
     "dispersion", "base",
     "The survey asks whether all agents can terminate explicitly in O(k) rounds without knowing k, m "
     "or Delta. In the model where a terminated agent is invisible the answer is no, and the "
     "obstruction is exactly the single-agent instance; in the model where it is visible the "
     "obstruction disappears and the completion signal is what remains open.",
     "Negative in one model, open in the other"),
    ("grid-one-colour-closure", "Three oblivious robots with one colour and towers on a grid",
     "exploration-luminous", "grid-fsync-stop",
     "Two of the three gaps of the earlier report are closed: the residual interior class and the "
     "number of excursions into the interior. What is left is the frame lemma, the analysis of a "
     "line of three and an L close to a boundary.",
     "One gap left"),
    ("ring-starts", "Which starts of a ring admit terminating exploration?",
     "exploration-luminous", "ring-fsync-stop",
     "For three robots of three distinct colours on a ring, terminating exploration is solvable "
     "from a configuration if and only if two of the robots are adjacent. The algorithm is a "
     "bouncing pair and a recolouring landmark, and every move is forced.",
     "Characterised, for three colours"),
    ("torus-corrections-applied", "The corrections: what was applied, and what was not",
     "exploration-luminous", "torus-fsync-perpetual",
     "The forty-one corrections that the refereeing found, and where each of them was "
     "applied. A few claims got weaker, in the direction the reviews asked; no conclusion "
     "that a review said was right was changed.",
     "A bookkeeping table"),
    ("torus-two-colours-samepair", "The torus with two colours: the same-coloured pair",
     "exploration-luminous", "torus-fsync-perpetual",
     "The hole of the chain: a same-coloured adjacent pair with an isolated third robot is "
     "fatal whatever the colour-change bits. The report repairs both of the referee's false "
     "steps and names the exact residual: the same-coloured-pair cycle.",
     "Part of the proof of Statement S"),
    ("torus-two-colours-cycle", "The torus with two colours: the cycle that would have to exist",
     "exploration-luminous", "torus-fsync-perpetual",
     "The last computation: the same-coloured-pair cycle cannot be instantiated, because the "
     "canonical L shape has eleven successors and every one of them is fatal. So the chain "
     "closes.",
     "Part of the proof of Statement S"),
    ("torus-two-colours-branches", "The torus with two colours: the three branches left open",
     "exploration-luminous", "torus-fsync-perpetual",
     "The staircase, the lone robot leaving the line sideways, and the I-shape and "
     "roles-reversed branches: all three are always fatal.","Part of the proof of Statement S"),
]


REVIEWS = [
    ("dispersion-ring-review", "dispersion-ring"),
    ("dispersion-promise-review", "dispersion-promise"),
    ("grid-three-robots-review", "grid-three-robots"),
    ("grid-two-robots-review", "grid-two-robots"),
    ("crash-terminating-review", "crash-terminating"),
    ("trees-known-n-review", "trees-known-n"),
    ("torus-two-colours-structural-review", "torus-two-colours-structural"),
    ("torus-two-colours-cluster-review", "torus-two-colours-cluster"),
    ("torus-two-colours-meetings-review", "torus-two-colours-meetings"),
    ("torus-two-colours-colours-review", "torus-two-colours-colours"),
    ("torus-two-colours-branches-review", "torus-two-colours-branches"),
    ("torus-two-colours-final-review", "torus-two-colours-final"),
]


LEAN_OF = {
    "crash-colours": "MobilityMatters/Theorems/RingCrash.lean",
    "crash-terminating": "MobilityMatters/Theorems/RingCrashTerminating.lean",
}


# the pages of the site that explain the Lean formalisations
LEAN_PAGE = {
    "crash-colours": "crash-lean.html",
    "crash-terminating": "crash-terminating-lean.html",
}


def status_class(status):
    """The badge of a status: proved, partial, open, withdrawn, or neither."""
    s = status.lower()
    if "withdrawn" in s or "superseded" in s:
        return "withdrawn"
    if s.startswith("not") or "not proved" in s or "not settled" in s:
        return "partial"
    if "partly" in s or "sentence" in s or "gap" in s:
        return "partial"
    if "solved" in s or "proved" in s or "characterised" in s:
        return "proved"
    if "open" in s:
        return "partial"
    return ""


def normalise_status(status):
    """A status cell of NEW-RESULTS.md (SOLVED, PARTLY, ...) as a label."""
    m = re.match(r"\s*(SOLVED|PARTLY|WITHDRAWN|YES)\b\s*(.*)$", status)
    if not m:
        return status
    word = {"SOLVED": "Solved", "PARTLY": "Partly solved", "WITHDRAWN": "Withdrawn",
            "YES": "Solved"}[m.group(1)]
    return (word + " " + m.group(2)).strip()


def lean_badge(state):
    if state == "FORMALISED":
        return "<span class=\"badge formalised\">In Lean</span>"
    if state == "PARTLY":
        return "<span class=\"badge formalised\">Partly in Lean</span>"
    return ""
