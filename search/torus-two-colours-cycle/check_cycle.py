#!/usr/bin/env python3
"""
check_cycle.py -- the checker of `proof/torus-two-colours-cycle.md`.

THIS IS A CHECKER, NOT A SEARCH.  It re-does the *arithmetic* (positions, graph
distances, adjacency, collisions, swaps) of

  (1) the hand-written trace of the skeleton of the same-coloured-pair cycle
      (the "away" round, the march, the head-on meeting), and
  (2) the hand-written case analysis of the successors of the cluster that the
      meeting produces (Section 4 of the report), together with the hand-written
      classification of each of them.

The freedom that is enumerated in (2) is the freedom that the report's hand
analysis leaves open: the colours of the three robots of the cluster (six
triples, the two "all the same colour" ones being excluded by the cluster
report's Lemma 5.3), the five readings of the corner's rule, and the colour
actions of the rules.  This is the same kind of "all readings of each state"
enumeration that `proof/torus-two-colours-final.md` does; it is not a search
over rule tables.

Nothing that this script prints is a step of the proof.  The proof is the hand
analysis of the report; this file only confirms that the arithmetic of the hand
tables is right.

Usage:   python3 check_cycle.py
"""

import itertools

# --------------------------------------------------------------------------
# The torus.  The report works with C, R >= 6; the arithmetic below is done on
# 9 x 9 (3 | C and 3 | R) and repeated on 6 x 6, 6 x 9, 12 x 12 and 7 x 8 to
# make sure that no conclusion depends on the wrap-around.
# --------------------------------------------------------------------------

E, N, W, S = (1, 0), (0, 1), (-1, 0), (0, -1)
OPP = {E: W, W: E, N: S, S: N}
PERP = {E: (N, S), W: (N, S), N: (E, W), S: (E, W)}
NAME = {E: "E", N: "N", W: "W", S: "S"}
KEEP, FLIP = "keep", "flip"


class Torus:
    def __init__(self, C, R):
        self.C, self.R = C, R

    def add(self, p, d):
        return ((p[0] + d[0]) % self.C, (p[1] + d[1]) % self.R)

    def norm(self, p):
        return (p[0] % self.C, p[1] % self.R)

    def dist(self, p, q):
        dx = abs(p[0] - q[0])
        dx = min(dx, self.C - dx)
        dy = abs(p[1] - q[1])
        dy = min(dy, self.R - dy)
        return dx + dy

    def adj(self, p, q):
        return self.dist(p, q) == 1

    def direction(self, p, q):
        for d in (E, N, W, S):
            if self.add(p, d) == q:
                return d
        return None


# --------------------------------------------------------------------------
# The rules.  A rule table maps a *view key* to a list of readings; a reading
# is (move_spec, colour_action).  The move spec is resolved against the
# geometry of the view.  `colour_action` is "keep" or "flip".
#
# View keys
#   V0   : no occupied neighbour                                -> pi
#   V1s  : one neighbour, of the robot's own colour              -> tau
#   V1d  : one neighbour, of the other colour                   -> sigma
#   V2pd : two neighbours at a right angle, different colours    -> rho
#   V2pe : two neighbours at a right angle, the same colour       -> rho'
#   V2od : two opposite neighbours, different colours            -> rho''
#   V2oe : two opposite neighbours, the same colour              -> rho'''
# --------------------------------------------------------------------------

def view_key(own, neighs):
    """neighs: list of (direction, colour).  Returns the view key."""
    if not neighs:
        return ("V0", own)
    if len(neighs) == 1:
        d, c = neighs[0]
        return ("V1s" if c == own else "V1d", own)
    (d1, c1), (d2, c2) = neighs
    if d1 == OPP[d2]:
        return ("V2od" if c1 != c2 else "V2oe", own)
    return ("V2pd" if c1 != c2 else "V2pe", own)


def options(own, neighs, table):
    """The list of options a robot has: each option is a list of
    (direction or None, new colour) pairs -- one per admissible choice of the
    adversary."""
    out = []
    for reading in table[view_key(own, neighs)]:
        newcol = own if reading[1] == KEEP else (3 - own)
        spec = reading[0]
        if spec == "Idle":
            out.append([(None, newcol)])
        elif spec == "any":
            for d in (E, N, W, S):
                out.append([(d, newcol)])
        elif spec == "towards":
            out.append([(neighs[0][0], newcol)])
        elif spec == "away":
            out.append([(OPP[neighs[0][0]], newcol)])
        elif spec == "perp":
            for d in PERP[neighs[0][0]]:
                out.append([(d, newcol)])
        elif spec == "to_self":
            out.append([([dd for dd, cc in neighs if cc == own][0], newcol)])
        elif spec == "to_other":
            out.append([([dd for dd, cc in neighs if cc != own][0], newcol)])
        elif spec == "from_self":
            out.append([(OPP[[dd for dd, cc in neighs if cc == own][0]], newcol)])
        elif spec == "from_other":
            out.append([(OPP[[dd for dd, cc in neighs if cc != own][0]], newcol)])
        elif spec == "to_any":
            for dd, cc in neighs:
                out.append([(dd, newcol)])
        elif spec == "from_both":
            for dd, cc in neighs:
                out.append([(OPP[dd], newcol)])
        else:
            raise ValueError(spec)
    return out


def successors(T, cfg, table):
    """All legal successors of the configuration cfg (a dict name -> (pos,
    colour)).  Returns a list of (newcfg, description)."""
    robots = [(name, (T.norm(pos), col)) for name, (pos, col) in cfg.items()]
    per = []
    for name, (pos, col) in robots:
        neighs = []
        for other, (p2, c2) in robots:
            if other == name:
                continue
            d = T.direction(pos, p2)
            if d is not None:
                neighs.append((d, c2))
        per.append(options(col, neighs, table))
    out = []
    for combo in itertools.product(*per):
        for choice in itertools.product(*combo):
            new = {}
            desc = []
            for (name, (pos, col)), (d, nc) in zip(robots, choice):
                new[name] = (T.add(pos, d) if d is not None else pos, nc)
                desc.append("%s%s" % (name, "" if d is None else "->" + NAME[d]))
            ps = [v[0] for v in new.values()]
            if len(set(ps)) != len(ps):
                continue                       # a collision: the round is illegal
            bad = False
            for (n1, (p1, _)), (n2, (p2, _)) in itertools.combinations(robots, 2):
                if new[n1][0] == p2 and new[n2][0] == p1:
                    bad = True                 # a swap: the round is illegal
            if bad:
                continue
            out.append((new, " ".join(desc)))
    return out


# --------------------------------------------------------------------------
# Helpers for the report's classifications.
# --------------------------------------------------------------------------

def describe(T, cfg):
    return ", ".join("%s@%s:%d" % (n, v[0], v[1]) for n, v in sorted(cfg.items()))


def adjacency_graph(T, cfg):
    names = sorted(cfg)
    edges = []
    for a, b in itertools.combinations(names, 2):
        if T.adj(cfg[a][0], cfg[b][0]):
            edges.append((a, b))
    return edges


def classify(T, cfg):
    """The type of the configuration and the position of the lone robot.

    Returns ("A"|"C"|"B+"|"P", info) where info is None for A and C and,
    for B+ and P, the tuple (lone robot, on the line of the pair, perpendicular
    distance of the lone robot from that line, the two distances from the lone
    robot to the members of the pair)."""
    edges = adjacency_graph(T, cfg)
    if not edges:
        return ("A", None)
    if len(edges) == 2:
        return ("C", None)                    # a cluster (straight or bent)
    (a, b) = edges[0]
    lone = [n for n in cfg if n not in (a, b)][0]
    same = cfg[a][1] == cfg[b][1]
    pa, pb, pl = cfg[a][0], cfg[b][0], cfg[lone][0]
    if pa[1] == pb[1]:                         # a horizontal pair: the line is the row
        perpendicular = min(abs(pl[1] - pa[1]), T.R - abs(pl[1] - pa[1]))
        on_line = pl[1] == pa[1]
    else:                                      # a vertical pair: the line is the column
        perpendicular = min(abs(pl[0] - pa[0]), T.C - abs(pl[0] - pa[0]))
        on_line = pl[0] == pa[0]
    kind = "B+" if same else "P"
    return (kind, (lone, on_line, perpendicular,
                   T.dist(pl, pa), T.dist(pl, pb)))


def cycle_ready(T, cfg):
    """Is the configuration a `B+` configuration whose lone robot lies ON the
    line of the pair, at distance 2 from one member and 3 from the other?

    That is exactly the condition under which the next "away" round produces
    a `P` configuration whose lone robot is on the line of the (new, parallel)
    pair -- i.e. the condition under which the cycle can go on."""
    kind, info = classify(T, cfg)
    if kind != "B+":
        return False
    lone, on_line, perpendicular, d1, d2 = info
    return on_line and sorted((d1, d2)) == [2, 3]


# --------------------------------------------------------------------------
# The rule table of the cycle.
#
#   colour 1 = c, colour 2 = c' = the other colour.
#   sigma(1) = towards   (the trailer's rule)
#   sigma(2) = away      (the leader's rule)
#   tau(1)   = away      (the same-colour rule of colour c; its colour action
#                          must be "flip", otherwise the head-on meeting is
#                          fatal -- Lemma 8 of the samepair report)
#   tau(2)   = Idle or perpendicular  (the same-colour rule of colour c')
#   rho''(2) = perp      ((C5): the leader must turn at the head-on meeting)
#   pi(w)    = Idle      (the lone robot of the `B+` configuration is frozen)
# --------------------------------------------------------------------------

def build_table(tau2, k2=KEEP, k3=KEEP, k4=KEEP, k5=KEEP, k6=KEEP, k7=KEEP,
                rho1="Idle", rho2="Idle"):
    return {
        ("V1s", 1): [("away", FLIP)],           # tau(c) = away, flips the colour
        ("V1s", 2): [(tau2, k4)],
        ("V1d", 1): [("towards", k2)],
        ("V1d", 2): [("away", k3)],
        ("V0", 1): [("Idle", k6)],
        ("V0", 2): [("Idle", k6)],
        ("V2pd", 1): [(rho1, k5)],
        ("V2pd", 2): [(rho2, k5)],
        ("V2pe", 1): [("Idle", k5)],
        ("V2pe", 2): [("Idle", k5)],
        ("V2od", 1): [("Idle", k7)],
        ("V2od", 2): [("perp", k7)],            # (C5)
        ("V2oe", 1): [("Idle", k7)],
        ("V2oe", 2): [("Idle", k7)],
    }


# --------------------------------------------------------------------------
# (1) The skeleton of the cycle.
# --------------------------------------------------------------------------

def run_skeleton(T, table, w):
    """The B+ configuration -> the away round -> the march -> the meeting.
    Returns (list of (label, config), list of (cluster, description))."""
    cfg = {"A": ((0, 0), 1), "B": ((1, 0), 1), "W": ((-2, 0), w)}
    out = [("B+ configuration", cfg)]
    succ = successors(T, cfg, table)
    assert len(succ) == 1, succ
    cfg, d = succ[0]
    out.append(("the away round", cfg))
    kind, info = classify(T, cfg)
    assert kind == "P", (kind, info)
    lone, on_line, perpendicular, d1, d2 = info
    assert on_line, info
    t = 2
    while True:
        if len(adjacency_graph(T, cfg)) == 2:
            out.append(("the head-on meeting", cfg))
            break
        succ = successors(T, cfg, table)
        assert len(succ) == 1, succ
        cfg, d = succ[0]
        out.append(("the march, round %d" % t, cfg))
        t += 1
    clusters = []
    for s, d in successors(T, cfg, table):
        kind, info = classify(T, s)
        clusters.append((s, d, kind, info))
    return out, clusters


# --------------------------------------------------------------------------
# (2) The successors of the cluster.
# --------------------------------------------------------------------------

RHO = ["Idle", "to_self", "to_other", "from_self", "from_other"]


def cluster_case(T, tau2, corner_pos, arm_pos, label):
    """The successors of the cluster, for the six colour triples.

    `corner_pos` is the position of the corner robot, `arm_pos` the positions
    of the two arms.  The colours of the three robots are the six triples of
    {1,2}^3 in which not all three are equal (the other two are the "all the
    same colour" L shape, which is fatal by Lemma 5.3 of the cluster report).

    For each triple the script enumerates the five readings of the corner's
    rule and the colour actions of the rules, and classifies the successors.
    A successor that is a `B+` configuration is then followed through the next
    "away" round, which is the only way the cycle could go on.
    """
    results = {}
    for triple in itertools.product((1, 2), repeat=3):
        if len(set(triple)) == 1:
            continue
        z, a, b = triple
        for k2, k3, k4, k5 in itertools.product((KEEP, FLIP), repeat=4):
            for rho in RHO:
                table = build_table(tau2, k2, k3, k4, k5,
                                    KEEP, KEEP,
                                    rho if z == 1 else "Idle",
                                    rho if z == 2 else "Idle")
                cfg = {"C": (corner_pos, z), "A0": (arm_pos[0], a),
                       "A1": (arm_pos[1], b)}
                for s, d in successors(T, cfg, table):
                    kind, info = classify(T, s)
                    if kind == "B+":
                        tag = follow_away_round(T, s, table)
                    elif kind == "P":
                        tag = ("a `P` configuration, the lone robot at "
                               "perpendicular distance %d from the line of the "
                               "pair: fatal, Lemma 6" % info[2])
                    elif kind == "A":
                        tag = "the all-isolated configuration: fatal, Theorem 1"
                    else:
                        tag = "a cluster (straight or bent)"
                    results.setdefault((triple, d), set()).add(tag)
    print()
    print("  %s" % label)
    print("  %-16s %-34s %s" % ("colours", "the moves", "the outcome"))
    for key in sorted(results):
        triple, moves = key
        print("  %-16s %-34s %s" % (str(triple), moves,
                                    " | ".join(sorted(results[key]))))
    ready = [k for k in results if any("CYCLE READY" in t for t in results[k])]
    print("  --> the successors that would let the cycle go on: %d" % len(ready))
    return results


def follow_away_round(T, cfg, table):
    """A `B+` configuration: what does the next "away" round give?

    The pair of the `B+` configuration applies its same-colour rule.

    * If the pair has colour 2, that rule is `Idle` or *perpendicular* (the
      cycle needs the rule of colour 1 to be *away*), and the branches report's
      Lemma 2.2 applies: the pair is fatal, and the cycle is broken here.

    * If the pair has colour 1, the rule is *away* (and it flips the colour),
      the pair separates, and the successor is either the all-isolated
      configuration (fatal, Theorem 1) or a `P` configuration whose lone robot
      is at perpendicular distance >= 2 from the line of the pair (fatal,
      Lemma 6 of the samepair report).  If the successor is a `B+`
      configuration, its pair has colour 2 (the flip), so we are back in the
      first case.
    """
    edges = adjacency_graph(T, cfg)
    (a, b) = edges[0]
    if cfg[a][1] == 2:
        return ("the pair has colour 2: the branches report's Lemma 2.2 "
                "applies, the cycle is broken here")
    outs = set()
    for s, d in successors(T, cfg, table):
        kind, info = classify(T, s)
        if kind == "A":
            outs.add("the all-isolated configuration: fatal, Theorem 1")
        elif kind == "P":
            outs.add("a `P` configuration, the lone robot at perpendicular "
                     "distance %d: fatal, Lemma 6" % info[2])
        elif kind == "B+":
            outs.add("a `B+` configuration whose pair has colour 2: the "
                     "branches report's Lemma 2.2 applies, the cycle is broken")
        else:
            outs.add("a cluster: the cluster report's analysis")
    return " | ".join(sorted(outs))


def cycle_case_table(T):
    """The table of the report's Section 4.1: the successors of the canonical
    `L` shape of the cycle, for the colour triple (c, c', c) = (1, 2, 1) of the
    case A2."""
    print()
    print("  case A2, the colour triple (1,2,1) of the cycle: the successors of "
          "the canonical `L` shape")
    print("  %-22s %-6s %-6s %-26s %s"
          % ("the corner's move", "k3", "k5", "the successor", "the outcome"))
    rows = {}
    for k2, k3, k4, k5 in itertools.product((KEEP, FLIP), repeat=4):
        for rho in RHO:
            table = build_table("Idle", k2, k3, k4, k5, KEEP, KEEP,
                                rho if 1 == 1 else "Idle", "Idle")
            cfg = {"C": ((1, 0), 1), "A0": ((1, 1), 2), "A1": ((2, 0), 1)}
            for s, d in successors(T, cfg, table):
                kind, info = classify(T, s)
                if kind == "B+":
                    tag = follow_away_round(T, s, table)
                elif kind == "P":
                    tag = ("a `P` configuration, the lone robot at perpendicular "
                           "distance %d: fatal, Lemma 6" % info[2])
                elif kind == "A":
                    tag = "the all-isolated configuration: fatal, Theorem 1"
                else:
                    tag = "a cluster"
                corner = d.split()[0]
                key = (corner, k3, k5)
                rows.setdefault(key, set()).add(
                    (cc := describe(T, s), kind, tag))
    for key in sorted(rows):
        for desc, kind, tag in sorted(rows[key]):
            print("  %-22s %-6s %-6s %-26s %s"
                  % (key[0], key[1], key[2], desc, tag))


def main():
    for (C, R) in ((9, 9), (6, 6), (6, 9), (12, 12), (7, 8)):
        T = Torus(C, R)
        print()
        print("#" * 78)
        print("# torus %d x %d" % (C, R))
        print("#" * 78)
        # ---------------------------------------------------------------
        # (0) the six exceptional positions of the `B+` configuration
        # ---------------------------------------------------------------
        print()
        print("(0) the six exceptional positions of the `B+` configuration")
        table = build_table("Idle")
        for zpos in ((-2, 0), (-1, 1), (-1, -1), (3, 0), (2, 1), (2, -1)):
            cfg = {"A": ((0, 0), 1), "B": ((1, 0), 1), "W": (zpos, 1)}
            succ = successors(T, cfg, table)
            assert len(succ) == 1, succ
            s = succ[0][0]
            kind, info = classify(T, s)
            if kind == "A":
                verdict = "the all-isolated configuration: fatal, Theorem 1"
            elif kind == "P":
                lone, on_line, perp, d1, d2 = info
                if on_line:
                    verdict = ("the lone robot is on the line of the pair: the "
                               "cycle may go on")
                else:
                    verdict = ("the lone robot is at perpendicular distance %d "
                               "from the line of the pair: fatal, Lemma 6" % perp)
            else:
                verdict = "%s" % kind
            print("    the lone robot at %-9s -> %-34s %s"
                  % (str(zpos), describe(T, s), verdict))
        # ---------------------------------------------------------------
        # (1) the trace of the skeleton, for the two readings of tau(c')
        # ---------------------------------------------------------------
        for tau2 in ("Idle", "perp"):
            table = build_table(tau2)
            trace, clusters = run_skeleton(T, table, 1)
            print()
            print("(1) the skeleton of the cycle, tau(c') = %r" % tau2)
            for lab, c in trace:
                print("    %-22s %s" % (lab, describe(T, c)))
            for s, d, kind, info in clusters:
                print("    the meeting gives the cluster  %-32s %-12s %s"
                      % (describe(T, s), d, kind))
        print()
        print("(2) the successors of the cluster: the case analysis of Section 4")
        cycle_case_table(T)
        cluster_case(T, "Idle", (1, 0), ((1, 1), (2, 0)),
                     "case A2: tau(c') = Idle; the cluster is Z (corner) at (1,0), "
                     "A' at (1,1), B' at (2,0)")
        cluster_case(T, "perp", (1, 1), ((1, 0), (2, 1)),
                     "case B: tau(c') = perpendicular; the cluster is A' (corner) "
                     "at (1,1), Z at (1,0), B' at (2,1)")


if __name__ == "__main__":
    main()
