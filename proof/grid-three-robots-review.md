# Referee review of `proof/grid-three-robots.md` (3 robots, 3 colours, terminating grid exploration)

**Verdict: VERIFIED.** The algorithm in `search/grid/alg3c.py` (rules 1-8 of Section 4.1) is correct in the
model of Nagahama, Ooshita and Inoue (IJNC 12(1):73-102, 2022): FSYNC, phi = 1, no common chirality, towers
allowed, designated corner start. It solves terminating exploration on every m x n grid with m >= 3 and n >= 2,
and on 2 x n grids with n >= 3 when the start formation is laid along the long side. The proof by induction on
columns has no real gaps; I found only minor wording issues (listed in Section 3). An independent simulator
that explores every adversary choice confirms the result on 1,532 grids. The literature claims hold up:
I found no published 3-robot terminating algorithm for this model.

The note's own caveats remain:
- the lower bound of exactly 3 robots (that two robots cannot do it) is not proved;
- the 2 x 2 grid is not covered by `alg3c`.

## 1. The model, checked against the source

Source: the local PDF `MobilityMatters/papers/Nagahama2022Grid.pdf`, Sections 2.1-2.4 and Algorithm 4.

| Point | Paper | Note's model / `alg3c` | OK? |
|---|---|---|---|
| What a robot sees | V = (c_r, M north, M west, M own node, M east, M south). M is the **multiset** of colours on the node; it is the empty set for an empty node and ⊥ for a node that does not exist (a wall). | Same: own colour, own-node multiset, 4 neighbour multisets, walls as None. | yes |
| No chirality | The robot "obtains eight views" (4 rotations and their mirror images) and cannot tell which is the true one. | All 8 symmetries of the square (D4). | yes |
| Rules and the adversary | A rule is a guard and an action. "If several views of r match some guard or some view of r matches several guards, one combination of a view and a rule is selected by the scheduler." The action is executed in the frame of the matched view. | The rule is a function of the class of views under the 8 symmetries. Every frame that realises the representative view is a legal scheduler choice, independently for each robot and each round. | yes |
| Towers | Allowed. The paper's Algorithm 4 (4 robots, 3 colours) itself uses the towers {W,B} and {W,W,B}, and its terminal configuration contains a 3-robot tower. | Uses {A,B}, {B,M} and the final {A,B,M}. | yes |
| Robots on the same node | Each robot sees its own colour c_r, so robots in a tower can act differently according to their colours. | Rules 4, 6 and 7 depend on own colour. | yes |
| Enabled, terminal, termination | A robot is enabled if one of its views matches a guard. Terminating exploration requires (1) every node is visited and (2) there is a suffix in which no robot is enabled. | "Stay, keep colour" entries are just absent rules. The final {A,B,M} tower matches no rule. | yes |
| Initial configuration | "A solves P if there exists an initial configuration C0" from which every execution solves P. All of the paper's algorithms start in a fixed formation at a corner, for m x n grids with m >= 2 and n >= 3. | M(0,0), A(1,0), B(2,0), or the same formation along the long side for 2 x n. | yes (the orientation convention is the same as the paper's) |
| FSYNC | All robots are activated every round. | Same. | yes |

Two remarks on fidelity:
- **Rule tables as functions of view classes.** A rule table written as a function of view classes is
  equivalent to the paper's guard/action rule sets. Take the guard to be the class representative. The views
  of the robot that match it are exactly those from frames f with v_f = representative. The scheduler picks
  one of these frames.
- **Null actions.** Entries described in the note as "stay" (for example "arrival", "done") must be read as
  *no rule*, not as a rule with a null action. Under the paper's definition a matching null-action rule would
  keep the robot "enabled" and break condition 2. Both the code and the note treat them as no rule.

## 2. Independent simulator

Files (new, mine): `search/grid/review/indep_sim.py`, `run_review.py`, `trace.py`. They do not import
`core.py` or `sim.py`.

- **Views and representatives.** For each robot in each round, the simulator computes its view in all 8
  frames. It picks a class representative with its *own* canonical form (the lexicographic maximum of the
  repr string; `core.py` uses a minimum key).
- **Adversary choices.** The table is looked up on the representative. For **every** frame whose view equals
  the representative, the simulator applies the action in that frame and collects the *set* of physical
  outcomes.
- **Search over executions.** It branches over the product of all robots' outcome sets, i.e. all adversary
  choices. It does a DFS on (configuration, visited set) and reports:
  - a cycle on the DFS path (an infinite execution);
  - a move into a wall;
  - a terminal configuration with unvisited nodes;
  - executions longer than 40mn + 200 rounds.
- **Sanity tests.**
  - A lone robot with a "move N" rule is detected as branching, and as moving into a wall.
  - Removing the far-wall swap is detected as `TERMINATED-UNEXPLORED`.
  - The 2 x 2 grid is detected as `TERMINATED-UNEXPLORED`, as expected, since it is not claimed.
- **Two rule tables were run.**
  1. **`text_rule`:** rules 1-8 re-implemented from the *prose* of Section 4.1 of the note, without looking at
     the code's logic. Where the prose says "the wall whose opposite is not X", the implementation returns an
     error marker if the candidate is not unique; this never happened.
  2. **`alg3c.rule`:** called through an adapter.
- **Results.**
  - All m x n grids with 3 <= m <= 40 and 2 <= n <= 40, plus all 2 x n grids with 3 <= n <= 40: 1,520 grids.
  - Also 3x80, 80x3, 2x80, 80x2, 2x3, 2x4, 3x2, 60x60, 45x71, 71x45, 100x5 and 5x100.
  - Both tables: **0 failures and 0 branching states.** So every execution is unique, visits all nodes and
    ends in a terminal configuration.
  - There are 37 distinct view classes, the same number `sim.py` reports, obtained with a different
    canonicalisation. The two tables agree on all 37.
  - **Equivariance.** On every reached view v and every g in D4, rule(g·v) = g·rule(v) for both tables. So the
    rule is a well-defined function of the view class, independent of the canonical form.
  - **Symmetric views.** Exactly 4 reached views with a move have a non-trivial stabiliser (of order 2). These
    are B or A on the pair's line, with the wall or nothing across. In each, the move lies on the mirror axis,
    so it is unambiguous in Rauch et al.'s sense.
  - **Round counts.** The terminal round is 2mn - 4 (e.g. 3x3: 14; 40x40: 3196), consistent with "about
    2mn + O(n)".
- **Compute:** about 3 CPU-minutes.

## 3. The proof by induction (Section 4.2), checked by hand

Invariant: D_x = {M(0,x-1), A(0,x), B(1,x)}.

- **Descent.**
  - B at (1,x) has neighbours (0,x) = A, (1,x-1), (2,x) and (1,x+1), and the last three are empty. M is
    diagonal to B, so B sees only A and travels by rule 2. A sees M and B, exactly one {B}, and follows by
    rule 1.
  - The pair keeps the form "A behind B" along the column. Neither robot is ever adjacent to M again until
    the arrival.
  - At row m-1, B sees the wall opposite A and steps onto A's node while A steps onto B's node, which is the
    swap. An east wall (x = n-1) does not interfere, because rule 2 only tests the node opposite A.
- **Ascent.**
  - B reaches (0,x), sees the north wall opposite A, M on one side and A below, and stays (rule 3, second
    case). A joins it.
  - **m = 3.** The swap at row 2 puts B at (1,x) and A at (2,x); then B moves to (0,x). Checked by trace.
- **Shift.**
  - The tower {A,B} sees only {M} and moves to the node opposite M; M follows (rule 5).
  - The new tower {B,M} sees only M. The B robot moves away from the north wall; the east wall, if present
    (x+1 = n-1), is excluded because its opposite is M. The M robot recolours to A.
  - M now sees {B,M}, not {A,B}, so it stays. The result is D_{x+1}.
- **Final corner** (x = n-1).
  - The tower {A,B} sees the wall opposite M, so rule 4 does not fire. M joins (rule 5), giving {A,B,M} at
    (0,n-1).
  - No rule has own multiset {A,B,M}, so the configuration is terminal.
  - All columns 0..n-1 have been swept top to bottom.
  - **n = 2.** D_1 is the last column. Checked.
- **First column.**
  - The initial configuration is D_0 = M(0,0), A(1,0), B(2,0). M is at distance 2 from B, so the descent
    proceeds as above.
  - On the way up, B at (1,0) sees M ahead and A behind and climbs onto M (rule 3, first case).
  - Then rule 7 applies to the tower {B,M}. The two walls are N and W; the candidate directions are S and E.
    S is excluded because A is there, so the B robot goes E and becomes A.
  - Rule 8 applies to A at (1,0). Its only wall is W, since m >= 3. It goes E and becomes B. Rule 1 does not
    fire, because the tower is {B,M}, not {B}.
  - This gives D_1.
  - **m = 3.** The initial swap puts B at (1,0) at once. Checked.
- **Walls.** Every "away from the wall" choice in rules 6, 7 and 8 has exactly one candidate in every reached
  view, confirmed by the error marker never firing.
- **2 x n.** A 2 x n grid is the image of an n x 2 grid under a reflection of the plane. Robots without
  chirality cannot detect reflections, so the execution is isomorphic. I also simulated it directly.

Minor wording issues, none affecting correctness:
1. "M sees A only in the first round, and then stays." In fact M also sees B when B arrives at (0,x), then the
   {A,B} tower. Neither matches an M rule except rule 5 at the intended moment.
2. Section 1: the "stay" items should be stated as "no rule" (see Section 1 above).
3. Section 4.3 says "is the transpose of an n x 2 grid". More precisely, the initial formation is chosen along
   a side of length >= 3. This is the same convention Nagahama et al. use for their m >= 2, n >= 3
   algorithms.

## 4. Literature check (is 3 robots without chirality already known?)

- **Nagahama et al. 2022** (local PDF), Table 1, row FSYNC / phi = 1 / no chirality:
  - with 3 colours: lower bound 2, upper bound 4;
  - with 2 colours: lower bound 3, upper bound 5.
  - Their conclusion leaves the gaps open.
  - Their Theorem 1 (2 robots impossible) is for SSYNC/ASYNC only. Its Case 2 activates a single robot, so it
    does not transfer to FSYNC.
- **Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021** (author PDF from perso.limos.fr, read in full via
  pdftotext). The model is exclusive, FSYNC, self-inconsistent, with ambiguous rules allowed and
  **perpetual** exploration.
  - Theorem 1: 2 robots cannot do perpetual exploration with phi = 1. Lemmas 1-7 show that robots far from
    walls move only in straight lines, and that a turn is adversarial.
  - Vone33 (3 robots, 3 colours, colours L, F, X) is perpetual. It has no termination mechanism, and the paper
    does not discuss terminating exploration. Its conclusion lists only colour optimality and the torus as
    open.
  - So it does not answer the terminating question. The note correctly credits it as the source of the
    landmark-and-pair idea.
- **Bramas-Lafourcade-Devismes, TCS 2023** (local), Darwich et al. 2023 (torus), "77 Shades of Grey" (2026)
  and Optimal Asynchronous Perpetual Grid Exploration (2026) (local PDFs, related work grepped): none gives a
  terminating 3-robot algorithm on a finite grid without chirality at phi = 1.
- **Web searches** (extended, October 2026) found no later result.
- I agree with the note's verdict that the 3-robot algorithm appears new, with roughly the confidence it
  states (about 85%). The residual risk is Japanese domestic reports; the IEICE 2026 D-1-04 abstract is for
  phi = 2 and was not accessible.

## 5. What remains

- **Lower bound.** Whether 2 robots can do terminating exploration in this model (FSYNC, phi = 1, no
  chirality, towers) is unproved.
  - Rauch et al.'s argument is for perpetual exploration, with exclusivity.
  - With towers there are new views. For example, a 2-robot tower sees no neighbour, so its view is fully
    symmetric and every move from it is adversarial. This probably helps the impossibility argument, but it
    has not been written down.
  - The survey answer should therefore read: "3 robots and 3 colours suffice; whether 2 suffice is open for
    terminating exploration (expected not)".
- **2 colours.** Whether 3 robots can manage with 2 colours is open. The published lower bound for 2 colours is
  3 robots, so a 3-robot, 2-colour algorithm would be optimal.
- **The 2 x 2 grid** is not covered by `alg3c`. The note says the 8-colour `alg3` covers it; I did not check
  that.
