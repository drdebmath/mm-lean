# Terminating grid exploration under ASYNC, phi = 1, no chirality: four robots suffice, three (very likely) do not

Survey problem: variant `grid-async-stop` of `exploration-luminous.json`. Its open question is: "Close the
gap between three and six robots for terminating grid exploration under ASYNC with phi = 1 and no
chirality [Nagahama2022Grid]."

## Corrections applied

These follow the referee report `proof/grid-async-terminating-review.md`, whose scripts are in
`search/grid-async-stop/review/`.

1. Section 5: the reference to a rule "H9" is removed; that rule existed only in an earlier draft.
2. Section 4.1: the column-0 trace is "steps 23-30", not "22-30".
3. Section 4.1: "length independence" is restated as a finite-template argument, so the computer check
   becomes a proof for every grid size. The referee's exact rule-sequence pattern is recorded.
4. Section 4.1: the referee's independent checks of Theorem A are recorded.
5. Lemma B1: added the sentence that, after choosing the mirrored future, the scheduler follows the
   mirrored game strategy.
6. Claim B: the gaps G1-G4 found by the referee are stated, next to the gaps we had already acknowledged
   (G5, G6).
7. Claim B: the confidence is lowered to the referee's estimate. B is true with about 80% probability;
   the sketch is complete with probability under 50%.

## 0. Status in one paragraph

- **Upper bound, proved: four robots suffice.** Four robots with five colours explore every m x n grid
  (m, n >= 3) and stop, under ASYNC, with phi = 1, no chirality, towers allowed and a designated start at a
  corner. The published bound is six robots with three colours (Nagahama, Ooshita, Inoue, Section 4.3.6).
  - The proof is by hand (Section 4.1). The algorithm is *sequential*: in every reachable configuration
    exactly one robot is enabled, its move is fixed by its view, and each action is a pure move or a pure
    colour change. Lemma 1 shows that every ASYNC execution of such an algorithm is the same single
    execution.
  - Computer checks: the strict sequential run on all 529 grids with 3 <= m, n <= 25, and an exhaustive
    ASYNC model check on all grids with 3 <= m, n <= 9. The model check covers every interleaving of Look,
    colour-change and Move events, stale snapshots and every frame choice.
- **Lower bound, not fully proved: three robots cannot do it.** We claim that three robots cannot do
  terminating exploration under SSYNC, hence under ASYNC, with phi = 1 and no chirality, for any number of
  colours (Theorem B). If it holds, the answer to the survey question is exactly **four**.
  - Its key local lemma is machine-checked as a finite game (Section 4.2, Lemma B2). In the interior, three
    robots can travel only while they are all on one line, and then they cannot tell its two sides apart.
  - The global bookkeeping near the walls is written out only as an argument (Lemmas B4-B5). It has not
    been checked line by line, so Theorem B is a **claim with a detailed proof sketch**, not a theorem.
    Following the referee, we put the probability that it is true at about 80%, and the probability
    that the sketch is complete as written below 50%. Gaps G1-G6 are in Section 4.2. So the gap is now
    **3 to 4**.
- **Colours.** Whether four robots can do it with fewer than five colours is open (Section 7).

## 1. The model (Nagahama, Ooshita, Inoue, IJNC 12(1):73-102, 2022, Sections 2.1-2.4; checked against the PDF)

- **Grid.** An anonymous m x n grid with no node or edge labels. Robots do not know m or n.
- **Robots.** k identical luminous robots. The only persistent memory is a light with l colours.
- **View, phi = 1.** A robot sees:
  - its own colour;
  - the multiset of colours on its own node (so it sees towers and their colours);
  - the multisets on its four neighbours;
  - "bottom" for a neighbour that does not exist, so a robot on the border sees the wall.
- **No chirality.** The robot receives all eight rotations and reflections of its view and cannot tell which
  one is real. If several (view, rule) pairs match, the scheduler picks one. So when a view is symmetric,
  the adversary chooses the real direction of the move inside the orbit of the view's symmetry group.
- **Towers** are allowed; robots are not exclusive.
- **Look-Compute-Move.** The colour changes "at the end of the Compute phase". The move is *instantaneous*
  to a neighbouring node ("moves instantaneously to a neighboring node during the Move phase"). Hence:
  - a robot is never seen on an edge;
  - a robot that recolours and moves can be seen with its new colour at its old node;
  - "a robot r can move based on the outdated snapshot obtained during the previous Look phase".
- **ASYNC.** The time between Look, Compute and Move is finite but unpredictable. The scheduler is fair:
  every robot is activated infinitely often. SSYNC executions are ASYNC executions, so an impossibility
  under SSYNC holds under ASYNC.
- **Algorithm solves the problem** if there is an initial configuration from which every execution solves
  it. All the published algorithms use a designated formation at a corner. We do the same.
- **Terminating exploration.**
  1. Every node is visited.
  2. There is a suffix in which no robot is enabled (no rule would change its colour or position).

## 2. Literature

### What we searched

- arXiv; Semantic Scholar, including the forward citations of arXiv 2102.06006 (Nagahama et al.); web
  search in "extended" mode; and the local copies of Bramas et al. TCS 2026, Bramas et al. ICDCN/TCS 2023,
  Rauch et al. NETYS 2021 and Ooshita-Tixeuil 2022.
- Semantic Scholar lists five citing papers:
  - Bramas et al., SSS 2024 and TCS 2026 (ASYNC perpetual grid exploration);
  - Altisen et al., ICDCS 2026 (synthesised obstacle avoidance);
  - an SN Computer Science 2025 paper on symmetry breaking in grids with asynchronous robots;
  - the Kim et al. maximum independent set paper (Computer Journal).
- None of them treats terminating exploration with phi = 1 and no chirality.

### What we could not access

- DBLP and Google Scholar (bot checks).
- Semantic Scholar keyword search (rate-limited after one call).
- Member-only IEICE/IPSJ technical reports. The IEICE 2026 abstract D-1-04 (Kondo, Kim, Katayama) is on
  phi = **2** and was not readable (noted in `proof/grid-three-robots.md`).

### The papers

| Paper | Model | Result | Answers or implies the question? |
|---|---|---|---|
| Nagahama, Ooshita, Inoue, IJNC 2022 (APDCM 2021; arXiv 2102.06006) | Terminating; FSYNC/SSYNC/ASYNC; phi = 1, 2; towers; corner start | ASYNC, phi = 1, no chirality: **6 robots, 3 colours** (Section 4.3.6). Theorem 1: 2 robots impossible under SSYNC with phi = 1, any colours, with or without chirality, grids at least 9 x 9. ASYNC with chirality: 3 robots, 3 colours. | It is the source of the gap 3-6; its conclusion lists closing it as future work. |
| Ooshita, Tixeuil, ring exploration with myopic luminous robots (arXiv 1805.03965; IS 2022) | Rings, phi = 1, SSYNC/ASYNC | 3 robots perpetual and 4 robots terminating, necessary and sufficient | No: a ring has no "which side" problem. Its inchworm idea is the one we use for the trio. |
| Bramas, Lafourcade, Devismes, ICDCN 2021 / TCS 2023 | Perpetual, FSYNC, exclusive, chirality | 2 robots, 3 colours | No: chirality and FSYNC. |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | Perpetual, FSYNC, no chirality, exclusive | 2 robots impossible; 3 robots, 3 colours | No: FSYNC. |
| Bramas, Devismes, Lafourcade, ..., SSS 2024 / TCS 2026 (`Bramas2026AsyncGrid.pdf`) | **Perpetual**, ASYNC, **exclusive** | phi = 1 impossible for any number of robots and colours (the "test of the fence"); phi = 2, 3 algorithms | No: perpetual and exclusive. Its fence argument needs exclusivity. Our trio uses towers. |
| Our FSYNC work: `proof/grid-three-robots.md` (3 robots, 3 colours), `proof/grid-two-robots.md` (3 robots, 2 colours; 2 robots impossible) | FSYNC, phi = 1, no chirality, towers | 3 robots optimal under FSYNC | No: FSYNC. Its marker-plus-pair idea fails under SSYNC (a pair cannot move, Theorem 1 of Nagahama et al.), so we replace the pair by an inchworm trio. |
| Devismes et al., "Optimal grid exploration by asynchronous oblivious robots" (arXiv 1105.2461) | Unlimited visibility, oblivious | 3 robots necessary, 4 sufficient in general | No: different visibility. |

### Verdict

No published work closes the gap 3-6 for terminating exploration with ASYNC, phi = 1, no chirality and
towers. Confidence about 85%; the residual risk is unread Japanese domestic reports.

- The four-robot algorithm below is new as far as we can tell. Its trio moves with the ring inchworm of
  Ooshita and Tixeuil, and it sweeps columns with a north-wall marker as in our FSYNC algorithm.
- The three-robot impossibility under SSYNC without chirality is, as far as we found, not in the
  literature.
  - With chirality, three robots *do* suffice (Nagahama et al., Section 4.3.5), so any impossibility must
    use the missing chirality.
  - Under FSYNC, three robots suffice without chirality (our earlier report), so it must also use the
    asynchrony.

## 3. Method

1. **Geometric search** (`seqgait.py`). We searched, in the interior and with "generic" colours (every
   robot distinguishable), for a sequential gait: a cycle of one-robot-at-a-time moves, each fixed by the
   symmetry of the mover's view, that translates the configuration and never passes through an *aligned*
   configuration. An aligned configuration has all robots on one row or column; it is mirror-symmetric about
   that line, so the robots lose the side.
   - 3 robots: there is no cycle at all among non-aligned configurations (box sizes 3-5).
   - 4 robots: none (box sizes 3-5).
   - 5 robots: there is a translating cycle.

   So four robots cannot carry their orientation through the interior either. Instead the orientation is
   stored in a **marker** left on the north wall, while the other three travel as an aligned **inchworm**.
2. **Design by hand, checked by machine** (`alg4.py`, `model.py`). The rule table was built so that exactly
   one robot is enabled at every step. The strict simulator rejects any step with two enabled robots, an
   ambiguous move, or a combined recolour-and-move. Conflicts it found were fixed by hand (Section 5).
3. **Exhaustive ASYNC model check** (`async4.py`). The state is (configuration, pending action of each
   robot, visited set). The events are: Look (which fixes the world action, the adversary choosing among
   all matching frames), colour change, and Move. The checker verifies that:
   - the event graph is acyclic, so every fair execution is finite;
   - every final state has visited all nodes.

   A mutation test (a rule allowing two robots to act together) is caught: 27 bad final states on the
   4 x 4 grid.
4. **Lower bound.** We use the mirror principle (Lemma B1), a machine-solved finite game for the interior
   (`game3c.py`, Lemma B2), and a "turtle" argument (Lemmas B3-B5).

## 4. Results

### 4.1 Theorem A: four robots with five colours suffice under ASYNC

**Colours.**
- a, b, c: the inchworm trio, with a the tail, b the middle and c the head.
- m: the marker.
- e: auxiliary.

**Coordinates.** Rows 0..m-1 are numbered from the north and columns 0..n-1 from the west, for exposition
only. "Forward" for the trio is the direction from the tail to the head.

**Initial configuration:** m at (0,0), tower {a,b} at (1,0), c at (2,0). This needs m >= 3, n >= 3; it is
the same requirement as the six-robot algorithm.

#### Rules

A guard lists the robot's own colour, the multiset on its node, and N, E, S, W in *some* frame. A view
matches if some orientation of it matches. "G" means empty or wall; "GM" means empty, wall or {m}. Every
unlisted view: stay.

**Inchworm (main phase).**
- A1: a alone, N = {b}, others GM: move N (the tail joins the middle).
- B1: b in {a,b}, N = {c}, others GM: move N (the middle joins the head).
- C1: c in {b,c}, S = {a}, N empty, E and W in G: move N (the head leaves forward).

**Reversal at the south wall.**
- R1: c in {b,c}, S = {a}, N = wall, E and W in G: recolour to a.
- R2: a alone, N = {a,b}, E and W in G, S in GM: recolour to c.

**Shift at the north wall, marker to the west (column x >= 1 to x+1).**
- G1: c in {b,c}, S = {a}, N = wall, W = {m}, E empty: recolour to e.
- G2: b in {b,e}, S = {a}, N = wall, W = {m}, E empty: move E.
- G3: m alone, N = wall, E = {e}, S empty, W in G: move E.
- G4: m in {e,m}, N = wall, E = {b}, S = {a}, W in G: move E.
- G5: b in {b,m}, N = wall, W = {e}, S empty, E in G: move S.
- G6: a alone, N = {e}, E = {b}, W and S in G: move E.
- G7: e alone, N = wall, E = {m}, S empty, W in G: recolour to m.
- G8: m alone, N = wall, W = {m}, S = {a,b}, E in G: recolour to a.
- G9: a in {a,b}, N = {a}, S empty, E and W in G: recolour to c.

**From column 0 to column 1.** Here the marker sits at the NW corner, ahead of the trio.
- H1: b in {b,c}, N = {m}, S = {a}, W = wall, E empty: move E.
- H2: a alone, N = {c}, W = wall, E empty, S in G: move N.
- H3: c in {a,c}, N = {m}, E = {b}, W = wall, S in G: move N.
- H4: m in {c,m}, S = {a}, E empty, N = W = wall: move E.
- H5: a alone, N = {c}, E = {b}, W = wall, S in G: recolour to c.
- H6: c alone, N = {c}, E = {b}, W = wall, S in G: move E.
- H7: c alone, E = {m}, S empty, N = W = wall: recolour to m.
- H8: m alone, W = {m}, S = {b,c}, N = wall, E in G: recolour to a.

#### Execution

Notation: x@p means "x is at node p", and {..}@p a tower at p.

**Inchworm.** Write I0 = a, b, c on three consecutive nodes of a line, in that order towards the head;
I1 = {a,b}, c; I2 = a, {b,c}.
- In I0 only A1 is enabled. In I1 only B1. In I2 only C1, which recreates I0 one node further on.
- Every move is along the line and points at, or away from, a uniquely coloured neighbour. So it is fixed
  by every symmetry of the view, and the adversary has no choice.
- The guards accept a wall or the marker on the *sides* of the line. So the same rules work in column 0,
  in column n-1, and next to the marker.

**Descent and reversal (column x).** The head reaches row m-1 in some I0. A1 and B1 then give
a@(m-2,x), {b,c}@(m-1,x).
- C1 is blocked by the wall. R1 gives a@(m-2,x), {a,b}@(m-1,x).
- R2 gives c@(m-2,x), {a,b}@(m-1,x). This is I1 heading north.

**Arrival at the north wall, x >= 1.** The ascent ends in A0 = m@(0,x-1), {b,c}@(0,x), a@(1,x).
- If x = n-1, the east neighbour of the tower is a wall. G1 does not apply, and no rule applies to any
  robot: the configuration is **terminal**.
- Otherwise G1-G9 fire one at a time, in this order:
  1. A0, then G1: m@(0,x-1), {b,e}@(0,x), a@(1,x).
  2. G2: m@(0,x-1), e@(0,x), b@(0,x+1), a@(1,x).
  3. G3: {e,m}@(0,x), b@(0,x+1), a@(1,x).
  4. G4: e@(0,x), {b,m}@(0,x+1), a@(1,x).
  5. G5: e@(0,x), m@(0,x+1), a@(1,x), b@(1,x+1).
  6. G6: e@(0,x), m@(0,x+1), {a,b}@(1,x+1).
  7. G7: m@(0,x), m@(0,x+1), {a,b}@(1,x+1).
  8. G8: m@(0,x), a@(0,x+1), {a,b}@(1,x+1).
  9. G9: m@(0,x), a@(0,x+1), {b,c}@(1,x+1). This is I2 heading south in column x+1, with the marker at
     (0,x).

**Column 0.** The start, after B1 and C1, is the descent of column 0 below the marker at (0,0). The ascent
ends in C0 = m@(0,0), {b,c}@(1,0), a@(2,0); C1 is blocked because its forward node holds {m}.
- H1-H8 fire one at a time (the trace is steps 23-30 of `alg4.py` on 6 x 4, counting the initial configuration as step 0):
  1. H1: m@(0,0), c@(1,0), b@(1,1), a@(2,0).
  2. H2: m@(0,0), {a,c}@(1,0), b@(1,1).
  3. H3: {c,m}@(0,0), a@(1,0), b@(1,1).
  4. H4: c@(0,0), m@(0,1), a@(1,0), b@(1,1).
  5. H5: c@(0,0), m@(0,1), c@(1,0), b@(1,1).
  6. H6: c@(0,0), m@(0,1), {b,c}@(1,1).
  7. H7: m@(0,0), m@(0,1), {b,c}@(1,1).
  8. H8: m@(0,0), a@(0,1), {b,c}@(1,1). This is I2 heading south in column 1, marker at (0,0).

**Why no other robot is enabled.** In each configuration listed above, we checked the views of the other
robots against every guard and every orientation.
- The simulator does this check at every step (status `MULTI` otherwise).
- The design choices that make it work are the ones in Section 5. For example:
  - C1 requires empty sides, so the head does not leave while the marker or a second robot is beside it;
  - the guards with a corner distinguish "tower to the south" from "tower to the east" only through the
    other neighbours, so each such guard pins those down (H5-H8).

**Correctness for every grid with m, n >= 3.**
- Each column x is swept top to bottom and back by the trio. Column 0 is swept below the marker's start
  node (0,0), which the marker occupies from the start.
- The marker moves from (0,x-1) to (0,x) in each shift. So when the trio arrives at the top of column x,
  the marker is always at (0,x-1); the only exception is column 0.
- By induction on x, columns 0..x are fully visited when the trio arrives at the top of column x.
- At x = n-1 the arrival configuration is terminal. Every node has been visited, and no robot is enabled.
- **Every grid size, by a finite-template argument.** Every configuration listed above is a translate of
  one of finitely many *templates*:
  - the inchworm in a column, with its rows and its neighbouring columns empty except for the marker;
  - the reversal at the south wall;
  - G1-G9 and H1-H8.

  A robot's view depends only on its 3 x 3 neighbourhood. That neighbourhood is fixed by the template,
  the robot's row class (0, 1, interior, m-2, m-1) and its column class (0, 1, interior, n-2, n-1).
  So the facts "exactly one robot is enabled, with a unique pure action" need checking only on the
  finitely many template instances. The grids with m, n <= 8 contain every combination of classes, and
  they pass. The check up to 25 x 25 is therefore a proof for every m, n >= 3, not just evidence.
- **The exact rule sequence** (the referee's `review/pattern.py`, all 196 grids with 3 <= m, n <= 16;
  already valid for m = 3 and n = 3):

  ```
  B1 (C1 A1 B1)^(m-3) R1 R2 B1 (C1 A1 B1)^(m-3)  H1..H8
  [ (C1 A1 B1)^(m-2) R1 R2 B1 (C1 A1 B1)^(m-2)  G1..G9 ]  for x = 1..n-2
    (C1 A1 B1)^(m-2) R1 R2 B1 (C1 A1 B1)^(m-2)            for x = n-1, then terminal
  ```

  This sequence has 6mn - 15 steps (3735 on 25 x 25).
- The number of moves is exactly 6mn - 15, so exploration takes O(mn) activations.

**Lemma 1 (sequential algorithms are ASYNC-robust).** Suppose that in every configuration reachable by
single-robot steps from C0:
- at most one robot is enabled;
- its world action is unique;
- the action is a pure colour change or a pure move.

Then every ASYNC execution from C0 passes through exactly the configurations of the sequential execution,
and stops in its final configuration.

*Proof.* We show by induction that between two consecutive configuration changes, only the unique enabled
robot r has a pending non-null action.
- A Look by another robot sees a configuration in which that robot is not enabled. So its cycle is null.
- A pending action of r was computed from the current configuration, because the configuration has not
  changed since r's Look: r is the only robot that can change it.
- When r's single atomic event (a colour change or a move) happens, the next configuration of the
  sequential run is reached. All other robots still have only null pending cycles.
- By fairness, r is eventually activated, so the execution does not stall before the final configuration.
- In the final configuration no robot is enabled, so no event changes it. □

**The referee's independent checks** (`search/grid-async-stop/review/`). The referee wrote these scripts
from the rule list alone, importing none of our code.
- `indep4.py seq 20`: all 324 grids are OK, with exactly one enabled robot and one pure action at every
  step. The large grids 3 x 60, 60 x 3 and 31 x 47 are also OK.
- `indep4.py async 10`: the exhaustive ASYNC check passes on all 64 grids. This checker uses the paper's
  definition of "enabled", which is guard matching.
- `mutate.py`:
  - the injected faults are caught;
  - one harmless widening correctly passes;
  - the other colour reading (the colour becomes visible only with the move) is also OK, on
    3 <= m, n <= 8.
- `pattern.py 16`: the rule-sequence pattern above holds.

The referee's verdict on Theorem A is correct, at 97%; on Lemma 1, correct, at 99%.

A detail of Lemma 1, made explicit here. After a pure recolour, robot r still has a null Move phase
pending, and r may itself be the next enabled robot. It acts after its current cycle ends, by fairness.

Lemma 1 plus the facts above prove **Theorem A**: four robots with five colours solve terminating
exploration of every m x n grid with m, n >= 3, under ASYNC, with phi = 1, no chirality and towers.

**Model check.** We also explored every ASYNC interleaving directly on all grids with 3 <= m, n <= 9 (49
grids): no cycle, exactly one final state, all nodes visited, never more than one pending action
(`python async4.py 9`, 0.3 s).

### 4.2 Theorem B (claim): three robots cannot, under SSYNC (hence ASYNC), with phi = 1 and no chirality

**Claim B** (see gap G1: as stated, it is weaker than a lower bound in the paper's sense). Fix any
algorithm for 3 robots with any finite number of colours, phi = 1 and no chirality.
Fix initial configurations that lie within a fixed distance d0 of the border; the designated corner
formations are an example. Then for all large enough m x n grids there is a fair SSYNC execution, with one
robot activated per round in round-robin order, in which some node far from the border, and from the start's row and column, is never visited (G2).

Nagahama et al.'s Theorem 1 does this for 2 robots by a trap. Three robots *can* cross the interior
(Lemma B3), so the argument must instead show that they cannot *steer*.

**Lemma B1 (mirror principle; proved).** Let sigma be the reflection of the plane across a row or a column
line. Let C be a configuration that is sigma-symmetric (robots and colours). Let E be an execution
segment from C in which no robot ever sees a wall, either in E or in sigma(E). Then sigma(E), with the same
activation sets, is also an execution.

*Proof.* A robot at sigma(p) has the mirror view of the robot at p. Since robots receive all eight
orientations, the same rule matches in the mirrored frame, and the adversary picks it. □

After the adversary chooses the mirrored future, it must from then on follow the sigma-conjugate of its
game strategy of Lemma B2. That conjugate is again a winning (safe) strategy, because the game is
D4-invariant.

In particular, an *aligned* configuration (all robots on one line l) in the interior is
sigma_l-symmetric. From it, the adversary may choose which of two mirror-image futures happens, with full
look-ahead.

**Lemma B2 (interior local lemma; machine-checked, `game3c.py 5 2`, 5 s).** We consider a game in the
plane with no walls.
- *The robots.* Round-robin activation. The robots are controlled by a *global* controller that sees the
  whole configuration, and are pairwise distinguishable ("generic colours"). Both are
  over-approximations of any real algorithm.
- *The adversary* resolves each requested move inside the orbit of the mover's view-symmetry group:
  - no robot in sight: any of 4 directions;
  - robots in sight only on one axis: the two perpendicular directions are swapped;
  - otherwise: no choice.

The adversary has a strategy with these properties, from every connected configuration:
1. The spread (the side of the bounding box) stays at most 5 forever. All 24 843 states reachable within
   that box were examined.
2. Each maximal non-aligned period moves the configuration's anchor by at most 2 (Chebyshev). This holds
   for every non-aligned period that starts from a connected non-aligned configuration, or by one move from
   a safe aligned one (948 start states).

So in the interior three robots make progress only while aligned. Pairs and single robots cannot travel at
all: a lone robot or tower has a fully symmetric view, and a pair can make at most one axial move before
it becomes a tower or two lone robots. This is the mechanism of Nagahama et al.'s Theorem 1.
(`seqgait.py` gives the cruder fact that there is no cycle of deterministic moves among non-aligned
configurations of 3 robots at all.)

**Lemma B3 (runs; proved given B2).** Fix the adversary's positional strategy from B2. Then while the
robots are aligned on a line l in the interior, the configuration up to translation, with colours, ranges
over a finite set Q. This is because the spread is at most 5 and the colours are finite. Its evolution is
deterministic, so it is eventually periodic. Hence an aligned period either:
- ends within L = 3|Q| steps, with displacement at most L (a *short run*); or
- drifts periodically along l until a robot sees a wall (a *long run*); or
- stays in a bounded region forever.

**Lemma B4 (free periods; argued).** Consider a *free period*: a maximal time interval in which no robot
sees a wall. By B2 and B3 its trajectory is a sequence of runs along rows and columns, joined by
non-aligned periods of drift at most 2.

- Each change of axis starts at an aligned configuration. By B1, the adversary chooses the sign of all
  later displacements perpendicular to the old line.
- Choosing these signs greedily (the "sign game" on partial sums) keeps the robots within distance
  O(L) of the start of the period. The exceptions are:
  - one long run, which goes straight to a wall;
  - the first run, whose direction may be fixed by the information the robots carried in from the wall.

So a free period that starts at distance at most D' from the border visits only nodes within O(L + D') of
the border, plus the nodes of at most one row or column through its start region.

**Lemma B5 (wall phases; argued).** Along the north wall the wall breaks the N-S mirror, but not the
E-W mirror.
- The E-W heading of the robots survives only in non-symmetric configurations.
- A dive deeper than the interior bound of B2 must be aligned vertically, so it is E-W symmetric. By B1 the
  adversary resets the heading at every deep dive.
- After a reset, the adversary chooses the heading towards the nearer corner.
- The deterministic wall walk is finite-state, so it reaches the next deep dive within L_w steps or reaches
  a corner. Here L_w is the number of wall-adjacent local configurations.

By induction on the deep dives, every deep dive, and so every long vertical run, starts within O(L_w) of a
corner. The same holds on the other three walls.

**Conclusion.**
- Every long run lies on a row or column within O(L + L_w) of the border.
- Every other move stays within that distance of the border, by B4 and B5.
- So, for a grid with min(m, n) larger than a constant depending on the algorithm, some node far from the
  border and from the start's row and column is never visited. The original text said "the central
  node", which is wrong (G2).
- Moreover the execution is fair, since activation is round-robin.

**What is rigorous and what is not.**
- B1 and B3 are proved.
- B2 is machine-checked, in a model that over-approximates the robots.
- B4 and B5 are careful but informal. They still need:
  1. a precise definition of the "information carried in" from a wall phase;
  2. a walled analogue of B2, i.e. a game in a box touching one wall: configurations that keep one
     robot on the wall while the others wander;
  3. the corner cases near two walls.

  We did not machine-check (2). It is the step most likely to hide a gap.
- Hence the status "claim with a detailed proof sketch".

**Gaps.** G1-G4 were found by the referee; G5 and G6 are the ones we had already acknowledged.

- **G1: the quantification over starts.** The paper's definition says "there exists an initial
  configuration C0". C0 may depend on the grid and lie anywhere, including the interior or the middle of a
  side. Claim B fixes starts within d0 of the border. So even if Claim B is proved, it is **not** a lower
  bound in the paper's sense.
  - To fix this, quantify over all C0, interior starts included. An interior start begins a free period,
    so B2-B4 should apply, with "information carried in" replaced by the start's colours. This is not done.
- **G2: the unvisited node.** "The central node is never visited" is false for some allowed starts. For a
  start near the middle of the north wall, the first run (exempted in B4) can be a dive straight down the
  central column.
  - The conclusion must name a node at distance > C from the border *and* from the start's row and
    column. Such a node exists when min(m, n) > 4C + O(1).
- **G3: staircase runs along a row.** The mirror across a row l swaps only north and south, so the
  east-west heading survives. The robots can repeat: a short run east, a non-aligned excursion, a short
  run east on row l +- 1, and so on.
  - This is neither a single long run nor bounded, so the sign-game sentence of B4 does not cover it.
  - It needs a periodicity argument. Fix the adversary's sign policy as a finite-state rule. Then the
    composite motion, up to translation, is finite-state and deterministic, hence eventually periodic.
    So it is either short or goes to a wall within O(L) of one row, and "long run" should be redefined to
    include it.
- **G4: disconnected starts of side 3 to 5.**
  - B2 covers connected starts, and the referee's `review/game_indep_all.py` covers every start of side
    <= 2.
  - For side > 5, the "pairs and singles cannot travel" argument applies.
  - A free period that begins after a wall phase from a disconnected configuration of side 3-5 is not
    covered. Phase 1 must be rerun with such starts, without counting as a controller win the spread
    caused by an isolated robot.
- **G5: no walled analogue of B2** (acknowledged, see item 2 above).
- **G6: Lemma B5 and the corners are informal.** In particular, the non-aligned drift after a heading
  reset must also be sign-controlled. B1 gives this, but it is not written out.

**Confidence (the referee's estimate):** B is true, about 80%; the sketch is complete, below 50%. The
referee independently reproduced Lemma B2 (`review/game_indep.py`): the numbers are identical to
`game3c.py` for D = 5 and D = 4, with R = 2.

## 5. Computer checks (all in `search/grid-async-stop/`, one core)

| Script | What it does | Result | Time |
|---|---|---|---|
| `seqgait.py K D` | Sequential translating gaits avoiding aligned configurations, generic colours | K=3: no cycle at all (D=3,4,5); K=4: none (D=3,4,5); K=5: yes (D=3,4) | < 2 s |
| `alg4.py 25` | Strict sequential run of the 4-robot algorithm | 529 grids (3 <= m, n <= 25) OK; 3735 steps on 25 x 25 | 10 s |
| `async4.py 9` | Exhaustive ASYNC model check (all interleavings, stale snapshots, all frames) | 49 grids: acyclic, 1 final state each, all visited, at most 1 pending action | 0.3 s |
| (inline mutation) | Mutated rule enabling two robots | Caught: 27 bad final states on 4 x 4 | < 1 s |
| `merge4.py 9` | All colour merges 5 -> 3 or 4 of the rule table | Every merge conflicts; 5 is needed *for this design* | < 1 s |
| `game3.py`, `game3b.py` | Earlier, less complete versions of the local game | Superseded by `game3c.py` | |
| `game3c.py 5 2` | Lemma B2 | Adversary safe from every connected start; no start with drift > 2 | 5 s |

Total CPU about 1 minute.

**How the rule table was debugged.** Each `MULTI` report from the strict simulator was one of these:
- two orientations of the same view matching a guard meant for another situation (for example G3
  against an early version of H1, and a corner rule of an earlier draft against C0; that rule is not in
  the final table);
- a robot whose view was mirror-symmetric, so its move would have been ambiguous (the first versions of G5
  and H6).

Each was fixed by changing the gadget, and the final table passes every check. The rule function in
`alg4.py` is the authoritative description; Section 4.1 transcribes it.

## 6. Caveats

- **Towers.** The algorithm uses towers (inchworm, shifts), as all the published ASYNC algorithms with
  phi = 1 do. It is not exclusive.
- **Start.** The start is a designated corner formation, as in the paper. We have not attempted arbitrary
  initial configurations.
- **Grid sizes.** m, n >= 3 is required. The six-robot algorithm also needs it.
- **Colours.** Five colours against the published three. So the result is a trade-off on that axis:
  4 robots / 5 colours versus 6 robots / 3 colours.
- **The lower bound is not a theorem** (Section 4.2). It is a scheduler-based argument, so it does not
  contradict our FSYNC three-robot algorithms. Under FSYNC a pair can travel; under SSYNC it cannot.
- **Model reading.** We read the paper as stating that the colour change happens at the end of Compute and
  is visible before the move. Our algorithm never recolours and moves in one action, so it is safe under
  either reading.

## 7. What remains open

1. **Make Claim B a theorem.** Close gaps G1-G6 of Section 4.2. That means:
   - all initial configurations;
   - the correct unvisited node;
   - staircase runs;
   - disconnected starts of side 3-5;
   - a walled version of the game of Lemma B2;
   - a written-out proof of Lemmas B4 and B5. If the claim holds, the answer to the survey question is
   **four**.
2. **Colours for four robots.** Is there a 4-robot ASYNC algorithm with 3 or 4 colours? Every colour merge
   of the present table fails, so a new design would be needed. A SAT search over sequential rule tables
   is the natural next step.
3. **Without the designated start** (arbitrary initial configurations): open, as in the paper.
4. **Recommended survey wording:** "Four robots with five colours suffice (ASYNC, phi = 1, no chirality,
   towers, corner start) [this report]; two robots are impossible [Nagahama2022Grid]; three robots are
   believed impossible under SSYNC/ASYNC (the interior lemma is machine-checked; the full proof is
   pending)."
