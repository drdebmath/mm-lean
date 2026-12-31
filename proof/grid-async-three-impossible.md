# Terminating grid exploration, SSYNC/ASYNC, phi = 1, no chirality: three robots are impossible

Survey problem: variant `grid-async-stop` of `exploration-luminous.json`. Follow-up to
`proof/grid-async-terminating.md` (four robots with five colours suffice; Claim B, "three robots cannot", with
gaps G1-G6) and its referee report `proof/grid-async-terminating-review.md`. Code:
`search/grid-async-three/`.

## Corrections applied (independent referee, `proof/grid-async-three-impossible-review.md`)

The referee accepted the report and reproduced L1-L3 independently (`search/grid-async-three/review/`).
Every correction is applied:

1. **M1 (model in the statement).** The self-inconsistent-robot model (the scheduler picks among the
   matching view/rule combinations at every activation, Nagahama et al. Sections 2.2.2-2.2.3) is now in
   the statement of Theorem B, in Section 0 and in the proposed survey wording. The reading with a fixed
   private frame per robot is explicitly not covered.
2. **E5 (Lemma S2).** The segment bound is now on **horizontal displacement**, not on length: a straight
   vertical run (column-aligned throughout) can last about m steps but makes no horizontal move, and the
   next horizontal move after it is a mirror bit. A mirror-free tail cannot contain a non-straight run,
   and after a straight run it stays column-aligned, so it has zero horizontal drift.
3. **E6 (periods modulo K).** P := 2N_p wherever a period or preperiod is bounded; "zero displacement" in
   P1 means a bounded orbit. When several rules match, the rule (hence the colour) is chosen by the same
   K-equivariant rule, so the abstract dynamics is deterministic.
4. **E4 (frame of sigma2).** The frame g0 is chosen on one representative of each orbit of K = {id, row
   reflection, column reflection, rotation by 180} (which acts freely on non-aligned diagonal states) and
   transported, instead of "the g0 whose first move is horizontal".
5. **E7-E10.** The case split for W0 (r' = r: initial window; r' != r: frame); the phase after the centre
   phase counts as "first"; ties in rule Y go towards the nearer north/south wall; Lemma C looks ahead to
   the next **mirror bit**.
6. **E1-E3.** L3.1 coverage sentence added; the run `./wallgame 9 1 robust` is now in `results.txt`.
   Following the referee's note, phase 2 of `wallgame.c` is now **strict** (the offset is checked
   before an aligned outcome is accepted). Rerun: `./wallgame 9 1 robust` and `./wallgame 14 1 robust`
   give no lost state, so L2 is stated in the strict form (offset within 1 also at the aligned state).

## Corrections applied (internal referee, 22 October 2026)

A higher-effort referee subagent checked Sections 4.2-4.4 and the code before this report was handed over
(verdict: Theorem B true at about 90%; proof complete after the fixes below at about 80%). Its items, all
applied:

1. **Mode after the centre phase** (serious, fixed): a run of the centre phase into the east/west band now
   starts an **EW**-phase, and into the north/south band an NS-phase; "NS before EW" applies only at the
   start and after corner mode. D_s is defined once, globally, with d0 = Y.
2. **Idealised strip:** every look-ahead of NS-mode is computed in the infinite strip (no east/west walls);
   a row choice is a vertical move out of a row-aligned state in row context 'F'.
3. **sigma2 is played in a frame fixed for the whole non-aligned stretch** (its objective, the minimum
   corner, is not D4-invariant); abstract states are taken modulo translations and row/column reflections.
4. **sigma2 robust to wall realisations:** phase 2 rerun requiring every wall alternative to be safe
   (`./wallgame 14 1 robust`: no lost state). New run.
5. **L3.2 enumeration** widened to every pair near one corner or one wall (`./confine2 4 9 16`: 42 949
   instances, none lost). New run.
6. **Mirror bit = a horizontal move out of a column-aligned state**, with the lemma that a drifting cycle
   containing a column-aligned state contains a mirror bit (P1').
7. Wording of S1; 8. the exact-mirror argument in S2; 9. the period boundaries in S3.
10. Minor: Lemma F counts 95 nodes, not 123.

## 0. Status

- **Claim B is now a theorem, with a computer-assisted proof (Theorem B, Section 4), accepted by an
  independent referee** (`proof/grid-async-three-impossible-review.md`; L1-L3 reproduced exactly). Fix any
  algorithm for three robots with any finite number k of colours, phi = 1, no chirality, towers allowed,
  and self-inconsistent robots (the scheduler resolves symmetric views at each activation, choosing among the
  matching view/rule combinations, as in Nagahama et al. Sections 2.2.2-2.2.3). There is N0(k)
  such that on every m x n grid with m, n >= N0(k), and from **every** initial configuration (so in
  particular from any designated start the algorithm may choose), the scheduler has a fair SSYNC execution
  that never visits some node. One robot is activated per round, in round-robin order; every such execution
  is also an ASYNC execution.
- **Consequence.** Three robots solve neither terminating nor perpetual exploration in this model. With
  Theorem A of `grid-async-terminating.md` (four robots, five colours), the answer to the survey question
  "three or more, up to six?" is **exactly four** robots, in this model. For robots that each keep a fixed
  private frame (self-consistent robots) the lower bound is not proved.
- **How the gaps of the earlier sketch are closed.**
  - G1 (all initial configurations) and G4 (disconnected starts): the local game is now solved from *every*
    configuration of spread <= 14, near walls too, and a far-apart start is handled by a separate
    confinement lemma (Lemmas L1 and L3).
  - G5 (a walled version of the interior lemma): replaced by a game with wall contexts (Lemma L1). Near a
    wall nothing beyond bounded spread is needed, because the global argument treats wall bands as
    anchored.
  - G2, G3, G6 (the unvisited node, staircase runs, wall phases and corners): replaced by a global argument
    modelled on the one already refereed for two robots under FSYNC (`proof/grid-two-robots.md`, Lemmas
    4-6): strip modes, mirror bits and a greedy choice of the mirror bits (Section 4.4).
- **What is proved by machine and what by hand.**
  - Machine: three finite games (Lemmas L1-L3), each over-approximating every algorithm. Two independent
    implementations (Python and C) agree on every case run in both.
  - By hand: the reduction to the games and the global argument (Sections 4.3-4.5).
- **Confidence.** That Theorem B is true: about 90% (the referee's estimate). The machine part is reproduced exactly by an
  independent implementation; the hand part has no remaining gap known to the referee.
  It has been refereed independently (accepted; corrections above). The step most
  worth checking is the strip lemma (Lemma S2), where the
  three-robot case differs from the two-robot one: runs are not straight, and they contain mirror choices.

## 1. The model

The model of Nagahama, Ooshita and Inoue (IJNC 12(1):73-102, 2022, Sections 2.1-2.4), exactly as in
`grid-async-terminating.md` Section 1; the referee checked that reading against the PDF.

- **Grid.** An anonymous m x n grid. The robots do not know m or n.
- **Robots.** Three identical robots. Each carries a light with one of k colours; there is no other memory.
- **View (phi = 1).** A robot sees its own colour, the multiset of colours on its node (towers are visible),
  the multisets on its four neighbours, and "bottom" for a missing neighbour (a wall).
- **No chirality.** In every Look the robot receives all eight rotations and reflections of its view. If
  several (view, rule) pairs match, the scheduler picks one. So when the view has a symmetry, the scheduler
  picks the real direction of the move inside the orbit of the move under the view's symmetry group. This is
  a fresh choice at every activation (the robots are self-inconsistent).
- **Towers** are allowed, in the start and during the execution.
- **Schedulers.** SSYNC: in each round the scheduler activates a non-empty subset of the robots, each
  performing an atomic Look-Compute-Move cycle; every robot is activated infinitely often. ASYNC contains
  every SSYNC execution. We use only **sequential round-robin** activation: robot 1, 2, 3, 1, 2, 3, ...
- **Solving.** An algorithm solves terminating exploration if there is an initial configuration C0 (it may
  depend on m and n) from which every fair execution visits every node and then has a suffix in which no
  robot is enabled. Perpetual exploration asks that every node be visited infinitely often. An execution that
  never visits some node defeats both.
- **Colours are unbounded:** the theorem holds for each finite k, with N0 depending on k.

## 2. Literature

### What we searched

- The earlier report and its referee (21 October 2026) checked Semantic Scholar's forward citations of
  arXiv 2102.06006, web searches in "extended" mode, and the local copies of Bramas et al. (TCS 2026, SSS
  2024), Bramas et al. (ICDCN 2021 / TCS 2023), Rauch et al. (NETYS 2021) and Ooshita-Tixeuil (2022).
- For this report a new search was run on 22 October 2026 (Section 2.4 lists its outcome).

### The relevant papers

| Paper | Model | Result | Answers or implies the question? |
|---|---|---|---|
| Nagahama, Ooshita, Inoue, IJNC 2022 (APDCM 2021; arXiv 2102.06006) | Terminating; FSYNC/SSYNC/ASYNC; phi = 1, 2; towers; corner start | ASYNC, phi = 1, no chirality: 6 robots, 3 colours. Theorem 1: **2 robots** impossible under SSYNC (any colours, with or without chirality, grids >= 9 x 9). ASYNC with chirality: 3 robots. | Source of the gap; 3 robots left open. Its Theorem 1 is the two-robot base of our argument. |
| `proof/grid-async-terminating.md` (ours) | Same model | 4 robots, 5 colours, ASYNC; Claim B sketched | Upper bound 4; this report proves its Claim B. |
| Bramas, Devismes, Lafourcade et al., SSS 2024 / TCS 2026 | **Perpetual**, ASYNC, **exclusive** (no towers) | phi = 1 impossible for any number of robots | No: its fence argument needs exclusivity. Our theorem allows towers, and it is for 3 robots only. |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | Perpetual, **FSYNC**, no chirality, exclusive | 2 robots impossible; 3 robots, 3 colours | No: FSYNC. Under FSYNC three robots *can* explore (our `grid-three-robots.md`), so our proof must use SSYNC, and it does (Lemmas L1-L3 activate one robot at a time). |
| `proof/grid-two-robots.md` (ours) | FSYNC, phi = 1, no chirality, towers | 2 robots impossible; its global argument | Template for our Section 4.4. |
| Ooshita, Tixeuil, IS 2022 (rings) | Rings, phi = 1 | 4 robots terminating | No: rings have no "which side" problem. |

### Verdict

As far as we can tell, the impossibility for three robots (SSYNC/ASYNC, phi = 1, no chirality, towers) is
new, and so is the tight answer four. Confidence about 85% that it is not in the literature; the residual
risk is unread Japanese domestic reports.

### 2.4 The new search (22 October 2026)

- Forward citations of the APDCM and IJNC versions, from Semantic Scholar and OpenAlex: the five citing
  papers known before, plus two papers by Sardar, Das and Mukhopadhyaya ("Grid exploration ... with
  minimum repetitions", TCS 2022; "Exploration of a grid with blocked nodes", 2025). Their abstracts could
  not be read (403 / paywall), but the group works on oblivious robots with full visibility, so an overlap is
  very unlikely.
- Das, Goswami, Mondal, Sau (2025): triangular grids, FSYNC, perpetual. Not relevant.
- Ooshita's recent papers (OpenAlex, 2022-2026): rings, gathering, crash tolerance, deployment; nothing on
  grids. arXiv cs.DC since mid-2021 and web searches in English and Japanese: nothing on terminating grid
  exploration with phi = 1.
- Devismes et al. (SSS 2012 / Computer Journal 2017): "three robots necessary and sufficient", but for
  oblivious robots with **full visibility**. Not to be confused with our setting.
- **Not accessed:** DBLP (bot check), Google Scholar, the full texts of the SN Computer Science 2025 paper
  and of the two Sardar et al. papers, the IEICE 2026 abstract D-1-04 (phi = 2, title only).

## 3. Method

1. **Over-approximate every algorithm by a game** (as in the earlier Lemma B2). Three labelled robots
   ("generic colours"); round-robin activation; a *controller* picks the action of the active robot (stay,
   or a requested direction); the *adversary* replaces the requested direction by its image under any
   symmetry of the mover's **labelled** view (walls included). A real view (with colours) has at least these
   symmetries, so the adversary's options in the game are legal scheduler choices, and the controller can
   play whatever a real algorithm would. A strategy that wins for the adversary in the game therefore works
   against every algorithm with any number of colours.
2. **Solve three finite games** (`wallgame.c`, `wallgame.py`, `confine2.c`, `confine2.py`).
3. **Glue them** with a global argument that has the shape of the two-robot FSYNC proof: strip modes, mirror
   bits, greedy choices, and a count of the nodes that can be visited.

## 4. Result

### 4.1 Theorem B

**Theorem B.** Let A be any algorithm for three robots with k colours (phi = 1, no chirality, towers
allowed, self-inconsistent robots (the scheduler resolves symmetric views at each activation, choosing among the
matching view/rule combinations, as in Nagahama et al. Sections 2.2.2-2.2.3)). There is N0(k) such that for every m x n grid with m, n >= N0(k) and every initial configuration
C0, the round-robin SSYNC scheduler, with suitable choices of the frames, produces an execution of A from C0
in which some node is never visited.

**Corollary.** Under SSYNC, and hence ASYNC, with phi = 1 and no chirality, three robots can solve neither
terminating nor perpetual grid exploration, whatever the number of colours and the designated start. With
Theorem A of `grid-async-terminating.md`, the minimum number of robots for terminating exploration in the
model of Nagahama et al. under ASYNC, phi = 1, no chirality (self-inconsistent robots) is **four**. The
reading in which each robot keeps one fixed private frame is not covered.

### 4.2 The local lemmas (machine-checked)

**Game states.** A state lists the three labelled positions, the wall context and whose turn it is. The wall
context says, for each axis, whether a wall is within reach: rows are 'F' (far: no robot is on row 0 or 1 or
row m-2 or m-1), 'N' (some robot is on row 0 or 1; rows are absolute) or 'S'; columns are 'F', 'W' or 'E'.
In 'F' the state is taken modulo translation along that axis. The *spread* is the larger side of the bounding
box minus one. The *isolation* is the largest, over the robots, of the Manhattan distance from a robot to the
nearer of the other two.

A move from 'F' that pushes the bounding box outwards may or may not bring a wall into reach: the real
distance decides, and the game lets the **controller** choose. This only helps the controller.

**Lemma L1 (spread; `./wallgame 14 1`, 36 s).** Let Lost be the set of states from which the controller can
force the spread above 14 (any controller, any wall choices). Then:

1. every state in Lost has isolation >= 13 (in fact, the isolation histogram of Lost starts at 13);
2. so every state of spread <= 14 and isolation <= 12 is safe, and the adversary has a positional strategy
   sigma1 that keeps every safe state safe forever.

The game has 29 862 075 states (all spreads <= 14, all 9 wall contexts, all turns); 73 728 are lost.

**Lemma L2 (drift; `./wallgame 14 1 robust`).** In the open plane (context F/F), from every safe non-aligned
state there is a positional adversary strategy sigma2, whose outcomes are safe for every wall realisation, under which the bounding box's corner stays
within Chebyshev distance 1 of its initial position until, and including, the step at which the
configuration becomes **aligned** (strict form; `./wallgame 9 1 robust` gives the same at D = 9) (all three
robots on one row or one column). This holds for all 1 188 576 safe non-aligned plane states.

**Lemma L3 (confinement; `./confine2 4 9`, `python confine2.py 2 lone`).** Consider a group of one or two
robots that sees no other robot, near at most one corner (walls: one row and one column).

1. (Homes: every node of a quarter plane up to distance 16 from the corner, `./confine2 4 9 16` and
   `confine2.py 2 lone`; the lone run covers homes in [0, 4]^2, which is enough, since a lone robot within
   radius 2 of a home at distance >= 3 from a wall never sees that wall.) A lone robot can be kept within Manhattan distance 2 of its initial node forever. (Distance 1 is not
   enough next to a wall: `confine2.py 1 lone` loses.)
2. Two robots whose initial nodes are at Manhattan distance <= 9 can each be kept within distance 4 of its
   initial node forever. (Radius 2 is not enough near a corner: a robot of an adjacent pair on a wall sees an
   asymmetric view and can step away twice.) Two robots at distance >= 10 are two lone robots, by item 1.

**Remarks on the games.**

- The plane part of L1 at spread 5 has exactly the numbers of `game3c.py` and of the referee's
  `game_indep.py` (24 843 states, 900 lost), and L2 at spread 5 has no lost state with drift 2, as there.
- The lost states always have the same shape (a robot already almost a spread away from the others), at
  every spread 5-14 we ran (the histograms are in `search/grid-async-three/results.txt`). So the controller
  can never pull a *together* group apart; it can only enlarge an already separated configuration.

### 4.3 From the games to the real system

**Far start (Lemma F).** If C0 has spread > 14 or is Lost, some robot r is at distance >= 8 from both
others.

- *Proof.* If every robot were within distance 7 of another, the graph "within 7" on three vertices would
  have no isolated vertex, so it would be connected; any two robots would be within 14, and the spread would
  be <= 14. A Lost state has isolation >= 13.

Then the adversary confines r (radius 2, L3.1) and the other two (radius 4, L3.2, or radius 2 each if they
are at distance >= 10). By induction over time, r stays at distance >= 8 - 2 - 4 = 2 from the others, so
nobody sees r and r sees nobody, and the games of L3 describe the real dynamics. The robots visit at most
13 + 41 + 41 = 95 nodes. Otherwise **C0 is safe**, and sigma1 keeps every later state safe: spread <= 14 forever.

**Canonical frames (the precise mirror principle).**

- The real system is equivariant: if phi is a rotation or reflection that maps the grid onto itself, or
  any isometry of the plane when no robot sees a wall, then phi maps executions to executions. Indeed a
  robot's set of possible world moves at phi(C) is the phi-image of its set at C.
- The games are invariant under the symmetries of their state space, so sigma1 and sigma2 can be chosen on one
  representative of each orbit and *transported*: at a real state X = g(Y), with Y the representative, the
  adversary plays g(sigma(Y)). A transported winning strategy is winning.
- If Y has a non-trivial stabiliser (for example Y is aligned on a column, and g' = g composed with the
  reflection in that column also maps Y to X), the adversary may use g or g'. This is the only freedom we
  use. Using g' instead of g replaces the whole future by its mirror image, as long as no robot sees a wall
  that the mirror does not preserve.
- **sigma2 is not transported step by step.** Its objective (the minimum corner of the box stays within
  distance 1) is invariant only under a diagonal reflection. At the first state X0 of a non-aligned plane
  stretch the adversary fixes g0 with X0 = g0(Y0) and plays sigma2 in that frame for the whole stretch.
  If X0 is fixed by a diagonal reflection, g0 is chosen on one representative of each orbit of
  K = {id, row reflection, column reflection, rotation by 180} and transported; K acts freely on
  non-aligned diagonal states, so this is K-equivariant (in particular Sym-equivariant in NS-mode).
- **Choice of rule.** When several rules match, the scheduler's choice of rule (and so of the new colour)
  is made by a fixed K-equivariant rule, so the abstract dynamics is deterministic. Abstract states are
  taken modulo translations and reflections in rows and columns (not all of D4), and N_p counts them
  (at most 72 times the number of game states, times k^3 colourings).
- The *abstract state* (the orbit of the game state, together with the robots' colours, the turn and
  sigma2's offset) evolves deterministically and independently of these choices. Only the real embedding
  changes.

### 4.4 The global argument

All constants below depend only on k. Let N_p be the number of abstract states of the open plane, and choose
Q > P + 20 (P := 2N_p, below).

**Plane facts.** Far from the walls the abstract dynamics is a map on N_p states, so from any state it is
eventually periodic. Since states are taken modulo K, a repeat X_{t+p} = k X_t + v with k != id gives a pure
translate only after 2p steps; we write **P := 2N_p** and use P wherever a period or preperiod is bounded
(P1, S1, S2, S3). A cycle whose k contains the row reflection has zero vertical drift, so runs have k
without it.

- **(P1)** A cycle that contains no aligned state has a bounded orbit (zero displacement). (L2: a non-aligned period that never
  ends keeps the box corner within distance 1 of its start.)
- **(P1')** A cycle with non-zero horizontal drift that contains a column-aligned state contains a
  **mirror bit** (a horizontal move out of a column-aligned state): leaving the alignment needs such a
  move, and staying aligned forever gives zero horizontal drift. Symmetrically for rows.
- **(P2)** A cycle whose vertical displacement is not zero, and which contains no row-aligned state, contains
  a column-aligned state. (By P1 it contains an aligned state.) Symmetrically for horizontal displacement.
- A **vertical run** is the motion along such a cycle (non-zero vertical drift, no row-aligned state); it
  continues until a robot comes within reach of the north or south wall. Horizontal runs likewise.

**Modes.** As in `grid-two-robots.md`, the adversary works in one of four modes. They are defined by the
wall context of the game state (Section 4.2): the column context is 'F' when no robot is in column 0, 1,
n-2 or n-1, and similarly for rows.

- **Centre phase:** only at the start, and only if C0 is at distance >= Y = Q + 2P + 40 from every wall.
  It lasts while every robot is at distance >= Q from every wall. When it ends because a robot comes
  within Q of an east/west wall, the next mode is **EW** (reference: the current row, d0 <= Q + 15); if a
  north/south wall, **NS**. The rule "NS before EW" below applies only at the start and after corner mode.
- **NS-mode:** lasts while the column context is 'F'. It is entered at the start (when C0 is within Y of a
  north or south wall and its column context is 'F'), from the centre phase, from corner mode, or from
  EW-mode when that ends.
- **EW-mode:** symmetric (row context 'F').
- **Corner mode:** both contexts are not 'F'. The spread is <= 14, so all robots lie in a 16 x 16 square at
  a corner. Policy: sigma1, with fixed tie-breaks.
- A phase continues as long as its condition holds; when it fails, the next mode is the one whose
  condition holds (NS before EW if both do). A single move changes one coordinate of one robot, so a phase
  never jumps from NS to EW "through the middle": when an NS-phase ends, some robot is in column 1 or
  n-2.

**Tie-breaks at other symmetric states.** A labelled state fixed by a diagonal reflection offers two
options, one horizontal and one vertical move; the adversary takes a fixed one (the horizontal move), which
is a Sym-equivariant rule in NS-mode and in EW-mode. A triple tower (all robots on one node) is fixed by all
of D4: the adversary first picks the axis by the same fixed rule, and then the sign is a mirror bit or a row
choice as below. Every option offered by a stabiliser element is safe for L1 and L2, because the games are
invariant under that element.

**Centre phase (Lemma C).** In the open plane the two kinds of mirror choices are independent: a reflection in
a column does not change the vertical motion, and conversely.

- *Policy.* At a **mirror bit** (a horizontal move out of a column-aligned state; a column-aligned state
  left by a vertical move involves no choice), the adversary looks ahead in the abstract dynamics to the
  next mirror bit (at most P steps, or never). Both futures are mirror
  images in the column, so the next one is at x +- Delta. It picks the sign that brings it towards x0, the
  initial column. Rows likewise, towards y0.
- *Bound.* By induction, every mirror axis is within P of (x0, y0), and every position between two of
  them within 2P. This holds until the abstract dynamics enters a cycle with no column-aligned state and
  non-zero horizontal drift (a horizontal run), or the symmetric vertical case. In a horizontal run the
  cycle contains row-aligned states (P2), so the rows stay within 2P of y0 while the robots run to the
  east or west band. That starts an EW-phase with reference row within 2P of y0. Vertical runs
  likewise.
- No wall is seen during the phase, since Y > 2P + 15.

**Global constants.** D_s := Y + 2P + 15 (one value for all phases, valid since every phase starts with
d0 <= Y); S, c0 and F below are defined from this D_s.

**NS-mode.** Here no robot sees the east or west wall, so the dynamics is equivariant under the group Sym of
horizontal translations and reflections in columns. Rows are not quotiented: a **strip state** is a state
modulo Sym, with its exact distance to the north or south wall.

- **Mirror bits.** A column-aligned state is fixed by the reflection in its column; the adversary's choice
  there is a *mirror bit*. Every other choice is made by a Sym-equivariant rule, so the sequence of strip
  states is a function of the start and is independent of the mirror bits (as in `grid-two-robots.md`,
  Lemma 6). The bits decide only on which side of each axis the next segment lies.
- **Idealised strip.** All look-aheads of NS-mode (rule Y, the greedy delta, the tie-break) are computed in
  the infinite strip with the same m and no east/west walls; until the phase ends, the real execution
  coincides with it, so the look-aheads never depend on the mirror bits.
- **Row choices (rule Y).** A row choice is a vertical move out of a row-aligned state in row context 'F'
  (no robot on rows 0, 1, m-2, m-1); such a state is fixed by the reflection in its row. Horizontal moves
  and stays keep it row-aligned. Between two row choices the two options are mirror images in the row,
  even if mirror bits occur in between (those reflect columns and do not change rows). The adversary compares the two options. Their futures are mirror images in the
  row until one of them comes within reach of a wall, and the strip-state sequence of each is computable
  without the mirror bits. It picks the option that is shallower (nearer to its nearer north/south wall) at
  the next row choice, or that reaches a wall first; if neither option has a next row choice, the one whose
  run goes to the nearer wall. On a tie (Delta = 0), and when neither option has a next row choice and
  neither is a run, it moves towards the nearer north/south wall. This rule depends only on strip states,
  so it is Sym-equivariant.

**Lemma S1 (depth).** Let an NS-phase start at depth <= d0, where depth is the distance from the
configuration to the nearer of the north and south walls. Then outside vertical runs, its depth stays at most
D_s = max(d0, Q) + 2P.

- *Proof.* Depth can grow only away from the walls, by plane dynamics. Take a maximal interval in which no
  robot sees the north or south wall. Its first row choice is at depth at most (entry depth) + P, since
  between row choices the plane dynamics moves at most P unless it is a vertical run. (The interval is a
  maximal interval in row context 'F'; it starts at depth <= max(d0, 16), since wall contact puts a robot on
  row 0 or 1 and the spread is <= 14.) At each row choice,
  rule Y picks the shallower of depth +- Delta, so the depth at row choices never increases. A vertical run
  can start only after the last row choice; its sign was then chosen towards the nearer wall, unless the run
  starts before any row choice of the interval, that is, as a **dive** away from the wall the interval
  started at. Between row choices the depth changes by at most P. QED.

**Lemma S2 (window).** Let an NS-phase start with column r and depth <= d0. Let S be the number of
strip states of depth <= D_s, and c0 = 3(S + 2P) + 20. The adversary's **target** is
r' = max(c0, min(r, n - 1 - c0)): the start column, moved at least c0 away from the east and west walls.
Then every mirror axis of the phase lies within |r - r'| + S + 2P of r', every robot outside vertical runs is
at depth <= D_s, and every robot in a vertical run is within P of the run's current axis.

- *Segments.* Consider the time between two consecutive mirror bits (a *segment*). Inside a vertical run,
  segments are at most P long (P2 and P1': the run's cycle has a mirror bit), or the run is straight
  (column-aligned throughout), in which case it has no mirror bits and no horizontal motion. Outside runs the strip state
  takes at most S values. If a segment outside runs lasted more than S steps, a strip state would repeat, and
  by determinism the segment would be periodic and mirror-free forever. A non-straight run has a mirror bit
  in every period (P2 + P1'), so a segment contains at most 2P steps of non-straight run. A straight run can
  last about m steps but makes no horizontal move; after it the configuration is column-aligned, so the next
  horizontal move is a mirror bit and ends the segment. Hence every finite segment moves the robots
  **horizontally by at most S + 2P** (its length need not be bounded).
- *Greedy.* At a mirror bit with axis a, every other choice (sigma1 transported, sigma2 in its fixed
  frame, rule Y, the diagonal tie-break) is equivariant under the reflection tau_a, so the two
  continuations are tau_a-images up to the next mirror bit (in the idealised strip; see S3 for why the
  real phase does not end inside a segment far from the walls), so the next axis is a' = a +- delta, with delta fixed by
  the strip states. The adversary picks the sign that brings a' towards r'; on a tie (delta = 0) it picks
  the option whose segment keeps the larger distance from the nearer east/west wall. Then
  |a' - r'| <= max(|a - r'|, S + 2P), and while a < r' - (S + 2P) the axes do not decrease (symmetrically
  near the east wall).
- *Infinite mirror-free tail.* A mirror-free tail cannot contain a non-straight run (such a run has a
  mirror bit in every period), and after a straight run it stays column-aligned, with zero horizontal drift.
  So a tail with zero horizontal drift obeys the same bound, and a tail with non-zero drift is a horizontal
  motion with a fixed heading and no vertical run; by S1 it is at depth <= D_s, so it ends the phase at
  depth <= D_s. (This excludes a mirror-free zigzag across the grid.)

QED.

**Lemma S3 (an NS-phase ends near a north or south wall).** When an NS-phase ends, the robots are at depth
<= D_s + 2P.

- *Proof.* The phase ends when a robot reaches column 1 or n-2. Outside vertical runs the depth is <= D_s
  (S1). Inside a vertical run, the axes are within S + 2P of r' >= c0, hence at distance > 2P + 2 from the
  walls, unless they are still below r' - (S + 2P) (the run started near a wall). In that case the run's
  mirror bits are forced (towards r') or tie-broken by the same translation-invariant rule in every period;
  period boundaries are taken at mirror bits, whose states are fixed by the reflection in their own column,
  so one abstract period later the state is a pure translate, so the run's real
  motion repeats from period to period up to a translation by a non-negative multiple of the per-period
  axis increase, away from the wall. Its smallest column therefore does not decrease from one period to the
  next, and if a robot reaches column 1 during the run, it does so in the run's first period, at depth
  <= D_s + 2P. QED.

**EW-mode:** the same, with rows and columns exchanged.

**Assembly.**

- If C0 is far apart (Lemma F): the robots visit at most 95 nodes.
- Otherwise spread <= 14 forever. If C0 is at distance >= Y from all walls, the centre phase runs first. It
  either never ends (the robots stay within 2P of (x0, y0)) or ends with a run into the north/south band
  (an NS-phase with reference r within 2P of x0 and d0 <= Y) or into the east/west band.
- If C0 is within Y of a wall, the first phase is NS, EW or corner mode, with reference x0 (or y0) and
  d0 <= Y.
- An NS-phase ends only when a robot reaches column 1 or n-2. By Lemma S3 the robots are then at depth
  <= D_s + 2P, so the next phase (EW-mode, or corner mode) starts within D_s + 2P + 15 of a north/south
  wall and next to an east/west wall: its reference row is in the frame and its d0 is <= 1. Corner mode
  keeps the robots in a 16 x 16 corner square, and leaving it starts an NS- or EW-phase with reference
  within 16 of a wall and d0 <= 16. EW-phases behave symmetrically.
- So every phase other than the first starts with a reference within D_s + 2P + 16 of a wall. (The phase
  that follows the centre phase counts as "first": its reference is about x0 or y0.) Its target
  r' is then within c0 + D_s + 2P + 16 of a wall, and all its mirror axes, runs and bands are in the frame.

**What is ever visited.** Every visited node is in one of the following sets:

- the **frame**: nodes within distance F = 2c0 + D_s + 4(S + 2P) + 60 of some wall. It contains the corner
  squares, the bands of depth D_s + 2P, and all windows of later phases;
- the **initial windows**: the columns within W0 = c0 + 2(S + 2P) + 2P + 15 of x0, and the rows within W0
  of y0 (the first phase, and the run that ends the centre phase). Case split for the first non-centre
  phase: if r' = r, its window is in the initial windows; if r' != r (its reference is within c0 of an
  east/west wall), its window reaches up to 2c0 + S + 3P + 2P + 15 from x0, but lies in the frame;
- the 95 nodes of Lemma F, in the far case.

**Counting.** These sets cover at most 2F(m + n) + (4 W0 + 2)(m + n) + 95 nodes. For m, n >= N0(k),
large enough that this is less than mn, some node is never visited. QED.

**Where the hypotheses are used.**

- *SSYNC rather than FSYNC:* only through L1-L3, where one robot moves at a time. Under FSYNC a pair can
  travel, and three robots do explore (`grid-three-robots.md`).
- *No chirality:* through the mirror bits and rule Y.
- *Finitely many colours:* through N_p and S, in the periodicity of mirror-free segments.
- *Towers:* allowed throughout; the games put robots on the same node freely.

### 4.5 How the gaps of the earlier sketch are closed

| Gap | Where it is closed |
|---|---|
| G1: only starts near the border | Lemma F and L1 cover every start: far apart, or safe of spread <= 14 anywhere. |
| G2: "the central node" | Replaced by the count of the frame and the initial windows. |
| G3: staircase runs along a row | Every motion away from walls is eventually periodic in the abstract dynamics; staircases are runs or bounded segments, and the strip argument never needs them to be straight. |
| G4: disconnected starts of side 3-5 | L1 and L2 are solved from *every* state of spread <= 14, connected or not. |
| G5: walled analogue of B2 | Not needed in that form. L1 includes the wall contexts, and near a wall the global argument needs only bounded spread. |
| G6: wall phases and corners | Lemmas S1, S2 and the assembly, following the refereed two-robot proof. |

## 5. Computer checks

All on one core; total CPU about 6 minutes (including exploratory runs).

| Script | What it does | Result | Time |
|---|---|---|---|
| `wallgame.py D R [plane]` | The game of L1/L2 in Python (spread <= D) | D = 5, walls: 621 075 states, 29 664 lost, all with isolation >= 4; drift <= 2 from all 23 472 safe plane states. D = 5, 6, 7 plane: lost states have isolation >= D - 1 | 70 s (D = 5, walls) |
| `wallgame.c` (`./wallgame D R [plane]`) | The same game in C, bitsets | Identical numbers at D = 5 (walls and plane). D = 6-9, 14: lost states have isolation >= D - 1; drift <= 1 (R = 1, strict, robust) from every safe plane state at D = 9 and D = 14 | 36 s at D = 14 |
| `analyse_lost.py` | Isolation histogram of the Python game's lost states | as above | < 1 s |
| `confine2.py rho [M] [lone]` | Lemma L3 in Python | lone: radius 2 holds everywhere, radius 1 fails at walls; pairs: radius 2 fails at 119 of 1295 instances (all near a corner) | 5 s |
| `confine2.c` (`./confine2 rho M`) | Lemma L3 in C | identical numbers at rho = 2, 3; rho = 4, M = 9: no lost instance (5277); rho = 5, M = 11: none | 1.5 s |
| `./wallgame 14 1 robust` | Phase 2 with every wall realisation required safe | no lost state (1 188 576 starts) | 36 s |
| `./confine2 4 9 16` | L3.2 over every pair near one corner or wall | 42 949 instances, none lost | 13 s |
| `trace2.py` | Prints a controller escape in the pair game | e.g. a vertical pair leaving a wall gains three steps | < 1 s |

The outputs are in `search/grid-async-three/results.txt`.

## 6. Caveats

- **The global argument is by hand** and has not been refereed. It follows the refereed two-robot proof, but
  three robots differ in two places, both handled in Lemma S2: runs wobble (their cycles contain
  non-aligned stretches), and they contain mirror bits themselves.
- **The games over-approximate.** Generic colours, a global controller and controller-chosen wall distances
  only help the robots. If an over-approximation had made the adversary lose, the proof would fail; it did
  not.
- **The runs added after the internal referee** (`wallgame 14 1 robust`, `confine2 4 9 16`) exist only in
  C; the referee reproduced both with its own patched copies.
- **Both game implementations are ours.** The plane part agrees with the referee's independent
  `game_indep.py`; the wall contexts (new here) were checked only by our two implementations.
- **N0(k)** is not computed. It is polynomial in k (N_p is at most about 3 x 10^7 k^3 x 9) and astronomically
  large; the theorem is about all large grids, which is what the survey question needs.
- **Model.** Nagahama et al.'s "no chirality" lets the scheduler choose the frame at every activation. With
  a fixed but unknown frame per robot (self-consistent robots), our mirror bits are not available, and the
  theorem does not apply as proved.

## 7. What remains open

1. **Refereed** (`proof/grid-async-three-impossible-review.md`, accepted; all corrections applied). A
   further check of the hand argument by a second reader would still be welcome.
2. **Colours for four robots.** Is there a four-robot ASYNC algorithm with fewer than five colours?
3. **Self-consistent robots** (a fixed frame per robot, no common chirality): the mirror principle needs a
   new idea.
4. **Survey wording.** "Four robots suffice (5 colours) and are necessary under SSYNC/ASYNC with phi = 1 and
   no chirality, towers allowed, any start, for self-inconsistent robots (the scheduler resolves symmetric
   views at each activation, as in Nagahama et al.) [this report, computer-assisted, refereed]; the
   published bound was six [Nagahama2022Grid]. The lower bound is not proved when each robot keeps a fixed
   private frame."
