# Terminating grid exploration, FSYNC, phi = 1, no chirality: two robots are impossible; three robots with two colours suffice

**Formalised in Lean (5 Nov 2026):** Theorem 1 is `GridTwoRobotsTheorem.twoRobotsFail` (Lemmas 1–6 and the assembly in `MobilityMatters/Theorems/GridTwoRobots*.lean`), and the agent complexity of `grid-fsync-stop` is `agentComplexity_three_grid`; no `sorry`, standard axioms only.

Follow-up to `proof/grid-three-robots.md`, which gives a terminating algorithm for 3 robots with 3 colours.

**Results.**

- **(A) Two robots are impossible, for any number of colours.** Fix any 2-robot algorithm with k colours.
  - On every m x n grid with m, n >= N(k) = 10^5 k^4, and from every initial configuration, the scheduler has
    an execution in which some node is never visited (Theorem 1, Section 4.1).
  - The initial configuration may be anywhere and may contain a tower.
  - So two robots solve neither terminating nor perpetual exploration in the Nagahama-Ooshita-Inoue model
    (towers allowed). With the 3-robot algorithm, **3 robots is exactly optimal**.
  - The statement holds even if the rule table may depend on m and n, as long as the number of colours k stays
    fixed while the grid grows.
- **(B) Three robots with two colours suffice.** The algorithm has 2 colours and 23 enabled views (Section
  4.2, where they are listed; code `search/grid2/alg32.py`).
  - It uses towers and starts from a fixed configuration at a corner.
  - It is deterministic: no move is ever decided by the scheduler.
  - Every m x n grid with 4 <= m <= 30 and 3 <= n <= 30 is explored and the robots terminate (756 grids,
    machine check). Rotating the start covers the grids with m = 3 and n >= 4. The referee's independent
    simulator confirms every such grid up to 40 x 40 (Section 5).
  - A phase-by-phase argument extends this to all such grids.
  - This improves the 3-colour algorithm of `grid-three-robots.md`. It also beats Nagahama et al.'s best
    2-colour algorithm without chirality, which needs 5 robots. (With common chirality, their Algorithm 5
    already uses 3 robots and 2 colours.)
  - Whether **one** colour can suffice for 3 robots when towers are allowed is still open (Section 7).

## 1. Model

This is the model of Nagahama, Ooshita and Inoue (IJNC 12(1), 2022, Sections 2.1-2.3), as in
`grid-three-robots.md` Section 1. In short:

- **Grid and scheduler.** An anonymous m x n grid; robots do not know m or n. FSYNC: every robot performs
  Look-Compute-Move in every round.
- **Lights.** Each robot has a light with k colours and no other memory.
- **View (phi = 1).** A robot sees its own colour, the multiset of colours on its node, and the multisets on
  its 4 neighbours. A neighbour that does not exist is shown as "bottom" (a wall).
- **No chirality.** The robot cannot tell which of the 8 rotations or reflections of its view is the true
  one. When the view is symmetric, the scheduler chooses the frame. (Nagahama: "If several views of r match
  some guard ..., one combination of a view and a rule is selected by the scheduler.") So the realised move is
  any element of the orbit of the rule's direction under the stabiliser of the view. The scheduler chooses
  independently for each robot (also for two robots on one node) and in each round.
- **Moves.** Towers (several robots on one node) are allowed. Swapping along an edge is not forbidden.
- **Initial configuration.** "A solves P if there exists an initial configuration C0 such that A solves P
  from C0." So C0 is the algorithm's choice. For the lower bound we allow *any* C0, for each grid.
- **Terminating exploration.** Every node is visited, and eventually no robot is enabled.

Notation:

- Rows are 0..m-1 from north, columns 0..n-1 from west. Distances are L1.
- A node is on the **boundary** if it is in row 0, row m-1, column 0 or column n-1. A robot sees a wall iff it
  is on the boundary.
- The **separation** s is the distance between the two robots.
- A **pair** is two robots at distance 0 (a tower) or 1 (adjacent).

## 2. Literature

Re-checked in October 2026, in addition to the survey in `grid-three-robots.md` Section 2. A sub-agent read the
full texts and checked forward citations through OpenAlex, Semantic Scholar and HAL.

| Paper | Model | Result | Answers (A) or (B)? |
|---|---|---|---|
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 (LNCS 12754); French version AlgoTel 2022 (hal-03657044) | FSYNC, phi = 1, no chirality, **perpetual**, robots never share a node, ambiguous rules allowed | Thm 1: 2 robots fail for any bounded number of colours. Algorithm with 3 robots and 3 colours. Conclusion: optimality in colours is open | (A) no: towers are excluded by definition, and Lemma 5 ("no wall seen implies distance one") never treats distance 0. The lemmas are only sketched. (B) poses it as open |
| Nagahama, Ooshita, Inoue, IJNC 2022 | Towers allowed, terminating | FSYNC, phi = 1, no chirality: 4 robots/3 colours, 5 robots/2 colours. Lower bound 2 for 3 colours and 3 for 2 colours (both from Bramas et al.). SSYNC: 2 robots impossible | Neither: the FSYNC lower bound is 2. Future work: "close the gap" |
| Bramas, Lafourcade, Devismes, TCS 2023 (ICDCN 2021) | **Common chirality**, no co-location, perpetual | phi = 1: 2 robots/3 colours, optimal. 2 robots/2 colours impossible. **3 oblivious robots impossible** (Thm 4) | (B) partly: implies 3 robots with 1 colour fail *without* towers. Nothing on 2 colours |
| Darwich et al., TCS 2023 | Torus, exclusive, perpetual | Without chirality: 3 robots/3 colours; **conjectures that 3 colours are necessary** | (B) only a conjecture, on the torus |
| Bramas et al., SSS 2024 (TCS 2026) | ASYNC, exclusive | phi = 1 impossible. Remark that co-location "may help" with fewer robots or colours | Neither |
| Bramas et al., Beedroids FUN 2022; 77 Shades of Grey FUN 2026 | 3D grids | No 2D colour lower bound | Neither |
| Kondo, Kim, Katayama, IEICE General Conference 2026 D-1-04 | Terminating, 3 robots, visibility **2** (from the title) | Not read (403) | Probably neither |

- **No journal version of Rauch et al. exists.** HAL, OpenAlex and web searches show only NETYS 2021 and the
  AlgoTel 2022 version.
- **No relevant thesis.** Arthur Rauch's thesis (tel-04857796, 2024) is on another topic, and Bramas has no
  HDR on HAL.
- **Misquotation.** Darwich et al. and Bramas et al. (SSS 2024) cite Rauch et al. Thm 1 as holding "for any
  finite visibility range". The NETYS text proves only phi = 1.

**Verdicts.**

- **(A)** No published proof covers towers, or the terminating version with towers, at FSYNC, phi = 1 without
  chirality. Theorem 1 below appears to be new. Its proof follows the plan of Rauch et al. (the robots are kept
  near the walls), but every step is redone with explicit constants: towers, terminating exploration, and
  arbitrary initial configurations are all included. Confidence about 85%.
- **(B)** No 3-robot, 2-colour result for 2D grids was found in any model. Rauch et al. explicitly ask whether
  3 colours are optimal, but for their exclusive perpetual model, which our algorithm (it uses towers) does
  not settle. Confidence about 85%.

**Not accessible:**

- DBLP (rate-limited) and Google Scholar.
- IEICE and IPSJ technical-report full texts.
- The Kondo-Kim-Katayama abstract.
- The full texts of the 2026 TCS version of SSS 2024 and of DAM 2025.

## 3. Method

**(A) is a pen-and-paper adversary argument.**

- Its local facts were machine-checked by exhaustive enumeration (`search/grid2/lemmas.py`):
  - the symmetry classification of all views (Lemma 1);
  - the "freeze" lemma, including the one exception it found (Lemma 2);
  - the confinement of a lone robot (Lemma 3).
- The global part is a finite-state argument: canonical states, "mirror bits" chosen by the scheduler, and a
  greedy window.

**(B) is a hand design plus a small search.**

- I designed the main phase by hand (`main2.py`). It sweeps columns 1..n-1 with a marker robot and a
  follower/leader pair, using only 2 colours.
- Column 0 and the hand-over to column 1 were found by a depth-first search (`gadget.py`). The search ranges
  over the actions of views that the main phase does not use; the main-phase actions are fixed.
- The whole algorithm was then verified by simulation (`alg32.py`).
- A general lazy-SAT search with counterexample clauses (`cegar.py`, `col0.py`) was too weak here. It did not
  even finish the 3 x 3 grid with 3 colours.

## 4. Results

### 4.1 Theorem 1 (two robots)

**Theorem 1.**

- Let A be any algorithm for 2 robots with k colours (FSYNC, phi = 1, no chirality, towers allowed). Let
  N(k) = 10^5 k^4.
- On every m x n grid with m, n >= N(k), from every initial configuration, A has an execution in which some
  node is never visited.
- Hence A solves neither terminating nor perpetual exploration.

Throughout, the "adversary" is the scheduler's frame choice. Let L = 2k^2. This bounds the number of
**pair states**: a tower with its two colours, or an adjacent pair with the colours at its two ends, once an
orientation of the pair's line is fixed.

#### Lemma 1 (local symmetry; machine-checked for all placements, C = 2, 3)

The deterministic directions of a robot r at p (those fixed by the stabiliser of its view) are as follows.

- **r is not on the boundary.**
  - The other robot is on p, or at distance >= 2: only "stay".
  - The other robot is at p + u: "stay", u, -u.
- **r is on a side (not a corner), with outward normal w.**
  - The other robot is adjacent *along* the wall: every direction.
  - Otherwise (alone, in a tower, or the other robot at p - w): "stay" and -w.
- **r is on a corner.**
  - The other robot is adjacent: every direction.
  - Otherwise: only "stay".

Every other move is decided by the adversary within its orbit. For a robot that is not on the boundary and has
no adjacent robot, that orbit is all 4 directions.

*Proof.* With two robots, a view has at most one occupied neighbour. The stabiliser is the group of symmetries
of the square fixing the occupied neighbour (if any) and the set of walls. A direction is deterministic iff the
stabiliser fixes it. The exhaustive check in `lemmas.py` (L1) confirms the list. QED.

**Consequences: the choices available to the adversary for a pair whose robots are both off the boundary.**
Let the pair be at a and b = a + u.

- **Adjacent pair.** A choice exists iff some robot moves perpendicular to u.
  - If one robot moves perpendicular and the other stays or moves away, the result has s >= 2 whatever the
    side.
  - If both move perpendicular, choosing opposite sides gives s = 3.
  - The only other case is a **turn**: one robot steps perpendicular, to a ± e, while the other steps into a.
    The pair becomes {a, a ± e}, and the adversary chooses the sign. Call a the **pivot**.
- **Tower at a.** If both robots move, opposite directions give s = 2. If exactly one moves, this is a
  **split**: the pair becomes {a, a + e} with e any of the 4 directions, chosen by the adversary. The pivot is
  a.
- **No choice.** Then by Lemma 1 the pair stays on its line, and a tower stays put.
  - The next pair state is a function of the current one (translation invariance).
  - So after at most L choice-free rounds the pair state repeats. From then on the motion is periodic, a
    translation along the line, until a robot reaches the boundary.
  - Thus a choice-free stretch either lasts at most L rounds and moves the pair at most L along its line, or
    is infinite: either a bounded oscillation, or a **run**, i.e. drift along the line until a robot reaches
    the boundary.

#### Lemma 2 (freeze; machine-checked, then by locality)

Let both robots be off the boundary with s >= 2, and suppose it is not the case that one robot is on an
**inner corner** (a node at distance 1 from two walls) and the other is diagonal to it.

- Then there are unit vectors e1, e2 such that each p_i + e_i is off the boundary, and |q1 - q2| >= 2 for all
  q_i in {p_i, p_i + e_i}.
- Each robot sees nothing, so its move orbit is all 4 directions. The adversary therefore keeps robot i in
  {p_i, p_i + e_i} forever: whenever it moves, send it to the other node.
- Hence the robots never see each other or a wall again, and visit at most 4 nodes from now on. This regime
  is **terminal**.

*Proof.*

- **s >= 4.** Any off-boundary neighbours work, and they exist when m, n >= 4.
- **s <= 3.** The pair and the boundary within distance 2 of it embed into a grid with m, n <= 12.
  `lemmas.py` (L2) checks all 66 272 such pairs on all grids with 5 <= m, n <= 12.
  - The only failures are the stated exception: 4 per grid, 256 in total.
  - In the exception, the corner robot can only step next to the other robot.

QED.

#### Lemma 3 (separated robots; machine-checked)

If s >= 8, the adversary can keep each robot within distance 3 of its current node forever. Then s >= 2 always,
the robots never see each other, and this regime is terminal.

*Proof.* A lone robot either stays, steps inward from a side (deterministic), or moves within an orbit (all
neighbours off the boundary, the two along-wall neighbours on a side, the two neighbours at a corner).
`lemmas.py` (L3) solves this one-robot game on every grid with 4 <= m, n <= 8 from every start: the adversary
can keep the robot in the ball of radius 3. For larger grids the game near the robot is identical. QED.

#### Lemma 4 (centre)

Let R = 2L + 10. Suppose that at some time both robots are at distance >= R from every wall and s <= 7.

Then the adversary can ensure one of the following:

1. the robots stay forever within L-infinity distance 2L + 3 of a point rho_0 near them; or
2. the robots stay in that box until a **run** begins from inside it, along a row or column. The run is
   deterministic and lasts until a robot reaches the boundary row or column.

*Proof.*

- **Isolation.** If s >= 2, freeze (Lemma 2: there is room, and the exception cannot occur). The same applies
  whenever the robots later become isolated. Otherwise the robots form a pair.
- **Choices.** Whenever a choice can isolate the robots, take it and freeze.
- **The remaining choices are turns and splits.** At such a choice point j, with pivot p_j and new axis
  alpha_j:
  - The deterministic stretch up to the next choice point lies on the line through p_j along alpha_j.
  - The two (resp. four) options are images of each other under the reflection fixing the old line (resp. the
    symmetries fixing p_j). Their futures are images of each other, since the dynamics is equivariant away
    from walls.
  - So p_{j+1} = p_j + sigma_j kappa_j alpha_j, where |kappa_j| <= L + 1 is fixed by the pair state and the
    sign sigma_j is the adversary's.
  - The adversary chooses sigma_j to move the alpha_j-coordinate of the pivot towards rho_0, the first pivot.
    For a split it also chooses alpha_j.
- **Bound.** By induction, each coordinate of p_j - rho_0 stays at most L + 1 in absolute value. Positions
  between choice points are within L + 1 of the current pivot. Before the first choice point they are within L
  of the start.
- **Ending.** An infinite choice-free stretch is either a bounded oscillation (case 1) or a run (case 2).
- **No walls are seen.** All of this stays at distance >= R - 2L - 4 > 3 from the walls, so no robot sees a
  wall and freezing has room. QED.

#### Lemma 5 (strip: band depth)

**Setting.** Call it **NS-mode** while every robot is in columns [3, n-4]. Then no robot sees the east or west
wall, and the dynamics is equivariant under the group Sym of horizontal translations and of reflections in
vertical lines.

The **depth** of a robot is its distance to the nearer of the north and south walls. Consider the following
adversary policy P.

- **(P1)** s >= 8: apply Lemma 3 (terminal).
- **(P2)** Both robots off the boundary with s >= 2, outside the exception of Lemma 2: freeze (terminal).
- **(P3)** A pair with both robots off the boundary.
  - If an option leads to a P2 configuration, take it.
  - Otherwise:
    - a **turn of a vertical pair** (options east/west) and a **split** (choose east/west) are *mirror
      choices*, decided in Lemma 6;
    - a **turn of a horizontal pair** (options north/south): take the option whose next pivot is not deeper.
      The two options are mirror images in the row of the pair, so their futures are mirror images until the
      shallower one reaches the wall. That only helps.
    - any remaining choice, e.g. a horizontal pair at depth 1 with both robots stepping perpendicular: a fixed
      Sym-equivariant rule (both towards the wall).
- **(P4)** Some robot on row 0 or row m-1, and s <= 7: any fixed Sym-equivariant choice.
  - Define it on one representative of each Sym-orbit and transport it.
  - If the configuration is fixed by a reflection tau, the joint options split into tau-orbits of size 1 or 2.
    The rule picks an orbit; inside an orbit of size 2 the choice is a mirror choice.

**Claim.** If an NS-phase starts with depth <= d0, then while it lasts, every configuration outside runs has
depth <= d0 + 2L + 2 (or the regime is terminal).

*Proof.*

- **When can depth grow?** By Lemma 1, deterministic moves increase depth only in two ways: a robot steps
  inward from row 0 (to depth 1), or a vertical pair moves along its column.
- **Wall contact.** P4 configurations have depth <= 7.
- **Off the boundary.** Consider a maximal interval with both robots off the boundary, forming a pair.
  - It starts at depth <= max(d0, 8).
  - Its first stretch adds at most L, unless it is a run.
  - From then on, the pivots never get deeper: horizontal turns by P3; vertical turns and splits start a
    horizontal stretch, so the next pivot is on the same row.
  - Positions stay within L + 1 of the pivot.

QED.

#### Lemma 6 (strip: window)

Let D = 4L + 19. Consider an NS-phase that starts with depth <= R + 7 and with robot 1 in column r. Let
w = 2S + 16, where S = 2 (D+1) 113 k^2 bounds the number of strip states defined below.

Then, while the phase lasts, every visited node either has depth <= D or lies in a column within distance w of
r. Equivalently, the robots either stay in the north or south band of depth D, or run along a column within w
of r.

*Proof.*

- **Strip states.** These are the configurations modulo Sym, outside the terminal regimes. In each one,
  either a robot is on row 0 or row m-1 and s <= 7, or the robots form an off-boundary pair of depth <= D (by
  Lemma 5).
  - Their number is at most S: 2 bands, D + 1 rows, 113 offsets of the second robot, k^2 colourings.
- **Macro-steps.** A run between the two bands is one macro-step. Its horizontal displacement is 0, and its
  arrival state is a function of its start state (m is fixed).
- **Determinism up to mirror bits.** Policy P is Sym-equivariant except at mirror choices.
  - At a mirror choice the configuration is fixed by a reflection tau_a in a vertical line x = a.
  - The two continuations are tau_a-images of each other, and so are their whole futures up to the next
    mirror choice.
  - Hence the sequence of strip states is deterministic and independent of the mirror bits. The bits only
    decide on which side of the axis each segment lies.
- **Segment lengths.** If a mirror-free segment lasts more than S macro-steps, a state repeats inside it. From
  then on the sequence is periodic and mirror-free forever.
  - So every finite segment has at most S macro-steps. Each macro-step moves the robots horizontally by at
    most 1, and runs by 0.
  - Hence robots stay within S + 8 of the axis a, and the next axis is a' = a ± delta with |delta| <= S + 8.
- **Greedy.** The adversary picks the sign that brings a' towards r. Then
  |a' - r| <= max(|a - r|, S + 8). By induction every axis is within S + 8 of r, and every robot column is
  within 2S + 16 = w of r.
- **Infinite mirror-free tail.**
  - With zero horizontal drift it obeys the same bound.
  - With nonzero drift it contains no run: a run starts from a vertical pair, which is fixed by the
    reflection in its column; without a mirror bit, the configuration stays fixed by that reflection and
    cannot drift. So the tail stays in one band of depth <= D, until the phase ends at column 2 or n-3.

QED.

The same lemmas hold for **EW-mode** (every robot in rows [3, m-4]) with rows and columns exchanged.

#### Assembly (proof of Theorem 1)

Let the grid have m, n >= N(k). The adversary applies the following **modes**.

- **Corner mode.** Some robot is in a column <= 2 or >= n-3, *and* some robot is in a row <= 2 or >= m-3.
  - Unless s >= 8 (Lemma 3, terminal), both robots are then in a 10 x 10 corner square.
  - The policy is arbitrary.
- **NS-mode** (every column in [3, n-4]) with policy P, and **EW-mode** symmetrically.
  - A new phase gets a new reference (r, or a row r').
  - A phase ends when its condition fails. The next mode is Corner if its condition holds, else the other
    strip mode. If both strip modes are possible, take NS.
- **Initial phase.**
  - If s >= 8: Lemma 3.
  - Else if both robots are at distance >= R from all walls: Lemma 4. A run ending at a wall starts an NS- or
    EW-phase whose reference is the run's column or row.
  - Else: start NS-mode if some robot is within R + 7 of the north or south wall and all columns are in
    [3, n-4]; otherwise EW-mode or Corner mode. This case analysis is exhaustive.

**References of later phases.** Every phase other than the first starts near a wall.

- A Corner square, or a strip phase ending when a robot reaches column 2 or n-3 (resp. row 2 or m-3), leaves
  the robots in a band of depth <= D of the other strip.
- So every later phase starts with depth <= max(12, D) and with a reference within D + 7 of a wall.

**What is ever visited.** By Lemmas 3-6, every visited node lies in one of the following:

- the **frame**: nodes within distance Y = D + w + 12 of some wall. It contains the bands, the corner squares,
  and every window of a later phase together with its runs;
- the **initial window**: the columns within w + 2L + 3 of the initial reference (or rows, for an EW start or
  a horizontal initial run);
- in the centre case only, the rows (resp. columns) of the box of Lemma 4: at most 4L + 7 lines.

Terminal regimes add nothing new outside these sets.

**Counting.** Choose a column outside the frame and outside the initial column window, and a row outside the
frame and outside the box rows.

- With L = 2k^2, D <= 27k^4, S <= 6328k^4, w <= 12672k^4 and Y <= 12711k^4, this needs at most
  2Y + 2w + 4L + 30 <= 50804 k^4 < N(k) lines in each direction.
- The node at that row and column is never visited. QED.

#### Remarks

- **Where the finite colour count is used.** Only through S and L, in the periodicity of mirror-free stretches.
  With unbounded memory two robots *could* count steps along a wall, and the argument breaks there.
- **Ambiguous rules are allowed.** The algorithm may use them; the adversary resolves them.
- **Stronger than needed.** The adversary never needs SSYNC: frame choices under FSYNC suffice.
- **Covers more models.**
  - Exclusive models (no towers, no swaps) are covered too.
  - This gives a complete proof of the phi = 1 case of Rauch et al. Thm 1. Their Lemmas 3-5 are only sketched
    there, and their Lemma 5 overlooks towers.

### 4.2 Three robots, two colours (W, K)

Code: `search/grid2/main2.py` (main phase), `alg32.py` (complete algorithm). Rows 0..m-1 are numbered from
north and columns from west, for exposition only.

**Start.** K at (0,0), W at (2,0), K at (3,0). This needs m >= 4. Node (1,0) is visited on the way back.

**Roles.**

- A **marker** X sits on the north wall just west of the column being swept.
- A **follower** F (colour W) and a **leader** L (colour K) shuttle down and up the column.
- The marker's colour carries the phase:
  - K while the pair is away;
  - W for one round after the tower shift;
  - K again at the start of the next descent.

**Main rules.** Every direction is defined from the view (the unique neighbour of some kind, the node opposite
it, or the node opposite a unique wall), so no rule is ambiguous. `alg32.py` asserts this for every view that
occurs.

1. **Follow.** W alone, whose only occupied neighbour is a single K: move towards it.
2. **Leader.** K alone, whose only occupied neighbour is a single W:
   - if the node opposite W is a wall, move onto W (the pair swaps at the far wall);
   - otherwise move to the node opposite W (travel).
3. **Arrival.** K alone, sees a W opposite a wall and a K beside it: stay. (The leader has reached the north
   wall next to the marker.)
4. **Descent start.** W alone with one K neighbour and one W neighbour, beside a wall: move towards K.
5. **Marker.**
   - K beside the leader K: stay.
   - K beside the tower {W,K}: step onto the tower's node and turn W.
   - W beside the tower {W,K}: stay.
   - W beside a single W, at a wall: turn K.
6. **Tower {W,K}.**
   - Beside a single K: both robots move to the node opposite K. If that node is a wall (NE corner): stay.
   - Beside a single W: the K robot moves away from the wall, into the column; the W robot stays (split).
7. **3-tower.** Stay. This is the final configuration at the NE corner.

**Column 0 hand-over (found by `gadget.py`; 6 extra views).** When the pair comes back up column 0, the leader
at (1,0) sees K ahead (the corner robot), W behind and a wall. The next five rounds are:

| Round | Configuration before the round | What happens |
|---|---|---|
| t | K(0,0), K(1,0), W(2,0) | Leader turns W and steps east to (1,1); follower moves up to (1,0) |
| t+1 | K(0,0), W(1,0), W(1,1) | The corner K and the robot at (1,0) swap (the robot at (1,0) turns K); the robot at (1,1) turns K |
| t+2 | K(0,0), K(1,0), K(1,1) | The robot at (1,0) turns W and steps south; the robot at (1,1) turns W |
| t+3 | K(0,0), W(1,1), W(2,0) | The robot at (2,0), alone at the west wall, turns K and steps east |
| t+4 | K(0,0), W(1,1), K(2,1) | A normal descent of column 1, with the marker K at (0,0) |

The table of all 23 enabled views is printed by `alg32.py` (and listed in the transcript of this work).

**Correctness for every m >= 4, n >= 3.** By induction over the columns, as in `grid-three-robots.md` Section
4.2.

- **Column 0.**
  - At the start, the robot at (2,0) sees only K south of it and follows (rule 1), so the pair travels south.
  - The pair swaps at the south wall (rule 2) and comes back.
  - The corner robot sees nobody until the leader reaches (1,0).
- **Hand-over.** The five rounds above put the pair in column 1, descending, with the marker K at (0,0). Every
  view in them involves a wall or a robot at distance <= 2 from (0,0) or (1,1), so it does not depend on m or
  n once m >= 4 and n >= 3.
- **Sweep of column x.** The pair descends (rules 1, 2), swaps at the south wall, and ascends. Its leader stops
  at (0,x) beside the marker (rule 3), and the follower joins it, forming the tower {W,K}.
- **Shift.**
  - If x < n-1: the tower shifts east and the marker follows, turning W (rules 6 and 5). The tower now sees a
    W and splits (rule 6), while the marker stays (rule 5).
  - At the descent start, the follower moves towards the leader K, not towards the marker W (rule 4). The
    marker turns K (rule 5).
  - This is the descent of column x + 1.
- **Termination.** If x = n-1, the tower sees the east wall opposite the marker and stays. The marker steps
  onto it, and the 3-tower is terminal.
- **Why the views are the same on all grids.** All views away from the walls are translation-invariant, and
  the views at the walls depend only on which wall they see. So the sequence of phases is the same on every
  grid, with stretches of travel whose length depends on m.
- **Machine check.** The check below exercises every combination: column 1, interior columns, the last column,
  short and long columns.

## 5. Computer checks

All code is in `search/grid2/`. Use the venv Python. Total compute was about
3 CPU-hours, mostly the unsuccessful lazy-SAT runs.

**`lemmas.py`** (about 1 s):

- **L1.** The symmetry classification (Lemma 1) agrees for all 11 860 (2 colours) and 26 685 (3 colours)
  robot views on 5x5, 6x7 and 4x6 grids.
- **L2.** Freeze holds for all 66 272 off-boundary pairs with s >= 2 on grids with 5 <= m, n <= 12, except
  the 256 inner-corner diagonal pairs (4 per grid).
- **L3.** A lone robot can be confined to radius 3 from all 900 starts on grids with 4 <= m, n <= 8.

**`main2.py`.** From the column-1 descent start, columns 1..n-1 are swept and the robots terminate, for all
3 <= m <= 12 and 2 <= n <= 12. This uses 31 views.

**`alg32.py 30`** (20 s):

- All m x n grids with 4 <= m <= 30 and 3 <= n <= 30 (756 grids): explored, terminated, no ambiguous move.
- The only failures in the range are the n = 2 grids (m x 2, 27 of them). Those are listed as a caveat
  (Section 6).

**`gadget.py` / `gadget2.py`.** DFS for the column-0 hand-over: 4 solutions at depth 4, found in 2 s.

**`model.py`.** The general simulator: canonical views over the 8 symmetries, and deterministic actions as
those fixed by the view's stabiliser. It is an independent re-implementation, not `search/grid/core.py`.

**`cegar.py`, `col0.py`.** Lazy SAT with counterexample clauses. This was ineffective: it did not finish the
3x3 grid with 3 colours (116 000 iterations), and the column-0 completion produced only MAXIT/UNSAT. It is kept
for the record; it does not support any claim.

## 6. Caveats

**About (A):**

- **The global argument is by hand.**
  - It is long, and the policy has several cases (P1-P4, three modes).
  - The equivariance of policy P under Sym is what makes the strip-state sequence deterministic up to mirror
    bits. This is the crux.
  - It has not been machine-verified, and an independent review is advisable.
  - The local lemmas are machine-checked on bounded grids and extended by locality.
- **The constant is crude.** N(k) = 10^5 k^4 has not been optimised. The argument needs both sides large;
  thin grids (e.g. 3 x n) are not covered and may well be explorable by two robots.
- **Scheduler assumption.** The proof assumes the scheduler resolves symmetric views independently for each
  robot, including robots in the same tower. This is Nagahama's model. It is used only to separate a tower
  whose two robots both move.
  - If co-located robots with equal views were forced to move identically, that case changes. Such a tower
    then just translates by an adversarial step, which the adversary can steer like a split, so I expect the
    result still holds. This variant was not written out.

**About (B):**

- **Grid sizes.**
  - Covered: every m x n grid with min(m, n) >= 3 and max(m, n) >= 4. Grids with m = 3 are handled by
    starting along the long side.
  - Not covered: 3 x 3, and the 2 x n grids (as well as m x 2 with m >= 4). The 3-colour algorithm also
    handles 2 x n only through its 8-colour variant.
- **Model features used.** Towers (the tower {W,K}, the final 3-tower), a designated corner start, and FSYNC.
  The algorithm is deterministic.
- **Correctness proof.** Beyond the inductive phase argument, it rests on simulation up to 30 x 30. The views
  used are exactly the 23 enabled ones, plus no-op views.

## 7. Open questions

1. **3 robots, 1 colour, towers allowed.**
   - Without towers this is impossible even with chirality (Bramas et al. TCS 2023, Thm 4).
   - With towers there is a new possibility. Two co-located robots and one single robot on a line can
     translate deterministically: the single robot moves away from the tower, and the two tower robots move
     towards it. Two identical robots alone cannot move deterministically at all.
   - So any 1-colour algorithm must move all three robots as one collinear unit, which keeps no marker. I
     expect the side-memory argument of Theorem 1 to adapt and give impossibility, but this was not done.
   - **Progress** (`proof/grid-one-colour.md`): the expected conclusion is **not** proved, but the
     analysis is now much further along, and the report says exactly which three pieces are
     missing. The classification of the views of three one-colour robots gives that every
     *interior* view is mirror-symmetric, so away from a wall the algorithm can never make a
     left/right decision, and that no robot can ever see a tower and a lone robot in two
     different directions (that needs four robots): with three robots a tower is invisible as
     such, so the "tower as a marker" trick needs `phi = 2`. Three pairwise isolated robots far
     from the walls can be kept inside six nodes, so a correct algorithm must keep two of them
     adjacent; the only configuration from which the scheduler cannot reach that trap in two
     rounds is the "dumbbell" (a tower of two plus a lone robot), and that unit is confined to
     one line, where it can only turn with an adversarial side. The remaining gaps are the wall
     phase, the residual interior class (a pair plus a distant third robot), and the bound on the
     number of excursions into the interior. The report's own expectation that the answer is
     "impossible" is around 70%.
2. **2 x n grids and 3 x 3** for the 2-colour algorithm (small special cases).
3. **Exclusive models.** Rauch et al. ask, for their exclusive perpetual model, whether 3 robots need 3
   colours. Our 2-colour algorithm uses towers essentially (shift, split, final 3-tower), so that question
   remains open.
4. **Review of Theorem 1.** An independent check of the strip argument (Lemmas 5-6), possibly a mechanised
   check of the strip-state determinism for small k.
