# Four oblivious robots explore a torus without chirality

Darwich et al. explore a torus with five oblivious robots of visibility 2 and no common chirality, and conjecture that five are necessary. Four suffice: a 12-rule algorithm, here called Q4, explores every torus whose sides are at least 9. With the paper's own Theorem 2, four is exact for oblivious robots. The result was found by a computer search, proved by hand with computer-checked local lemmas, refereed, and is now proved in Lean for every such torus.

## The claim and its source

Omar Darwich, Ahmet-Sefa Ulucan, Quentin Bramas, Anissa Lamani, Anaïs Durand and Pascal Lafourcade, *Perpetual torus exploration by myopic luminous robots*, Theoretical Computer Science 976 (2023) 114143, doi:10.1016/j.tcs.2023.114143 (conference version: SSS 2022).

The model (Section 3 of the paper):

- **Graph.** A C × R torus, with C, R ≥ nφ + 1 for n robots, so at least 9 for four robots with φ = 2.
- **Rounds.** FSYNC: every robot acts in every round.
- **Memory.** Oblivious: one colour, no memory between rounds.
- **View, φ = 2.** A robot sees the 12 nodes at distance at most 2: four neighbours, four nodes two steps away in a straight line, four diagonal nodes.
- **Opacity.** If three robots are aligned, the two at the ends do not see each other. A diagonal node is never hidden.
- **No chirality, self-inconsistent.** In every round the scheduler gives each robot any of the eight symmetries of the square as its frame. When a view is symmetric, the scheduler chooses which of the equivalent moves is made.
- **Exclusivity.** Two robots never share a node and never swap along an edge, under any choice of the scheduler.
- **Start.** Chosen by the algorithm (one start per torus).
- **Goal.** Perpetual exploration: every node is visited infinitely often in every execution.

The paper gives algorithm A₄ with five oblivious robots for this case, and A₃ with four oblivious robots when robots share chirality. Its conclusion (Section 8) states: "we conjuncture that three colors are necessary when robots have a visibility range one and that five robots are necessary with oblivious robots when the visibility range is two." The survey records the second half as an open question: can four oblivious robots with φ = 2 explore a torus perpetually without chirality?

## The algorithm Q4

Each rule lists the robots a robot sees, as offsets (east, north) in some frame, and the move in that frame. By symmetry it applies to every rotation and reflection of that view.

| sees | move | | sees | move |
|---|---|---|---|---|
| nobody | stay | | (1,0), (1,1) | stay |
| (1,0) | W | | (−1,0), (0,−1), (1,1) | E (symmetric view: E or N) |
| (2,0) | E | | (2,0), (1,1) | N |
| (1,1) | stay | | (0,−1), (2,0), (1,1) | E |
| (1,1), (−1,1) | S | | (2,0), (0,2), (1,1) | stay |
| (1,1), (−1,1), (−1,−1) | stay | | (2,0), (−2,0), (1,1) | stay |

The start is a `>`-shaped triple {(0,0), (0,2), (1,1)} and a fourth robot, the landmark, at (−4, 2), out of sight of the triple.

**Travel.** Every robot of the triple has a single possible move, east, whatever frame it is given:

```
. o . . .       . . o . .       . . . o .
. . o . .  -->  . . . o .  -->  . . . . o      (tip at the right; one step per round)
. o . . .       . . o . .       . . . o .
```

The tip sees (−1, ±1); its view is symmetric under the north–south mirror, which fixes east. Each wing sees the other wing two steps away and the tip on a diagonal, and the rule "(2,0), (1,1) → N" becomes east after the diagonal reflection.

**Meetings.** On a torus the triple comes back to the landmark from behind. A meeting lasts 6 or 7 rounds. It ends with a triple again, travelling away from a new landmark (one of the four robots), in the same direction or turned by 90 degrees. There are two kinds of approach, the landmark in an edge row of the triple's band (A) or two rows outside it (B). In A the scheduler chooses, through the frame of the one robot with an ambiguous rule, whether the triple turns or goes straight on:

```
A, branch "turn": the triple leaves southwards and one robot stays behind as landmark L
o...o.   .o..o.   ..o.o.   ..o...   ..oo..   .o....   .L....
.o....   ..o...   ...o..   ...oo.   ....o.   ...o.o   ......
o.....   .o....   ..o...   ...o..   ...o..   ....o.   ...o.o
......   ......   ......   ......   ......   ......   ....o.
```

**Why every node is visited.** Each meeting moves the landmark by a fixed vector, and A-type and B-type meetings alternate. Over every two meetings the landmark drifts by (−3, 0), (−2, 1), (0, 3) or (−1, 2), so it moves without bound either upward or leftward on the unrolled torus. Each lap after an A-type meeting covers three full rows or three full columns, and the row index (or column index) advances so that, with no gaps, the laps sweep all rows (or all columns) again and again. So every node is visited infinitely often, whatever the scheduler does.

## How it was established

1. **Search.** An exhaustive synthesis over rule tables, with all scheduler choices expanded, steered towards "travelling triple plus frozen landmark", found 13 tables; Q4 is one of them.
2. **Checked by computer.** Two independent exhaustive checkers (the author's and the referee's, written from the table alone) found no failure on all 1024 tori with 9 ≤ C, R ≤ 40.
3. **Argued by hand, refereed.** The report proves the theorem for every C, R ≥ 9: four local lemmas (travel, the four meetings, the window that makes the torus look like the plane, full laps), the first by inspection and the other three by small enumerations on the plane, then the drift-and-sweep argument by hand. The referee's verdict: correct, with minor fixes, all applied.
4. **Proved in Lean, for every torus.** The library now proves the whole statement, local lemmas and global argument included, in the survey's torus model.

## What is proved in Lean

The rule table, checked against the search code:

```lean-ref
MobilityMatters/Theorems/TorusFourObliviousPhi2.lean :: ruleTable
```

Lemma 1, travel: in every one of the eight frames, each robot of the triple can only move east.

```lean-ref
MobilityMatters/Theorems/TorusFourObliviousPhi2.lean :: travel_possibleMoves
```

A first formalisation checked the 9 × 9 torus in the kernel (288 reachable configurations, matching the referee's checker):

```lean-ref
MobilityMatters/Theorems/TorusFourObliviousPhi2.lean :: explore_9_9
```

That check is superseded by a proof for every torus. The model of `TorusQ4Every` is the generated torus model of the variant: every C × R torus, opacity, the eight frames chosen per robot and per round (or the four rotations, for chirality), FSYNC, exclusivity, a designated start. `SolvesTorus` asks that the start is exclusive, that no execution ever has a collision or a swap, and that every node is visited at infinitely many rounds.

```lean-ref
MobilityMatters/Theorems/TorusQ4Every.lean :: q4_solves
```

The survey's open question, stated as "no algorithm with at most four robots and one colour explores every torus it admits", is refuted:

```lean-ref
MobilityMatters/Survey/ExplorationLuminous/GeneratedTorus.lean :: open_phi2_answered
```

Status: **proved in Lean** for every torus with C, R ≥ 9 (no `sorry`, no extra axiom; the meetings are enumerated on the plane by `decide` inside the proof).

## What this does not say

- **The lower bound is the paper's, and only partly in Lean.** "Four is exact" uses Theorem 2 of the paper: three oblivious robots cannot explore, even with chirality. The library proves that theorem with chirality (`GeneratedTorusOneColour.lb_colours_chirality_phi2`). The step "impossible with chirality, hence impossible without" is argued by hand and is not formalised for the no-chirality model.
- **It is about oblivious robots.** With lights, fewer robots suffice: the paper's A₂ (three robots, three colours) works here too, and the library proves that three robots are the least for this variant, colours allowed.
- **The reading of opacity matters.** Q4 relies on a robot seeing a diagonal node past one occupied neighbour, as the paper's definition ("if three robots are aligned") allows. The referee checked a stricter reading in which a diagonal node is hidden when *either* orthogonal neighbour is occupied; under it Q4 fails. That reading contradicts the paper's text, but a reader who uses it should know.
- **Sides below 9** are outside the paper's assumption. The referee found that Q4 also works for C ∈ {7, 8} with 7 ≤ R ≤ 20 and fails for sides 5 and 6; the library does not cover these.

The survey entry has not been changed; that is the survey authors' decision.

## Further reading

- The report [Four oblivious robots with visibility 2 explore a torus without chirality](../report-torus-four-oblivious-phi2.html) and its [referee report](../report-torus-four-oblivious-phi2-review.html).
- The Lean files: [TorusFourObliviousPhi2](../lean-TorusFourObliviousPhi2.html) (the table, travel, the 9 × 9 check) and [TorusQ4Every](../lean-TorusQ4Every.html) (every torus).
- The [catalogue of false results](../false-results.html).
