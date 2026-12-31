# Shrink under non-rigid moves: two robots on one point

*Shrink* is the two-colour algorithm for mutual visibility of Di Luna et al. It is proved correct for rigid moves, and its authors conjecture that it works unchanged when the scheduler may stop a robot before it arrives. It does not: in a legal non-rigid SSYNC execution with four robots, one interrupted move puts two robots on one point, and two rounds later all four have terminated with those two still together. The execution is checked in Lean in exact rational arithmetic. This page shows it, and says why the colour question itself is answered elsewhere.

## The claim and its source

Giuseppe A. Di Luna, Paola Flocchini, Sruti Gan Chaudhuri, Federico Poloni, Nicola Santoro and Giovanni Viglietta, *Mutual visibility by luminous robots without collisions*, Information and Computation 254 (2017) 392–418, doi:10.1016/j.ic.2016.09.005 (arXiv:1503.04347).

The model:

- **Robots.** n anonymous point robots in the plane. They do not know n.
- **Frames.** Each robot has its own origin, orientation, unit and handedness, chosen by the adversary and possibly changed between activations: no chirality, no common axis.
- **Visibility.** Unlimited range, but obstructed: r sees s only if no third robot lies on the segment between them.
- **Lights.** One persistent light, visible to others and to its owner; all lights start *Off*. Apart from the light the robots are oblivious. Shrink uses two colours, *Off* and *Vertex*.
- **Scheduler.** SSYNC, fair.
- **Moves.** In the conjecture: non-rigid. A moving robot travels straight and may be stopped anywhere after at least min(δ, length of the path); δ > 0 is fixed by the adversary and not known to the robots.
- **Start.** Any configuration of distinct points.
- **Goal.** Reach n distinct positions with no three robots collinear, and terminate. Collisions are forbidden.

Shrink in one paragraph: a robot that is a strict vertex of the convex hull of what it sees sets its light to *Vertex*; if every robot it sees shows *Vertex* it terminates; otherwise it moves a little towards the inside, to a point it computes from its two hull neighbours and the nearest robot inside its "movement region". When a robot is the only one inside the hull and all others show *Vertex*, it moves to "the midpoint of any edge" of the hull (line 22).

In Section 7 the authors write: "We conjecture that Algorithm 1, which uses only 2 colors and has been designed and proven correct for Rigid SSynch robots, can be applied with no changes also to Non-Rigid SSynch robots (we could prove that 2 colors are sufficient in this model under the assumption that the robots know δ)."

## The execution

Four robots, all lights *Off*:

```
C = (0, 0)    A = (10, 0)    B = (3, 9)    Q = (19/5, 63/20)   (Q inside triangle CAB)
```

| round | activated | what happens |
|---|---|---|
| 0 | C, A, B | Each is a strict vertex, turns *Vertex*, still sees Q *Off*, and makes its default move inward. New positions: C₁ = (13/4, 9/4), A₁ = (23/4, 9/4), B₁ = (4, 9/2). Q stays and is still inside. |
| 1 | C₁, Q | Q is the lone inside robot and all others show *Vertex*: it heads for the midpoint M = (29/8, 27/8) of edge C₁B₁. C₁ computes its own destination (Q + M)/2 = (297/80, 261/80). C₁ arrives. **The adversary stops Q halfway, at the same point.** |
| 2 | Q | Q now sits on a hull vertex (the point it shares with C), turns *Vertex*, sees only *Vertex* lights, and terminates. |
| 3 | C, A, B | Each sees only *Vertex* lights and terminates. |

After round 3 the four robots occupy three points, and all have terminated.

Why the two destinations meet. From C₁'s point of view, with A₁ − C₁ = a and B₁ − C₁ = b, the robot Q is at Q − C₁ = a/10 + 2b/5. Its *level* α + β is exactly 1/2, which is the far edge of C₁'s movement region, and line 19 of the algorithm then picks Q as the point u. C₁ moves to the midpoint of u and v = b/2, which is M. So C₁ aims at the midpoint of Q's own path. In the rigid model this is harmless: Q lands on M, C₁ halfway. A non-rigid scheduler may stop Q halfway too.

Legality. Q's path has length √(13/160), so stopping at its midpoint is allowed whenever δ ≤ √(13/640) ≈ 0.1425. Every other move reaches its destination. The edge C₁B₁ is the nearest edge midpoint to Q (squared distances 13/160, 193/160 and 13/10), so the execution also follows the nearest-midpoint rule that the same paper uses in its Algorithm 2. The adversary gives C₁ the handedness in which A₁ is its counter-clockwise neighbour.

## What is proved in Lean

The file transcribes Shrink over an exact rational plane (the kernel computes with it), builds the four rounds from the transcription, and proves:

```lean-ref
MobilityMatters/Theorems/MutualVisibilityShrink.lean :: shrink_collides_under_nonrigid_ssync
```

Read: for every δ with 0 ≤ δ and δ² ≤ 13/640, the execution is a legal non-rigid SSYNC execution of Shrink; after the round in which Q is interrupted (index 2 in Lean, which counts configurations from 0) robots C and Q share the point (297/80, 261/80); two rounds later all four robots have terminated and C and Q still coincide. The statement holds for three conventions about whether a robot sees another robot on its own point, and for both readings of line 19 (the literal "closer to b" and the intended "closer to v").

The aftermath on its own:

```lean-ref
MobilityMatters/Theorems/MutualVisibilityShrink.lean :: allTerminated
```

and the failure stated against the survey's goal for this family, in the real plane:

```lean-ref
MobilityMatters/Survey/MutualVisibility/ShrinkCounterexample.lean :: not_goalTerminating_plane
```

Status: **refuted in Lean** for the explicit execution, with δ² ≤ 13/640. The collision was first found and checked by hand in exact arithmetic, then replayed independently by a referee, who added the aftermath.

The two robots that meet show different colours (*Vertex* and *Off*). Section 2.2 of the paper speaks of collisions "of robots with the same color"; the aftermath makes that qualifier irrelevant, because the run ends terminated with fewer than n positions, which fails the task itself.

## Argued by hand, not in Lean

- **Every δ.** Shrink uses only levels, midpoints and a comparison of distances, so it commutes with similarities. Scaling the start by max(1, δ/0.1425) gives the same execution for any δ > 0. This scaling argument is in the refereed report, not in Lean.
- **Knowing δ does not save the unchanged algorithm**, for the same reason: Shrink never reads δ. The paper's δ-known algorithm (Section 6.4) is a *modified* Shrink, and it is not affected.
- **Line 22.** "Any edge" is resolved here by the nearest-midpoint rule or by the robot's frame, which the adversary chooses. The result does not exclude that some other fixed resolution of line 22 works. The report proposes a refinement that forbids the bad edge and sketches why it keeps the safety invariants; its liveness is open.

## The colour question has a positive answer elsewhere

The survey's open question for this variant asks whether two colours are enough in non-rigid SSYNC when δ is unknown. A reader should not take this page as a "no". Subhash Bhagat and Krishnendu Mukhopadhyaya, *Mutual visibility by robots with persistent memory*, FAW 2019, LNCS, pp. 144–155, doi:10.1007/978-3-030-18126-0_13 (arXiv:1708.02825), solve terminating, collision-free mutual visibility in this model (SSYNC, non-rigid, δ and n unknown, no chirality) with one bit of persistent internal memory. One internal bit is a two-colour light the others do not read, so it is also a two-colour full-light algorithm: **two colours suffice**, by a different algorithm. The project rates this verdict *medium* confidence, because their proofs are thin in places. The survey's summary of the variant is out of date on this point.

So the finding is narrow: the conjecture about *Shrink* is false; the number of colours is not changed by it.

## What this does not say

- Shrink is still correct for rigid SSYNC, as the paper proves.
- The refutation is about four robots in one explicit configuration; it says nothing about how often such configurations arise.
- The library's formal model is the rational plane of this file, linked to the survey's goal by `not_goalTerminating_plane`; the variant's generated row is not discharged by it, because the counterexample is about one algorithm, not about the row.

## Further reading

- The report [Mutual visibility with two colours under non-rigid SSYNC](../report-mutual-visibility-nonrigid.html) and its [referee report](../report-mutual-visibility-nonrigid-review.html).
- The Lean file, with its correspondence table: [MutualVisibilityShrink](../lean-MutualVisibilityShrink.html).
- The [catalogue of false results](../false-results.html).
