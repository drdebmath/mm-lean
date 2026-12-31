# Two-colour gathering: one robot that cannot see its neighbour

A published algorithm gathers any number of robots with two full-light colours under a semi-synchronous scheduler with non-rigid moves. Read in the paper's own convention, where a robot does not see the lights of robots standing on its own point, it does not gather: three robots can be kept apart for ever. Read with *local awareness*, where it does see them, it gathers. Both facts are proved in Lean. This page shows the failing execution, says where the published proof stops, and states exactly what is and is not proved.

## The claim and its source

Satoshi Terai, Koichi Wada and Yoshiaki Katayama, *Gathering problems for autonomous mobile robots with lights*, Theoretical Computer Science 941 (2023) 241–261, doi:10.1016/j.tcs.2022.11.018 (arXiv:1811.12068). Page and line numbers below refer to arXiv v1, which is the version the project read.

The model of Algorithm 1 (*Full-Light-Gather-with-2colors*):

- **Scheduler.** SSYNC: in each round a fair scheduler activates a non-empty set of robots, which Look, Compute and Move within the round.
- **Moves.** Non-rigid: the scheduler may stop a moving robot anywhere on its path once it has travelled at least δ > 0.
- **Lights.** Full light with two colours, A and B. A robot sees its own light and the lights of the robots it sees. All lights start at A.
- **View.** Set-view: at each occupied point a robot sees the *set* of colours there, not how many robots carry them.
- **Local-unawareness.** A robot does not see the other robots at its own position. The paper says it "usually assume[s] the local-unawareness" (Section 1), and footnote 4 makes the observed lights at one's own point undefined under it. Algorithm 1's row in Table 2 carries no local-awareness mark, unlike Algorithm 3.
- **Frames.** Agreement on chirality.
- **Start.** The algorithm's input is an *onLDS* configuration: all robots on one line segment, all lights A. (The paper's Lemma 8 reduces arbitrary starts to this one.)
- **Goal.** Gathering: from some round on, all robots are at one point and stay there.

Theorem 5 (p. 20): "Gathering is solvable in full-light of 2 colors, non-rigid, and SSYNC, with set-view and agreement of chirality." Its proof is Lemmas 8 to 14, which follow the *colour-configuration* of the longest segment (LDS): which colours sit at its two endpoints and in between, written for example ABA or BB\*B.

## The execution

Three robots r0, r1, r2 on one line, at distinct points, all lights A; δ = 1. A position is a coordinate on the line.

| round | r0 | r1 | r2 | active | stopping |
|---|---|---|---|---|---|
| 0 | 0, A | 1, A | 6, A | r1 | reaches |
| 1 | 0, A | 0, A | 6, A | all | after one third |
| 2 | 1, B | 1, B | 5, B | r0, r2 | (no move) |
| 3, 5, 7, … | 1, A | 1, B | 5, A | r1, r2 | reaches |
| 4, 6, 8, … | 1, A | 5, B | 5, A | r0, r1 | reaches |

- **Round 0.** r1 sees three A positions and is not at an end, so it walks to the nearest end, 0.
- **Round 1.** Every robot sees A at 0 and 6 only: each turns B and heads for the midpoint 3. The scheduler stops all three after a third of the way, a distance of 1 = δ. r0 and r1 stop together at 1, r2 at 5.
- **Round 2.** All lights are B. r0 and r2 are active, at the two ends: they turn A and stay. r1 is not active and stays B at 1, on the same point as r0.

Now the loop. Draw the segment [1, 5] with the lights at each end:

```
rounds 3, 5, 7, ...            rounds 4, 6, 8, ...
  1              5               1              5
 {A,B} -------- {A}             {A} -------- {A,B}
 r0 r1           r2             r0            r1 r2
```

- **r1 (B).** It does not see r0's light, because r0 is on its own point. So it sees a single A position, at the other end, and moves there (line 18 of the algorithm). It reaches it.
- **The A robot at the far end.** It sees A and B together at the other end. The A positions are the two ends, but the B position is not the midpoint, so the rule that would make the A robots leave the ends (lines 14–16) does not fire. It stays.
- **The other A robot** is not activated.

Round 4 is round 3 mirrored, and the pair of rounds repeats for ever. Every robot is activated infinitely often, so the scheduler is fair, and r0 and r2 are never on the same point.

## Where the published proof stops

Lemma 12 (b) treats a BB\*B configuration in which robots at both ends are activated. It says that the active robots turn A, "robots with A do not move and robots with B move to the midpoints of the LDS", so the configuration "eventually becomes ABA". It overlooks a B robot that was *not* activated and is still at an end. Under local-unawareness that robot cannot see the A robot beside it, so it sees one A position, not two, and runs to the far end instead of the midpoint. The A robots never see a lone B at the midpoint, which is their only reason to move. Lemma 13, proved "similar to the one of Lemma 9", inherits the gap.

The mixed point {A, B} is created by the non-rigid scheduler: two robots leaving the same end are stopped at the same place.

## What is proved in Lean

The execution is built from the rule table, round by round. The overlooked case is this one evaluation: in round 3, r1 (B, at 1) computes "stay B, go to 5".

```lean-ref
MobilityMatters/Variants/Gathering/TwoColourCounterexample.lean :: rule_c3_1
```

The schedule is SSYNC in the library's sense (every round activates someone, every robot is activated infinitely often):

```lean-ref
MobilityMatters/Variants/Gathering/TwoColourCounterexample.lean :: σ_isSSync
```

and the robots never gather:

```lean-ref
MobilityMatters/Variants/Gathering/TwoColourCounterexample.lean :: not_gathers
```

The same run is then lifted into the survey's generated model of this variant (SSYNC, fair, non-rigid with δ = 1, common chirality), with Algorithm 1 transcribed as a program and the start (0, 1, 6) injective:

```lean-ref
MobilityMatters/Survey/Gathering/TwoColourCounterexampleModel.lean :: algorithm_fails
```

Status: **refuted in Lean**, for Algorithm 1 under local-unawareness. No `sorry`, no extra axiom. The table was also reproduced by a direct simulation before it was formalised.

## The repair: local awareness

If a robot sees the lights of the robots on its own point, r1 in round 3 sees A at both ends and goes to the midpoint (line 19), as Lemma 12 (b) expects. The library proves that this reading of Algorithm 1 gathers from every onLDS start, for every fair SSYNC schedule, every non-rigid stopping choice and every frame of common chirality:

```lean-ref
MobilityMatters/Survey/Gathering/TwoColourAwareSolves.lean :: algorithm_solves
```

The proof replaces the paper's transition diagram (its Figure 3) by one lexicographic measure: the length of the segment in units of δ, then a rank of the colour-configuration, then the number of A robots, then the robots not yet at their targets. Some robot whose activation lowers the measure always exists and stays available until it is activated, so fairness forces progress. Before the formal proof, 4800 random fair non-rigid runs with 3 to 6 robots all gathered.

Status of the repair: **proved in Lean** from onLDS starts.

## What this does not say

- **It does not show that two colours are too few.** Whether *some* two-colour full-light algorithm gathers under local-unawareness in this model is open. The library does contain a three-colour program proved to gather on the instances of this model that it admits (three robots), but nothing about two colours under local-unawareness either way.
- **Arbitrary starts are not covered by the repair.** Theorem 5 starts anywhere; the formal repair starts on a segment. The reduction of Lemma 8 (ElectOneLDS with non-rigid moves) is not formalised, so the survey's row "two colours suffice" stays *stated only*.
- **FSYNC is not treated.** Under FSYNC the lone inactive B robot cannot arise; the paper's algorithm very likely gathers there, but this is not proved here.
- **The journal version was not compared line by line** with arXiv v1. If the journal text adds a local-awareness assumption to Algorithm 1, the counterexample is about the arXiv reading only.

The survey entry has not been changed: correcting what it records about a published theorem is the survey authors' decision.

## Further reading

- The [catalogue of false results](../false-results.html), which lists this finding with its evidence.
- The project's reports `docs/two-colour-counterexample-2026-10-28.md` (the execution) and `docs/two-colour-local-aware-2026-10-28.md` (the repair) in the repository.
