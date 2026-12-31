# Exploration-odd: one misplaced else in line 23

Four oblivious robots cannot explore a ring of even size and stop, but on rings of odd size they can, under SSYNC: the appendix of a 2010 paper gives the algorithm *Exploration-odd* for every odd n > 7. Read literally, line 23 of its Phase 1 lets two robots move that should stay, and the algorithm then forms two towers and stops early on every odd ring that was checked. With the reading that the paper's own proofs assume, an exhaustive model check finds it correct for every odd n from 9 to 21. Nothing in this refutation is proved in Lean.

## The claim and its source

Anissa Lamani, Maria Gradinariu Potop-Butucaru and Sébastien Tixeuil, *Optimal Deterministic Ring Exploration with Oblivious Asynchronous Robots*, SIROCCO 2010, LNCS 6058, pp. 183–196, doi:10.1007/978-3-642-13284-1_15; read in the arXiv version, arXiv:0910.0832v1 (2009), whose Appendix A contains the algorithm. The model of Appendix A:

- **Ring.** An anonymous, unoriented ring of n nodes, n odd. There is no common chirality; when a robot's view is symmetric, the adversary picks the direction.
- **Robots.** k = 4 anonymous, oblivious, deterministic robots, with no lights and no communication. A robot sees the whole ring, with weak multiplicity detection (a node is empty, holds one robot, or holds a tower).
- **Scheduler.** The ATOM model, that is SSYNC: at each instant the adversary activates a non-empty set of robots, which perform atomic Look–Compute–Move cycles; every robot is activated infinitely often.
- **Initial configuration.** Any configuration without towers.
- **Goal.** Terminating exploration: every node is visited, and eventually no robot moves again.

Appendix A (p. 14) opens: "we propose a deterministic algorithm for the ring exploration problem using only four robots in the ATOM model. We consider rings of odd size n such that n > 7." The conclusion (p. 11) says that four-robot exploration of odd rings "is feasible in the ATOM model as presented in the appendix". The survey records this as "four robots suffice under SSYNC for odd n > 7".

## Line 23

In a symmetric configuration of four robots on an odd ring there is one axis, through an empty node and the middle of an edge. The robots form two *twin* pairs, mirror images of each other: one pair across a hole of even length E (containing the axis node), the other across a hole of odd length O; c is the length of the two side holes. Lines 22–31 of Algorithm 6 (p. 16) handle the case E ≠ O + 1:

```
22: else
23:   if Distance(me, symRobot) is even and is bigger than 2 then
24:     if I'm in an 1.block then
25:       Move to my adjacent empty node towards my symmetric robot
26:     end if
27:   else
28:     if I'm not part of an 1.block that contains one robot that is not my symmetric robot then
29:       Move in the opposite direction of my symmetric robot
30:     end if
31:   end if
```

The `else` of line 27 is aligned with the `if` of line 23. So it applies to every robot whose twin distance is *not* "even and bigger than 2", and that includes the even pair when E = 2. Read literally, both pairs then move away from their twins. The paper's proofs say otherwise: the proof of Lemma 8 (p. 18) states "R3 and R4 are the only robots allowed to move", R3 and R4 being the odd pair, and the proof of Lemma 6 lets the even pair move only inside a 1.block. The *fixed* reading follows the proofs: when E = 2 the even pair stays.

## The example: two robots meet

Take any odd n ≥ 9 and robots on nodes 1, 3, 5, 7. The holes are 2, 2, 2 and n − 6. The configuration is symmetric about node 4: the even pair is {3, 5} with E = 2, the odd pair is {7, 1} across the long hole with O = n − 6, and c = 2. Since E ≠ O + 1, lines 22–31 apply. Here is the run for n = 11 (nodes 0 to 10, left to right; R is a robot, T a tower of two):

```
node      0  1  2  3  4  5  6  7  8  9 10
round 0   .  R  .  R  .  R  .  R  .  .  .
round 1   .  .  T  .  .  R  .  R  .  .  .
round 2   .  .  T  .  .  .  R  R  .  .  .
```

| round | occupied nodes | what happens |
|---|---|---|
| 0 | 1, 3, 5, 7 | Literal line 23: all four robots are told to move away from their twins. The scheduler activates only the robots on 1 and 3. |
| 1 | tower on 2; 5; 7 | Robot 1 moved away from its twin 7, to node 2; robot 3 moved away from its twin 5, also to node 2. A tower forms. |
| 2 | tower on 2; 6; 7 | Phase 3: the single on 5 is isolated and moves away from the tower, to 6. |
| — | tower on 2; 6; 7 | The two singles are adjacent, so neither is isolated, and the configuration is not one of the shapes from which the tower phase continues. No robot moves again. |

Only nodes 1, 2, 3, 5, 6 and 7 have been visited. Under FSYNC the same start gives two towers, on 2 and 6, which is the "two towers" behaviour the site's summary describes. With the fixed reading the robots on 3 and 5 stay in round 0, only the odd pair moves, and no tower forms prematurely.

This counterexample is the referee's; a script checked it for every odd n from 9 to 39.

## What is checked, and how

- **Model check.** The report transcribes Algorithms 5–8 into a decision table over all placements of four robots and runs an exhaustive checker for SSYNC: one search for fair executions that never terminate, one for executions that stop without visiting some node. With the literal line 23, both properties fail for every odd n with 9 ≤ n ≤ 21. With the fixed reading, both hold for every odd n with 9 ≤ n ≤ 21, from every tower-free start. For n = 5 and 7, excluded by the paper, the checker finds livelocks.
- **Independent transcription.** The referee wrote a second implementation from the paper's text, sharing no code with the first. Its decision tables agree with the report's for every n ≤ 21, and it confirmed the SSYNC verdicts independently for n = 9 and 11.
- **Interpretation choices.** Algorithm 5 as printed is not executable in one case (a configuration with a tower but no tower plan would run Phase 1), and some distances are ambiguous. The report lists each choice; the referee judged each one forced or immaterial for the cases that occur.

So the status is: **checked by computer** (exhaustive model check on 9 ≤ n ≤ 21, two independent transcriptions, refereed), together with a hand-checked counterexample for every odd n ≥ 9.

## In Lean

There is **no Lean theorem** about this defect. The library does contain a transcription of the algorithm's rule table, written for a different result (the failure of Exploration-odd under ASYNC), and that transcription carries a flag `lit` for the two readings of line 23. The branch that differs is the last one: with `lit = true` the even pair is sent away from its twin when E is at most 2 and c ≠ 1; with `lit = false` it stays.

```lean-ref
MobilityMatters/Theorems/RingOddFourAsync.lean :: symInstr
```

This is a definition, not a proof. Nothing is proved in Lean about either reading under SSYNC: neither the counterexample above nor the correctness of the fixed reading. The same file states the ASYNC counterexample's configurations and proves only small facts about them; its main theorem is marked as not formalised.

## What this does not say

- **It is a defect of the printed pseudo-code, not of the paper's reasoning.** The referee's verdict is that the proofs of Lemmas 6 and 8 describe the fixed rule; the paper's intended algorithm is not shown wrong under SSYNC on the checked range.
- **The fixed algorithm is verified only for 9 ≤ n ≤ 21.** For larger odd n the paper's proof is the only evidence; it was not re-checked line by line.
- **Only the arXiv version was read.** The SIROCCO version and Lamani's PhD thesis (2013) were not consulted and may print line 23 differently.
- **ASYNC is a separate question.** The same report shows that Exploration-odd, with either reading, fails under ASYNC for every odd n ≥ 13 (a hand-checked execution with three stale moves) and for n = 9, 11 by model check. Whether some four-robot algorithm explores odd rings under ASYNC is still open.

The survey entry has not been changed. A correction to what the survey says about a published algorithm is the survey authors' decision.

## Further reading

- The report: [Four oblivious robots on odd rings under ASYNC](../report-ring-odd-four-async.html), and its [referee report](../report-ring-odd-four-async-review.html).
- The Lean transcription: [RingOddFourAsync](../lean-RingOddFourAsync.html).
- The list of [published claims found false](../false-results.html).
