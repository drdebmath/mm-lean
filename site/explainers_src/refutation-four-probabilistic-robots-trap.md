# Four probabilistic robots that never stop: a trap on rings of size 4L + 3

Four anonymous, oblivious robots that may toss coins are known to be necessary and sufficient to explore a ring and stop. The published algorithm is claimed to terminate with probability 1 on every ring of more than eight nodes. On rings with 4L + 3 nodes (11, 15, 19, ...) there is a starting configuration from which a fair sequential scheduler keeps the robots moving for ever, whatever the coins say. Lean proves the trap. Below: the trap on 11 nodes, what is proved, and the caveats, including one the library itself raises.

## The claim and its source

Stéphane Devismes, Franck Petit and Sébastien Tixeuil, *Optimal probabilistic ring exploration by semi-synchronous oblivious robots*, Theoretical Computer Science 498 (2013) 10–27, doi:10.1016/j.tcs.2013.05.031 (SIROCCO 2009, LNCS 5869). The version read here is the earlier research report: INRIA RR-6838 (2009), *Optimal Probabilistic Ring Exploration by Asynchronous Oblivious Robots*, arXiv:0902.1834. The model of the report:

- **Ring.** An anonymous, unoriented ring of n nodes. There is no common chirality. When a robot's view is symmetric and it decides to move, the adversary picks the edge.
- **Robots.** k = 4 anonymous, oblivious robots with no lights and no communication. A robot sees the whole ring, with multiplicity detection.
- **Scheduler.** Look–Compute–Move cycles are atomic (so this is SSYNC, despite the report's title). The scheduler is "distributed fair": any non-empty set of robots may act at an instant, and every robot acts infinitely often. The sequential fair scheduler (one robot per instant) is a special case. The paper defines a scheduler as a *predicate on computations*: it fixes which computations are admissible.
- **Coins.** A robot told to *try to move* tosses a fair coin and moves only if it wins.
- **Initial configuration.** Any configuration without a tower.
- **Goal.** Terminating exploration: every node is visited, and the computation reaches a terminal configuration, one from which no robot moves with positive probability. The report's text (p. 7): "Using probabilistic solutions, termination is not certain, however the overall probability of non-terminating computations is 0."

Theorem 3 (p. 23) states: "Algorithm 1 is a probabilistic exploration protocol for 4 robots in a ring of n > 8 nodes." Its proof rests on Lemma 7 (p. 20): from any start the robots reach four consecutive occupied nodes, a *4-segment*, in finite expected time.

## The rule that causes the trap

Describe a configuration of four isolated robots by its four *holes*, the runs of free nodes between neighbouring robots. Let l_max be the longest hole. Rule 4(c) of Algorithm 2 (lines 17–18, p. 18) reads:

> if every robot is neighbor of a l_max-hole then
> Try to move through a neighboring l_max-hole

The proof of Lemma 7, case 4(c) (p. 21), argues that with positive probability exactly one robot moves, "As a consequence, we retreive Subcases 4.(a) or 4.(b)", the cases in which only some robots act and the configuration makes progress. That sentence is false in one situation. Take n = 4L + 3 with L ≥ 2 and holes (L−1, L, L, L). Every robot neighbours a hole of length L, so rule 4(c) applies. Let the robot at the left end of the short hole move alone. Its only longest hole is on its left; it steps into it, and the holes become (L, L, L, L−1): the same shape, turned by one place. Case 4(c) again, not 4(a) or 4(b).

## The example: eleven nodes

With n = 11 and L = 2, put the robots on nodes 0, 2, 5 and 8. The holes are {1}, {3, 4}, {6, 7} and {9, 10}, of lengths 1, 2, 2, 2. The scheduler always activates, alone, the robot whose clockwise neighbouring hole is the short one; if its coin loses, it activates the same robot again. Below, R is a robot and a dot a free node; nodes 0 to 10 are read left to right. The trace shows only activations whose coin wins.

| step | ring (nodes 0–10) | holes | robot activated |
|---|---|---|---|
| 0 | `R.R..R..R..` | 1, 2, 2, 2 | node 0, moves to 10 |
| 1 | `..R..R..R.R` | 2, 2, 1, 2 | node 8, moves to 7 |
| 2 | `..R..R.R..R` | 2, 1, 2, 2 | node 5, moves to 4 |
| 3 | `..R.R..R..R` | 1, 2, 2, 2 | node 2, moves to 1 |
| 4 | `.R..R..R..R` | 2, 2, 2, 1 | node 10, moves to 9 |
| 5 | `.R..R..R.R.` | 2, 2, 1, 2 | node 7, moves to 6 |

At every step the holes are one hole of length 1 and three of length 2: case 4(c), every robot enabled, never a 4-segment, never a terminal configuration. The short hole travels round the ring, so the four robots take turns and the schedule is fair. The robots do visit every node; what fails is termination.

One detail matters. After a move, the robot that just moved again borders the short hole, on its other side. Activating it again would make the configuration swing back and forth with a single robot active, which is unfair. The trap activates the *other* end, as the trace does.

## What Lean proves

The Lean file models the four holes, rule 4(c), the sequential scheduler with one coin per activation, and terminating exploration. Only rule 4(c) is formalised; the trap never leaves that case.

```lean-ref
MobilityMatters/Theorems/RingProbabilisticTime.lean :: rule4c
```

The main theorem has two parts. First, for *every* coin sequence, the computation driven by the trap scheduler starts without a tower, follows the trap schedule, and never reaches a terminal configuration. Second, there is a coin sequence for which that computation is fair and does not achieve terminating exploration.

```lean-ref
MobilityMatters/Theorems/RingProbabilisticTime.lean :: trap
```

A companion file builds the actual product measure of independent fair coins and proves the probabilistic statement: with probability 1 the trap computation is fair and does not terminate.

```lean-ref
MobilityMatters/Survey/ObliviousExploration/ProbabilisticContract.lean :: trap_fair_nonterminating_probability_one
```

So, reading the scheduler as the paper defines it (a predicate selecting the fair computations), the computations admitted under this adversary are non-terminating with probability 1, not 0. This is what the site records as **refuted in Lean**, for every n = 4L + 3 ≥ 11.

## A caveat the library raises itself

The trap scheduler is fair only on coin sequences with infinitely many wins. On the sequence where every coin loses, it activates the same robot for ever. Lean proves this too:

```lean-ref
MobilityMatters/Survey/ObliviousExploration/ProbabilisticContract.lean :: trap_not_pathwise_fair
```

That set of coin sequences has probability 0, and under the paper's predicate-style definition those computations are simply not admitted. But if one requires an adversary to be a single policy that is fair on *every* coin outcome, the trap scheduler does not qualify as written. For that reason the library's file for the survey variant is more cautious: it describes the trap as a possible gap in the proof of Lemma 7, case 4(c), and says it does not refute the paper's theorem under that stricter reading. Whether a scheduler that is fair on every coin outcome can also keep the robots trapped with positive probability is not proved in the library.

## The repair

The report proposes a one-rule change: in rule 4(c), when exactly three holes have length l_max, only the two robots lying between two longest holes try to move. If exactly one of them moves, its other longest hole becomes the unique longest hole, which is case 4(a), and the configuration makes progress. A search of the corresponding stochastic game found no trap for any 9 ≤ n ≤ 40 with the repair, and a hand proof in the report shows that the repaired algorithm (and the original one when n is not 3 mod 4) terminates in O(n) expected moves against every scheduler. The repair and the time bound are **argued by hand and checked by computer**; they are not formalised in Lean.

## What is checked by computer and by a referee

- The report's exhaustive search shows that, for n ≤ 40, traps exist exactly when n ≡ 3 (mod 4), and that the only states an adversary can keep for ever are rotations and reflections of (L−1, L, L, L).
- The referee report re-read the algorithm, confirmed the trap by hand for n = 11 and 15, confirmed it with an independent simulator for n = 11, 15, 19, 23, and found the trap set to be exactly the one claimed for 9 ≤ n ≤ 40. It also noted a typo in the source: Lemma 7, case 4(c), cites "Line 26" for the rule of Line 18.

## What this does not say

- **Only the 2009 report was read.** The SIROCCO 2009 and TCS 2013 versions could not be consulted. The journal version may have changed rule 4(c); if so, the trap concerns the report only.
- **It does not say four robots are insufficient.** The repaired algorithm works, so four probabilistic robots remain necessary and sufficient for n > 8, as the survey says.
- **It does not concern n ≢ 3 (mod 4),** where (L−1, L, L, L) does not exist and the original algorithm is correct.
- **The trap uses an adaptive scheduler,** one that sees whether the last coin was won. Against a schedule fixed in advance the original algorithm might still terminate with probability 1 on these rings; that was not analysed.
- **Lean models one rule.** `Terminal` is the paper's notion only on configurations where rule 4(c) applies, which is every configuration the trap visits.

The survey entry has not been changed. A correction to what the survey says about a published theorem is the survey authors' decision.

## Further reading

- The report: [Time of probabilistic terminating ring exploration with four robots](../report-ring-probabilistic-time.html), and its [referee report](../report-ring-probabilistic-time-review.html).
- The Lean file: [RingProbabilisticTime](../lean-RingProbabilisticTime.html).
- The list of [published claims found false](../false-results.html).
