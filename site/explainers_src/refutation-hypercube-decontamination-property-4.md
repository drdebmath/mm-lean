# Decontaminating a hypercube: one node breaks Property 4

A paper on cleaning a contaminated hypercube with mobile agents states a small combinatorial property of the hypercube and uses it in a time bound. The property is false for exactly one node, in every dimension. Lean proves the failure, and also proves that the property holds everywhere else. This page shows the node, says what is proved, and says what has not been checked.

## The claim and its source

Paola Flocchini, Miao Jun Huang and Flaminia L. Luccio, *Decontamination of hypercubes by mobile agents*, Networks 52(3):167–178, 2008 (DOI 10.1002/net.20240; a preliminary version appeared at IPDPS 2005), study a team of agents that clean the nodes of the d-dimensional hypercube H_d, with n = 2^d nodes. A node that no agent guards is contaminated again if it has a contaminated neighbour.

The combinatorics are those of Section 2 of the paper:

- **Nodes** are the binary strings of length d. Positions are counted from the right, starting at 1.
- **m(x)** is the position of the most significant 1 of x (and m(00…0) = 0).
- **C_i** is the set of nodes with m(x) = i. So C_0 = {00…0}, C_1 = {00…01}, and C_i has 2^(i−1) nodes (the paper's Property 2).
- A neighbour y of x, obtained by flipping the bit at position j, is a **small neighbour** if j ≤ m(x), and a **big neighbour** otherwise.

Property 3 (page 173) says that one small neighbour of x ∈ C_i lies in some C_j with j < i, and the other small neighbours lie in C_i. Property 4, on the same page, reads:

> **Property 4.** Let x be any node in C_i with i > 1. There must exist at least one small neighbor y of x such that y is in C_i, and a small neighbor z of y such that z is in C_{i−1}.

The paper does not prove Properties 2–4 itself; it refers to an earlier technical report by the same authors (*Capturing an intruder in the hypercube by mobile agents*, University of Ottawa, TR-2005-2).

## The example: the node 0…011

Take i = 2. The class C_2 has two nodes, 0…010 and 0…011. Here are the small neighbours of each, in the 3-cube (the same picture sits in the two lowest bits of every H_d with d ≥ 2):

| node | m | class | small neighbours (flip position 1, flip position 2) |
|---|---|---|---|
| 011 | 2 | C_2 | 010 ∈ C_2, 001 ∈ C_1 |
| 010 | 2 | C_2 | 011 ∈ C_2, 000 ∈ C_0 |
| 001 | 1 | C_1 | 000 ∈ C_0 |

Now apply Property 4 to x = 011:

```
x = 011  (C_2)
  small neighbour in C_2:   y = 010         (the only choice)
     small neighbours of y: 011  (C_2)
                            000  (C_0)
     needed: one in C_1  ->  none
```

So the property fails at x = 0…011. At the other node of C_2 it holds: for x = 0…010 take y = 0…011, whose small neighbour 0…001 is in C_1. For i ≥ 3 the property holds at every node: flip a lower bit so that y keeps its most significant 1 and also has a 1 at position i − 1, then flip the most significant bit of y.

## What is proved in Lean

The failure, for every dimension d ≥ 2. In the Lean file bits are indexed from 0, so `nodeOf {i0, i1}` is the node whose 1s are at the two lowest positions, that is 0…011, and `msbPos` is m.

```lean-ref
MobilityMatters/Variants/Decontamination/Hypercube.lean :: property4_fails
```

Read the statement as: x = 0…011 is in C_2, and there are no y and z with y a small neighbour of x in C_2 and z a small neighbour of y in C_1.

The positive half, so the failure is known to be the only one:

```lean-ref
MobilityMatters/Variants/Decontamination/Hypercube.lean :: property4_of_three_le
```

Both are statements about the hypercube alone. They do not depend on any model of agents, schedulers or contamination, so this is not a refutation that comes from the shape of a formal model: it is a fact about binary strings, checked against the printed statement on page 173 (text layer and rendered page). The same file also proves Properties 1, 2 and 3 and Lemma 1 of the paper.

## Where the paper uses Property 4

A search of the paper finds one use: the proof of Theorem 7 (page 175), which says that Algorithm Clean *with visibility* cleans the hypercube in time of order log n. The proof is an induction on time: at time i the nodes of C_i are clean, and only the agents in C_i move. In the induction step, for a node y ∈ C_j with j > i + 1 that holds agents, the proof calls on Property 4 to find a small neighbour z ∈ C_j of y that is not yet guarded, so that the agents on y must still wait.

**Whether Theorem 7 survives has not been checked.** The project's notes record that the effect on Theorem 7 was not examined. A reader who wants to check it can narrow the search: the proof uses Property 4 for a node of C_j with j ≥ i + 2, so the failing node of C_2 can only be involved in the step from time 0 to time 1.

## The repair

The statement becomes true if "i > 1" is replaced by "i > 2", or if the node 0…011 is excluded (for i = 2, the property holds at 0…010). Which repair the proof of Theorem 7 needs is part of the unchecked question above.

## What this does not say

- It does not say that Theorem 7, or any other theorem of the paper, is false. Only Property 4 is shown false, and only at one node.
- It says nothing about the paper's other results: the lower bound of order n/√(log n) agents (Theorem 1, which rests on the pathwidth of the hypercube) and the agent and move counts of the four versions of Algorithm Clean. None of the algorithms is formalised. The Lean file states Theorem 1 but does not prove it.
- The survey's two rows for this paper (the decontamination result and its lower bound) are STATED ONLY. This finding does not change them.
- The technical report from which Property 4 is quoted was not consulted, so it is not known whether the error is in the report or in the copying.

## Further reading

The finding is listed on the site's page of [false results](../false-results.html), under errors found in papers.
