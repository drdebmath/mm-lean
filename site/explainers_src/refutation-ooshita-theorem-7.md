# Two luminous robots and a forgotten tower: Theorem 7 of Ooshita and Tixeuil

Two robots with two colours and visibility 1 can explore a ring for ever under FSYNC, and a published theorem says that the two-rule algorithm of the paper does so from *every* configuration from which exploration is possible at all. One configuration is missing from the paper's list: the two robots stacked on one node as a tower, one showing each colour. From there exploration is possible, but the paper's algorithm never moves. Lean proves both facts on every ring of at least three nodes. This page shows the two runs side by side and says what the refutation does and does not affect.

## The claim and its source

Fukuhito Ooshita and Sébastien Tixeuil, *Ring exploration with myopic luminous robots*, Information and Computation 285 (2022) 104702, doi:10.1016/j.ic.2021.104702 (SSS 2018); read in the arXiv version, arXiv:1805.03965v1 (2018). The model of Section 3.1:

- **Ring.** An anonymous, unoriented ring of n nodes; the robots do not know n.
- **Robots.** k = 2 identical robots, each with a light of colour G or W (Col = {G, W}). Lights are the only memory.
- **View.** Visibility φ = 1: a robot sees its own colour and the multisets of colours on its node and on its two neighbours. Multiplicities are visible.
- **Orientation.** No chirality. A robot cannot tell its forward view from its backward view; when its view is symmetric, the scheduler decides the direction of a move.
- **Scheduler.** FSYNC: every robot acts in every round.
- **Towers.** Allowed. Section 2.1 defines a node as a tower when it holds at least two robots, and configurations are multisets of colours per node.
- **Goal.** Perpetual exploration: every node is visited infinitely often.

The paper calls a configuration *solvable* if some algorithm, chosen for that configuration, explores from it, and calls an algorithm *universal* if it explores from every solvable configuration (Section 2.2). Algorithm 1 has two rules (p. 7):

```
0GW : ∅ (G) W :: G, ←      a G robot with W on one side moves away from it
0WG : ∅ (W) G :: W, →      a W robot with G on one side moves towards it
```

From two adjacent robots of different colours, both move the same way each round and the pair walks round the ring (Theorem 3). Lemma 5 shows that two robots at distance at least 2 are stuck, and Lemma 6 that two adjacent robots of the same colour are stuck. The paper then concludes (p. 8): "From Theorem 3 and Lemmas 5 and 6, a set of solvable configurations is Cs = {GW, WG}", followed by

> **Theorem 7.** In case of φ = 1, k = 2, and Col = {G, W}, Algorithm 1 is universal with respect to perpetual exploration for n ≥ 6 in the FSYNC model.

Theorem 3 and Lemmas 5 and 6 cover robots on two distinct nodes. They say nothing about a tower.

## The example: the tower {G, W}

Put both robots on node x, one showing G and one showing W. Each robot sees empty neighbours and the multiset {G, W} on its own node. Neither view matches a guard of Algorithm 1, whose guards both require a single robot with one neighbour occupied. So with Algorithm 1 nothing ever happens:

```
Algorithm 1                         Algorithm 1 plus one tower rule
round 0   .  .  GW .  .  .          .  .  GW .  .  .
round 1   .  .  GW .  .  .          .  .  W  G  .  .
round 2   .  .  GW .  .  .          .  .  .  W  G  .
round 3   .  .  GW .  .  .          .  .  .  .  W  G
```

On the right, a third rule is added for the G robot of a lone tower:

```
T : ∅ (G over W) ∅ :: G, ← ∨ →      the G robot leaves the tower, direction chosen by the scheduler
```

Its view is symmetric, so the scheduler picks the side; either way, after one round the robots are adjacent, G and W, and Algorithm 1 takes over: G moves away from W, W follows, and the pair walks round the ring for ever. Hence the tower {G, W} is solvable, it is not in Cs, and Algorithm 1 does not explore from it. Theorem 7 fails as stated, on every ring size, including every n ≥ 6.

## What Lean proves

The Lean file formalises the paper's model: views with multiplicities, algorithms as maps from views to actions, the requirement that an algorithm treat a view and its mirror image consistently (what the paper's "forward or backward view matches a guard" amounts to), FSYNC executions in which the scheduler chooses the direction of every symmetric move, and perpetual exploration. The extended algorithm is Algorithm 1 with the tower rule above.

The tower is solvable: every FSYNC execution of the extended algorithm from the tower {G, W} explores perpetually, on every ring of at least three nodes.

```lean-ref
MobilityMatters/Papers/Ooshita2022Ring.lean :: tower_solvable
```

Algorithm 1 does not explore from it: no robot is ever enabled, so the configuration never changes and the neighbouring nodes are never visited.

```lean-ref
MobilityMatters/Papers/Ooshita2022Ring.lean :: algorithm1_not_tower
```

Together they give the negation of Theorem 7. The statement reads: it is not true that, for every configuration of two robots with colours in {G, W}, if some well-defined algorithm explores perpetually from it, then Algorithm 1 does.

```lean-ref
MobilityMatters/Papers/Ooshita2022Ring.lean :: theorem7_fails
```

So the status is **refuted in Lean**, for every n ≥ 3. The library's notes on the paper record that the statement and the omitted case were checked twice against the arXiv text.

## The repair

Either of two one-line changes makes Theorem 7 true, as far as the library's notes go:

- add the tower rule T to Algorithm 1, so that the tower {G, W} is handled; or
- restrict Theorem 7 to configurations without towers.

The first needs one more fact for a complete proof: that the other two towers, {G, G} and {W, W}, are unsolvable. The library's notes record that this follows from the argument the paper uses for towers in its Theorem 12, but it is **not formalised**. So the repaired theorem itself is not proved in Lean.

## What this does not say

- **The rest of Section 3.1 stands.** Theorem 3 (Algorithm 1 explores from GW and WG) and Lemmas 5 and 6 are proved in the same Lean file (Theorem 3 for n ≥ 3, the two lemmas for n ≥ 6). Two colours still suffice for two robots under FSYNC; only the claim that Algorithm 1 covers every solvable start is wrong.
- **Towers are not an artificial addition.** They are configurations of the paper's own model, and towers appear among the initial configurations of the paper's Algorithm 3 for three robots.
- **Only the arXiv version was read.** The SSS 2018 and Information and Computation versions were not available; the journal text may already list the towers or exclude them.
- **The other results of the paper** (terminating exploration with three robots, the SSYNC and ASYNC algorithms) are not affected by this refutation. Their status in the library is recorded separately; the ASYNC model is not formalised.

The survey entry has not been changed. A correction to what the survey says about a published theorem is the survey authors' decision.

## Further reading

- The list of [published claims found false](../false-results.html), which carries this entry.
