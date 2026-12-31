# Reading the labelled-tree rendezvous proof

Two agents explore the same anonymous tree. They have different positive labels, no map, and no common start time. How can they find each other in O(n + log λ) rounds, where λ is the smaller label? This guide connects the paper's argument to the Lean statements. It explains an existing result; it does not add a new theorem.

## Source and exact scope

The source is Anders Dessmark, Pierre Fraigniaud, Dariusz R. Kowalski and Andrzej Pelc, *Deterministic rendezvous in graphs*, Algorithmica 46 (2006), 69–96. See [the publication record](https://pelc.uqo.ca/pelc/2006.html) and [DOI 10.1007/s00453-006-0074-2](https://doi.org/10.1007/s00453-006-0074-2). Section 2 contains Extend-Labels and Theorem 2.1 (printed pp. 73–74), the tree upper bound Theorem 2.2 (p. 74), and the lower bound Theorem 2.3 (pp. 74–75). These citations were checked against the local PDF.

The formal model has finite port-numbered trees. The agents start on different nodes and have distinct positive integer labels. They can meet an agent that is still asleep at its starting node. Meeting means occupying the same node in the same round; crossing an edge in opposite directions does not count. The running time is measured from the later wake-up. No optimal logarithmic memory bound is asserted: the implementation records a growing history, and the theorem proves bounded measured memory on each admitted instance.

| Paper step | Lean declaration | What to check |
|---|---|---|
| Section 2: explore and find the centre | `TreeUpper.tourLen_eq`, `plan_spec` | A tour has length 2(n−1); both agents identify the same centre node or edge |
| Theorem 2.1: labels break symmetry with arbitrary startup | `TreeUpper.ext_differ` | The label sequences differ within a bound depending on the smaller label, for every offset |
| Theorem 2.2: rendezvous on trees | `TreeUpper.solo_meet_delay`, `t_solves`, `upper` | Independent executions are connected to actual admitted delayed runs |
| Theorem 2.3: size lower term | `TreeDistanceLower.lb_trees_size` | The formal proof uses long paths, not the paper's stronger adjacent-start example |
| Theorem 2.3: label lower term | `TreeLabelLower.exists_same_code`, `lb_trees_label` | Pigeonhole indistinguishability on a two-node tree |
| Survey optimal-time statement | `TreeUpper.obligation_optimal_time_labelled_trees` | The exact generated proposition packages upper and lower clauses |

Declaration names beginning `TreeUpper` are in namespace `MobilityMatters.Survey.Rendezvous.TreeUpper`; the other module namespaces follow the same pattern. The code excerpts below are extracted from current source at build time, rather than copied into this page.

## Start by reading the destination

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: upper
```

Read the proposition before the tactics. `ClaimT model_labelled_trees` fixes which instances, programs, admission conditions and delayed executions are quantified over. `Bound.bigO` describes the time bound. The expression uses `Nat.log2 ... + 1`, so the label contribution remains positive when λ = 1.

The proof begins with `refine`: it constructs the algorithm and the evidence demanded by `ClaimT`, leaving smaller goals. The witness `0` is the constant for the covered team bound; the numeral 4 supplies the separate time big-O constant. A call to `t_admits_twoPath` supplies an admitted instance, avoiding an upper claim over an empty world. The final calls to `t_time_le` and `t_solves` provide complexity and correctness separately. `omega` finishes arithmetic after those semantic facts are established; it is not proving the algorithm's correctness by itself.

## Exploring without knowing the size

The algorithm follows a basic depth-first walk: leave through port 0 initially, then use the port after the arrival port modulo the degree. In a tree one full period traverses each edge once in each direction.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: tourLen_eq
```

This helper assumes a tree compatible with the port graph and a start node of positive degree; the admitted two-agent instances supply the relevant conditions. The equality tells the later time argument the cost of exploration. It does not mean the agent was given n. A stack of ports records the path back to its own starting node; the program detects completion of the tour from this local bookkeeping.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: plan_spec
```

The recorded addresses let the agent reconstruct distances and choose a centre. The centre is intrinsic to the tree, so the two agents agree on a node or on an edge even though their starting nodes and local port numbers differ. With a central node, both can simply wait there. With a central edge, labels must break the symmetry between its ends.

## Why distinct labels work even with an offset

Extend-Labels writes a marker `10`, then doubles each bit of a label's binary representation, and repeats that block forever. A 1 means cross the central edge; a 0 means stay. The marker makes a restart distinguishable from an ordinary doubled bit pair.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: ext_differ
```

The variables `a b : ℕ` are the labels. The hypotheses `ha`, `hb` and `hab` assert positivity and distinctness. Crucially, `τ : ℕ` is arbitrary: the earlier agent's sequence may already be partway through its block. The conclusion supplies a bounded index at which their actions differ.

The proof analyses the relative alignment of the blocks. If the sequences disagree, exactly one agent crosses the central edge in that round. If they were on opposite ends, they then occupy the same end. This is the source of the logarithmic label term, rather than an assumption that the agents began the label phase simultaneously.

## From solo executions to the model

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: solo_meet_delay
```

This helper assumes a compatible tree, positive and distinct labels, and positive degree at both starting nodes; it does not itself require the starts to be different. The binders `wA wB` are wake-up times. The expression `max wA wB` is the later one; the existential `∃ r` produces a global meeting round. The equality of positions is the rendezvous conclusion. Bounds on each agent's own elapsed rounds also help prove bounded memory on the instance.

The proof uses `le_total` to decide which wake-up is earlier, applies the ordered version of the lemma, and then restores symmetry with equalities such as `max_eq_left` and `min_comm`. Swapping agent names in a proof is justified by these rewrites, not by silently assuming the labels or start times are ordered.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: t_solves
```

This more general helper assumes two agents, injective positive labels and a tree, together with the section’s conditions on the model axes. The final `upper` theorem derives these hypotheses from admission in the concrete labelled-tree model. It bridges the mathematical walk to an actual program in the generated model. Before the first meeting, each agent follows its solo execution; after it observes the other agent on its node, the implementation stays. Admission and the program's register behavior matter here: a proof only about a geometric meeting path would not establish that every run admitted by the operational model meets.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: t_time_le
```

The time bound is counted after the later start. The library derives the concrete estimate used to obtain a constant multiple of n + ⌊log₂ λ⌋ + 1. The theorem also carries the time-boundedness evidence needed by the model. Do not read the big-O declaration as a statement about the total waiting time before either agent wakes.

## Two different lower-bound mechanisms

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeDistanceLower.lean :: lb_trees_size
```

This helper is stated for the simultaneous-start model; the generated delayed claim later transfers it using simultaneous starts as a permitted case. For the size term, start the agents at opposite ends of a long path. Each moves at most one edge per round. They cannot close the initial distance faster than two edges per round, regardless of their programs. Increasing the path length supplies arbitrarily large admitted instances.

This differs from the paper's Theorem 2.3 proof: its two joined stars give a linear bound even for adjacent starting agents. The path proof establishes the generated existential growth claim, but does not formalise that stronger adjacent-start assertion.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: exists_same_code
```

For the label term, use the two-node tree. Before seeing the other agent, an agent's behavior is determined by its label. There are more possible sufficiently long labels than parity histories of a fixed shorter length. A pigeonhole argument therefore finds two different labels with identical histories.

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: lb_trees_label
```

Put those agents on opposite ends and start them together. Identical move/stay parity keeps them apart through the chosen prefix. The instances have only two nodes, so this lower bound cannot be explained by a large n; it isolates the dependence on the smaller label. Simultaneous startup is a permitted choice within the model that allows arbitrary delays.

## Returning to the survey statement

```lean-ref
MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: obligation_optimal_time_labelled_trees
```

The proof is a pair of already established facts: the upper claim and the two-term lower claim. For each solver and each threshold N, the size clause supplies an admitted instance with n ≥ N; separately, for each solver on instances of at most two nodes and each N, the label clause supplies such an instance with ⌊log₂ λ⌋ + 1 ≥ N. Each clause has its own positive constant c and says either time is unbounded on its witness or the corresponding size or label measure is at most c · time + c. These are two growth clauses, not a demand that one instance witness both. In Lean, `⟨..., ...⟩` constructs that conjunction. The compact proof is meaningful because the work is carried by the named dependencies above.

The final scope is the generated labelled-tree model with delayed startup. It includes no claim of memory optimality, no extension to arbitrary cyclic graphs, and no new proof of the source's adjacent-start size lower bound. See the [existing result page](../results/rendezvous-labelled-trees.html) for the full dependency presentation, and the [hub board](https://example.invalid/board) for ongoing contributions.
