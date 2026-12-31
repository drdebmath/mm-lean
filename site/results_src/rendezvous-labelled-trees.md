title: Two labelled agents meet in a tree in time Θ(n + log λ), whatever the delay
family: rendezvous
variant: labelled-trees
order: 2
nav: Rendezvous in trees
summary: Two agents with distinct labels, in an anonymous tree whose size they do not know, woken by an adversary at different rounds, meet within O(n + log λ) rounds of the later start, where n is the number of nodes and λ the smaller label [Dessmark2006Deterministic, Theorem 2.2]; and no algorithm does better in general (Theorem 2.3). Both halves are proved in Lean over the survey's generated model, with the start delay.
---

# Row obligation_Dessmark2006Deterministic_labelled_trees_0
role: main
label: O(n + log λ) rounds suffice
theorem: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: obligation_Dessmark2006Deterministic_labelled_trees_0
axioms: propext, Classical.choice, Quot.sound
checked: TreeUpper.lean has no `#print axioms` line; the output above was obtained on 13 November 2026 with `lake env lean` on a scratch file that imports the module, against the current build.

One algorithm and one constant `C` such that, on every instance the algorithm admits (two agents with distinct positive labels on a finite tree, with any wake-up rounds), the agents meet, the memory the run uses is bounded, and the time, counted from the later start, is at most `C · (n + ⌊log₂ λ⌋ + 1) + C`, where `n` is the number of nodes and `λ` the smaller label (`ClaimT` with `Bound.bigO`). The proof gives `C = 4` without the additive term.

# Row obligation_lb_Dessmark2006Deterministic_labelled_trees_0
role: main
label: Ω(n) and Ω(log λ) rounds are needed
theorem: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: lb_Dessmark2006Deterministic_labelled_trees_0
depends: obligation_Dessmark2006Deterministic_labelled_trees_0 (nonvacuity)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Two growth clauses, one per term. For every algorithm that meets on every instance it admits there is a constant `c > 0` such that, for every `N`, some admitted instance has at least `N` nodes and `n ≤ c · time + c`; and, for every such algorithm, a constant `c > 0` such that, for every `N`, some admitted instance with at most two nodes has `⌊log₂ λ⌋ + 1 ≥ N` and `⌊log₂ λ⌋ + 1 ≤ c · time + c` (`NeedsOmegaTimeT`). An algorithm whose time is not bounded on an instance counts as meeting every lower bound there. The sum `n + log λ` is split into its two terms on purpose: one clause for the sum could be met by the size alone.

# Row obligation_optimal_time_labelled_trees
role: main
label: Θ(n + log λ) rounds
theorem: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: obligation_optimal_time_labelled_trees
depends: obligation_Dessmark2006Deterministic_labelled_trees_0 (uses), obligation_lb_Dessmark2006Deterministic_labelled_trees_0 (uses)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

The conjunction of the two rows above: the upper bound `O(n + log λ)` and both lower terms.

# Section model
The model is the graph-agent engine with a start delay (`Assemble/GraphAgents/Compose.lean`, `composeDelay`) on the variant's axes. An instance is a finite tree with a port numbering (the ports of a node are numbered `0, …, deg − 1`, with no relation between the two ends of an edge), and two agents on distinct start nodes with distinct positive labels. An agent knows its label, the degree of its node and the port it arrived by; it does not know the size of the tree, and it sees the other agent only when both are on the same node. The adversary chooses a wake-up round for each agent; an agent that has not woken up stays on its start node and can be met there. The agents meet when they are on the same node in the same round (crossing on an edge does not count), and the time is counted from the round in which the later agent wakes up. An algorithm solves an instance when it meets in every such run and the memory it uses (a register holding a natural number) is bounded over the runs.

# Step 1 | The tour: a depth-first walk that comes back after 2(n − 1) moves
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: exitOf
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: tourLen_eq
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: cover [statement]

An awake agent first explores the tree by the basic walk: it leaves its start by port 0, and from then on leaves every node by the port after the one it arrived by (modulo the degree). In a tree this walk crosses every edge once in each direction and is back on its first edge, leaving the start by port 0 again, after exactly `L = 2(n − 1)` moves (`tourLen_eq`: the moves of one period are in bijection with the ordered pairs of adjacent nodes, of which a tree has `2(n − 1)`). Every node is visited during the tour (`cover`).

# Step 2 | Knowing where it is: the stack of ports
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: stk_spec [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: detect [statement]

During the tour the agent keeps a stack of ports: it pushes the port it leaves by when it goes down a new edge and pops it when it comes back up. The stack is then the *address* of the current node: the ports of the path without backtracking from the start to it (`stk_spec`). The agent records the address of every node it visits. It knows that the tour is over without knowing `n`: for `1 ≤ t ≤ L`, the stack is empty and the next port is 0 exactly when `t = L` (`detect`).

# Step 3 | The centre of the tree, from the recorded addresses
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: dist_addr [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: centre_adj [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: plan_spec [statement]

The distance between the nodes with addresses `a` and `b` is `|a| + |b| − 2 · lcp(a, b)`, where `lcp` is the length of their longest common prefix (`dist_addr`). So from the recorded addresses the agent computes the eccentricity of every node and the *centre* of the tree, the nodes of least eccentricity. A tree has one centre node or two adjacent ones (`centre_adj`, `centre_two`). The agent's plan is the shortest address of a centre node, and, when the centre has two nodes, the port from that node to the other one (`plan_spec`). The centre is a property of the tree, so both agents find the same node or the same edge, each from its own start.

# Step 4 | Procedure Extend-Labels
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: extW
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: ext_differ [statement]

On a central edge the agents break the symmetry with their labels, by the source's Procedure Extend-Labels. The sequence of a label `ℓ` repeats a block of `2 · size(ℓ) + 2` symbols: `1 0`, then the bits of `ℓ` from the most significant, each written twice. For two distinct positive labels and any offset `τ`, the sequence of the first, shifted by `τ`, and the sequence of the second differ at some place `j < 2 · size(λ) + 4`, `λ` the smaller label (`ext_differ`, the source's Theorem 2.1). The reason: let `p` be the offset modulo the first block length. If `p = 0` and the two labels have the same length, they differ at their first differing bit; if one is shorter, its block restarts with `1 0` while the longer one is inside a pair of equal symbols, so they differ there. If `p` is even and positive, the first sequence is inside a pair of equal symbols while the second starts with `1 0`. If `p` is odd, the first sequence has a `0` where the second has its first `1`, or a `1` followed by its own restart or by a `1` where the second has `0`, or a pair `0 0` against the second's `1` (the leading bit of a label is `1`).

# Step 5 | The agent
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: k0
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: tDecide

The agent counts its own rounds from its wake-up. Rounds `0` to `L − 1`: the tour (steps 1 and 2). Round `L`: it computes the plan (step 3). Then it walks to its centre node along the planned address, at most `L/2 = n − 1` moves, and waits there until its own round `k0 = L + 1 + L/2`. If the centre has two nodes, from its round `k0 + i` on it crosses the central edge when symbol `i` of its Extend-Labels sequence is `1`, and stays otherwise. As soon as it sees the other agent on its node it stays for ever. Its whole state (round, phase, stack, recorded addresses, tour length, remaining path, port of the central edge) is kept in the register (`tProgram`).

# Step 6 | Two solo runs meet, whatever the delay
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: parQ_flip [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: solo_meet_delay [statement]

Let agent A wake no later than agent B, `τ` rounds earlier. If `τ ≥ L`, A completes its tour before B wakes, and the tour passes B's start node, where B sleeps: they meet before B's start. Otherwise both reach their label phase. If the centre is one node, both are on it from B's round `k0` on. If it is an edge, in the label phase each agent is on one end of the central edge, on the end where it began the phase if it has crossed an even number of times, on the other end if odd. While the two sequences agree, both cross or both stay, so whether they are on the same end does not change; at the first place where the sequences differ, exactly one crosses and the relation flips (`parQ_flip`). So they are on the same end at B's round `k0`, or one round after the first differing symbol, which by step 4 comes before `2 · size(λ) + 4`. Hence they meet within `k0 + 2 · size(λ) + 4` rounds after B's start (`solo_meet_delay`).

# Step 7 | From the solo runs to the runs of the model
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: t_run_eq [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: t_solves [statement]

Step 6 is about each agent running alone. In a run of the model, an agent's moves depend on the other agent only when they are on one node, so up to their first common node each agent follows its solo run from its own wake-up round, and from then on both stay (`t_run_eq`). Hence every delayed run meets. Each agent takes at most `2(n − 1) + k0 + 2 · size(λ) + 4` of its own rounds before the meeting, so the register takes finitely many values over all the runs: the memory is bounded (`t_solves`).

# Step 8 | The time bound
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: t_time_le [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeUpper.lean :: upper [open]

From the later start the agents meet within `k0 + 2 · size(λ) + 4 = 3(n − 1) + 1 + 2(⌊log₂ λ⌋ + 1) + 4 = 3n + 2⌊log₂ λ⌋ + 4` rounds, which is at most `4 (n + ⌊log₂ λ⌋ + 1)` (`t_time_le`). With step 7 this is the upper row, with the constant 4 (`upper`); an instance with two nodes is admitted (`t_admits_twoPath`), so the claim is not about an empty class.

# Step 9 | The size term: the path with the agents at its ends
lean: MobilityMatters/Survey/Rendezvous/TreeDistanceLower.lean :: sync_close [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeDistanceLower.lean :: lb_trees_size [statement]

Now the lower bound. Put the two agents (labels 1 and 2) at the two ends of a path of `m + 2` nodes and start them together. Each agent moves at most one edge per round (`sync_close`), so they cannot be on one node before round `(m + 1)/2`. The time of any algorithm on this instance is therefore at least `(m + 1)/2`, while `n = m + 2`: the size term holds with `c = 2` (`lb_trees_size`).

# Step 10 | The label term: the two-node tree
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: k2PG
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: exists_same_code [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: apart [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: lb_trees_label [statement]

On the tree of two nodes, each with one port, an agent alone sees the same thing on both nodes, so its run is a function of its label only, and its position in round `t` is its start moved by the parity of the number of moves it has made (`solo`, `X`). Fix `K`. The `2^(K+1)` labels of `[2^(K+1), 2^(K+2))` have only `2^K` sequences of parities at rounds `1, …, K`, so two of them, `a` and `b`, share one (`exists_same_code`, by the pigeonhole principle). Put `a` and `b` on the two nodes and start them together: in every round up to `K` they are on different nodes (`apart`), so the time is at least `K + 1`, while `⌊log₂ min(a, b)⌋ + 1 = K + 2`. This is the label term, on instances of two nodes, with `c = 1` (`lb_trees_label`).

# Step 11 | Carrying the lower bounds to the model with delays
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: needsOmegaTimeT_D_parts [statement]
lean: MobilityMatters/Survey/Rendezvous/TreeLabelLower.lean :: lb_Dessmark2006Deterministic_labelled_trees_0 [open]

Steps 9 and 10 are proved in the model in which both agents start in round 0. A run with simultaneous starts is a run with delays (both wake at round 0), so an algorithm that meets under every delay meets with simultaneous starts, within no more time; the growth clauses therefore hold in the model with delays (`needsOmegaTimeT_D_parts`). The lower row is the pair of the two terms, and the optimality row is the upper row with the lower row (`obligation_optimal_time_labelled_trees`). The lower row is not vacuous: the algorithm of steps 1 to 8 meets on every admitted instance (`lb_Dessmark2006Deterministic_labelled_trees_0_solver`).

# Section routine
`TreeUpper.lean` is about 2000 lines. The steps above show the statements that carry the argument; the rest is routine: the bookkeeping of the stack and of the recorded addresses during the tour (`dfs_step`, `dfs_iter`, `seenT_sound`, `recorded`), the walk to the centre and the wait (`path_iter`, `wait_iter`, `solo_after`), the eccentricity computed from a list (`eccL`, `eccL_eq`, `mem_cands_iff`), and the translation between the agent and the engine's program (`t_step_walk`, `t_step_still`, `t_look_extra`, `t_timeBound`). The tree facts reused (the basic walk, non-backtracking addresses, distances in trees) come from `Survey/Exploration/TreeLog` and `TreePolylog`.

# Section not-formalised
* The survey's `Ω(n)` term is argued in the source on two stars of `n/2 − 1` leaves whose centres are joined, with the agents at the two centres: a bound that holds even when the agents start next to each other. The Lean proof uses the path with the agents at its two ends, where the bound comes from the distance alone. The generated statement only asks for some instances of growing size, so the path suffices; the stronger form of the source (distance 1) is not formalised.
* The memory: the survey records the memory of this variant as not known to be optimal (“memory is unbounded”); the algorithm here keeps its whole history in a register of unbounded size, and only boundedness over the runs of one instance is proved. No memory bound is claimed or formalised.

# Section caveats
* **The constant.** The upper row is an `O(·)`: the proof gives the constant 4, `time ≤ 4 (n + ⌊log₂ λ⌋ + 1)`; the exact count is `3n + 2⌊log₂ λ⌋ + 4` rounds after the later start.
* **What λ is.** `λ` is the smaller of the two labels (the model's `minLabel`), as in the source; labels are positive integers.
* **Meeting.** The agents must be on the same node in the same round; crossing on an edge does not count. A sleeping agent can be met on its start node, and the time is counted from the later start, as in the source.
* **History.** Until 12 November 2026 the generated model had no delay (every run started together) and the row was proved with the label phase in lockstep; the model now has the source's delay, and the proof above handles any delay ([the notes of 11–12 November 2026](../report-cheap-rows-2026-11-11.html), §12.3–12.5).

# Section differences
* The source's bound is stated as `O(n + log l)` with the label `l` of the smaller agent; the formal bound uses `⌊log₂ λ⌋ + 1`, the number of bits of `λ`, so that the term is positive for `λ = 1`.
* Section 5 of `TreeUpper.lean` (`code`, `code_differ`) is the label code of the earlier version with simultaneous starts; the delayed proof uses Extend-Labels (`ext`, `ext_differ`) and does not use `code`. The module docstring says so (corrected on 13 November 2026). The statements on this page are the current ones.
