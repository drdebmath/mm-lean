# Why two starts defeat gathering on the three-dimensional cube

Can identical robots gather when they cannot tell one robot from a tower? On the eight vertices of Q₃, the accepted Lean development exhibits two concrete starts for which every rule has an adversarial round-robin execution that never gathers. One uses nine robots with a hidden tower; the other uses three single robots on a path. These are impossibility results about the stated model, not new claims beyond the source.

## Source and the meaning of ungatherable

Serafino Cicerone, Alessia Di Fonso, Gabriele Di Stefano and Alfredo Navarra, [*Gathering in Vertex- and Edge-Transitive Graphs without Multiplicity Detection under Round Robin*](https://arxiv.org/abs/2511.08222v1), arXiv:2511.08222v1 (2025), define configurations and ungatherability in §3, printed and PDF page 4. Section 4, Theorem 1 (page 6), includes configurations with every vertex occupied; Corollary 1 (page 8) treats three-vertex paths under the stated symmetry conditions. Section 5.2 (page 9) applies these observations to hypercubes. The local PDF and the `Cicerone2025Gathering` reference entry were checked for these details.

A paper configuration records occupied vertices without multiplicities. Its definition calls a configuration gatherable if one algorithm succeeds for **all** robot placements corresponding to that occupancy; ungatherable therefore allows a failing placement to depend on the algorithm. In the formal path result a stronger, specifically scoped fact is proved: the *same* placement of three single robots defeats every rule, although the adversarial execution may depend on the rule. The full-cube proof likewise fixes a nine-robot placement. The source's success definition also requires remaining gathered; the executions here never even reach a gathered state.

| Paper idea | Lean declarations | Formal contribution here |
|---|---|---|
| Theorem 1: every vertex occupied | `w9`, `view_full`, `full_cube_unsolvable` | One nine-robot Q₃ placement defeats every rule |
| Hidden tower keeps occupancy full | `orbit_step`, `pos9_never` | A 72-round orbit, or a stationary run, never gathers |
| Corollary 1: a three-vertex path | `wP3`, `path3_start`, `path3_unsolvable` | One fixed Q₃ path with three robots defeats every rule |
| Path case analysis | `cert_ok`, `ok_sound`, `leaf_never`, `execLeaf` | A checked certificate supplies an actual never-gathering execution |

The excerpts below are extracted from the current Lean source. The accepted task 4 is recorded in `proof/hub-audit-2026-11-13.md` and accepting commit `59275544`.

## The model and the theorem's quantifiers

Robots are anonymous and oblivious: each activation applies the same rule to the current local view, without persistent memory. The view reports occupancy, capped at one, so a tower looks like a single robot. The scheduler activates one robot at a time in round-robin order. At each activation the adversary can choose a coordinate permutation for the robot's local frame; its origin is the robot's current vertex. A rule returns either stay or a local coordinate to flip. The executions in the proofs obey these constraints in `model_hypercube_rr`.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: full_cube_unsolvable
```

Read the conjunction in order: every algorithm admits the particular instance `w9`, every cube vertex is occupied at its start, and for every algorithm `Solves` fails on that instance. The proof constructs these three pieces using `⟨...⟩`; `full_cube_not_solved` supplies the substantive last piece. Failure to solve follows from an allowed execution that never gathers, not merely from a bad first move.

## The full cube: a tower that walks

The start places one robot on each vertex of the Gray cycle `000, 100, 110, 010, 011, 111, 101, 001`, plus a ninth robot at `000`. Consecutive vertices, including the last and first, differ in one coordinate. Every vertex is occupied, and the second robot at `000` is invisible to the observation model.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: view_full
```

Here `k` is any number of robots, `c` their positions, `hc` says every word is occupied, and `p` and `π` are the observer's position and frame. The conclusion says the no-multiplicity view is `Vfull` in every frame. The proof uses `funext` to compare views pointwise and obtains a robot at each framed vertex; capping the positive count at one gives the result.

If the rule stays on this view, all robots stay forever. If it chooses coordinate `j`, the adversary swaps `j` with the coordinate leading to the next Gray vertex. In activation order 0 through 8, the active robot leaves the tower for the next vertex, leaving one robot behind and creating the next tower. The view remains full. After eight nine-activation epochs, or 72 rounds, the labelled configuration repeats.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: orbit_step
```

The binder `i : Fin 72` ranges over the finite period. `Function.update` changes only the active robot, and the equality identifies the result with the next orbit state. `decide +kernel` checks all 72 cases in the kernel.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: pos9_never
```

For arbitrary rule `u` and time `t`, the conclusion denies `Gathered`. The proof splits on `u.move 3 Vfull`: `none` invokes the stationary run, and `some j` invokes the orbit. Both use the fact that the corresponding orbit state is not gathered. The execution construction then supplies the schedule and frames needed to turn this invariant into failure of `Solves`.

## The three-robot path: a checked case analysis

The second start has one robot at each of `100`, `000`, and `010`. The paper's Corollary 1 argues informally that a solving algorithm must generate a path again on its way to gathering, and that an indistinguishable initial path creates a loop. The Lean proof does not formalise that argument: it checks a finite certificate of adversarial executions instead.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: path3_unsolvable
```

Again the conjunction asserts admission for every rule, the `cubeOnPath3` shape, and failure of every rule on the fixed instance `wP3`. In the encoding, `s0 = ![1, 0, 2]` denotes those three vertices. Words are coded by numbers below eight; six coordinate permutations represent the frames. A view becomes a seven-bit occupancy pattern, and the rule's answer is stay or one of three coordinates.

The certificate tree asks for the rule's answer at a pattern. Each internal node covers all four possible answers. A leaf gives an activation order and a lasso: a finite prefix of frames followed by a nonempty cycle. The checker requires the cycle length to be a multiple of three, checks that the finite run does not gather, and checks that the cycle returns to its starting configuration. Repeating it preserves both the round-robin phase and the non-gathering behavior.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: cert_ok
```

This states that `ok` accepts `cert` with an empty list of assumed rule answers. The certificate was found by an offline search; that search is not a paper proof and is not trusted as the justification. `decide +kernel` checks this concrete acceptance in Lean's kernel, without `native_decide`.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: ok_sound
```

For any rule on patterns `R`, any tree `t`, and partial answers `P`, acceptance and `Consistent R P` yield an accepted leaf with answers still consistent with `R`. The proof follows the branch matching `R`'s actual answer, using the four possibilities. Thus the tree does not assume the algorithm makes whichever choices the adversary prefers.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: leaf_never
```

Given consistency and an accepted leaf, this theorem says the coded run's gathered test is false for **every** time `t`. Its argument extends the checked finite prefix and cycle using the return to the cycle start and the period aligned with the scheduler.

```lean-ref
MobilityMatters/Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean :: execLeaf
```

`execLeaf` turns the coded lasso into an `HExecution` for rule `u` and instance `wP3`. Its fields provide positions, the active robot, frames, initial state, legal active and idle steps, and the round-robin schedule. The proof relates coded views and moves to the model through `view_eq` and `hdest_mvE`. Finally `path3_not_solved` combines this execution with `ok_sound` and `leaf_never` to contradict a supposed solution.

## Limits of these results

These declarations cover Q₃, not all dimensions Qd. For the path they establish the displayed fixed placement; transferring it to every isomorphic P₃ by cube automorphisms is not formalised here. The nine-robot full-cube witness does not establish that eight single robots on all eight vertices are impossible to gather for every rule. The source's occupancy-based definition permits a different placement for each rule, so it must not be read as that stronger eight-robot statement. The certificate establishes the formal path result through its checked execution and soundness proofs, not by validating the paper's informal reasoning as written.
