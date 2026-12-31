title: Five oblivious robots explore a ring and stop; four do not
family: exploration-luminous
variant: ring-oblivious-fsync-stop
order: 1
nav: Five oblivious robots on a ring
summary: Under the fully synchronous scheduler, robots without lights that see only their own node and its two neighbours can explore a ring and stop with five robots that start on consecutive nodes [Datta2013Local], and no rule table for four robots or fewer explores the ring of eight nodes and stops. Both halves are proved in Lean over the survey's generated model; the lower bound is proved by a machine-checked case analysis on the ring of eight nodes, not by the source's argument.
---

# Row obligation_Datta2013Local_ring_oblivious_fsync_stop_0
role: main
label: Five robots suffice
theorem: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Some algorithm of the model uses at most five robots and at most one colour, is admitted on some ring, and on every ring the model has (every ring of at least three nodes) explores the ring and stops in every fully synchronous execution. `Claim` bounds no memory and no time (`Bound.finite`). The statement does not mention the start: the algorithm designates its own start on each ring, and that this start is the source's single block of five robots is proved separately (step 5).

# Row obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0
role: main
label: Four robots do not
theorem: MobilityMatters/Survey/ExplorationLuminous/Datta2013Lower.lean :: obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved
depends: obligation_Datta2013Local_ring_oblivious_fsync_stop_0 (nonvacuity)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Among the algorithms of the class `TowerlessStart` (on every ring that can hold the team, the designated start puts at most one robot on a node), none uses at most four robots and explores and stops on every ring of at least eight nodes. `QuestionOn` is the negation of a claim restricted to the instances with `8 ≤ size`. The generated statement takes the class of programs as a parameter; it is proved for the class that the generator's reviewed table names. The class is not empty of solvers: the five-robot algorithm above belongs to it (`programsMet_towerless`).

# Row obligation_optimal_agents_ring_oblivious_fsync_stop
role: main
label: Five robots are optimal
theorem: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerOptimal.lean :: obligation_optimal_agents_ring_oblivious_fsync_stop_proved
depends: obligation_Datta2013Local_ring_oblivious_fsync_stop_0 (uses), obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0 (uses)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Both halves at once: some algorithm with at most five robots explores every ring and stops (the colour bound is `Bound.finite` here, but every algorithm of this model has one colour), and the lower bound of the row above. The proof uses the same algorithm as the first row, and repeats the eight-line argument of the lower bound rather than importing that row's file.

# Row obligation_optimal_colours_ring_oblivious_fsync_stop
role: context
label: No light is optimal
anchor: caveats

The survey's optimality of the number of colours; discussed under the caveats.

# Section model
The model is the ring model of [Ooshita2022Ring] (`Papers/Ooshita2022Ring.lean`) on every ring of `n ≥ 3` nodes, restricted to algorithms of one colour. An algorithm fixes a team, a rule table and a start on every ring. The rule table reads only the robot's view, the robots on its node and on its two neighbours (visibility 1, with the number of robots on each node); it is the same in both orientations, since a robot has no chirality; and nothing else is stored, so the robots are oblivious and do not know `n`. The algorithm *solves* the ring of `n` nodes when every fully synchronous execution from its start visits every node and reaches, from some round on, configurations in which no robot is enabled. The model counts robots (`agents`) and colours; memory and time are not measured.

# Step 1 | What a robot sees, and what “explore and stop” means
lean: MobilityMatters/Papers/Ooshita2022Ring.lean :: View
lean: MobilityMatters/Papers/Ooshita2022Ring.lean :: WellDefined
lean: MobilityMatters/Papers/Ooshita2022Ring.lean :: ExploresTerminating
lean: MobilityMatters/Assemble/LuminousRing.lean :: TowerlessStart

A robot's view is the multiset of colours on the node it calls left, on its own node and on the node it calls right. With one colour, a view is three numbers `l(o)r`: the numbers of robots on the left neighbour, on the robot's own node, and on the right neighbour. A rule table maps a view to nothing (the robot is not enabled) or to a move: stay, left, right, or “either”, where the scheduler chooses the direction. A robot cannot tell left from right, so the table must give the mirrored move on the mirrored view (`WellDefined`). An execution explores and stops when every node is occupied at some round and, from some round on, no robot is enabled. A start is towerless when no node holds two robots; the class `TowerlessStart` asks it only on the rings that have at least as many nodes as robots.

# Step 2 | Algorithm 1 of the source, as a rule table
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: rule5
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: walker_wd

The algorithm is Algorithm 1 of [Datta2013Local] (Section 3.2), four rules on `l(o)r`, each read in both orientations:

* `0(1)1`: move towards the occupied neighbour;
* `2(1)2`: move to either side, as the scheduler chooses;
* `0(2)1`: a tower of two moves to the empty neighbour;
* `2(1)0`: a lone robot next to a tower moves onto the tower.

Every other view has no rule. The table reads the same in both orientations (`walker_wd`), so it is an algorithm of the model.

# Step 3 | The run from one block, on rings of at least six nodes
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: start5
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: trajP
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013BlockCast.lean :: stepS_castU [statement]
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: solves_big

The start is five robots on the nodes `0, 1, 2, 3, 4`. In round 1 the two end robots see `0(1)1` and move inwards: towers of two stand on nodes 1 and 3, a lone robot on node 2. In round 2 the towers see `0(2)1` and move outwards, to nodes 0 and 4, and the lone robot sees `2(1)2` and moves to node 3 or to node 1, as the scheduler chooses. The two choices are mirror images; take node 3. From then on the tower on node 0 is a landmark and never moves; the other tower walks away from it one node per round, with the lone robot one node behind it (the tower sees `1(2)0` and moves on; the robot sees `0(1)2` and follows). After `n − 3` rounds the walking tower is next to the landmark, the robot joins it in the next round, and the configuration, a tower of three next to a tower of two, has no enabled robot. Every node has been occupied on the way.

The proof computes these rounds on the line of integers, where the configurations are explicit (`trajP` for one choice, `trajM` for the other), and carries each round to the ring: as long as the robots span fewer than `n − 1` nodes, a round on the ring is the round on the line placed on the ring (`stepS_castU`), since each robot sees only its neighbours.

# Step 4 | The rings of three, four and five nodes
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: static4
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: datta5_solves
check: On each of the rings of three, four and five nodes, Lean's `decide` evaluates the rule table on the designated start and finds no enabled robot, and checks that the start occupies every node.

A ring of three or four nodes cannot hold five robots without a tower; there the algorithm designates a start that occupies every node and in which no robot is enabled (three robots on one node and one on each other node of the ring of three; two on one node and one on each other node of the ring of four). On the ring of five nodes the block occupies every node and every robot sees `1(1)1`, which has no rule. A start that occupies every node and in which no robot is enabled is an exploration that stops at once (`solves_static`). Together with step 3, the algorithm explores and stops on every ring of at least three nodes, in every fully synchronous execution (`datta5_solves`).

# Step 5 | The start is the source's: one block of five robots
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: datta5
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: datta5_block
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Block.lean :: datta5_towerless

The algorithm `datta5` has five robots, one colour, the rule table of step 2 and the start of steps 3 and 4. On every ring of at least five nodes robot `i` starts on node `i`: the start is the single block of the source, and it is towerless. So `datta5` belongs to the class `TowerlessStart` of the lower bound, and it is the solver that makes that bound non-vacuous (`programsMet_towerless`).

# Step 6 | One colour, visibility 1: a configuration is an occupancy
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: Tab.WD
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: next
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: Terminal

Now the lower bound. Robots of one colour that see their node and its two neighbours cannot tell two robots on one node apart, so a configuration is an occupancy (the number of robots on each node) and a rule table is a function of `(l, o, r)` with five values: no rule, stay, left, right, either. One fully synchronous round moves the robots of each node by the table; for “either” the scheduler picks one direction for the node. A configuration is terminal when no occupied node has a rule.

# Step 7 | A failing run of the occupancy model refutes the algorithm
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: FailsFrom
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: not_solves_of_failsFrom [statement]

A run *fails* when it never reaches a terminal configuration, or when some node is never occupied. Every run of the occupancy model is the image of a fully synchronous execution of the ring model with the same algorithm (the scheduler sends all robots of a node the same way), and a terminal occupancy is a configuration with no enabled robot. So a failing run from the occupancy of the start shows that the algorithm does not solve the ring (`not_solves_of_failsFrom`).

# Step 8 | The replay principle
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: RingSym.next_occ [statement]
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: neverTerm_loop [statement]

A rotation or a reflection of the ring commutes with a round, because the table is the same in both orientations (`RingSym.next_occ`). Hence if a run passes only through non-terminal configurations and comes back to a rotated or reflected copy of a configuration it has already had, the scheduler can repeat the same choices, moved by the symmetry, for ever: the run never terminates (`neverTerm_loop`). This is the fully synchronous form of Theorem 2.1 of the source, proved here.

# Step 9 | Failure certificates, and a checker proved sound
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: Cert
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerModel.lean :: check_sound [statement]

A certificate for a start is a decision tree over the rule table: a node of the tree asks for the value of the table on one view `(l, o, r)` and has one subtree for each possible value (left and right are impossible on a symmetric view `l = r`); a leaf is a run that fails whatever the rest of the table is, either a run that returns to a rotated or reflected copy of a configuration (step 8), or a run that reaches a terminal configuration with a node never occupied. The checker `check` follows a certificate on the ring of eight nodes, and it is proved sound: if it accepts a certificate for a start of at most four robots, then every well-defined table fails from that start (`check_sound`).

# Step 10 | The eighteen starts of the ring of eight nodes
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerData.lean :: certs_ok
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerData.lean :: table_complete
check: The kernel evaluates the checker on the 18 certificates (1382 leaves in all) and finds each one valid (`certs_ok`, by `decide`); it also checks that the table of 162 starts lists every towerless start of one to four robots on the ring of eight nodes, each with a canonical start and a symmetry that carries it there (`table_ok`, `table_complete`).

Up to rotation and reflection, the ring of eight nodes has 18 towerless starts of one to four robots (1, 4, 5 and 8 for one, two, three and four robots). A search outside Lean (`search/datta-lower/`) produced a certificate for each; the kernel checks them, so the search itself need not be trusted. The 162 towerless starts are the images of the 18 under the symmetries of the ring, and the image of a failing run is a failing run (`failsFrom_sym`).

# Step 11 | No algorithm of four robots or fewer explores the ring of eight nodes and stops
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerData.lean :: not_solves_eight

Let an algorithm have one colour, at most four robots and a towerless start. On the ring of eight nodes its start is one of the 162 starts of step 10, so every well-defined table, in particular its own, has a failing run from it, and by step 7 it does not explore that ring and stop.

# Step 12 | The rows
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013Lower.lean :: obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved [open]
lean: MobilityMatters/Survey/ExplorationLuminous/Datta2013LowerOptimal.lean :: obligation_optimal_agents_ring_oblivious_fsync_stop_proved [open]

The upper row is `datta5` with steps 3 to 5. For the lower row, an algorithm of the class with at most four robots that solved every ring of at least eight nodes would solve the ring of eight nodes, against step 11. The optimality row is the pair of the two.

# Section routine
The proof of step 3 computes each round explicitly, case by case over the five robots (`step0_line`, `step1_line_pos`, `walkP_line`, `arriveP_line` and their mirror images), and the translation between the line and the ring (`Datta2013BlockCast.lean`) is bookkeeping about integers modulo `n`. In the lower bound, the soundness of the checker (`runNT_sound`, `runTerm_sound`, `symN_sound`) and the encoding of configurations of the ring of eight nodes as numbers (`enc`, `oc`) are routine; `Datta2013LowerData.lean` is generated, 2917 lines of certificates.

# Section not-formalised
* The lower bound is proved on the ring of eight nodes only. The survey's statement is for every ring of more than seven nodes; the generated statement asks for one ring of at least eight nodes per algorithm, so the ring of eight suffices. The failure on each larger ring separately is not formalised (a search outside Lean finds no solver on the rings of nine and ten nodes either).
* The source's own proof of the lower bound (Theorem 3.2, a case analysis from one block) is not formalised; the proof here is a different one, by certificates.
* The survey's optimality of the number of colours (“no light”, row `obligation_optimal_colours_ring_oblivious_fsync_stop`) is booked **vacuous** in the tracker: its lower half holds only because the model allows one colour and nothing else, so it says nothing about lights.

# Section caveats
* **The start is the algorithm's, not the adversary's.** In the generated model the algorithm designates its start on each ring. The upper row therefore does not say by its type that the start is the source's block; that is the separate theorem `datta5_block` (step 5). For the lower row this makes the statement stronger than the source's: the algorithm may choose any towerless start, and the proof shows that every one fails.
* **Small rings.** The model asks for every ring of at least three nodes, and Algorithm 1 is the source's for `n ≥ 7` only (the source uses `n − 1` robots and another algorithm for `3 ≤ n ≤ 6`). On the rings of three and four nodes, which cannot hold five robots without a tower, the designated start occupies every node and nobody moves; on five and six nodes the same rules work from the block.
* **The scheduler.** The lower bound holds already against a scheduler that sends all robots of a node the same way; the model's scheduler may also split them.
* **Staying rules.** The model allows a rule that is enabled and stays; the source has none. This only gives an algorithm more options; the lower bound holds anyway.

# Section differences
* In the source's description of Algorithm 1, the configuration after round 2 is written `21020^{n−4}`; with the rules it is `2 0 0 1 2 0^{n−5}` (the landmark, two empty nodes, the lone robot, the walking tower), and the source's count of rounds to termination is one off against the execution formalised here (the walking tower arrives at round `n − 3`, the configuration is terminal from round `n − 2`). Neither affects the result.
* The source's Theorem 2.1, on which its lower bound rests, has a gap recorded in [the notes on the source](../report-datta2013-local-notes.html) (`proof/datta2013-local-notes.md`); the fully synchronous form needed here is proved (step 8).
