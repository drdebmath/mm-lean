# Dispersion on dynamic graphs: the dynamics environment (11 Nov 2026)

Progress note of the fix-queue lane.  Saved as the work goes; a later section supersedes an
earlier one.

## 0. Task

The graph-agent engine (`Assemble/GraphAgents.lean`) is static: `graphAgentSystem` moves the agents
on the instance's fixed port graph, and the dynamic dispersion models (`model_dynamic`,
`model_dynamic_global`, `model_dynamic_ring`, all `1-interval`) are static.  Add an environment in
which an adversary chooses the present edges each round (a connected spanning subgraph of the
instance's graph: 1-interval connectivity), a move through an absent edge blocked; as a separate
builder (static families untouched), wired into the dynamic dispersion models by the generator;
then re-examine every dynamic dispersion row.

## 1. Inventory

* **The exploration family's dynamic ring** (`Assemble/DynamicRing*.lean`, 5000 lines) is a
  ring-only engine with its own `Algorithm`/`View`/`Config` types (ports `port0/port1`, mutual
  exclusion on ports, `lastBlocked` in the view, arbitration of competing requests).  It cannot run
  the dispersion programs (`GraphUniformProgram` on `AgentSnap` views), so it is **not reused as an
  engine**.  Its kernel `Assemble/DynamicGraph.lean` (`Request`, `move` against a snapshot,
  `deleteEdge`, `cycle_deleteEdge_connected`) is the model for the blocked move.
* **The graph-agent engine**: `Common.System` has a per-round adversary choice `Adv`; for the
  graph agents `Adv = AgentEnv V W X` (the whiteboards and an `extra`, `X = Unit`), and `move`
  ignores it.  A dynamic system can keep `Pos`, `Light`, `Snap`, `Act` (so every program runs on it
  unchanged) and differ in `Adv` (the round's graph) and `move` (blocked).
* **Rows on the dynamic models** (status before, `site/build_progress.family_rows`): restricted
  `Agarwalla2018DynamicRings_dynamic_ring_0`, `Mondal2025DkDDynamicRing_dynamic_ring_1`,
  `Mondal2025SimulatingChirality_dynamic_ring_2`, `optimal_memory_dynamic_ring`,
  `optimal_time_dynamic_ring` (PROVED (STATIC ENGINE), the tour walker), `Saxena2025PathConnected_dynamic_global_1`
  (PROVED (WEAKENED), the rotor); proved `lb_Kshemkalyani2020Dynamic_dynamic_global_0` (Ω(k), the
  static ring argument, rotor witness) and `lb_Mondal2025DkDDynamicRing_dynamic_ring_0` (Ω(n), tour
  walker witness); stated `lb_Kshemkalyani2020Dynamic_dynamic_{0,1}`, `optimal_{memory,time}_dynamic`
  (false in the static model: the rotor solves every static graph), the other dynamic-global rows.
* **Files reading the dynamic models**: `Survey/Dispersion/{UniformTime, TourWalkDynamicRing,
  UniformRotorRows, Proofs, UniformRotorUpper, RingTimeLowerGlobal, UniformRotorSolver}.lean`.

## 2. Design (built)

* `Assemble/GraphAgentsDynamic.lean`: `dynAgentSystem w p` reuses `Pos`, `Light`, `Snap`, `Act`
  and *Look* of `graphAgentSystem w p`; its `Adv` is `AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n))`
  (the whiteboards and the graph of the round), and its *Move* is the static one unless the action
  leaves through a port `q < degree v` whose edge is absent from the round's graph (`dynBlocked`):
  then the agent stays.  `RoundGraphsOk`: every round graph is a spanning subgraph of `H`;
  connected in every round (`1-interval`), temporally connected (`temporal`), `H` (`static`).
  `DynExecOk`, `dynTask`, `DynTimeBound`/`dynInstanceTime`, `dynUsedRegs`/`dynUsedMemory`/
  `dynInstanceBits`; models `assembleDyn`, `assembleUniformDyn`, `assembleTCountedDyn`.  The
  agents see their node only (the engine's view): they are not told which edges are present,
  nor that a move failed.
* `Assemble/GraphAgentsDynamicEmbed.lean`: `dyn_step_full` (with the graph `H` the dynamic round is
  the static round), `toDynRun` (a static run as a dynamic run), `solves_of_dyn`,
  `timeBound_of_dyn`, `instanceTime_le_dyn`, and the transfers `needsOmegaTimeT_dyn`,
  `needsOmegaTimeT_dyn_counted` (a time lower bound of the static uniform model holds in the
  dynamic one: a dynamic solver is a static solver, and its dynamic time is at least its static
  time).
* `generate_models.py`: a dispersion variant whose dynamics is not `static` gets
  `assembleTCountedDyn` (identifiers counted) or `assembleUniformDyn` (`dynamic-ring`, free label);
  the variant must be fault-free and not `bound-n` (checked).  Regenerated `Dispersion/Models.lean`:
  three models change (`dynamic`, `dynamic_global`, `dynamic_ring`), plus the import.

## 3. Rows

| row | before | now |
|---|---|---|
| `Agarwalla2018DynamicRings_dynamic_ring_0`, `Mondal2025DkDDynamicRing_dynamic_ring_1`, `Mondal2025SimulatingChirality_dynamic_ring_2`, `optimal_memory_dynamic_ring`, `optimal_time_dynamic_ring` | PROVED (STATIC ENGINE) | STATED ONLY: the tour walker is not a dynamic solver (a lone walker is blocked by the edge in front of it); [Agarwalla2018DynamicRings] needs visibility beyond the node, which the engine does not give ("without any visibility the problem is impossible"). The static proofs are kept as `…_static_engine` over `TourWalkDynamicRing.staticDR` |
| `lb_Mondal2025DkDDynamicRing_dynamic_ring_0` (Ω(n), `k = n`) | PROVED | PROVED (VACUOUS): re-proved over the dynamic model by the transfer (`…_vacuous`); no solver of the dynamic model is known |
| `lb_Kshemkalyani2020Dynamic_dynamic_global_0` (Ω(k)) | PROVED | PROVED (VACUOUS): the transfer (`RingTimeLowerGlobal.…_vacuous`); the rotor witness is gone (the engine reads `global` as `local`, and local communication cannot disperse on 1-interval connected graphs, [Kshemkalyani2020Dynamic] Thm 1) |
| `Saxena2025PathConnected_dynamic_global_1` | PROVED (WEAKENED) | STATED ONLY: the rotor is not shown to disperse on dynamic graphs; the static statement is kept as `UniformRotorUpper.…_rotor_static_engine` |
| `lb_Kshemkalyani2020Dynamic_dynamic_{0,1}`, `optimal_{memory,time}_dynamic` (`QuestionOnT`, team ≥ 5) | STATED ONLY, false in the static model (the rotor solved every static graph) | STATED ONLY, no longer refuted: the rotor is no longer a solver; [Kshemkalyani2020Dynamic] Thm 1 (local communication, even with 1-neighbourhood knowledge) gives the impossibility for robots that know more than the engine's agents (an engine program is simulated by a robot of the source that ignores what it sees, the footprint taken complete); not proved in Lean |

Not reused: the exploration family's dynamic-ring engine (§1).  Remaining model gaps of the
variants: visibility beyond the node (`dynamic-ring` sources), `global` communication (read as
`local`), the knowledge of the present edges at the node.

## 4. The capabilities the sources assume (11 Nov 2026, second batch)

Read with `pdftotext` from `../MobilityMatters/papers`; the survey records
(`data/problems/…/dispersion.json`, read only) in brackets.

| variant | sources | communication | visibility | senses the present incident edges | learns a failed move | other |
|---|---|---|---|---|---|---|
| `dynamic` (local) | [Kshemkalyani2020Dynamic] Thm 1 (impossible, `k ≥ 5`) | local (co-located) | 1-hop: "1-neighbourhood knowledge: a robot at `v` knows the full information about the robots in the neighbour nodes `N_r(v)` [of the round's graph]: which are occupied, the IDs, the counts" (§II) [survey: "Agents see the ports of the current round. 1-neighbourhood knowledge means an agent knows which neighbouring nodes are occupied and by whom"] | yes (the neighbours are those of `G_r`, and the ports of `v` are labelled `1..δ(v)`) | implicitly ("aware of the port of `u` it used to leave and the port of `v` it used to enter") | ports fixed per edge over the run (`δ(v)` the dynamic degree); the impossibility holds *even with* 1-neighbourhood knowledge, so the faithful model gives it |
| `dynamic-global` | [Kshemkalyani2020Dynamic] Thms 3–5 (`Θ(k)`, `Θ(log k)` bits); [Saxena2025PathConnected] (T-path connected); [Saxena2025Balanced] | global: "a robot is capable to communicate with any other robot in the graph, irrespective of their positions, in a round; they don't have the position information" | 1-hop (as above); [Saxena2025Balanced] §2: "1-hop visibility: an agent at `v` can also see all neighbours of `v`, including the IDs of agents at them … can determine `ρ(e_v, r)` [whether the edge is present] at the beginning of round `r`" | yes | yes ([Saxena2025Balanced]: "the agent also understands whether it had a successful or an unsuccessful move in the last round") | nodes anonymous; IDs in `[1, k]` |
| `dynamic-ring` | [Agarwalla2018DynamicRings]; [Mondal2025DkDDynamicRing]; [Mondal2025SimulatingChirality] | local (co-located; "detect the robot with least label among co-located") | full ring: the view `⟨CLOCKWISE, ANTICLOCKWISE, MULTIPLICITY, MISSING-EDGE⟩` with `k ≥ n/2`: which nodes are holes, singletons, multinodes, and the distance of the missing edge (§2.3); Mondal: `φ ≥ n/2`, weak global multiplicity detection | yes (the missing edge is in the view) | not needed (the missing edge is seen before moving) | **chirality**: Agarwalla's `VP-1-Interval-Chain` (Thm 2) and Mondal DkD assume it; without it Agarwalla covers rooted starts, odd `n`, `n = 4` only; Mondal2025SimulatingChirality removes it (`ℓ ≥ 3`, `O(ℓn)`) |

Consequences for the model:

* The capabilities change what a program sees, so they need a **view type** of their own: the
  `GraphUniformProgram` view (`GraphUniformView … ℕ ℕ`) has no room for neighbour occupancy, global
  packets or a ring view.  A program of the capability model is a new type; the uniform programs
  embed into it (ignoring the new fields).
* The static-to-dynamic transfer of the time lower bounds (`needsOmegaTimeT_dyn`) does **not**
  survive: a capability program (global communication) is not a static program.  The two lower
  bounds (`Ω(k)`, `Ω(n)`) must be re-proved in the capability engine by the distance argument
  (an agent moves at most one edge per round, whatever it sees).
* `dynamic-ring`: the survey's variant records no orientation; the engine's ring ports are
  unoriented (no chirality).  The rows citing Agarwalla's chiral algorithm are therefore stated
  without the chirality the source's proof uses (a model-fidelity finding for the variant).

## 5. The capability engine (built, 11 Nov 2026, second batch)

* `Assemble/GraphAgentsDynCap.lean`: `DynCaps` (`sensing`, `hop1`, `global`, `ring`, all default
  `false`); the view `CapView` (the uniform view `base`, the present ports `present`, the lights
  at the neighbours through present ports `nbr`, the packets of every agent `global`, the ring
  view `ring`: for `d = 1 … n-1` the weak multiplicity `min 2 count` of the `d`-th node along
  port `0` and whether the edge entering it is present); programs `CapProgram`
  (`CapProgram.ofUniform` embeds the uniform programs); `capSystem` (the round's graph is the
  adversary's choice, a move through an absent edge is blocked, `capMove`); runs `CapRun`,
  `CapAdmitted`, `CapExecOk` (as `DynExecOk`), `capTask`, `CapTimeBound`/`capTime`, `capBits`,
  `capLabelCharge` (the label counted unless the program is label-blind); the model
  `assembleCap caps counted axes goal`.  The synchronous run with every edge present
  (`capSyncRun`) is admitted (`capSyncRun_admitted`), and a round moves an agent at most one edge
  (`capSync_pos_succ`).  The static engine and the static families are untouched.
* `generate_models.py`: a reviewed table `DYN_CAPS` (variant → capabilities, with the source
  sentence); a dynamic dispersion variant without an entry, or whose `global` disagrees with the
  communication axis, stops the generator.  Generated:
  `model_dynamic = assembleCap { sensing := true, hop1 := true } true …`,
  `model_dynamic_global = assembleCap { sensing := true, hop1 := true, global := true } true …`,
  `model_dynamic_ring = assembleCap { sensing := true, ring := true } false …`.
  **Claims unchanged** (the generated `Claims.lean` is byte-identical); only these three models
  and the import of `Dispersion/Models.lean` change.
* `Survey/Dispersion/CapTimeLower.lean`: the locality argument in the capability engine
  (`capSync_pos_near`, `capSync_card_le`, `team_le_capTime`, `needsOmegaTimeT_cap`: one constant
  `c = 2` for every program, whatever it sees), and the rows
  `obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_vacuous` and
  `obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_vacuous` (moved here from
  `RingTimeLowerGlobal` and `TourWalkDynamicRing`; same names, still vacuous).

## 6. Plan for the solver of `dynamic-global` (step 3, not done)

Cheapest real solver: `dynamic-global` (the ring needs chirality, which the variant does not
record).  The program, stateless (`states = 1`, `dataStates = 1`, no register), memory = the
label only (`Θ(log k)` with the label counted, as the source):

1. **Decode** (a function of `v.global`, identical for every agent): a node is identified by the
   set of labels at it (labels unique): from the packet `p` of agent `a`, `L(p) = {own} ∪ here`.
   The occupied nodes are the distinct `L(p)`; `L ~ L'` (present edge) when some packet with
   `L(p) = L` has a port `q` with `present q` and the labels of `nbr q` equal `L'`; `L` is
   *frontier* when some packet has `present q` and `nbr q = ∅`.
2. **Choose** (`Classical.choose` on the decoded data, or the least path in a fixed order of
   label lists): if some `|L| ≥ 2`, a shortest sequence `L₀, …, L_m` with `|L₀| ≥ 2`,
   `L_i ~ L_{i+1}`, `L_m` frontier.  It exists: the round's graph is connected and some node is
   empty (`#occupied < k ≤ n`), so a shortest path in the round's graph from a multinode to an
   empty node has occupied inner nodes.
3. **Act**: the agent with the least label at `L_i` leaves through a present port whose `nbr`
   labels are `L_{i+1}` (for `i = m`, a present port with `nbr q = ∅`); the others stay.  When
   every `|L| = 1`, everyone stays.
4. **Proof obligations** (in this order, each a lemma of a new `Survey/Dispersion/DynGlobalSolver.lean`):
   (a) decoding is faithful: `L(p)` is the label set of the packet's node, `~` is adjacency in the
   round's graph between occupied nodes, frontier = adjacent to an empty node (from `capLook`,
   `portPresent`, `w.G` compatible with `H`, labels unique by `InstanceOk`);
   (b) the path exists (a graph lemma on `SimpleGraph.Connected`, shortest walk to the set of
   empty nodes);
   (c) one round of the shift: the moves are not blocked (the ports are present in the round's
   graph by `present`), the occupied set grows by `L_m`'s empty neighbour, no node is emptied;
   (d) dispersed ⇒ nobody moves (stability), so `DispersedFrom` holds from the first dispersed
   round on;
   (e) every admitted run disperses by round `k - 1` (FSYNC: `Timing.predicate .sync`; delay 0),
   so `CapTimeBound … (k - 1)`; `capTask` (no register: `BddAbove` trivial); `capBits ≤ clog₂ k`
   plus the label charge.
5. **Rows**: with the solver, `lb_Kshemkalyani2020Dynamic_dynamic_global_0` loses `_vacuous`
   (PROVED); `Kshemkalyani2020Dynamic_dynamic_global_*` upper rows (`O(k)` rounds, `Θ(log k)`
   bits) can be booked if their generated shapes match `k - 1` rounds and `clog₂ k` bits; then
   `optimal_time_dynamic_global` if both halves hold.  Estimated size: 800–1200 lines (the decoder
   faithfulness (a) is the bulk).
6. The `dynamic` rows (`lb_Kshemkalyani2020Dynamic_dynamic_{0,1}`, `optimal_*_dynamic`) are now
   about a model faithful to [Kshemkalyani2020Dynamic] Thm 1 (local communication, 1-hop
   visibility, sensing); the impossibility proof (an adversary that keeps a ring split so two
   co-located groups never separate) would be a separate item.

## 7. The solver of `dynamic-global`: progress (11 Nov 2026, third batch)

* (b) **the path** — done: `Survey/Dispersion/DynGlobalPath.lean`, `exists_shift_path` (in a
  connected graph, from an occupied node to an empty one: a list of distinct occupied nodes,
  consecutive ones adjacent, the last adjacent to an empty node; by cutting a path before its
  first empty node, `chain_prefix`).
* (a) **the program and the decoding** — done: `Survey/Dispersion/DynGlobalProgram.lean`
  (`program`: one state, one data state, no register, the light kept; `act` = shift along a
  `Valid` list chosen from the packets; `pktSet_pkt`, `inNodes_iff`, `edge_real`,
  `edge_of_port`, `frontier_real`, `frontier_of_port`, `phi_inj`, `phi_card`).
* (c), (d) **one round** — done: `Survey/Dispersion/DynGlobalRound.lean`: `round_stay`
  (dispersed agents stay: no valid list exists), `exists_valid` (not dispersed, `k ≤ n`, the
  round's graph connected: a valid list exists, from `exists_shift_path`), `mover_mid`,
  `mover_last`, `round_grow` (not dispersed: the occupied nodes grow strictly).
* (e) **the runs** — done: `Survey/Dispersion/DynGlobalSolver.lean`: in every admitted run
  (synchronous, `1-interval`, unique labels, `k ≤ n`: `VariantOk`) the lights never change
  (`light_const`), the occupied nodes grow until the agents are dispersed (`progress`), and the
  run is dispersed from round `k - 1` on (`dispersed_from`); `solves`, `timeBound`
  (`CapTimeBound … (k - 1)`), `capBits_eq_zero` (no memory besides the identifier, which the
  model charges `⌈log₂ k⌉` bits).
* **rows** — done: `Survey/Dispersion/DynGlobalRows.lean` (`Kshemkalyani2020Dynamic_dynamic_global_0`,
  `Saxena2025PathConnected_dynamic_global_1` (weakened: the generated claim is unconstrained and
  the graphs are `1-interval`), `Saxena2025Balanced_dynamic_global_2` (with `k ≤ n` balanced is
  plain dispersion), `lb_…_dynamic_global_0_nonvacuous`, `optimal_time_dynamic_global`);
  `Survey/Dispersion/DynGlobalMemory.lean` (`lb_Kshemkalyani2020Dynamic_dynamic_global_1`: a
  label-blind program keeps two co-located agents together, `sync_symmetric`, so every solver is
  charged `⌈log₂ k⌉` bits; `optimal_memory_dynamic_global`).  `CapTimeLower`'s `Ω(k)` theorem is
  renamed without `_vacuous`.
* **chirality on `dynamic-ring`** — done: `DynCaps.chiral`, `PortsChiral`, `CapInstanceOk` (the
  model's `admits`); `DYN_CAPS["dynamic-ring"]` gets `chiral` (the survey records chirality under
  `assumes` of [Agarwalla2018DynamicRings] and [Mondal2025DkDDynamicRing]); Claims unchanged;
  the `Ω(n)` row re-proved over the chiral model (`ringInst_chiral`).  Next for the ring: a solver
  with full visibility and chirality ([Agarwalla2018DynamicRings]'s `1-Interval-Chain`).

## 8. The variant `dynamic`: [Kshemkalyani2020Dynamic] Theorem 1 (11 Nov 2026, fourth batch)

* **The rows** `lb_Kshemkalyani2020Dynamic_dynamic_{0,1}`, `optimal_{memory,time}_dynamic` are all
  generated as `QuestionOnT M True (atLeast 5) finite finite finite`: no program meets the goal on
  every admitted instance with five agents or more (the source's `k ≥ 5`).
* **The source's proof is informal**: it calls the local views of two middle robots of a path
  identical (unique identifiers and memory make them differ), and it lets the adversary bring any
  configuration to its path "in one or few rounds" (the adversary cannot force moves).  A
  rigorous adversary (`Survey/Dispersion/DynLocalImpossible.lean`), on the complete footprint
  `K₆` with five agents on one node (`k6Inst`):
  * `|O| ≤ k - 2` occupied nodes: `gSmall` (a clique on `O`, one edge to an empty node `e`, the
    other empty nodes hung from `e`): the agents reach `e` only, at most `k - 1` nodes occupied
    after the round (`not_inj_small`);
  * `|O| = k - 1`: there are `k - 2 ≥ 3` nodes with one agent (`three_singletons`), `A, B, C`;
    `gShift A B C` (a clique on `O \ {B, C}`, the path `A – B – C – e`, the empty nodes hung from
    `e`) forces, if dispersed after the round, the agent of `B` to `C` (`forced`); `gShift C B A`
    forces it to `A`; the agent of `B` sees the same in both (`capLook_congr`: without global
    communication and ring visibility a view depends on the round's graph through the edges at
    the agent's node only), so one graph fails (`exists_bad_graph`).  The agents' 1-hop view in
    this model shows the neighbours' whole lights (memory included), more than the source's IDs and
    counts; the argument does not use what they see.
  * `advRun` (the adversary picks a failing graph each round) is admitted and never dispersed:
    `not_capTask`, `fails`, `impossible`, `no_solver`.
* **Booking (superseded, fifth batch)**: the four rows are now PROVED, each paired with `met`
  (`QuestionOnT.Met`, the non-vacuity rule of the shape; the coordinator's decision of 11 Nov 2026).
  Earlier: as instructed, the four rows were named `_vacuous` (no program solves
  `model_dynamic`, `no_solver`); the result is the impossibility itself (`impossible`).  Note: the
  framework's own non-vacuity witness for `QuestionOn` shapes, `QuestionOnT.Met`, holds (`met`: the
  program that stays meets the goal on `K₆` with five agents that start dispersed), so the rows
  would count under that rule if the coordinator prefers.

## 9. Plan for the solver of `dynamic-ring` (not done; 11 Nov 2026)

Rows it would decide (`model_dynamic_ring = assembleCap {sensing, ring, chiral} false`, the label
not counted): `Agarwalla2018DynamicRings_dynamic_ring_0` (`k = n`, memory `O(1)`, time `O(n)`),
`Mondal2025DkDDynamicRing_dynamic_ring_1` (every team, time `O(n)`),
`Mondal2025SimulatingChirality_dynamic_ring_2` (`k ≥ 3`, time `O(k n)`, weaker),
`optimal_memory_dynamic_ring`, `optimal_time_dynamic_ring` (with `CapTimeLower`'s `Ω(n)`), and the
non-vacuity of `lb_Mondal2025DkDDynamicRing_dynamic_ring_0`.

**The algorithm** ([Agarwalla2018DynamicRings] §4, `VP-1-Interval-Chain`), stateless: a *chain* is a
multinode, then singletons, then a hole, read clockwise (port `0`) or anticlockwise; *good* when no
edge of it is missing.  Singletons of a good chain move toward its hole, unless the chain is
anticlockwise and its multinode is also in a good clockwise chain; the least-labelled agent of a
multinode moves clockwise if the node is in two good chains, toward the hole if in one.  The holes
decrease by one each round (`k - 1` rounds at most, for every `k ≤ n`).

**Lemmas**, in this order (a new `Survey/Dispersion/DynRing*.lean` series):
1. *The ring*: from `InstanceOk` (topology `ring`: `H` connected and 2-regular), `compat`,
   `nbr_inj` and `PortsChiral`: every node has degree 2, `succ v := w.G.nbr v 0` and
   `pred v := w.G.nbr v 1` are inverse permutations, and `succ^[j] v` (`j < n`) lists every node
   once (connectedness: a proper `succ`-closed set would be cut off).  `ringWalk w v d =
   (succ^[d] v, 0)` under chirality.
2. *The view*: `ring` of `capLook` is, for `d = 0 … n - 2`, the weak multiplicity of `succ^[d+1] v`
   and the presence of the edge `succ^[d] v – succ^[d+1] v`; `present` gives the two edges at `v`
   (so the agent sees every edge).  Decode chains in the agent's own coordinates (positions
   `0 … n-1` clockwise from itself).
3. *Chains exist*: with a multinode and `k ≤ n` there is a hole; walking clockwise from a multinode
   to the first non-singleton, the last multinode before a hole starts a clockwise chain; likewise
   anticlockwise; the two chains are edge-disjoint, so one is good (the round's graph misses at
   most one cycle edge: connected spanning subgraph of a cycle).
4. *One round*: agents of different good chains do not interfere (chains of one direction are
   disjoint; a clockwise and an anticlockwise chain can share their hole, which then receives two
   agents: still filled); no node is emptied; at least one hole is filled.  Dispersed: nobody moves.
5. *Runs*: lights constant, holes decrease until no multinode, dispersed from round `k - 1`;
   `capBits = 0`; with `CapTimeLower.needsOmegaTimeT_cap` the optimality rows.

Estimated size: 1500–2500 lines; (1) and (2) (the cyclic order from `IsRing` and chirality) are the
bulk and are reusable for any ring variant of the capability engine.

## 10. The `dynamic-ring` solver: progress (11 Nov 2026, fifth batch)

* The four `dynamic` rows rebooked PROVED (each paired with `met`; tracker section of the fifth
  batch, with the two flaws of the source's argument).
* Lemma 1, **the ring** — done: `Survey/Dispersion/DynRingCycle.lean`.  Abstract: inverse maps
  `f`, `g` on a finite type whose connected graph only joins `x` to `f x` or `g x` have minimal
  period `card V` (`cycle_period`, via `iterate_cover`).  Instance (topology `ring`, `PortsChiral`):
  `degree_two`, `succ`/`pred` (ports `0`/`1`, `succ_eq`, `pred_eq`), `adj_iff`, `pred_succ`,
  `succ_pred`, `ringWalk_eq` (`ringWalk w v d = (succ^[d] v, 0)`), `period`, `iterate_n`,
  `iterate_inj`, `iterate_surj`, `one_missing` (a round's graph misses at most one ring edge).
* Design of lemmas 2–4 (refined): the chains are stated abstractly on `(V, f, g)` with counts
  `cnt` and edge predicate `Ed u` (the edge `u – f u` present): `Cw m d` (multinode `m`, singletons
  `f^[b] m`, hole `f^[d] m`), `Acw m d` (with `g`), `GoodCw`, `GoodAcw`.  Combinatorics: both kinds
  exist when a multinode exists (minimal pairs); a cw and an acw chain share no edge and no interior
  node (the first non-singleton anticlockwise of a node is unique); with at most one missing edge
  one chain is good.  The program evaluates the same predicates on the agent's relative data
  `(min 2 (cnt (succ^[d] x)), present (succ^[d] x – succ^[d+1] x))`, which the `ring` view and the
  port-1 `present` give for every `d < n`.
* Lemma 3, **the chains** — done: `Survey/Dispersion/DynRingChains.lean` (abstract `(V, f, g, W, Ed)`):
  `Cw`, `GoodCw`, `GoodAcw` (an anticlockwise chain is `Cw g`), `InCw`, `InAcw`; `transport`
  lemmas along a map of rings; `scan_unique`, `interior_disjoint`, `edge_disjoint`,
  `exists_chain`, `one_good`.
* Lemma 4, **the round** — done (abstract): `Survey/Dispersion/DynRingRound.lean`: the rule
  `dirOf`, the move `next`; `next_of_disp` (dispersed agents stay), `keep` (no occupied node is
  emptied), `fill` (with a multinode, a hole, and at most one missing edge, a hole is filled).
* Next: lemma 2, the program in the engine (`DynRingProgram.lean`): the agent builds the relative
  ring `Fin (ring.length + 1)` from its view, evaluates `dirOf`'s predicates there; transport along
  `j ↦ succ^[j] x` shows its action is `dirOf` of the global configuration.
* Lemma 2, **the program and its view** — done: `Survey/Dispersion/DynRingProgram.lean`: `program`
  (stateless; the relative ring `Fin (ring.length + 1)` with `rf`, `rg`, `rW`, `rE`; `relDir`,
  `act`), `ring_fst`, `ring_snd`, `present_one`, `rn_eq`, `φ_f`, `φ_g`, `rel_W`, `rE_iff`,
  `leastHere_iff`, `relDir_eq` (the agent's direction is `dirOf` of the whole configuration),
  `move_eq` (its engine move is `next`).
* Next: lemma 5, the runs and the rows (`DynRingRows.lean`).
* Lemma 5, **the runs and the rows** — done: `Survey/Dispersion/DynRingRows.lean`: `pos_succ`
  (a round of the run is `next`), `hmiss` (at most one missing edge, from `one_missing`),
  `stay_of_inj`, `occ_grow`, `dispersed_from` (round `k - 1`), `solves`, `capTime_le_team`,
  `capBits_eq_zero`; rows `Agarwalla2018DynamicRings_dynamic_ring_0`,
  `optimal_memory_dynamic_ring`, `optimal_time_dynamic_ring`,
  `lb_Mondal2025DkDDynamicRing_dynamic_ring_0_nonvacuous` (PROVED), and
  `Mondal2025DkDDynamicRing_dynamic_ring_1`, `Mondal2025SimulatingChirality_dynamic_ring_2`
  (PROVED (WEAKENED): full visibility resp. chirality beyond their sources).
  **The `dynamic-ring` solver is complete.**
