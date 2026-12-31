# `decontamination` — the goal of the family, and the state of its obligations

**Status: the family goal is stated once, in Lean; the model of every variant exists; the
five obligations of the family are STATED ONLY (the model settles none of them).  What
`Proofs.lean` proves is the *content* of the two lower bounds (the counting argument of
the decontamination) and the *non-vacuity* of the model (some algorithm does meet the
goal, and the smaller values of the team exist and fail).**

Family `decontamination` of the survey ("Network decontamination", model
`mobile-agents-on-graphs`, 3 variants, 5 obligations stated in `Claims.lean` — 3
results and 2 lower bounds — plus the 6 optimality claims the survey records, no open
question).  The data:
`../MobilityMatters/data/problems/decontamination.json`; the
obligations: `MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.decontamination`; the proofs:
`MobilityMatters/Survey/Decontamination/Proofs.lean`.

## 1. What is in Lean

The **goal of the family** is stated once, for the whole family, in
`MobilityMatters/Survey/Decontamination/Goal.lean`, on top of
`MobilityMatters.Common.Goals` (the temporal vocabulary) and
`MobilityMatters.Common.Round` (the Look–Compute–Move engine).  It reads the survey's
own specification, `Specs.Decontaminates` (tagged `-- problem: decontamination`), on the
states of a run: a **run** is one `State` per round, a state being the node of every
**agent** and the set of the **contaminated** nodes.

| variant | the goal in Lean | the specification it reads | sanity |
| --- | --- | --- | --- |
| `trees` | `Survey.Decontamination.TreesGoal` | `Specs.Decontaminates`, with a connected clean part | satisfiable (`trivial_treesGoal`), not vacuous (`stuck_not_treesGoal`) |
| `hypercube` | `Survey.Decontamination.HypercubeGoal` | the goal of `trees` plus `Monotone` (#194): `HypercubeGoal` implies `TreesGoal` (`hypercubeGoal_treesGoal`, Goal.lean:267) | satisfiable (`trivial_hypercubeGoal`), not vacuous (`stuck_not_hypercubeGoal`) |
| `unknown-monotone` | `Survey.Decontamination.UnknownMonotoneGoal` | `Specs.Decontaminates`, with a connected clean part and a **monotone** strategy | satisfiable (`trivial_unknownMonotoneGoal`), not vacuous (`stuck_not_unknownMonotoneGoal`), and *strictly* stronger than the goal of the family (`walk_not_unknownMonotoneGoal`) |

The pieces the goal is made of:

* `Goal` is the spec predicate read on a run, and `goal_iff` splits it into the three
  parts it really has: `InitiallyContaminated` (every node but those the agents stand
  on is contaminated), `Recontamination` (the contamination spreads along the paths of
  **unguarded** nodes) and `Clean` (at some round no node is contaminated);
* `CleanConnected` is the connectedness of the clean part that the survey's statement
  of the family requires ("the clean part must stay connected");
* `Monotone` is the extra requirement of the variant `unknown-monotone`: no clean node
  ever becomes contaminated again ([Ilcinkas2009Monotonicity], §1);
* `StartsAt` is the **home base** at which all the agents start; it is part of the
  setting of the family and a precondition of its results, not a part of the goal
  (`trivial_startsAt` for the trivial instance).

The **measures** of the family are `Survey.Decontamination.Agents` (the number of
agents of the team, the primary measure), `Survey.Decontamination.MoveCost` (the number
of **moves**, a move being the traversal of one edge by one agent) and
`Survey.Decontamination.DecontaminationTime` (the round at which the network is clean,
with `decontaminationTime_spec` and `decontaminationTime_le_iff`).

The **defaults** of the family are in the same file: `standardAssumptions` (the
assumptions of the standard variant `trees`, checked against the survey by
`standardAssumptions_eq`), `defaultAssumptions` (the level-0 value of every axis a
variant leaves out: `knowledge = unknown`, `timing = async`, `topology = arbitrary`),
`effectiveAssumptions` (the recorded assumptions together with the defaults, checked
by `unknown_monotone_defaults` and `standard_defaults`) and `ignoredAxes` (the axes
the family ignores: `count`, `ids`, `faults`, `communication`, `initial`,
`node-memory`, `node-ids`, `algorithm`).

## 2. The model of each variant

The model of each variant is the **assembled** model of the mobile agents on graphs
(`MobilityMatters.Assemble.GraphAgents`), built from the axes of the variant and from
the goal of the family (`Survey.Decontamination.Models.familyGoal`):

| variant | the model | the assumptions it carries |
| --- | --- | --- |
| `hypercube` | `Survey.Decontamination.Models.model_hypercube` | `Claims.decontamination.assumptions_hypercube` (`model_hypercube_assumptions`) |
| `unknown-monotone` | `Survey.Decontamination.Models.model_unknown_monotone` (hub task 96, 25 Nov 2026: `ids := .unique` with the dense labels `[0,k)` of `.team`, `timing := .sync`, `knowledge := .unknown`, so the goal reads `Goal ∧ CleanConnected ∧ Monotone`, monotone connected **node** clearing; `nodeMemory := .none`, the engine's boards being adversary-written and read-only, GA-wb, task 365; `initial` stays `arbitrary`, rows take `homeBase_unknown_monotone`; the pinned sibling `model_unknown_monotone_lb` is these axes with `nodeMemory := .whiteboard`, `axes_unknown_monotone_lb_eq_variant`, and counts time in epochs) | `Claims.decontamination.assumptions_unknown_monotone` (`model_unknown_monotone_assumptions`) |

In that model:

* an **instance** is a `GraphAgentInstance`: a port-labelled graph `G` on `n` nodes, the
  underlying simple graph `H`, the **team** of agents (`w.team`), the **initial
  configuration** the adversary chooses (`w.start`), the **labels** the adversary assigns
  to the agents, and the data the other families of the model need (the black hole, the
  good agents, the weights, the treasure);
* an **algorithm** is a **uniform program** `p` for the Look–Compute–Move engine of
  `Graphs/AgentsRound.lean` (`p.agents` agents, an internal state, a *Compute* function)
  together with an output channel;
* `M.agents alg = p.agents`, `M.size w = w.n`, `M.degree w = w.D`, `M.edges w = |E H|`,
  `M.bits alg w` is the memory of the program and `M.time alg w` is the number of rounds
  until the goal of the family holds, in the worst case over the executions the axes
  admit;
* the model **admits** an algorithm on the instances of its own team (`M.admits alg w` is
  `w.team = p.agents`), so a claim of the survey asks for one algorithm with a given
  team that works on every instance of that team;
* `M.Solves alg w` is `graphTask`: the program uses as many agents as the instance has,
  the instance is well formed for the axes (`InstanceOk`), the program is admissible,
  and **every** execution the axes allow decontaminates the network
  (`decontaminationRead`: the goal of the family, the connectedness of the clean part,
  and — in the variant `unknown-monotone` — the monotonicity of the strategy).

## 3. The status of each obligation

**PROVED** — the obligation is discharged over the model of its variant, and the discharge
is **not vacuous**: the smaller values of the measure exist (the team of the one-agent
algorithm is below the bound, on an instance the model admits to it), and some algorithm
does meet the goal.

**PROVED (WEAKENED)** — the obligation is discharged, but the bound proved is weaker than
the survey's.  No row of this family carries it.

**PROVED (VACUOUS)** — the obligation is discharged, but the proof is vacuous: the
hypothesis of the bound is unsatisfiable in the model, so the proof establishes nothing
about the survey's bound.  The theorems are named `..._vacuous`.

**NEGATION PROVED** — a survey claim is refuted **by a theorem of the library**, and the
refutation does **not** come from the shape of a model.

**STATED ONLY** — the obligation is stated in `Claims.decontamination` and is not
discharged.  A refutation that comes from the *shape* of a model is **not** a result about
the survey: the rows that record such a refutation stay `STATED ONLY`.

### The feature of the model that decides what can be proved

**The adversary may not freeze the team.**  The *timing* axis of every variant of the
family is `async`, and the *repair* of the assembler (the coordinator's UPDATE 6) reads
that value with the **shared ASYNC bridge** (`MobilityMatters/Common/Async.lean`): the
events Look, Compute and Move, the action computed from the agent's last snapshot, the
fairness of the adversary, and the order Look < Compute < Move.  The adversary is
therefore **fair**: it cannot keep the team frozen for ever, and the execution in which
nobody ever acts — the **quiet execution** of `Common/Round.lean` — is **not** admitted
by the model.  A lower bound proved from that execution is **not** a result, and the file
discharges none of the obligations that way.

### The content of the bounds, and the non-vacuity of the model

`Proofs.lean` establishes the **content** of the lower bounds of the family, as a fact
about the *semantics* of the decontamination, and it does not depend on the frozen
execution:

* `recontaminate_compl` — the contamination of the next round never reaches an occupied
  node;
* `recontaminate_supset` — an unguarded contaminated node is contaminated again;
* `goal_forces_cover` — **in a run whose agents never move, the network is clean only if
  the team covers every node of it** (the contamination then never shrinks);
* `goal_fails_of_no_cover` — the contrapositive.

The **non-vacuity** of the model is established on the two-node network (the path
`0 - 1`, which is also the hypercube `Q_1`):

* `idle_solves_path2` — **the team that starts on every node of the two-node network meets
  the goal** (the idle program never moves, so the network is clean from the start, the
  clean part is connected and the strategy is monotone).  The witness rests on the
  *program*, and not on the frozen execution;
* `idle_does_not_clean_path2` — the one-agent team does not clean that network;
* `one_agent_does_not_solve_path2` — **the model does not solve that network with the
  one-agent team**: the execution in which every agent acts in every round is **fair**,
  and it is therefore one of the executions the model admits (the asynchronous value of
  the *timing* axis is the shared ASYNC bridge, in which the adversary is fair; the
  frozen execution is ruled out by `Timing.frozen_not_admitted`, not this one);
* (retired) `model_unknown_monotone_admits_one_agent`, `model_unknown_monotone_admits_one_agent_fixed`
  and `familyAxes_unknown_monotone` were stated for the old anonymous asynchronous axes of
  `unknown-monotone` and were removed by hub task 96 (25 Nov 2026), when the variant got distinct
  identifiers, synchronous rounds and the knowledge `unknown`; `model_hypercube_admits_one_agent`
  was removed on 12 Nov 2026 with the model of `hypercube` (defect queue item 38).  The
  arithmetic `model_unknown_monotone_bound_two_nodes` (`n/log₂ n = 2`, team `1` on the two-node
  network) is kept; it is separate from the competitive guarantee.

### Why the model settles none of the five obligations

* the two **lower bounds** of the family are the **pathwidth** of the hypercube
  ([Flocchini2008Hypercubes]) and the **search number** `mcs(G, v₀)` of the unknown graph
  ([Ilcinkas2009Monotonicity], §1) — combinatorial quantities the model does not have.
  The counting argument of `Proofs.lean` would give the bound "at least `n` agents", but
  it needs the frozen execution, and the repaired assembler does not admit it: with a fair
  adversary the team cannot be kept still for ever, and the counting argument is a
  statement about the *idle program* (`goal_forces_cover`, `goal_fails_of_no_cover`,
  `idle_does_not_clean_path2`, `one_agent_does_not_solve_path2`), not about every
  algorithm;
* the three **results** of the papers are the `Claim`s of the family: a `Claim` asks for
  one algorithm that decontaminates *every* instance the model admits to it — the
  instances of its own team — and the model has no component for the **home base** at
  which the agents of the family start, nor for the **map** of the graph the variants
  `trees` and `hypercube` know, nor for the **optimum** the competitive ratio of the
  variant `unknown-monotone` is measured against.

### The obligations, one row each

| variant | the claim of the survey | the Lean obligation | the goal of the variant | status |
| --- | --- | --- | --- | --- |
| `trees` | Survey result [Barriere2002Capture] (role "best"): `\text{optimal}` agents. | `Claims.decontamination.obligation_Barriere2002Capture_trees_0` | `TreesGoal` | NOT STATED (hub task 195, coordinator ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): no model, knowledge=known (a map of the tree) is not given to programs (GA-map, GA-known-n; item 38); the old every-team form was false (#195 T3: one agent fails on K_{1,3}). Restate with planned task 366: ClaimTOn, team ≥ mcsNumber w.H (home w), goal TreesGoal. |
| `trees` | Survey optimality: the measure `agents` is tight (the optimal team size; the survey records no formula, so no proposition is stated). | -- | `TreesGoal` | STATED ONLY — no proposition in `Claims.lean`. FAITHFUL as text (#195): source Barriere2002Capture Thm 2 p.206 ("minimal"). |
| `trees` | Survey optimality: the measure `time` is unknown. | -- | `TreesGoal` | STATED ONLY — no proposition in `Claims.lean`. FAITHFUL as text (#195): no decontamination time is bounded in the source. |
| `hypercube` | Survey lower bound [Flocchini2008Hypercubes] on the measure `agents`: at least `\Omega(n/\sqrt{\log n})`; bottleneck: pathwidth; precondition: connected monotone strategies. | `Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0` | `HypercubeGoal` (with `Monotone` as a precondition) | PROVED (`HypercubeRows.obligation_lb_Flocchini2008Hypercubes_hypercube_0`) — hub task 6906, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_hypercube`, every program. Caveat: own proof by a vertex-boundary inequality; the source cites pathwidth and node search |
| `hypercube` | Survey result [Flocchini2008Hypercubes] (role "best"): `O(n/\sqrt{\log n})` agents, `O(n \log n)` moves. | `Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0` | `HypercubeGoal` | PROVED (`HypercubeRows.obligation_Flocchini2008Hypercubes_hypercube_0`) — hub task 6906, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_hypercube`. Caveat: fair SSYNC with atomic cycles, weaker than the source's asynchronous agents; own program, not Algorithm `Clean`; the exact team count of Lemma 4 is STATED ONLY |
| `hypercube` | Survey optimality: the measure `agents` is tight (`\Theta(n/\sqrt{\log n})`). | -- | `HypercubeGoal` | STATED ONLY — no proposition in `Claims.lean` |
| `hypercube` | Survey optimality: the measure `time` is unknown. | -- | `HypercubeGoal` | STATED ONLY — no proposition in `Claims.lean` |
| `unknown-monotone` | Survey lower bound [Ilcinkas2009Monotonicity] on the measure `agents`: at least `\Omega(n/\log n)\cdot\text{opt}`; bottleneck: unknown topology; preconditions: monotone connected strategies, holds even for synchronous agents. | `Claims.decontamination.obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0` | `UnknownMonotoneGoal` | NOT STATED (24 Oct, Needs audit: the generated `NeedsOmegaEach` dropped the factor `opt` and read the competitive ratio per instance, which is false -- a strategy written for one graph uses its optimum; the Framework's measure `agents` is one number per algorithm and cannot state a ratio to `opt`, so the record is text only in `Claims.lean`; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct").  Before: STATED ONLY — the bound is the **search number** `mcs(G, v₀)` of the unknown graph times a factor `n/log n`, and the model has neither the search number nor the factor.  The counting argument of `Proofs.lean` would give the stronger bound "at least `n` agents", but it rests on the frozen execution, which the repaired assembler does not admit.  The content of the argument and the non-vacuity of the model are proved (`idle_solves_path2`, `idle_does_not_clean_path2`, `one_agent_does_not_solve_path2`; the former `model_unknown_monotone_admits_one_agent` was retired by hub task 96).  **25 Nov 2026, hub task 96:** STATED ONLY in `Formalization.Previews.Decontamination` (E3, `obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0`, Theorem 2, the pinned synchronous node-search shape `NeedsTeamRatio` over `model_unknown_monotone_lb` with `searchNumber_lb` and `homeBase_lb`; unchanged); the generated Claims row stays text only; paper credit needs the adversarial ternary-tree construction, the node analogue of the log search-number estimate, and a source-semantics bridge (edge search, writable boards) |
| `unknown-monotone` | Survey result [Ilcinkas2009Monotonicity] (role "best"): `O(n/\log n)\cdot\text{opt}` agents; achievable even asynchronously. | -- (withdrawn: `RESULT_NOT_STATED`, `REMOVED_BY_DESIGN`) | `UnknownMonotoneGoal` | NOT STATED (hub task 96, coordinator ruling of 25 Nov 2026): Theorem 4 (p.11) uses asynchronous searchers, writable `O(n)`-bit whiteboards (§1.2) and the edge-search benchmark `mcs(G,v₀)`; the engine has no writable boards (GA-wb, task 365) and the variant's model is synchronous.  The former obligation `∃ A, ClaimT M (atLeast (A*(n/log₂ n)+A)) …` dropped `mcs(G,v₀)` and was false at the old model (anonymous agents from one home base in lockstep never separate).  Before: STATED ONLY |
| `unknown-monotone` | Survey optimality: the measure `agents` is tight (competitive ratio `\Theta(n/\log n)`). | -- | `UnknownMonotoneGoal` | REPORT ONLY — no proposition in `Claims.lean`: it combines Theorem 2 (synchronous lower bound) and Theorem 4 (asynchronous upper bound, NOT STATED); no tightness statement until both faithful bounds and the transfer exist (hub task 96) |
| `unknown-monotone` | Survey optimality: the measure `time` is unknown. | -- | `UnknownMonotoneGoal` | STATED ONLY — no proposition in `Claims.lean` (the source analyses moves, p.11, with no tightness conclusion) |

### The variant module `Variants/Decontamination/Hypercube.lean` (Flocchini2008Hypercubes): no obligation discharged, no bridge

The module proves combinatorial facts of the paper (Properties 1-3, Property 4 for `i >= 3`,
Lemma 1, the count of Lemma 3) and Theorem 2's no-recontamination half *conditional on
Lemma 2* (`VacatedSafe`); Theorem 1 (the `Omega(n/sqrt(log n))` lower bound) is `Theorem1Statement`,
STATED ONLY.  None of this discharges a row, and no bridge is built, because the two models
disagree:

* the paper's runs are arbitrary move sequences along edges from a **home base** with no
  algorithm, scheduler, visibility, cloning or synchrony; the generated model has a uniform
  program, the fair ASYNC bridge and an adversarial start (no home base);
* `hypercube` upper bound (`O(n/sqrt(log n))` agents, `O(n log n)` moves): needs Algorithm Clean,
  which the module does not model (Lemma 2, Theorem 2 "all nodes decontaminated", Lemmas 4, Theorem 3, 4 are NOT STATED);
* `hypercube` lower bound: needs Theorem 1 (pathwidth of `Q_d`, node search = pathwidth + 1), not proved,
  and the model has no "connected monotone" precondition on the hypercube variant;
* `trees` and `unknown-monotone` rows: the module does not concern them.

All five rows therefore stay STATED ONLY; the `PROVED (CONDITIONAL)` content (Theorem 2, second half) has no
counterpart obligation in `Claims.decontamination`.

## 4. The sanity of the goals, in Lean

The goal file proves that the goals are neither vacuous nor trivial:

* the **trivial instance** — the two-node path `0 - 1`, with one agent that guards the
  home base `0` and one that walks to the node `1` in the second round — meets all
  three variant goals (`trivial_goal`, `trivial_treesGoal`, `trivial_hypercubeGoal`,
  `trivial_unknownMonotoneGoal`); the network is clean from the second round on, in
  one move (`trivial_moveCost`), with two agents (`trivial_agents`);
* the **stuck run** — one agent, on the home base, for ever — never cleans the network
  (`stuck_not_clean`), so it meets none of the goals
  (`stuck_not_goal`, `stuck_not_treesGoal`, `stuck_not_hypercubeGoal`,
  `stuck_not_unknownMonotoneGoal`);
* the **walking run** — one agent walking the three-node path `1`, `0`, `1`, `2` — cleans
  the network (`walk_goal`) but recontaminates the node `1` on the way
  (`walk_not_monotone`): the monotone goal of the variant `unknown-monotone` is
  strictly stronger than the goal of the family
  (`walk_not_unknownMonotoneGoal`).

The file compiles with no `sorry`, and the theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

## 5. What is still missing from the model

* the **home base**: the agents of the family all start at one node, and the model has
  no component for it — the *initial* axis of the family is `arbitrary`, and the
  adversary chooses the start of every agent (`InstanceOk`, `InitialOk`).  The results of
  the family are stated for a *known* graph and a *home base*, and the model does not
  instantiate either.
* the **search number** `mcs(G, v₀)`, the smallest team that clears a *known* graph in a
  monotone connected way, which is the optimum the competitive ratio of the variant
  `unknown-monotone` is measured against ([Ilcinkas2009Monotonicity], §1): the survey's
  lower bound is `Ω(n/log n)·opt`, and the model has no `opt` to put in it — the
  generated obligation is the bound without the factor.
* the **moves**: the measure of the family is the number of moves (`MoveCost`), and the
  assembler has no measure for it: the `time` of the model is the number of *rounds*
  until the goal holds.

[Barriere2002Capture]: https://doi.org/10.1145/564870.564906
[Flocchini2008Hypercubes]: https://doi.org/10.1002/net.20240
[Ilcinkas2009Monotonicity]: https://doi.org/10.1007/s00446-009-0089-1

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `ClaimT`, `QuestionOnT` and a
per-instance `NeedsOmegaEach` on the team of the instance (`scripts/formalize.py`,
`decontamination_team_shape`). The sources choose how many agents start together at the home
base, so in the input model "`g` agents suffice" is the class *every team of at least `g`*
(the extra agents stay at the home base), and "`O(g)` agents" is
`∃ A, ClaimT M (Bound.atLeast (fun w => A * g w + A)) …`: [Flocchini2008Hypercubes]
(`A·n/√log n + A`), [Bar2026Monotone] Theorem 3 (`n`). The classes that need a quantity the
model does not have keep `Bound.finite` with a note: the search number of the tree
([Barriere2002Capture]) and the diameter `D` ([Bar2026Monotone] Theorems 4 and 5). The generator
dropped the factor `opt` of [Ilcinkas2009Monotonicity]'s `O(n/log n)·opt` (a note said so; the
row was withdrawn as NOT STATED by hub task 96, 25 Nov 2026). The lower bound of [Flocchini2008Hypercubes] (audited
`PER_INSTANCE_OK`) reads the team of each instance; the two lower bounds of [Bar2026Monotone]
(`K_{n/2,n/2}`, wheels) are the uniform `QuestionOnT` with the class `team ≤ g - 1` (the
per-instance form said that every smaller team fails on *every* graph, which the source does
not claim: its bounds are for `K_{n/2,n/2}` and for wheels). The knowledge `known` of the variants
`trees` and `hypercube` is still not given to the program (the old assembler's limitation,
`Assemble/GraphAgents.lean`, "the knowledge axis"). Every booked row keeps its status: the
placeholder row of `dynamic-monotone` (no model) stays VACUOUS; the five rows of §3 stay
STATED ONLY. The non-vacuity facts are kept for the fixed-team assembler
(until 12 Nov 2026 `Proofs.model_hypercube_admits_one_agent_fixed`, `..._bound_two_nodes_fixed`, removed with the model of `hypercube` (defect queue item 38), and the
`unknown_monotone` ones; the admission lemmas of `unknown_monotone` were retired by hub task 96,
25 Nov 2026, the arithmetic `..._bound_two_nodes(_fixed)` is kept) and restated over the
generated models (the `hypercube` ones were removed on 12 Nov 2026 with that variant's model).

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Bar2026Monotone_dynamic_monotone_0` | `dynamic-monotone` | The survey records decontamination [Bar2026Monotone] with $D+2(m-n+1)$ agents, $O(n^2)$ time. NOT STATED (hub task 194, coordinator 2b of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the team class D + 2(m-n+1) needs the footprint diameter (`DIAMETER_VARIANTS` is static-only) and the variant has no model; the old form asked for every team, stronger than the source and false (Thm 1). Restate with planned task 356: ClaimTOn team ≥ diam + 2(m+1-n), time O(n²), goal `DynNodesGoal`; Lemma 6 (time) is informal. |
| `obligation_Bar2026Monotone_dynamic_monotone_1` | `dynamic-monotone` | The survey records decontamination [Bar2026Monotone] with $D+m-n+1$ agents, $O(\delta(n+m))$ time. NOT STATED (hub task 194, ruling of 19 Nov 2026, F7; withdrawn): no model and no FTEA dynamics value; goal would be `DynAllGoal`; restate with planned task 356. Note: "Case (k<n)" in §4.1 p.11 is the cyclomatic number µ(G), not the team, and is not a hypothesis of the row. |
| `obligation_Bar2026Monotone_dynamic_monotone_2` | `dynamic-monotone` | The survey records decontamination [Bar2026Monotone] with $n$ agents, $O(\delta n^2)$ time. NOT STATED (hub task 194, ruling of 19 Nov 2026, F7; withdrawn): no model and no FTEA dynamics value; goal would be `DynAllGoal`; restate with planned task 356. |
| `obligation_lb_Bar2026Monotone_dynamic_monotone_0` | `dynamic-monotone` | PROVED (`DynamicMonotoneRows.obligation_lb_Bar2026Monotone_dynamic_monotone_0`) — hub task 7368, restated with the source's order of quantifiers and booked by the coordinator 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: Theorem 1 (p. 6) WITHOUT its condition that the graph has maximum degree n/2: for every n > 4 the complete graph K_n, ports and home fixed before the program, defeats every team of at most n-2 agents although missing edges come back within a bounded time. With the condition the theorem is false for n >= 10 when ports and home are fixed before the program (`DynamicMonotoneMany.not_lowerAt_halfDegree`); with ports or home chosen after the program it is open. The survey: lower bound on the measure `agents`, at least n-1, which names K_{n/2,n/2}; that graph is no witness for even n >= 8. Earlier: STATED ONLY, NOT FAITHFUL (hub task 194): the uniform `QuestionOnT (fun _ => True)` form is weaker than Thm 1 p.6 (a small failing instance satisfies it); per-n restatement on K_{n/2,n/2}, co-located start, team ≤ n−2, goal `DynAllGoal`, with planned task 356.; proof submitted 24 Dec 2026 (hub task 6907: `DynamicMonotoneModel.lb_Bar2026Monotone_0`, MobilityMatters/Survey/Decontamination/DynamicMonotoneWheel.lean, over the hand-written `model_dynamic_monotone`; independent automated review ok; accepted 24 Dec 2026, Lean e96873c3d; the generated uniform form only, through the 5-node wheel; NOT Theorem 1 and no evidence for it, which stays OPEN; not bound, so not booked); bound 24 Dec 2026 to `model_dynamic_monotone`, still not booked: the uniform generated form is not the source's theorem |
| `obligation_lb_Bar2026Monotone_dynamic_monotone_1` | `dynamic-monotone` | PROVED (`DynamicMonotoneRows.obligation_lb_Bar2026Monotone_dynamic_monotone_1`) — hub task 6907, restated for every `n > 4` and booked by the coordinator 24 Dec 2026. Caveat: for each n, no algorithm solves all n-node instances with a team of at most m-n+1; the failing instance is the n-node wheel from the hub, and its ports and schedule are chosen after the algorithm, while the source fixes the graph first and does not speak of ports. The survey: lower bound on the measure `agents`, at least m-n+2. Earlier: STATED ONLY, NOT FAITHFUL (hub task 194): uniform form; per-n restatement on the wheel with n−1 rim nodes, start at the hub, team ≤ n−1, goal `DynAllGoal` (check the rim edges are recurrent), with planned task 356.; proof submitted 24 Dec 2026 (hub task 6907: `DynamicMonotoneModel.lb_Bar2026Monotone_1`, MobilityMatters/Survey/Decontamination/DynamicMonotoneWheel.lean, over the hand-written `model_dynamic_monotone`; independent automated review ok; accepted 24 Dec 2026, Lean e96873c3d; the generated uniform form only, through the 5-node wheel; weaker than Theorem 2, which is proved for every n >= 4 as `barTheorem2` (ports chosen by the adversary); not bound, so not booked); bound 24 Dec 2026 to `model_dynamic_monotone`, still not booked: the uniform generated form is not the source's theorem |
| `open_dynamic_monotone_decontamination_0` | `dynamic-monotone` | How many co-located agents are necessary and sufficient to clean every 1-interval connected dynamic graph monotonically, as a function of $n$, $m$ and $D$? $D+2(m-n+1)$ suffice, and $n-1$ (on $K_{n/2,n/2}$) and $n$ (on wheels) can be necessary [Bar2026Monotone]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Barriere2002Capture_trees_0` | `trees` | NOT STATED — 19 Nov 2026, hub task 195 (`RESULT_NOT_STATED`; see the row of `trees` in the table of results). Before: STATED ONLY (12 Nov 2026, no model, item 38) |
| `obligation_Flocchini2008Hypercubes_hypercube_0` | `hypercube` | PROVED (`HypercubeRows.obligation_Flocchini2008Hypercubes_hypercube_0`) — hub task 6906, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_hypercube`. Caveat: fair SSYNC with atomic cycles, weaker than the source's asynchronous agents; own program, not Algorithm `Clean`; the exact team count of Lemma 4 is STATED ONLY |
| `obligation_lb_Flocchini2008Hypercubes_hypercube_0` | `hypercube` | PROVED (`HypercubeRows.obligation_lb_Flocchini2008Hypercubes_hypercube_0`) — hub task 6906, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_hypercube`, every program. Caveat: own proof by a vertex-boundary inequality; the source cites pathwidth and node search |

## Audit #194: `dynamic-monotone`, `hypercube` (19 Nov 2026)

| variant / row | source | Lean | status |
|---|---|---|---|
| hypercube goal | [Flocchini2008Hypercubes] p.169 | `HypercubeGoal` (Goal ∧ CleanConnected ∧ Monotone), `hypercubeGoal_treesGoal` | goal fixed (#194); not yet read by the model (goal selector, planned task 356) |
| hypercube row 0 | [Fl] Thm 3/4 p.172 | `obligation_Flocchini2008Hypercubes_hypercube_0` | FAITHFUL statement; model gaps for 356: dimensional ports, ideal time, family axes |
| hypercube lb_0 | [Fl] Thm 1 p.169 | `obligation_lb_Flocchini2008Hypercubes_hypercube_0` | FAITHFUL (program class kept: connected monotone search) |
| dynamic goals | [Bar2026Monotone] p.4, Def 5, Remark 5 | `DynNodesGoal`, `DynAllGoal` | defined, sanity facts PROVED on hand-built runs (#194); `DynCleanConnected` (footprint up to t) is a modelling choice from the survey's statement, not from [Bar] |
| dynamic rows 0-2, lb_0, lb_1 | [Bar] Thms 1-5 | see the table above | rows 0-2 NOT STATED; lower bounds NOT FAITHFUL (uniform form) until 356 |
| optimality / open | survey | none | text only (#347); optimality-agents note corrected in the survey batch |

Sources: [agents] and [time] are survey keys (Flocchini2008Hypercubes, Bar2026Monotone); the open question is the survey's own, sourced to [Bar2026Monotone].
Known gaps for planned task 356 (FU-194): positions may jump between non-adjacent nodes in `Run`/`DynRun` (no `Adj` constraint; also in the pre-existing `Goal`); `DynInitiallyContaminated` includes non-edges (harmless under `Recurrent`); the module docstring's PENDING list and the `ignoredAxes` doc are stale.

## Audit #195: `trees` (19 Nov 2026)

| row | source | Lean | status |
|---|---|---|---|
| goal | [Barriere2002Capture] §2 p.202 (edge search, clear links connected) | `TreesGoal` = Goal ∧ CleanConnected (Goal.lean:234) | FAITHFUL as the family's node reading (declared deviation: the source is edge search); no Monotone clause needed (Thm 1: optimum reached monotonically) |
| result 0 | Thm 1 p.202, Thm 2 p.206; homebase and cs(T)=min_x cs_x(T) §4 p.204 | `obligation_Barriere2002Capture_trees_0` | NOT STATED (no model, GA-map; every-team form false, T3) |
| optimality agents | Thm 2 p.206 | — | FAITHFUL (text) |
| optimality time | — | — | FAITHFUL (unknown: the source bounds no decontamination time) |

Notes:
- The follow-up target `team ≥ mcsNumber w.H (home w)` (SearchNumber.lean:60-67) uses the node number mcs_x; Barriere's cs_x = µ(x) (ω = 1, Lemmas 6-7 pp.204-205) is an edge number. They are not proved equal on trees; if mcsNumber > µ(x) the row is a weakening, so #366 must prove mcsNumber T x ≤ µ(x) or mark the row NOT FAITHFUL. Running the plan under fair SSYNC (A1) with only co-located views (E4) is also a #366 proof obligation.
- The source's homebase is chosen by the strategy (cs = min_x cs_x, §4 p.204); the engine's start is the instance's, hence cs_x at the given homebase (Thm 4 p.207: cs_x − cs ≤ 1).
- "computed in linear time" is the time to compute the strategy; the "decentralised version with a linear number of messages" runs on the tree's processors (§1.3 p.202), not on the agents. No survey-data correction (the abstract matches).
- Axes proposed for #366 (decided there with #96/#356): unique ids (E1), rooted start, local communication (or E4 visibility under none), count k-le-n, the `home w` selector. Engine findings cited: A1, E1, E4, GA-map, GA-known-n, inert termination axis.
- Sanity (goal level, accepted while there is no model): sanity_met / sanity_not_met on path2 and star4_one_agent_not_treesGoal, ownscratch/lane1/T195Sanity.lean (propext, Classical.choice, Quot.sound).
- Citation fixes vs the Step-1 contract: homebase is §4 p.204 (not p.203); Models.lean "none" is l.27 and l.34-36 (not l.24, l.30-32).
