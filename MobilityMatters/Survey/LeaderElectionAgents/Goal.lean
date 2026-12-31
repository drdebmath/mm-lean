module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/LeaderElectionAgents/Models.lean`.
-/

/-!
# Leader election by agents: the goal and the measures of the family

The survey's family `leader-election-agents` ("Leader election by agents", model
`mobile-agents-on-graphs`) asks for **leader election by mobile agents**: `n` agents
with **distinct identifiers** are placed on the **nodes** of an anonymous
**port-labelled** graph, they **talk only to the agents at their own node**, and they
must **elect exactly one leader** -- "the leader agent knows it is a leader and the
other agents know they are not leaders" ([Kshemkalyani2024AgentLE], Abstract; §1.2,
*Computing Model*).

This file gives the family its **goal**, its **measures** and its **defaults**, once.
The two **variants** of the family differ only in what the agents *know* about the
graph; the goal itself is the same in both of them, and it is the **spec predicate**
of the family, `MobilityMatters.Specs.ElectsLeader` (the one tagged
`-- problem: leader-election-agents`), which is *used* here and not restated.

The file is written on top of the layers every model shares:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary: `EventuallyForever`
  (the election holds for good from some round on), `Terminating` (the agents stop
  for good) and `FirstTime` (the round at which a property holds for the first time,
  which is the **time measure** of the family);
* `MobilityMatters.Common.Round` gives the Look--Compute--Move engine
  (`System`, `Algorithm`, `Execution`), in which a run of the agents is an
  `Execution`; the goal is read on such an execution below;
* `MobilityMatters.Common.Memory` gives the **memory measure**, `Common.bits`: the
  number of bits an agent needs for its internal state.

## The model

* the **graph** `G = (V, E)` is connected and undirected, with `n` nodes and `m`
  edges; the node `v` has the **ports** `1, …, deg v`, and "the two endpoints of an
  edge label it independently" ([Kshemkalyani2024AgentLE], §1.2);
* there are `n` **agents**, `Fin n`, each with a **distinct identifier** ("the agents
  have unique IDs in the range `[1, n^{O(1)}]`", [Kshemkalyani2024AgentLE], §1.2);
* the agents talk to the agents **at their own node** only (the `local` value of the
  `communication` axis, `Graphs.localReadable`);
* a **round** is synchronous: "in each round, each agent performs its operations
  synchronously with others and hence the time complexity can be measured in rounds"
  ([Kshemkalyani2024AgentLE], Abstract); an agent moves along one edge in a round and
  is never on an edge at the end of a round;
* the agents may start **rooted** (all on one node), **dispersed** (one on each node)
  or in a **general** configuration ([Kshemkalyani2024AgentLE], §1.2); the family does
  not fix the `initial` axis, and the survey's primer says which of the three is the
  interesting one: "if all agents start on one node the task is easy (the smallest ID
  wins), so the interesting case is when they start with one agent on each node (a
  dispersed start)".  That ease holds only when the start is **known** to be rooted:
  under the arbitrary start of `no-knowledge` the agents do not know `n`, so the agents on
  a node cannot tell that no agent is elsewhere (in `known-n-delta`, with `k = n` known, a
  rooted team can count `n` agents and recognise the rooted start).  [Kshemkalyani2024AgentLE] p.5 makes
  the same point for the dispersed start ("even in this initial configuration, the agent
  positioned at a node does not know this configuration"; audit of hub task 271, G3;
  wording corrected by the coordinator, 20 Nov 2026).  The toy `rootedExec` below is such a known-rooted run.

## The goal

The goal of the family is `Specs.ElectsLeader`: from some round on, **exactly one**
agent -- the **same** one -- is the leader, and every other agent knows that it is
not.  The file below gives it

* the name `Goal`, and one name per **variant** of the family (`GoalNoKnowledge`,
  `GoalKnownNDelta`), each of which *is* the spec predicate;
* a reading in the vocabulary of `Common.Goals` (`GoalForever`: the election holds
  for ever, with the same leader);
* the **terminating** reading `TerminatingGoal`: the election is settled and the
  agents stop for good, which is what the algorithms of the literature do
  ([Kshemkalyani2024AgentLE], §1.3: the winner "declares itself a global leader");
* a reading on an **execution** of the Look--Compute--Move engine
  (`ExecutionElectsLeader`).

## The measures

* the **time**: the number of rounds until the election is settled -- `ElectionTime`.
  The bounds of the family are on this measure: `O(m)` rounds
  ([Kshemkalyani2024AgentLE], Theorem 2), `O(n log² n)` rounds
  ([Kshemkalyani2025NearLinear]), `O(n)` rounds ([Chand2026MDS]) and
  `O(n log² n + D Δ log n)` rounds when `n` and `Δ` are known
  ([Kshemkalyani2026Leader]);
* the **memory**: the number of **bits per agent** -- `MemoryBits`.  The bounds are
  `O(n log n)` bits ([Kshemkalyani2024AgentLE], Theorem 2) and `O(log n)` bits
  ([Kshemkalyani2025NearLinear]; [Chand2026MDS]; [Kshemkalyani2026Leader]).  The
  identifier itself costs `⌈log₂ n⌉` bits -- `IdBits`.

`MemoryBits` (the bits of a state type, `Common.bits`) and `IdBits` (`clog2 k`) are the
**abstract** measures of this file.  The survey rows do **not** read them: they read the
graph-agent engine's counted memory, `clog2` of the used (state, data, entry) triples plus
the register bits (`Parts.instanceBits`, `Assemble/GraphAgents/Compose.lean`), plus the
identifier charge `labelCharge' (.powTeam 2) w = clog2 (team + labelBound)`
(`composeTSpace`, same file; `Assemble/GraphAgents/Core.lean`, `labelCharge'`).  By that
charge alone every algorithm of `model_no_knowledge` uses at least `clog2 n` bits (engine
finding E7; audit of hub task 271, G4).

## The variants, their assumptions, and their Lean components

The assumptions are the ones the survey records for each variant
(`data/problems/leader-election-agents.json`).  Every one of them is defined *once*,
in the layer it belongs to; this file only says which definition each of them is.

| variant | its assumptions (the survey's JSON) | the Lean component of each |
|---|---|---|
| `no-knowledge` (the standard variant) | `dynamics=static`, `direction=undirected`, `ids=unique`, `communication=local`, `timing=sync`; `knowledge` is not stated, so it is the level-0 value of the family's own `knowledge` axis, `none` | the goal `GoalNoKnowledge` (the spec predicate `Specs.ElectsLeader`); `Graphs.Static`, `Graphs.Undirected`, `Graphs.UniqueIds`, `Schedule.AgentSync`, `Graphs.NoFaults`, `Graphs.localReadable` (the `local` communication), `Problems.KnowsNothing` (the `knowledge=none` value); the assumptions of the variant: `NoKnowledgeAssumptions` |
| `known-n-delta` | the above, plus `knowledge=n-delta` | the goal `GoalKnownNDelta`; `Problems.KnowsNDelta` (the `knowledge=n-delta` value) in place of `Problems.KnowsNothing`; the assumptions of the variant: `KnownNDeltaAssumptions` |

### The axes the family ignores, and the values they take

The family ignores the axes `count`, `faults`, `node-memory`, `node-ids` and
`algorithm` (`data/problems/leader-election-agents.json`, `ignore_axes`).  They take
the values of the **standard setting** of the model `mobile-agents-on-graphs`
(`data/models/mobile-agents-on-graphs.json`, §"description"): "`k ≤ n` agents, no
faults, no node memory, anonymous nodes, and a deterministic algorithm".  Their Lean
components are `Graphs.AtMostNodes`, `Graphs.NoFaults`, `Graphs.NoWhiteboard`,
`Graphs.PortNumbering` and `Graphs.DeterministicStep`.

Two further axes are not recorded for either variant either, and take their level-0
values: `topology` = `arbitrary`, that is, any connected graph
(`Graphs.ArbitraryTopology`) -- the survey's statement is about "an anonymous
port-labelled graph with `n` nodes, `m` edges and maximum degree `Δ`" -- and
`initial` = `arbitrary` (`Graphs.ArbitraryStart`); the three starts of
[Kshemkalyani2024AgentLE], §1.2, are *rooted* (`Graphs.Rooted`), *dispersed*
(`Graphs.Dispersed`) and *general*.

### The models, and the audit of hub task 129 (17 Nov 2026)

* **`no-knowledge`** has a generated model, `Survey/LeaderElectionAgents/Models/NoKnowledge.lean`
  (`model_no_knowledge`, the graph-agent engine `Assemble/GraphAgents`).  Its goal is read by
  the family goal file `Assemble/GraphAgents/Assumptions/Family/LeaderElectionAgents/Goal.lean`.
* **`known-n-delta`** has **no model**, and its rows are **NOT STATED** (F0, APPROVAL #129): the
  graph-agent engine does not give `n` and `Δ` to the program (generator item 38), and the
  model's `M.degree` is the instance's degree **bound** `D`, not `Δ`.  Its result row
  `obligation_Kshemkalyani2026Leader_known_n_delta_0` is **withdrawn** through
  `RESULT_NOT_STATED` of `scripts/formalize.py` (hub task 271, coordinator ruling R6, Lean
  commit `eb497487`): a proposition over an arbitrary model with these assumptions would be
  decided by a junk model.  It is restated by the planned hub task 141.

The audit (APPROVAL #129) records:

| item | finding | status |
|---|---|---|
| D1, the time | the engine's `holdsAt` did not read the round, so the time (`leastTime`, the first round in which `holdsAt` holds) was `0` for every algorithm that solves | FIXED: `holdsAt e t` is `StableFrom` of the flags at `t` (the election holds from round `t` on, with one fixed leader); `read` is unchanged (`goal_iff_exists_stableFrom`) |
| D2, the degree | the programs are told the degree bound `D` of the instance, which the sources do not give; the rows `_0`-`_2` read only `n` and `m` ([Kshemkalyani2024AgentLE] §1.2: \"The agents neither know the topology of `G` nor the graph parameters\") | DECLARED DEVIATION: NOT FAITHFUL on this point; rows `_0`, `_1`, `_2` STATED ONLY |
| D3, the label space | the generated model has the provisional label space `.any` (unbounded labels, identifiers not counted); [Kshemkalyani2024AgentLE] §1.2: \"unique IDs in the range `[1, n^{O(1)}]`\" | APPLIED: the generator entry `labelSpace := .powTeam 2` is in `Models/NoKnowledge.lean` (only `c = 2` is formalised; audit of hub task 271, G1) |
| D4, the start | the axis `start = delay` is not read under synchronous rounds (every agent is active in every round, so the start is simultaneous, as in the source) | NOTE: no axis change |
| D5, the termination | the axis `termination = return_` is not read by the goal of the family, which asks for the election to hold for good, not for the agents to stop | NOTE: no axis change |

### The audit of hub task 271 (18 Nov 2026)

The source-contract audit of hub task 271 (contract approved with changes by the coordinator,
18 Nov 2026) compared the eight survey records of the two variants with the sources and the
generated declarations:

| record | Lean | verdict | status |
|---|---|---|---|
| R1 [Kshemkalyani2024AgentLE] Theorem 2, `O(m)` rounds, `O(n log n)` bits | `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` | FAITHFUL up to the declared deviations (degree bound `D`; stabilisation, not termination) | STATED ONLY |
| R2 [Kshemkalyani2025NearLinear] Theorem 1.1, `O(n log² n)` rounds, `O(log n)` bits | `obligation_Kshemkalyani2025NearLinear_no_knowledge_1` | FAITHFUL up to the same deviations | STATED ONLY |
| R3 [Chand2026MDS] `O(n)` rounds, `O(log n)` bits | `obligation_Chand2026MDS_no_knowledge_2` | FAITHFUL; remark-level in the source (Remark 4.5 with Lemma 4.3, p.10) | STATED ONLY |
| R4 no-knowledge, memory optimality "unknown" | no declaration | FAITHFUL; [Kshemkalyani2025NearLinear] p.2 calls `O(log n)` optimal by dispersion lower bounds (also §5 p.9; [Kshemkalyani2026Leader] Table 1 p.2, §3 p.4); engine finding E7 | no proposition |
| R5 no-knowledge, time optimality "unknown" | no declaration | status FAITHFUL; the survey note is corrected in the survey batch (no source proves a time lower bound for leader election by agents; [Kshemkalyani2025NearLinear] p.2, §5 p.9; [Kshemkalyani2026Leader] Table 1 p.2, §3 p.4) | no proposition |
| R6 [Kshemkalyani2026Leader] Theorem 1, `O(n log² n + DΔ log n)` rounds, `O(log n)` bits | `obligation_Kshemkalyani2026Leader_known_n_delta_0`, withdrawn | statement FAITHFUL; no model | NOT STATED (`RESULT_NOT_STATED`; planned task 141) |
| R7 known-n-delta, memory optimality "unknown" | no declaration | FAITHFUL | no proposition |
| R8 known-n-delta, time optimality "unknown" | no declaration | FAITHFUL (the no-knowledge bounds carry over) | no proposition |

The audit also records engine finding E6 (graph agents): the sources let an agent write into
the memory of a co-located agent before leaving ([Kshemkalyani2024AgentLE] §1.2,
[Kshemkalyani2025NearLinear] §2, [Kshemkalyani2026Leader] §2); the engine shows only the
writer's pre-compute light, which costs at most a constant factor in time.

**Not the model of the rows.**  The definitions `GoalKnownNDelta`, `KnownNDeltaAssumptions`,
`NoKnowledgeAssumptions` and the toy system below (`leaderSystem`, `localLeaderAlg`,
`rootedExec`) are readings on the abstract shared layers (`Common.Round`, `Graphs.*`); no
survey row reads them.  The rows of `no-knowledge` are stated over the generated
`model_no_knowledge`, and `known-n-delta` has no model (audit of hub task 129, ruling
follow-up; hub task 271, G2).

## A toy system

The file ends with a small Look--Compute--Move **system** for the agents of the family
-- `leaderSystem`: a node for the position, the **identifier** for the light, the
**view** of an agent (its node, its own identifier and the identifiers of the agents at
its node) and the node to move to for the action -- together with the **local leader**
algorithm of [Kshemkalyani2024AgentLE] (§1.3) and a **rooted execution** of it on the
two-node graph, in which the two agents elect the smaller identifier on the node they
share.  That execution is the trivial instance (a known-rooted start) on which the goal of the family is met.

## What is proved here

* the goal of each variant **is** the spec predicate of the family
  (`goalNoKnowledge_iff_spec`, `goalKnownNDelta_iff_spec`);
* the goal **is** the election holding for ever, with the same leader
  (`goal_iff_goalForever`), and the terminating reading implies it
  (`terminatingGoal_imp_goal`);
* the goal holds on an execution of the engine whose agents carry the leader flag
  (`executionElectsLeader_of_flag`);
* the **measures**: the election time is the least round from which the election
  holds with a fixed leader (`electionTime_spec`, `electionTime_min`,
  `electionTime_le_iff`), and the memory is the number of bits of the agent's state
  (`memoryBits_*`);
* **sanity**: the goal is met on the trivial instance (a known-rooted start) -- two agents on one node, the
  one with the smaller identifier the leader (`trivial_electsLeader`), and on the
  **rooted execution** of the toy system of the family, in which the two agents of
  `Common/Round.lean` elect the smaller identifier on the node they share
  (`rootedExec_electsLeader`) -- and it is **not** true of every run: the two agents of
  a dispersed start, each alone at its node, both claim the leadership
  (`dispersed_not_electsLeader`), and a run in which no agent claims the leadership
  fails as well (`silent_not_electsLeader`).  The general form of the first obstruction
  is `not_electsLeader_of_agreeing`, which is the symmetry argument of the survey's
  third idea: agents that all see the same thing all decide the same thing, and so
  they all claim the leadership at once.

[Kshemkalyani2024AgentLE]: https://arxiv.org/abs/2403.13716
[Kshemkalyani2025NearLinear]: https://doi.org/10.65109/BKZJ3357
[Kshemkalyani2026Leader]: https://doi.org/10.1016/j.tcs.2025.115578
[Chand2026MDS]: https://doi.org/10.1007/978-3-032-16632-6_3
-/

namespace MobilityMatters.Survey.LeaderElectionAgents

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs

variable {k : ℕ} {V : Type*}

/-! ## The run of a leader election -/

/-- A **run of a leader election**: in the round `t`, the agent `a` believes that it is
the leader.  This is the *output* of the agents: the survey's requirement is that
"the leader agent knows it is a leader and the other agents know they are not
leaders" ([Kshemkalyani2024AgentLE], Abstract). -/
abbrev LeaderRun (k : ℕ) := ℕ → Fin k → Prop

/-! ## The goal of the family, once -/

/-- **Leader election**: from some round on, exactly one agent -- the same one -- is the
leader, and every other agent knows that it is not.  This is the spec predicate of the
family, `MobilityMatters.Specs.ElectsLeader` (the one tagged
`-- problem: leader-election-agents`), read on a run; it is not a second copy of it. -/
def Goal {k : ℕ} (leader : LeaderRun k) : Prop :=
  ElectsLeader leader

/-- The goal of the variant `no-knowledge`: the agents elect exactly one leader, and
they know no graph parameter at all ([Kshemkalyani2024AgentLE], §1.2: "The agents
neither know the topology of `G` nor the graph parameters"). -/
def GoalNoKnowledge {k : ℕ} (leader : LeaderRun k) : Prop :=
  Goal leader

/-- The goal of the variant `known-n-delta`: the agents elect exactly one leader, and
they know `n` and `Δ` ([Kshemkalyani2026Leader]). -/
def GoalKnownNDelta {k : ℕ} (leader : LeaderRun k) : Prop :=
  Goal leader

/-- The goal of the family is the spec predicate of the family. -/
theorem goal_iff_spec {leader : LeaderRun k} : Goal leader ↔ ElectsLeader leader := Iff.rfl

/-- The goal of the variant `no-knowledge` is the spec predicate of the family. -/
theorem goalNoKnowledge_iff_spec {leader : LeaderRun k} :
    GoalNoKnowledge leader ↔ ElectsLeader leader := Iff.rfl

/-- The goal of the variant `known-n-delta` is the spec predicate of the family. -/
theorem goalKnownNDelta_iff_spec {leader : LeaderRun k} :
    GoalKnownNDelta leader ↔ ElectsLeader leader := Iff.rfl

/-! ## The goal in the vocabulary of `MobilityMatters.Common.Goals` -/

/-- The goal of the family, read in the temporal vocabulary of `Common.Goals`: the
election holds **for ever** from some round on, and it is the **same** agent that is
the leader in every one of those rounds.  The difference between this and "some round
has a unique leader" is the whole point of the requirement: the leader must not
change once it is known. -/
def GoalForever {k : ℕ} (leader : LeaderRun k) : Prop :=
  ∃ a, EventuallyForever (fun t => t) (fun t => ∀ b, leader t b ↔ b = a)

/-- The goal of the family **is** the election holding for ever with the same leader. -/
theorem goal_iff_goalForever {leader : LeaderRun k} :
    Goal leader ↔ GoalForever leader := by
  constructor
  · rintro ⟨T, a, h⟩
    exact ⟨a, ⟨T, fun t ht => h t ht⟩⟩
  · rintro ⟨a, ⟨T, h⟩⟩
    exact ⟨T, a, fun t ht => h t ht⟩

/-- **The terminating reading of the goal**: the agents elect exactly one leader and
then stop for good.  This is what the algorithms of the literature do: the winner
"declares itself a global leader" and the election is over ([Kshemkalyani2024AgentLE],
§1.3).  It is the goal of `Common.Goals` read on the run of the agents. -/
def TerminatingGoal {k : ℕ} (leader : LeaderRun k)
    (stopped : (Fin k → Prop) → Fin k → Prop) : Prop :=
  Goal leader ∧ Terminating leader stopped (fun _ => True)

/-- The terminating reading of the goal implies the goal of the family: the election is
settled, so exactly one agent is the leader and every other agent knows it is not. -/
theorem terminatingGoal_imp_goal {k : ℕ} {leader : LeaderRun k}
    {stopped : (Fin k → Prop) → Fin k → Prop} (h : TerminatingGoal leader stopped) :
    Goal leader :=
  h.1

/-! ## The goal on an execution of the Look--Compute–Move engine -/

/-- The **leader predicate of an execution** of the Look--Compute–Move engine: in the
round `t`, the agent `a` believes that it is the leader when its internal state says
so.  The internal state is the private memory of the agent, and the belief "I am the
leader" is part of it. -/
def ExecutionLeader {k : ℕ} {sys : System (Fin k)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (believes : S → Prop) : ℕ → Fin k → Prop :=
  fun t a => believes (e.conf t a).2

/-- The **goal of the family**, read on an execution of the Look--Compute–Move engine:
the agents of the execution elect exactly one leader. -/
def ExecutionElectsLeader {k : ℕ} {sys : System (Fin k)} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (believes : S → Prop) : Prop :=
  Goal (ExecutionLeader e believes)

/-- An execution whose agents carry the leader flag elects a leader: the agent `a`
holds the flag in every round, and no other agent does, so from the first round on
exactly one agent is the leader and every other agent knows it is not. -/
theorem executionElectsLeader_of_flag {k : ℕ} {sys : System (Fin k)} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (a : Fin k) (believes : S → Prop)
    (hflag : ∀ t b, believes ((e.conf t b).2) ↔ b = a) :
    ExecutionElectsLeader e believes := by
  refine ⟨0, a, fun t _ b => ?_⟩
  show believes ((e.conf t b).2) ↔ b = a
  exact hflag t b

/-! ## The measures of the family -/

/-- The goal gives a round from which the election holds for good. -/
theorem goal_stable {k : ℕ} {leader : LeaderRun k} (h : Goal leader) :
    ∃ T, ∃ a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a := by
  obtain ⟨T, a, ha⟩ := h
  exact ⟨T, a, fun t ht => ha t ht⟩

/-! ## The goal in a round (hub task 129, 17 Nov 2026)

The engine reads the time of a run as the first round in which the goal holds in that round
(`holdsAt`), so the goal must be read **in a round** (APPROVAL #129, D1; the convention of
APPROVAL #125: the goal holds at round `t` and from then on).

| source | Lean name | status |
|---|---|---|
| the election holds from round `t` on, with one fixed leader (APPROVAL #129, D1) | `StableFrom` | DEFINED |
| once stable, stable for good | `StableFrom.mono` | PROVED |
| the goal of the family is stability from some round | `goal_iff_exists_stableFrom` | PROVED |
| the election time is a round of stability | `stableFrom_electionTime` | PROVED |
-/

/-- **The election holds from round `t` on**: there is one agent `a` such that, in every round
`t' ≥ t`, exactly `a` believes it is the leader (APPROVAL #129, D1). -/
def StableFrom {k : ℕ} (leader : LeaderRun k) (t : ℕ) : Prop :=
  ∃ a, ∀ t' ≥ t, ∀ b, leader t' b ↔ b = a

/-- **Once stable, stable for good**: stability from round `t` is stability from every later
round. -/
theorem StableFrom.mono {leader : LeaderRun k} {t t' : ℕ} (h : StableFrom leader t)
    (htt' : t ≤ t') : StableFrom leader t' := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun s hs => ha s (le_trans htt' hs)⟩

/-- **The goal of the family is stability from some round** (APPROVAL #129, D1). -/
theorem goal_iff_exists_stableFrom {leader : LeaderRun k} :
    Goal leader ↔ ∃ t, StableFrom leader t :=
  Iff.rfl

/-- The **time** of the election: the first round from which the election holds for
good, with the **same** leader in every one of those rounds.  This is the `time`
measure of the family, in rounds ([Kshemkalyani2024AgentLE], §1.2: "The time
complexity is the number of rounds of operations until a solution"). -/
noncomputable abbrev ElectionTime {k : ℕ} (leader : LeaderRun k) (h : Goal leader) : ℕ :=
  Measures.firstTime (P := fun T => ∃ a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a)
    (c := fun t => t) (goal_stable h)

/-- From the election time on, the election holds, with the same leader in every
round. -/
theorem electionTime_spec {k : ℕ} {leader : LeaderRun k} {h : Goal leader} :
    ∃ a, ∀ t ≥ ElectionTime leader h, ∀ b, leader t b ↔ b = a :=
  Measures.firstTime_spec (P := fun T => ∃ a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a)
    (c := fun t => t) (h := goal_stable h)

/-- **The election time is a round of stability**: from the election time on, the election
holds with one fixed leader (`StableFrom`). -/
theorem stableFrom_electionTime {k : ℕ} {leader : LeaderRun k} {h : Goal leader} :
    StableFrom leader (ElectionTime leader h) :=
  electionTime_spec

/-- The election time is no later than any round from which the election holds with a
fixed leader. -/
theorem electionTime_min {k : ℕ} {leader : LeaderRun k} {h : Goal leader} {t : ℕ}
    (ht : ∃ a, ∀ t' ≥ t, ∀ b, leader t' b ↔ b = a) : ElectionTime leader h ≤ t :=
  Measures.firstTime_le (P := fun T => ∃ a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a)
    (c := fun t => t) (h := goal_stable h) ht

/-- The election time is the least round from which the election holds with a fixed
leader. -/
theorem electionTime_le_iff {k : ℕ} {leader : LeaderRun k} {h : Goal leader} (t : ℕ) :
    ElectionTime leader h ≤ t ↔
      ∃ s ≤ t, ∃ a, ∀ t' ≥ s, ∀ b, leader t' b ↔ b = a :=
  Measures.firstTime_le_iff (P := fun T => ∃ a, ∀ t ≥ T, ∀ b, leader t b ↔ b = a)
    (c := fun t => t) (h := goal_stable h) t

/-- **The leader is unique from the election time on**: there is exactly one agent that
is the leader in every round from the election time on. -/
theorem electionTime_unique_leader {k : ℕ} {leader : LeaderRun k} {h : Goal leader} :
    ∃! a : Fin k, ∀ t ≥ ElectionTime leader h, ∀ b, leader t b ↔ b = a := by
  obtain ⟨a, ha⟩ := electionTime_spec (leader := leader) (h := h)
  refine ⟨a, ha, ?_⟩
  intro b hb
  have h1 := ha (ElectionTime leader h) le_rfl a
  have h2 := hb (ElectionTime leader h) le_rfl a
  rw [h1] at h2
  exact (h2.mp rfl).symm

/-- The **memory** of an agent, in bits: the number of bits of its internal state.
This is the `memory` measure of the family ("bits per agent",
`data/problems/leader-election-agents.json`, `measures`). -/
abbrev MemoryBits {S : Type*} [Fintype S] : ℕ := Common.bits (S := S)

/-- An agent with a single state needs no memory at all. -/
theorem memoryBits_unit : MemoryBits (S := Unit) = 0 := Common.bits_unit

/-- An agent with `c` states needs `⌈log₂ c⌉` bits. -/
theorem memoryBits_fin (c : ℕ) : MemoryBits (S := Fin c) = Nat.clog 2 c := Common.bits_fin c

/-- **The shape of an `O(log n)` bound on the memory of the family**: an agent with at
most `2 ^ (c * log₂ n)` states needs at most `c * log₂ n` bits, and that is
`Problems.LogMemory c b n`.  This is the shape of the bounds of
[Kshemkalyani2025NearLinear], [Chand2026MDS] and [Kshemkalyani2026Leader]. -/
theorem memoryBits_le_of_logMemory {S : Type*} [Fintype S] (c n : ℕ)
    (h : Fintype.card S ≤ 2 ^ (c * Nat.log 2 n)) :
    Problems.LogMemory c (MemoryBits (S := S)) n := by
  unfold Problems.LogMemory
  simp only [MemoryBits]
  exact (Common.bits_le_iff (S := S) (k := c * Nat.log 2 n)).2 h

/-- The **identifier** of an agent, in bits: the number of bits that tell the `k`
agents of the team apart.  The agents of the model carry distinct identifiers
([Kshemkalyani2024AgentLE], §1.2), so the identifier alone costs `⌈log₂ k⌉` bits. -/
def IdBits (k : ℕ) : ℕ := Common.bits (S := Fin k)

/-- The identifier of an agent among `k` agents costs `⌈log₂ k⌉` bits. -/
theorem idBits_eq (k : ℕ) : IdBits k = Nat.clog 2 k := Common.bits_fin k

/-- The identifier of the agents of a team of `k` agents costs at most `k` bits. -/
theorem idBits_le_card (k : ℕ) : IdBits k ≤ k := by
  have h := Common.bits_le_card (S := Fin k)
  simpa [IdBits] using h

/-! ## The assumptions of the variants -/

/-- The **standard assumptions** of the family: the ones the survey's standard variant
`no-knowledge` records, together with the values of the axes the family ignores
(`k ≤ n` agents, no faults, a deterministic algorithm).  The agents know no graph
parameter, so the algorithm they run does not depend on any
([Kshemkalyani2024AgentLE], §1.2). -/
def NoKnowledgeAssumptions {k : ℕ} {V L : Type*} [Fintype V]
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k L) (Follows : ℕ → Fin k → Prop) {Prog : Type*}
    (alg : (ℕ × ℕ) → Prog) : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧ Graphs.NoFaults Follows ∧
    Graphs.AtMostNodes k (Fintype.card V) ∧ Problems.KnowsNothing alg

/-- The assumptions of the variant `known-n-delta`: the same, with an algorithm that
may depend on `n` and `Δ`, and with the promise that the bounds `N` and `D` it is
given are correct ([Kshemkalyani2026Leader]). -/
def KnownNDeltaAssumptions {k : ℕ} {V L : Type*} [Fintype V]
    (G : Graphs.TemporalGraph V) (σ : Schedule.RoundSchedule (Fin k))
    (id : Graphs.Labelling k L) (Follows : ℕ → Fin k → Prop) {Prog : Type*}
    (_alg : ℕ → ℕ → Prog) (N D : ℕ) [DecidableRel (G 0).Adj] : Prop :=
  Graphs.Static G ∧ Graphs.Undirected (Graphs.toDigraph (G 0)) ∧
    Schedule.AgentSync σ ∧ Graphs.UniqueIds id ∧ Graphs.NoFaults Follows ∧
    Graphs.AtMostNodes k (Fintype.card V) ∧ Problems.KnowsNDelta (G 0) N D

/-! ## Sanity: the goal can be met, and it is not true of every run -/

/-- The **trivial instance** of the family (a known-rooted start): two agents on the same node, and the one
with the smaller identifier is the leader from the first round on while the other one
knows that it is not.  This is the "rooted" start of the survey's primer: "if all
agents start on one node the task is easy (the smallest ID wins)". -/
def trivialLeader : LeaderRun 2 := fun _ a => a = 0

/-- The trivial instance elects a leader: agent `0` is the leader from the start, and
every other agent knows it is not. -/
theorem trivial_electsLeader : Goal trivialLeader := by
  refine ⟨0, 0, fun t _ b => ?_⟩
  rfl

/-- The trivial instance elects a leader, in the reading of the variant
`no-knowledge`. -/
theorem trivial_goalNoKnowledge : GoalNoKnowledge trivialLeader := trivial_electsLeader

/-- The trivial instance elects a leader, in the reading of the variant
`known-n-delta`. -/
theorem trivial_goalKnownNDelta : GoalKnownNDelta trivialLeader := trivial_electsLeader

/-- The trivial instance elects a leader for ever, with the same leader. -/
theorem trivial_goalForever : GoalForever trivialLeader := by
  refine ⟨0, ⟨0, fun t _ => ?_⟩⟩
  show ∀ b, trivialLeader t b ↔ b = 0
  simp [trivialLeader]

/-- The **dispersed start**: the two agents stand on two different nodes, each of them
alone, so each of them believes it is the (local) leader of its node.  Two leaders is
too many: the goal fails.  This is the survey's primer's "the interesting case". -/
def dispersedLeader : LeaderRun 2 := fun _ _ => True

/-- The dispersed start does not elect a leader: both agents claim the leadership, and
the goal requires exactly one leader. -/
theorem dispersed_not_electsLeader : ¬ Goal dispersedLeader := by
  rintro ⟨T, a, h⟩
  have h0 : (0 : Fin 2) = a := by simpa [dispersedLeader] using (h T le_rfl 0)
  have h1 : (1 : Fin 2) = a := by simpa [dispersedLeader] using (h T le_rfl 1)
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)

/-- A run in which **no** agent ever claims the leadership fails as well: the goal
asks for a leader, not only for the absence of two. -/
def silentLeader : LeaderRun 2 := fun _ _ => False

/-- No leader is elected in the silent run. -/
theorem silent_not_electsLeader : ¬ Goal silentLeader := by
  rintro ⟨T, a, h⟩
  have h0 := h T le_rfl a
  simp [silentLeader] at h0

/-- Two agents of a team of at least two agents are different. -/
private theorem exists_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    ∃ b : Fin k, b ≠ a := by
  refine Fintype.exists_ne_of_one_lt_card (a := a) ?_
  simp [Fintype.card_fin]
  omega

/-- **The symmetry obstruction**: if the agents all agree on who the leader is -- which
is what happens when they all see the same thing and run the same program -- then the
goal cannot hold: there is either no leader at all or more than one.  This is the
argument of the survey's third idea, and the reason why the model of the family gives
the agents **distinct identifiers**: "suppose the agents are identical and follow the
same deterministic program.  In round 1 they all see exactly the same thing, so they
all do the same thing ... if one of them ever decides 'I am the leader', all of them
decide it at the same moment". -/
theorem not_electsLeader_of_agreeing {k : ℕ} (hk : 2 ≤ k) {leader : LeaderRun k}
    (h : ∀ t a b, leader t a = leader t b) : ¬ Goal leader := by
  rintro ⟨T, a, ha⟩
  obtain ⟨b, hb⟩ := exists_ne_of_two_le hk a
  have hla : leader T a := (ha T le_rfl a).mpr rfl
  have hlb : leader T b := by
    have hEq : leader T b = leader T a := h T b a
    exact hEq ▸ hla
  exact hb ((ha T le_rfl b).mp hlb)

/-! ## The goal is not trivial -/

/-- The goal of the family is **not** true of every run. -/
theorem goal_not_trivial : ¬ (∀ leader : LeaderRun 2, Goal leader) :=
  fun h => dispersed_not_electsLeader (h dispersedLeader)

/-- The goal of the variant `no-knowledge` is **not** true of every run. -/
theorem goalNoKnowledge_not_trivial :
    ¬ (∀ leader : LeaderRun 2, GoalNoKnowledge leader) :=
  fun h => dispersed_not_electsLeader (h dispersedLeader)

/-- The goal of the variant `known-n-delta` is **not** true of every run. -/
theorem goalKnownNDelta_not_trivial :
    ¬ (∀ leader : LeaderRun 2, GoalKnownNDelta leader) :=
  fun h => dispersed_not_electsLeader (h dispersedLeader)

/-! ## A toy system: two agents on a two-node graph -/

/-- The **two-node graph**: `0` and `1` are joined by one edge. -/
def twoNodeGraph : SimpleGraph (Fin 2) := SimpleGraph.fromRel fun x y => x ≠ y

/-- The Look-Compute-Move **system of the agents of a leader election** on a graph `G`:
the position of an agent is a **node** of `G`; its **light** is its **identifier**,
the part of its memory that the agents at its own node read and the others do not;
its **view** is its node, its own identifier and the identifiers of the agents at its
node -- the `local` communication of the model
([Kshemkalyani2024AgentLE], §1.2: "An agent at a node can communicate with some (or
all) agents present at that node"); and its **action** is the node to move to, or to
stay put.  The **agent system** of the model is PENDING, in
`MobilityMatters/Graphs/AgentsRound.lean`; this one is the part of it the goal needs. -/
noncomputable def leaderSystem (G : SimpleGraph V) (k : ℕ) [DecidableEq V] :
    System (Fin k) where
  Pos := V
  Light := ℕ
  Snap := V × ℕ × List ℕ
  Act := Option V
  Adv := Unit
  look := fun _ c i =>
    ((c i).1, i.val, (List.finRange k).filterMap fun j =>
      if (c j).1 = (c i).1 then some (c j).2 else none)
  move := fun _ c i a => match a with
    | none => (c i).1
    | some v => if G.Adj (c i).1 v then v else (c i).1

/-- The **local leader** algorithm: an agent believes it is the leader of its node when
no agent at its node has a smaller identifier.  This is the first stage of the
algorithm of [Kshemkalyani2024AgentLE], §1.3: "the agents compete to become 'local
leader'".  Its internal state is the belief itself, so the memory of the family is
measured on it. -/
def localLeaderAlg (G : SimpleGraph V) (k : ℕ) [DecidableEq V] :
    Algorithm (leaderSystem G k) Bool where
  init := false
  initLight := (0 : ℕ)
  compute := fun _ (_v, myId, others) =>
    (others.all fun j => decide (myId ≤ j), myId, none)

/-- The configuration of the **rooted execution**: both agents stand on the node `0`
for ever, and the agent with the smaller identifier believes it is the leader.  This is
the trivial instance of the family: the "rooted" start of [Kshemkalyani2024AgentLE],
§1.2. -/
def rootedConf (_t : ℕ) : Configuration (leaderSystem twoNodeGraph 2) Bool :=
  fun a => (((0 : Fin 2), a.val), decide (a = 0))

/-- The **rooted execution**: a fully synchronous execution in which the two agents
start on the same node and never move.  The agent with the smaller identifier is the
leader of the node from the first round on, and the other one knows it is not. -/
def rootedExec : Execution (leaderSystem twoNodeGraph 2) (localLeaderAlg twoNodeGraph 2)
    where
  conf := rootedConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext a
    fin_cases a <;> simp [step, leaderSystem, localLeaderAlg, rootedConf, List.finRange]

/-- The rooted execution is fully synchronous: every agent acts in every round. -/
theorem rootedExec_isFSync :
    ExecUnder Schedule.IsFSync rootedExec := by
  simp [ExecUnder, rootedExec, Schedule.IsFSync]

/-- **The goal of the family is met on the trivial instance**: in the rooted
execution, agent `0` is the leader from the first round on and agent `1` knows that it
is not. -/
theorem rootedExec_electsLeader :
    ExecutionElectsLeader rootedExec (fun s => s = true) := by
  refine ⟨0, 0, fun t _ b => ?_⟩
  show (rootedConf t b).2 = true ↔ b = 0
  simp [rootedConf]

end MobilityMatters.Survey.LeaderElectionAgents
