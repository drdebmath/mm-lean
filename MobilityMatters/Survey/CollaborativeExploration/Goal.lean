module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Specs.Graphs
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/CollaborativeExploration/Models.lean`.
-/

/-!
# Collaborative exploration: the goal and the measures of the family

The survey's family `collaborative-exploration` ("Collective exploration", model
`mobile-agents-on-graphs`) asks how much faster a **team** of `k` **agents** explores
than a single agent does.  A team of `k` agents starts at a node `s` -- the **root** --
of an unknown connected **graph** with `n` nodes; `D` is the largest distance from `s`,
the **depth**.  (In Lean, the generic `Model.diameter` of the composed models is
`graphDiameter`, the diameter of the graph, not the depth from the root; no row of the
variants `anonymous-n-agents`, `anonymous-small-team` and `connected` reads `D`, and
the rows that do are checked by their own audits, hub tasks 181-184.)  In synchronous
**rounds** every agent traverses at most one **edge**,
and the team must **visit every node**.  The agents are **distinguishable**, they share
what they learn when the variant says so (**global communication**), and they may write
on **whiteboards** at the nodes they occupy.

The family has **twelve variants** (the survey added `connected` on 2 Nov 2026) and
**one** axis of its own, the **team size**: `any` (any team; the survey speaks of
`k ≥ 2` agents, while the models read `Team.Any` as `1 ≤ k`,
`Assemble/GraphAgents/Assumptions/Family/Team/Any.lean`, so a single agent is
admitted), `k-eq-n` (exactly `k = n` agents) and `large` (`k ≥ D n^{1+ε}` agents).
The survey's axis `connectivity` (`free` or `connected`, [Mutzari2026Competitive]) is
recorded by every variant; only `free` is assembled.  The team size is *not* a goal:
it is the parameter the bounds of the family
are written in terms of.

This file gives the family its **goal**, its **measures**, and its **defaults**, once:

* the **goal** is the survey's own specification `MobilityMatters.Specs.TeamExploresBy`
  ("every node is visited by some agent by time `T`"), *reused* here and read on the run
  of the team; the two readings the literature uses are `Explores` (visit every node)
  and `ExploresWithReturn` (visit every node **and** come back to the root);
* the **measures** are the **time** (the number of rounds until every node has been
  visited; in the asynchronous variants, the total number of **moves**), the **memory**
  (bits per agent) and the **team size** `k`; the yardstick the family is measured
  against is the **competitive ratio** against the offline optimum `n/k + D`;
* the **defaults** are the assumptions of the **standard** variant `tree-global`, and
  the **axes the family ignores** are `count`, `ids`, `faults` and `initial`.

The **models** of the variants are not here: each one is generated, by
`scripts/generate_models.py`, in
`MobilityMatters/Survey/CollaborativeExploration/Models/<Variant>.lean`, composed by
`Assemble/GraphAgents/Compose.composeTSpace` from one value file per assumption
(`Assemble/GraphAgents/Assumptions/Model/…` and `…/Family/…`) and from the goal's
reading `Assemble/GraphAgents/Assumptions/Family/CollaborativeExploration/Goal.lean`,
which reads `Specs.TeamExploresBy` on the run of the agents.  The family's
`Models.lean` lists the variants that have **no** model, and why.

## The variants, their assumptions, and the conceptual definition of each

Every assumption of every variant is defined **once**, in the layer it belongs to; the
table below names the **conceptual** layer definition of each assumption of each
variant.  These are *not* what the generated models compose: the models compose the
value files of the graph-agent engine (for example
`Assemble/GraphAgents/Assumptions/Model/NodeIds/Anonymous.lean` for `node-ids =
anonymous` and `Assemble/GraphAgents/Assumptions/Family/Team/KEqN.lean` for `team =
k-eq-n`), listed in the `parts_<variant>` definition of each model file.  The goal is
the same in all twelve variants: `Explores` (or `ExploresWithReturn`).

| variant | its assumptions (the survey's JSON) | the conceptual definition of each |
|---|---|---|
| `tree-global` (**standard**) | dynamics = static; direction = undirected; node-ids = labelled; communication = global; timing = sync; topology = tree | dynamics: `Graphs.Static`; direction: `Graphs.Undirected`; node-ids: `Graphs.LabelledNodes`; communication: `Graphs.globalReadable`; timing: `Schedule.AgentSync`; topology: `Graphs.IsTreeTopology`; team: `Problems.TeamAny`; goal: `Specs.TeamExploresBy`, read as `Explores` |
| `tree-whiteboards` | dynamics = static; direction = undirected; node-ids = labelled; node-memory = whiteboard; timing = sync; topology = tree | as `tree-global`, with node-memory: `Graphs.Whiteboards` |
| `tree-silent` | dynamics = static; direction = undirected; node-ids = labelled; timing = sync; topology = tree (no communication: the level-0 value `none`) | as `tree-global`, with communication: `Graphs.silentView` |
| `tree-async-global` | dynamics = static; direction = undirected; node-ids = labelled; communication = global; topology = tree (no timing: the level-0 value `async`) | as `tree-global`, with timing: `Schedule.AgentAsync`; the time is then the number of **moves**, `MoveCount` |
| `tree-async-whiteboards` | dynamics = static; direction = undirected; node-ids = labelled; node-memory = whiteboard; topology = tree (no timing: `async`) | as `tree-async-global`, with node-memory: `Graphs.Whiteboards` |
| `tree-n-agents` | dynamics = static; direction = undirected; node-ids = labelled; communication = global; timing = sync; topology = tree; team = k-eq-n | as `tree-global`, with team: `Problems.TeamEqN` |
| `graphs-global` | dynamics = static; direction = undirected; node-ids = labelled; communication = global; timing = sync (no topology: the level-0 value `arbitrary`) | as `tree-global`, with topology: `Graphs.ArbitraryTopology` |
| `large-global` | dynamics = static; direction = undirected; node-ids = labelled; communication = global; timing = sync; team = large (no topology: `arbitrary`) | as `tree-global`, with topology: `Graphs.ArbitraryTopology` and team: `Problems.TeamLarge` |
| `large-local` | dynamics = static; direction = undirected; node-ids = labelled; communication = local; timing = sync; team = large (no topology: `arbitrary`) | as `large-global`, with communication: `Graphs.localReadable` |
| `anonymous-n-agents` | dynamics = static; direction = undirected; communication = local; timing = sync; team = k-eq-n (no node-ids: the level-0 value `anonymous`) | as `large-local`, with node-ids: `Graphs.PortNumbering` and team: `Problems.TeamEqN` |
| `anonymous-small-team` | dynamics = static; direction = undirected; communication = local; timing = sync (no team: the level-0 value `any`) | as `large-local`, with team: `Problems.TeamAny` |
| `connected` | dynamics = static; direction = undirected; node-ids = labelled; communication = global; timing = sync; connectivity = connected | **no model**: the assembler has no value `connected` for the axis `connectivity` (the team must induce a connected subgraph in every round, and the bound is competitive against the connected offline optimum of [Mutzari2026Competitive], §3; neither exists in the engine) |

The components live in the layers of `DESIGN.md`:
`Graphs.Static`, `Graphs.Undirected`, `Graphs.ArbitraryTopology` and
`Graphs.IsTreeTopology` in `MobilityMatters/Graphs/Dynamics.lean`;
`Graphs.LabelledNodes`, `Graphs.PortNumbering`, `Graphs.globalReadable`,
`Graphs.localReadable`, `Graphs.silentView` and `Graphs.Whiteboards` in
`MobilityMatters/Graphs/Agents.lean`; `Schedule.AgentSync` and `Schedule.AgentAsync`
in `MobilityMatters/Common/Schedule.lean`; `Problems.TeamAny`, `Problems.TeamEqN` and
`Problems.TeamLarge` in `MobilityMatters/Problems/Exploration.lean`; the goal
`Specs.TeamExploresBy` in `MobilityMatters/Specs/Graphs.lean`.

The **models** and the **engine** (updated 19 Nov 2026, hub task 180; this section
said PENDING before):

* the **model** of each variant, `model_<variant> : MobilityMatters.Formalization.Model`,
  is in `MobilityMatters/Survey/CollaborativeExploration/Models/<Variant>.lean`, for
  every variant except `tree-whiteboards`, `tree-async-whiteboards` (the engine's
  whiteboard is read-only for the agents) and `connected` (see the table above);
* the **agents' Look–Compute–Move system** -- positions on a graph, **ports**, the
  **view** of an agent and the communication model -- is
  `MobilityMatters/Graphs/AgentsRound.lean`, and the models compose it through
  `Assemble/GraphAgents/Compose.composeTSpace`; the goal below is stated on a run of
  positions, without the engine;
* the **asynchronous execution** is the engine's schedule axis `timing`; the
  asynchronous variants are assembled with it.

## The defaults of the family

The **standard variant** is `tree-global`, the one the survey marks `standard`:
a static undirected graph, **labelled** nodes, **global** communication, synchronous
rounds, a **tree**, and any team (`team = any`).  `standardAssumptions` below is that
list of assumption values, and it is checked against the generated
`Claims.collaborative_exploration.assumptions_tree_global`.

The **ignored axes** are the four axes of the model `mobile-agents-on-graphs` that the
family does not record: `count` (the number of agents is the family's own `team` axis),
`ids` (the agents are **distinguishable**, as the family's statement says), `faults`
(there are none) and `initial` (all the agents start at the **root**).  The values the
family's statement fixes them at are recorded in `fixedAssumptions`.

## The goal variants

The family has no `goal` axis of its own: the twelve variants ask for the same thing.
The literature phrases that thing in two ways, and the file below gives one Lean
definition for each.

| reading | Lean definition | where it comes from |
|---|---|---|
| the team visits every node | `Explores` | the survey's statement: "the team must **visit every node**"; the specification `Specs.TeamExploresBy` |
| the team visits every node and comes back to the root | `ExploresWithReturn` | "some papers also require all agents to return to `s`; the bounds coincide asymptotically"; [Fraigniaud2006Collective] collects the tree and returns to the root ([Cosson2023BFDN], §1: "a team of agents is tasked to collectively go through all the edges of an unknown tree as fast as possible and then return to the root") |

## The measures

* the **team size** `k`: `TeamSize`, the parameter of the family's `team` axis;
* the **time**: `ExplorationTime`, the number of rounds until every node has been
  visited -- the time of first success of `Common/Goals.lean`;
* the **cost** of the asynchronous variants: `MoveCount`, the total number of moves
  the team has made;
* the **memory**: `MemoryBits`, the bits an agent needs for a memory with `n` states,
  which is the general measure `MobilityMatters.Common.bits`;
* the **yardstick** of the family: `OfflineOptimum` and `CompetitiveRatio` -- the
  offline optimum is `n/k + D` rounds, and an algorithm is `CR(k)`-competitive when it
  finishes within `CR(k) · (n/k + D)` rounds.

The generated models do **not** read `MemoryBits`, `MoveCount` or `ExplorationTime`
(19 Nov 2026, hub task 180).  A model's **memory** is `Compose.Parts.instanceBits` (the
knowledge meaning's control bits of the memory contents the agents take, entry port
included, plus the register bits) plus the label charge `labelCharge'` of the variant's
label space; its **time** is `leastTime` of `Compose.Parts.TimeBound`, in rounds, the
first round at which `Specs.TeamExploresBy` holds.  The definitions of this file are the
survey's conceptual measures; that the asynchronous models do not read `MoveCount` is
for their audit (hub task 182).

## What is proved here

* the goal of the family **is** the exploration goal of `Common/Goals.lean`, read on the
  run of the team (`Explores_iff_exploration`), and **exploring with a return implies
  exploring** (`ExploresWithReturn.imp_explores`);
* the goal is read on the configurations of the Look–Compute–Move engine
  (`ExecutionExplores`), and the **trivial execution** of the toy system meets it;
* the **sanity** of the goal: it is met on the trivial instance -- the one-node graph,
  the team standing on it -- and it is *not* met by a team that never moves
  (`stuckRun_not_explores`), so the goal is neither vacuous nor trivially true;
* the **measures**: the exploration time is a round by which every node has been
  visited and is the least such round, the move count of a still team is `0`, and the
  memory measure is the general one of the shared layer;
* the **defaults**: the standard assumptions of the family agree with the generated
  ones, and they record nothing on the axes the family ignores.

[Fraigniaud2006Collective]: https://doi.org/10.1002/net.20127
[Cosson2023BFDN]: https://doi.org/10.4230/LIPIcs.DISC.2023.14
-/

namespace MobilityMatters.Survey.CollaborativeExploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Goals
open MobilityMatters.Specs

variable {V : Type*} {k : ℕ}

/-! ## The run of a team -/

/-- A **run of a team**: the node of every agent in every round.  The agents are
`Fin k` -- they are **distinguishable** -- and the nodes are `V`. -/
abbrev TeamRun (k : ℕ) (V : Type*) := ℕ → Fin k → V

/-! ## The goals of the family, one definition per reading -/

-- problem: collaborative-exploration
/-- **The goal of the family**: the team **visits every node** of the graph.  This is
the survey's specification `MobilityMatters.Specs.TeamExploresBy` with the round `T`
existentially quantified: "the team must **visit every node**". -/
def Explores (pos : TeamRun k V) : Prop :=
  ∃ T, TeamExploresBy pos T

-- problem: collaborative-exploration
/-- **The goal of the family, with a return to the root**: the team visits every node
*and* all the agents are back at the **root** `s`.  This is the model of collective
tree exploration of [Fraigniaud2006Collective]: "a team of agents is tasked to
collectively go through all the edges of an unknown tree as fast as possible and then
return to the root" ([Cosson2023BFDN], §1, "Problem setting").  On a tree, going
through all the edges and visiting all the nodes are the same thing, since every edge
of a tree separates it in two.

The survey adds that "some papers also require all agents to return to `s`; the bounds
coincide asymptotically". -/
def ExploresWithReturn (pos : TeamRun k V) (root : V) : Prop :=
  ∃ T, TeamExploresBy pos T ∧ ∀ a, pos T a = root

/-- **Exploring with a return implies exploring**: coming back to the root is extra
information about a completed exploration. -/
theorem ExploresWithReturn.imp_explores {pos : TeamRun k V} {root : V}
    (h : ExploresWithReturn pos root) : Explores pos := by
  obtain ⟨T, hT, -⟩ := h
  exact ⟨T, hT⟩

/-- The goal of the family **is** the exploration goal of `Common/Goals.lean`, read on
the run of the team: a node is visited when some agent stands on it. -/
theorem Explores_iff_exploration [Fintype V] (pos : TeamRun k V) :
    Explores pos ↔ Goals.Exploration pos (fun cfg v => ∃ a, cfg a = v) := by
  constructor
  · rintro ⟨T, hT⟩ v
    obtain ⟨t, ht, a, ha⟩ := hT v
    exact ⟨t, ⟨a, ha⟩⟩
  · intro h
    refine ⟨∑ v : V, Nat.find (h v), ?_⟩
    intro v
    have hle : Nat.find (h v) ≤ ∑ x : V, Nat.find (h x) := by
      have h1 : Nat.find (h v) ≤ Finset.univ.sum (fun x => Nat.find (h x)) := by
        exact Finset.single_le_sum (s := (Finset.univ : Finset V)) (f := fun x => Nat.find (h x))
          (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
      simpa using h1
    obtain ⟨a, ha⟩ := Nat.find_spec (h v)
    exact ⟨Nat.find (h v), hle, a, ha⟩

/-! ## The measures of the family -/

/-- The **team size**: the number `k` of agents of the team.  It is the parameter of
the family's **team size** axis, and the number the competitive ratio is written in
terms of. -/
def TeamSize (_pos : TeamRun k V) : ℕ := k

/-- The **time** measure of the family: the number of rounds until every node has been
visited.  It is the time of first success of `Common/Goals.lean`, read on the predicate
"every node has been visited by this round". -/
noncomputable abbrev ExplorationTime (pos : TeamRun k V) (h : Explores pos) : ℕ :=
  Measures.firstTime (P := fun T => TeamExploresBy pos T) (c := fun T => T) h

/-- In the round of the exploration time, every node has been visited. -/
theorem ExplorationTime_spec {pos : TeamRun k V} {h : Explores pos} :
    TeamExploresBy pos (ExplorationTime pos h) :=
  Measures.firstTime_spec (P := fun T => TeamExploresBy pos T) (c := fun T => T) (h := h)

/-- The exploration time is the *least* round by which every node has been visited. -/
theorem ExplorationTime_min {pos : TeamRun k V} {h : Explores pos} {t : ℕ}
    (ht : TeamExploresBy pos t) : ExplorationTime pos h ≤ t :=
  Measures.firstTime_le (P := fun T => TeamExploresBy pos T) (c := fun T => T) (h := h) ht

/-- The **cost** of the asynchronous variants: the number of **moves** the team has
made by round `T`, a move being the traversal of one edge by one agent.  The survey
measures the asynchronous variants by "the total number of moves" rather than by the
number of rounds. -/
noncomputable def MoveCount (pos : TeamRun k V) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, ∑ a : Fin k, if pos (t + 1) a = pos t a then 0 else 1

/-- The **memory** measure of the family: the number of bits of the persistent memory
of an agent.  It is the general measure `MobilityMatters.Common.bits` of the shared
layer: that many bits name the states of the agent's memory, and fewer do not
suffice. -/
abbrev MemoryBits (S : Type*) [Fintype S] : ℕ := Common.bits (S := S)

/-- **The bits of the memory are enough**: the states of the agent's memory are named
by `MemoryBits` bits. -/
theorem MemoryBits_le (S : Type*) [Fintype S] :
    Fintype.card S ≤ 2 ^ MemoryBits S :=
  (Common.bits_le_iff (S := S) (k := MemoryBits S)).mp le_rfl

/-- **Fewer bits do not suffice**: `k` bits name `2 ^ k` states, so the measure is at
most `k` exactly when there are at most `2 ^ k` states. -/
theorem MemoryBits_min {S : Type*} [Fintype S] {k : ℕ} (h : Fintype.card S ≤ 2 ^ k) :
    MemoryBits S ≤ k :=
  (Common.bits_le_iff (S := S) k).mpr h

/-- The **offline optimum**: the number of rounds an algorithm that knows the graph
would need, `n/k + D`: every one of the `n - 1` nodes other than the root must be
entered for the first time by some agent, and in one round `k` agents enter at most `k`
nodes, so at least `(n-1)/k` rounds are needed; and some agent must reach the deepest
node, which is `D` edges from the root ([Cosson2023BFDN], §1; the survey's statement:
"the offline optimum is `Θ(n/k + D)`"). -/
def OfflineOptimum (n k D : ℕ) : ℕ := n / max k 1 + D

/-- With at least one agent, the offline optimum is `n/k + D`. -/
theorem offlineOptimum_of_one_le {n k D : ℕ} (hk : 1 ≤ k) :
    OfflineOptimum n k D = n / k + D := by
  have hmax : max k 1 = k := Nat.max_eq_left (by omega)
  simp [OfflineOptimum, hmax]

/-- The offline optimum grows with the number of nodes. -/
theorem offlineOptimum_mono_n {n n' k D : ℕ} (h : n ≤ n') :
    OfflineOptimum n k D ≤ OfflineOptimum n' k D := by
  unfold OfflineOptimum
  have hdiv : n / max k 1 ≤ n' / max k 1 := Nat.div_le_div_right h
  omega

/-- The offline optimum grows with the depth. -/
theorem offlineOptimum_mono_D {n k D D' : ℕ} (h : D ≤ D') :
    OfflineOptimum n k D ≤ OfflineOptimum n k D' := by
  unfold OfflineOptimum
  omega

/-- An algorithm is **`CR(k)`-competitive** on an instance when it finishes within
`CR · (n/k + D)` rounds: the survey's yardstick, "an algorithm that explores every
tree in `CR(k)·(n/k+D)` rounds is called `CR(k)`-competitive". -/
def CompetitiveRatio (cr t n k D : ℕ) : Prop :=
  t ≤ cr * OfflineOptimum n k D

/-- A larger competitive ratio is a weaker requirement. -/
theorem CompetitiveRatio.mono {cr cr' t n k D : ℕ} (h : cr ≤ cr')
    (hc : CompetitiveRatio cr t n k D) : CompetitiveRatio cr' t n k D := by
  unfold CompetitiveRatio at *
  calc t ≤ cr * OfflineOptimum n k D := hc
    _ ≤ cr' * OfflineOptimum n k D := Nat.mul_le_mul_right _ h

/-! ## The defaults of the family -/

/-- The **standard variant** of the family: `tree-global`, the one the survey marks
`standard` -- the trees with complete communication. -/
def standardVariant : String := "tree-global"

/-- The **default assumptions** of the family: the assumptions of the standard variant,
together with the family's own **team size** axis at its level-0 value `any`. -/
def standardAssumptions : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"),
    ("dynamics", "static"), ("node-ids", "labelled"), ("team", "any"), ("timing", "sync"),
    ("topology", "tree")]

/-- The **axes the family ignores**: the four axes of the model
`mobile-agents-on-graphs` that the family does not record.  The number of agents is
the family's own `team` axis; the agents are distinguishable; there are no faults; and
they all start at the root. -/
def ignoredAxes : List String := ["count", "ids", "faults", "initial"]

/-- The assumptions that the family's **statement** fixes on the axes the family
ignores: the agents are **distinguishable** (`ids = unique`), there are **no faults**
(`faults = none`), and they all **start at the root** (`initial = rooted`). -/
def fixedAssumptions : Assumptions :=
  [("faults", "none"), ("ids", "unique"), ("initial", "rooted")]

/-- The default assumptions of the family record the team size at its level-0 value
`any` (the survey's "any number `k ≥ 2` of agents"; the generated models read
`Team.Any` as `1 ≤ k`, see the module docstring). -/
theorem standardAssumptions_team_any : ("team", "any") ∈ standardAssumptions := by
  simp [standardAssumptions]

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem standardAssumptions_no_ignored_axis :
    ∀ p ∈ standardAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp only [standardAssumptions, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ignoredAxes]

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look–Compute–Move engine:
the first component of their state.  The goal of the family is a statement about such a
position function.

This read of the engine is the one the other families use as well
(`Survey.Dispersion.trajectory`, `Survey.GatheringGraphs.positions`); it belongs to the
engine, and will move to `MobilityMatters/Common/Round.lean` (PENDING) with the rest
of it. -/
def ExecutionPositions {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- An execution of the engine meets the goal of the family when the team visits
every node of the graph. -/
def ExecutionExplores {sys : Common.System (Fin k)} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.Execution sys alg) : Prop :=
  Explores (ExecutionPositions e)

/-! ## The trivial instance -/

/-- A **toy system** for the sanity lemmas: `k` agents on the one-node graph.  An
agent's view is empty and its action is "stay", so the agents never move. -/
def trivialSystem (k : ℕ) : Common.System (Fin k) where
  Pos := Fin 1
  Light := Unit
  Snap := Unit
  Act := Unit
  Adv := Unit
  look := fun _ _ _ => ()
  move := fun _ c i _ => (c i).1

/-- The **toy algorithm**: the agents do nothing, in every round. -/
def trivialAlg (k : ℕ) : Common.Algorithm (trivialSystem k) Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), ())

/-- The **trivial execution**: in every round every agent is activated and stands on
the only node of the one-node graph. -/
def trivialExec (k : ℕ) : Common.Execution (trivialSystem k) (trivialAlg k) where
  conf := fun _ _ => (((0 : Fin 1), ()), ())
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [Common.step, trivialSystem, trivialAlg, Set.mem_univ]

/-- The trivial execution is fully synchronous: every agent acts in every round. -/
theorem trivialExec_isFSync (k : ℕ) :
    Common.ExecUnder MobilityMatters.Schedule.IsFSync (trivialExec k) := by
  simp [Common.ExecUnder, trivialExec, MobilityMatters.Schedule.IsFSync]

/-- The **run** of the trivial execution: the positions of the agents. -/
def trivialRun (k : ℕ) : TeamRun k (Fin 1) := ExecutionPositions (trivialExec k)

/-- In the trivial run every agent stands on the only node of the one-node graph. -/
theorem trivialRun_pos (k : ℕ) (t : ℕ) (a : Fin k) : trivialRun k t a = (0 : Fin 1) := rfl

/-- In the trivial execution every agent stands on the only node of the one-node
graph. -/
theorem trivialExec_pos (k : ℕ) (t : ℕ) (a : Fin k) :
    ExecutionPositions (trivialExec k) t a = (0 : Fin 1) := rfl

/-! ## Sanity: the goal is satisfiable, and it is not trivial -/

/-- On the one-node graph the team has visited the only node by round `0`. -/
theorem trivial_exploresBy0 {k : ℕ} (hk : 1 ≤ k) : TeamExploresBy (trivialRun k) 0 := by
  intro v
  have hv : v = 0 := Fin.ext (by omega)
  subst hv
  exact ⟨0, le_rfl, ⟨⟨0, by omega⟩, rfl⟩⟩

/-- **The goal of the family is satisfiable**: on the one-node graph the team visits
the only node in the first round. -/
theorem trivial_explores {k : ℕ} (hk : 1 ≤ k) : Explores (trivialRun k) :=
  ⟨0, trivial_exploresBy0 hk⟩

/-- **The goal of the family, with a return to the root, is satisfiable**: on the
one-node graph the team visits the only node and is at the root. -/
theorem trivial_exploresWithReturn {k : ℕ} (hk : 1 ≤ k) :
    ExploresWithReturn (trivialRun k) 0 := by
  refine ⟨0, ?_, ?_⟩
  · intro v
    have hv : v = 0 := Fin.ext (by omega)
    subst hv
    exact ⟨0, le_rfl, ⟨⟨0, by omega⟩, rfl⟩⟩
  · intro a
    rfl

/-- The trivial execution meets the goal of the family. -/
theorem trivialExec_explores {k : ℕ} (hk : 1 ≤ k) : ExecutionExplores (trivialExec k) :=
  trivial_explores hk

/-- The exploration time of the trivial instance is `0`: the only node is visited in
the first round. -/
theorem trivial_explorationTime {k : ℕ} (hk : 1 ≤ k) :
    ExplorationTime (trivialRun k) (trivial_explores hk) = 0 := by
  have hmin : Measures.firstTime (P := fun T => TeamExploresBy (trivialRun k) T)
      (c := fun T => T) (trivial_explores hk) ≤ 0 :=
    Measures.firstTime_le (P := fun T => TeamExploresBy (trivialRun k) T)
      (c := fun T => T) (h := trivial_explores hk) (trivial_exploresBy0 hk)
  exact Nat.eq_zero_of_le_zero hmin

/-- The trivial instance costs no move: the team never moves. -/
theorem trivial_moveCount (k : ℕ) (T : ℕ) : MoveCount (trivialRun k) T = 0 := by
  simp [MoveCount, trivialRun, trivialExec_pos]

/-- A team that never leaves the node it starts on: on the two-node graph the second
node is never visited. -/
def stuckRun (k : ℕ) : TeamRun k (Fin 2) := fun _ _ => 0

/-- The two nodes of the two-node graph are different. -/
theorem zero_ne_one_of_Fin2 : ¬ ((0 : Fin 2) = (1 : Fin 2)) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- **The goal of the family is not trivial**: a team that never moves does not visit
the second node of the two-node graph. -/
theorem stuckRun_not_explores {k : ℕ} : ¬ Explores (stuckRun k) := by
  rintro ⟨T, hT⟩
  obtain ⟨t, -, a, ha⟩ := hT 1
  have h0 : (0 : Fin 2) = 1 := by
    show stuckRun k t a = 1
    exact ha
  exact zero_ne_one_of_Fin2 h0

/-- The goal of the family, with a return to the root, is not trivial either. -/
theorem stuckRun_not_exploresWithReturn {k : ℕ} :
    ¬ ExploresWithReturn (stuckRun k) 0 := by
  intro h
  exact stuckRun_not_explores h.imp_explores

/-- The goal of the family is **not true of every run**. -/
theorem explores_not_trivial {k : ℕ} : ¬ (∀ pos : TeamRun k (Fin 2), Explores pos) :=
  fun h => stuckRun_not_explores (h (stuckRun k))

end MobilityMatters.Survey.CollaborativeExploration
