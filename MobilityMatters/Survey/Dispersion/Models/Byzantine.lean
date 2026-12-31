module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `byzantine` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Weak Byzantine agents" of the family
`dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = weak-byzantine`, `ids = unique`, `timing = sync`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 1`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_byzantine : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .weakByzantine
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 1
  faultsConsistent := by decide
  -- the label space: Molla2021ByzantineGraphs §1.1 (p. 2): each robot has "a unique identifier
  -- assigned to it from the range [1, n^c], where c > 1" (only the exponent c = 2 is
  -- formalised; the memory charge of the identifier is the engine's `clog2 k`, hub task 199 L,
  -- as #200 M6)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Weak Byzantine agents"
of the family `dispersion`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Weak Byzantine agents" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Molla2021ByzantineGraphs] (Thm 2, p. 14; model §1.1, pp.
2-3) and their Lean reading** (hub task 199, ruling of 19 Nov 2026).

Graph: an arbitrary connected, undirected, anonymous graph without node memory
(§1.1, p. 2): `topology := .arbitrary`, `direction := .undirected`,
`nodeIds := .anonymous`, `nodeMemory := .none`. Programs receive the
instance's degree bound D (engine finding); [Molla2021ByzantineGraphs] gives
no Δ, the upper row is unaffected.

Knowledge (K): "Each robot knows the value of n" (§1.1, p. 3); Phase 1 is the
gathering "on any graph of known size n" and "All non-Byzantine robots wait
for T1 rounds" (§3.1, p. 12). The model has `knowledge := .none`, and
`composeTCounted` never reads `knowsBound`; no graph-agent knowledge value
gives the exact n (engine finding GA-known-n; `BoundN` gives N ≥ n only). The
[Molla2021ByzantineGraphs] Thm 2 row is therefore NOT STATED until planned
task 141 (extended to the counted builder).

Agents: "a unique identifier assigned to it from the range [1, n^c], where c >
1" (§1.1, p. 2): `ids := .unique`, `labelSpace := .powTeam 2` (L; only c = 2
is formalised). The identifier is charged in memory as `clog2 k` by
`composeTCounted` (identifier charge, engine finding). k = n is the instance
predicate of the row (`team = size`); the axis is `count := .kLeN`. Memory:
registers are ℕ, so the unbounded memory of [Molla2021ByzantineGraphs] (maps,
O(m log n) bits, Remark 1, p. 11) is available.

Faults: weak Byzantine robots "perform moves that are deviations from the
algorithm" but cannot fake their identifier (p. 3): `faults := .weakByzantine`
with the variant's budget f = 1 (F; engine finding GA-budget: a declared
deviation, the special case f ≤ 1 of Thm 2's f ≤ ⌊n/2 − 1⌋; 1 ≤ n/2 − 1 iff n
≥ 4). G: `goodCount` is free (1 ≤ goodCount ≤ team) and the goal reads only
the first goodCount agents; harmless (coordinator ruling, as #200 M4): the
instance goodCount = team − |F| is admitted, and the upper rows are equivalent
at f ≤ 1. B: a faulty agent's position at t + 1 is unconstrained (it may
jump), while the source's robots move "to an adjacent node" (p. 3); the
adversary of the model is stronger than the source's until planned task 355
(GA-byz-move).

Time and communication: synchronous rounds (§1.1, p. 3): `timing := .sync`;
the start delay (`start := .delay`) is inert under synchronous timing.
Co-located robots exchange messages (fn 4, p. 3): `communication := .local`;
[Molla2021ByzantineGraphs] does not write into a co-located robot's memory. S:
Dispersion-Using-Map splits "each round ... into n sub-rounds" (§2.2, p. 9);
the engine has one exchange per round (E3), so Phase 3 costs O(n²) engine
rounds instead of O(n) (Lemma 4, p. 11), absorbed by Phase 1's Õ(n^9). The
view is richer than the source's (E2/E4): upper rows unaffected. Start: "any
arbitrary initial configuration" (Thm 2): `initial := .arbitrary`.

Goal: "each node has at most one non-Byzantine robot" and the robots
"subsequently terminate" (Def 1, p. 3): the family's goal is stabilisation
(the good agents dispersed from some round on), not termination;
`termination := .return_` is inert (engine finding).

Rows: the [Molla2021ByzantineGraphs] Thm 2 row is NOT STATED (K, B), restated
unchanged after planned tasks 141 (extended) and 355; the lower bounds Ω(k)
time ([Kshemkalyani2019Efficient] Thm 2.1) and Ω(log k) memory
([Augustine2018Tradeoffs] Thm 2, true here only by the identifier charge) stay
stated for every k; they are non-vacuous only once the model has a solver. The
impossibility of [Molla2021ByzantineGraphs] Thm 8 (p. 19) concerns k > n (fn
12) and is not a row of this variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_byzantine familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_byzantine : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_byzantine familyGoal false parts_byzantine

/-- The team belongs to the instance. -/
theorem model_byzantine_teamAt (u : model_byzantine.Algo) (w : model_byzantine.World) :
    model_byzantine.teamAt u w = model_byzantine.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
