module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.DynamicRingInterval
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `dynamic_ring` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dynamic rings" of the family `exploration`,
as the survey records them: `direction = undirected`, `dynamics = 1-interval`,
`termination = perpetual`, `topology = ring`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_dynamic_ring : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .none
  timing := .async
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .ring
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .perpetual
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **model** of the variant "Dynamic rings" of the family `exploration`:
a lone agent visits every node, and stops, returns, or keeps going
([Fraigniaud2005Automaton]).

The model is
`Assemble.DynamicRingInterval.assemble ℕ [("direction", "undirected"), ("dynamics", "1-interval"), ("termination", "perpetual"), ("topology", "ring")]`
(routed by `VARIANT_MODELS`; it does not read the axes above); it is the model
the survey's claims of the variant are stated over.

**The assumptions of [Ilcinkas2018Ring] and their Lean reading** (hub task
235, ruling of 20 Nov 2026; restated by hub task 394). The model is
`Assemble.DynamicRingInterval.assemble`: the synchronous engine
`Assemble.DynamicRing` restricted to T-interval-connected, δ-recurrent
schedules.

Graph (DR-M1, resolved by hub task 394): an evolving ring based on C_{n+3}.
The engine removes at most one ring edge per round (`DynamicRing.Deletion`).
The class `Admissible` adds Def. 3 p.1148, T-interval connectivity
(`Graphs.IntervalConnected T`: the edges present throughout every window of T
rounds form a connected graph), and Def. 4, δ-recurrence (`Recurrent δ`: every
edge of C_{n+3} is present in every δ consecutive rounds; δ = ∞ is `none` ). T
= 1, δ = ∞ admits every schedule of the engine (`admissible_one_none`). The
schedule is fixed after the agent and the world; for one deterministic agent
that is the adaptive adversary.

Agent and time (DR-M2): "We do not assume any limitation in terms of
computational capabilities or memory ... the agent can traverse at most one
edge per time unit. It may also stay at the current node" (p. 1148),
synchronous time units. The engine reads `timing = async` (fair SSYNC, finding
A1) with time in epochs; for one agent the timing and fault axes are inert
(one-agent axes finding, hub task 124); `faults = strong-byzantine` with
`f = 0` is no fault.

Goal (DR-M3): the source explores in the general sense, visit every node with
no stop and no return (footnote 1, p. 1146: "The rest of the paper just
considers the general version of the problem"). The survey axis
`termination = perpetual` is read as `Problems.CoversBy walk t`
(`Assemble/GraphAgents/Assumptions/Family/Exploration/Goal.lean` l. 35-36,
third branch of `T.sel` ), i.e. exactly "every node is visited by t":
faithful; the label `perpetual` is only a name.

Agent (DR-M2, engine reading): one agent (`admits`: team = k; the rows take k
= 1), unbounded memory (the state type is ℕ), at most one edge per round; it
may stay. Its private orientation is the world's. The goal is the source's
(DR-M3): `Explores`, every node visited, no stop. Time is `explorationTime`,
the worst-case number of completed rounds after which every node has been
visited. The engine's terminating goal over the class is `SolvesI`. -/
noncomputable def model_dynamic_ring : Model :=
  MobilityMatters.Assemble.DynamicRingInterval.assemble ℕ [("direction", "undirected"), ("dynamics", "1-interval"), ("termination", "perpetual"), ("topology", "ring")]

end MobilityMatters.Survey.Exploration.Models
