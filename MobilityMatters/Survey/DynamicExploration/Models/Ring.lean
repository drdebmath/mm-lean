module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.DynamicRing
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.DynamicExploration.Ring
public import MobilityMatters.Assemble.DynamicRing.Ring

@[expose] public section

/-!
# The model of the variant `ring` of the family `dynamic-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DynamicExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "1-interval-connected rings" of the family
`dynamic-exploration`, as the survey records them: `direction = undirected`,
`dynamics = 1-interval`, `timing = sync`, `topology = ring`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_ring : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .ring
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .stop
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **model** of the variant "1-interval-connected rings" of the family
`dynamic-exploration`: a team of agents explores the dynamic graph, and stops
or keeps exploring it ([DiLuna2020Dynamic]; [Gotoh2021Dynamic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources and their Lean reading** (hub task 218,
ruling of 19 Nov 2026): [DiLuna2020Dynamic] Thms 2-3 pp. 7-8, [Mandal2023Live]
Thm IV.8 p. 9, [Das2022Landmark] Thm 5 p. 21.

`Assemble.DynamicRing`: rings of n + 3 ≥ 3 nodes; at most one missing edge per
round, chosen by an adaptive adversary over every legal arbitration schedule;
no chirality (the reversed bit is adversarial); arbitrary, possibly co-located
starts; every agent reads the known bound N = n + 3 + boundSlack
(`Model.knownBound`; `axes_ring.knowledge` is not read); stopped agents stay
visible; the time is the number of completed rounds to termination
(`decisionTime`).

Rows: [DiLuna2020Dynamic] (two agents, known N, 3N − 6) and the lower bound
"one agent cannot explore" FAITHFUL and PROVED over `model_ring`. Hub task 384
(`Assemble.DynamicRing.Labelled`, readings `Reading.mandal`, `Reading.das`,
`Reading.diLunaUnknown` ) adds k-bit identifiers, optional size bound,
unrestricted node-based ports, edge-crossing exchange and invisible stopped
agents: [Mandal2023Live] Thm IV.8 (`statement_Mandal2023Live_ring_1`) and
[Das2022Landmark] Thm 5 (`statement_Das2022Landmark_ring_2`) are restated in
`Claims/DynamicExploration/Ring.lean`, and the second precondition of
[DiLuna2020Dynamic] (n unknown, Thm 2: `statement_DiLuna2020Dynamic_thm2` )
plus [Mandal2023Live] Thm III.2 (`statement_Mandal2023Live_thm_III_2`) are
stated in `Assemble.DynamicRing.Labelled` (all STATED ONLY; `model_ring` is
unchanged). -/
noncomputable def model_ring : Model :=
  MobilityMatters.Assemble.DynamicRing.assemble ℕ

end MobilityMatters.Survey.DynamicExploration.Models
