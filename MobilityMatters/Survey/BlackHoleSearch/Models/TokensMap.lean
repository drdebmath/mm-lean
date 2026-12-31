module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `tokens_map` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Tokens and a map" of the family
`black-hole-search`, as the survey records them: `appearance = initial`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`knowledge = map`, `marking = tokens`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_tokens_map : BlackHoleAxes where
  appearance := .initial
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .map
  marking := .tokens
  timing := .async
  topology := .arbitrary

/-- The **model** of the variant "Tokens and a map" of the family
`black-hole-search`: starting at a safe home base, some agent survives and
every survivor terminates reporting a port path to the black hole, wherever
the black hole is, in every fair asynchronous execution, the cost being the
number of moves; the reading is `BlackHoleModel.Solved`
([Flocchini2012PingPong], §2, pp. 5-6; [Dobrev2006Searching], §2.1).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 173 (18 Nov 2026): the assumptions of
[Flocchini2012PingPong] and [Dobrev2006Searching] and their Lean reading.**

Graph: "a simple biconnected graph" with a distinct label at each node for
each incident link ([Flocchini2012PingPong] §2, p. 5). Lean:
`topology := .arbitrary`, a simple 2-connected `GraphInst`
(`Assemble/BlackHole.lean:174-189`; E7 of hub task 169), the port labels
`0..deg-1` (E1 of hub task 169). FAITHFUL.

Agents: "a team of identical autonomous mobile agents", all entering from the
homebase, with "a map of (G, λ) with the indication of the homebase" (p. 5).
Lean: a `MapAlgo` (`Assemble/BlackHole.lean:296-303`), with distinct
identifiers (`Papers/BlackHoleModel.lean:203,240`; E3 of hub task 169) and
memory that is not counted (`bits := 0`, `Assemble/BlackHole.lean:539`; E2 of
hub task 169). DEVIATION (E3): the paper's agents are identical; harmless for
co-located agents that break symmetry with the first atomic action, but not
proved.

Pebbles: "Every agent has a pebble; all pebbles are identical. A pebble can be
carried, put down at a node if no other pebble is already there, and picked up
from a node by an agent without pebbles"; "when an agent enters a node, it can
see if there is a pebble dropped there" (p. 5). Lean (`marking := .tokens`):
the whiteboard of a node is the **number** of tokens on it, the agent sees
that number, and it may drop or pick up any number of them (`tokenCount`,
`tokenCarry`, `tokenize`, `Assemble/BlackHole.lean:347-375` ); the tokens each
agent carries at the start are chosen by the algorithm (`MapAlgo.tokens`,
`:302-303` ) and not measured. DEVIATION (E10 of hub task 173): tokens are
stackable, counted, fully visible, may be picked up by an agent that carries
some, and the budget is free (the proved two-agent algorithm uses four per
agent, `GeneratedTokensMap.tokensMapAlgo` ). The model's agents are therefore
stronger: a lower bound proved here holds for the paper's agents, and an upper
bound does not certify the one-pebble result; the survey's "one identical
pebble per agent" is in the text only.

Asynchrony: travel and idle times are "finite but otherwise unpredictable", a
computational step (look, drop or pick up, leave) is "performed in local
mutual exclusion", and links are not FIFO (pp. 4-6). Lean: `BlackHoleModel`
atomic actions under a fair schedule chosen by the adversary, agents in
transit delivered in any order (`Fair`, `Papers/BlackHoleModel.lean:295`;
`arriveStep`, `:265` ). FAITHFUL.

Goal and cost: "at least one agent survives, and all surviving agents know the
location of the black hole", and terminate (§2, p. 6; Theorems 1 and 3). Lean:
`Solved` (`Papers/BlackHoleModel.lean:302-304`), the port path, not the
covering walk (`coverGoal` is false with a map,
`Assemble/BlackHole.lean:412-415` ); the cost is the number of moves before
the goal is met, worst over the fair schedules and the black hole
(`CostBoundWith .async`, `:465-468`; E6 of hub task 169), the paper's measure
("the number of moves"). -/
noncomputable def model_tokens_map : Model :=
  assemble axes_tokens_map familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
