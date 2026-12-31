module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `emerging_ring_sync` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Eventually emerging black hole, synchronous
agents, oriented ring" of the family `black-hole-search`, as the survey
records them: `appearance = eventual`, `direction = undirected`,
`dynamics = static`, `faults = none`, `knowledge = sod`, `timing = sync`,
`topology = ring`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_emerging_ring_sync : BlackHoleAxes where
  appearance := .eventual
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .sod
  marking := .none
  timing := .sync
  topology := .ring

/-- The **model** of the variant "Eventually emerging black hole, synchronous
agents, oriented ring" of the family `black-hole-search`: some agent survives
and every survivor terminates reporting a port path to the black hole,
wherever and whenever the black hole appears (at the home base only from time
`1` ), the cost being counted in the rounds after the appearance; the run is
synchronous, and the reading is `ESolves` of `Papers/BlackHoleEmerging.lean`
and `SSolved` of `Papers/BlackHoleSyncModel.lean` ([Bonnet2026Searching], §2,
pp. 18:4-5).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 172 (18 Nov 2026): the assumptions of
[Bonnet2026Searching] and their Lean reading.**

Graph: a ring of `n ≥ 2` nodes that are consistently oriented, "all the agents
agree on what is the neighbor in the clockwise orientation" (§2, p. 18:3):
`topology := .ring`, `RingInst n` with `n ≥ 3`
(`Assemble/BlackHole.lean:193-202`; a 2-cycle is not a simple port graph),
admitted when the coding is a weak sense of direction and every port `0` leads
clockwise (`OrientedOf`, `Assemble/BlackHole.lean:240-243`, `Admitted`,
`:498-500` ). The coding of the port sequences is an extra input that carries
nothing beyond the orientation and `n` on an oriented ring, and Algorithm A3
does not read it. Theorem 4 assumes `n ≥ 5` ("otherwise, run Algorithm A0
first", p. 18:11); the formalised A3 solves every `n ≥ 3`, so the model is not
restricted.

Agents: three, with distinct identifiers and unbounded memory, reading the
states of the co-located agents (§2, p. 18:3): a `SodAlgo` is told `n` and the
coding (`Assemble/BlackHole.lean:307-313`); distinct identifiers
(`Papers/BlackHoleModel.lean:203,240`; E3 of hub task 169) and memory that is
not counted (`bits := 0`, `Assemble/BlackHole.lean:539`; E2 of hub task 169).
DEVIATION (E8 of this audit): a view lists only the agents still at the node
(`mateIds`, `Papers/BlackHoleSyncModel.lean:106-107` ), while the paper lets
an agent read "the states of any co-located agents" (p. 18:3): the model's
agents are weaker, so an upper bound proved here holds for the paper's agents
too, and a lower bound certifies only agents blind to terminated mates.

Synchrony and time: synchronous rounds; the black hole appears at a node and
at a time of the adversary's choice, at the home base only from `t₀ ≥ 1` (an
unsafe home base), and the cost is the number of rounds after the appearance
(`EventualCostBound`, `Assemble/BlackHole.lean:478-486`; §2, pp. 18:4-5: "the
time complexity is always computed starting from the time at which the BH
appears").

Goal: `ESolves` (`Papers/BlackHoleEmerging.lean:94`): for every node and time
of the appearance some round is `SSolved`
(`Papers/BlackHoleSyncModel.lean:157`), that is, some agent is alive and every
alive agent has terminated with a port path to the black hole. This is the
paper's explicit termination (§2, pp. 18:4-5) with the stronger requirement
that every survivor terminates; Theorem 1 is a lower bound for it, so the
lower bound transfers.

Communication: face-to-face only; no whiteboards and no pebbles (`marking :=
.none`: writes discarded, `unmark` ), and Algorithm A3 uses no whiteboard (§3,
p. 18:10). NOT MODELLED: pebbles ([Bonnet2026Searching] Table 1, p. 18:3: one
pebble in Theorem 3, two in Theorem 8; `marking` has no pebble value), and a
team that grows with the ring: an algorithm's team is one number (`teamOf`,
`Assemble/BlackHole.lean:329`; E9 of this audit). -/
noncomputable def model_emerging_ring_sync : Model :=
  assemble axes_emerging_ring_sync familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
