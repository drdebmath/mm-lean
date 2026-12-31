module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `emerging_sync` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Eventually emerging black hole, synchronous
agents, arbitrary graphs" of the family `black-hole-search`, as the survey
records them: `appearance = eventual`, `direction = undirected`,
`dynamics = static`, `faults = none`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_emerging_sync : BlackHoleAxes where
  appearance := .eventual
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .none
  marking := .none
  timing := .sync
  topology := .arbitrary

/-- The **model** of the variant "Eventually emerging black hole, synchronous
agents, arbitrary graphs" of the family `black-hole-search`: some agent
survives and every survivor terminates reporting a port path to the black
hole, wherever and whenever the black hole appears (at the home base only from
time `1`: the home base is not safe), the cost being counted in the rounds
after the appearance; the run is synchronous, and the reading is `ESolves` of
`Papers/BlackHoleEmerging.lean` and `SSolved` of
`Papers/BlackHoleSyncModel.lean` ([Kaur2026Black], §1, pp. 3-4;
[Bonnet2026Searching], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 173 (18 Nov 2026): the assumptions of [Kaur2026Black] and
[Bonnet2026Searching] and their Lean reading.**

Graph: [Kaur2026Black] works on "arbitrary static graphs" (connected; the
universal exploration sequence is for "all connected graphs", §3, p. 20).
Lean: `topology := .arbitrary`, a `GraphInst`, which is a **simple
2-connected** port graph (`Assemble/BlackHole.lean:174-189`; E7 of hub task
169). An upper bound proved here is therefore proved on fewer graphs than the
paper's; the lower bound of [Bonnet2026Searching] (Theorem 1, p. 7, on a ring
of `n ≥ 5` nodes) is unaffected, the rings being admitted instances.

Agents: a team co-located at the home base, with unique identifiers, in
synchronous Look-Compute-Move rounds, an agent reading "all the variable
values of all other agents present at the same node" ([Kaur2026Black] §1, pp.
3-4). Lean: a `KnownAlgo` is told `n` (`knowledge := .none` is the survey's
level 0, "n is known"; `Assemble/BlackHole.lean:286-293, 324` ), with distinct
identifiers (`Papers/BlackHoleModel.lean:203,240`; E3 of hub task 169) and
memory that is not counted (`bits := 0`, `Assemble/BlackHole.lean:539`; E2 of
hub task 169). The memory bound `O(log n)` of the survey's row
([Kaur2026Black] Remark 3.2, p. 26) is in the text only. DEVIATION (E8 of hub
task 172): a view lists only the agents still active at the node
(`SView.mates`, `Papers/BlackHoleSyncModel.lean:60`; `mateIds`, `:105-107` ),
not the terminated ones; the model's agents are weaker, so an upper bound
proved here holds for the paper's agents, and a lower bound certifies only
agents blind to terminated mates.

Black hole and synchrony: an **eventually emerging** black hole: it appears at
a node and a round of the adversary's choice (Definition 4, p. 4: the agents
on it that do not leave, and the agents entering it later, are destroyed), and
"if node H is an emerging black hole, it cannot emerge at round 0, but it may
emerge at any round r ≥ 1" (p. 4): the home base is **not safe**. Lean:
`erun`, `hole` (`Papers/BlackHoleEmerging.lean:81-85`), an agent that acts
dies iff its node after the round is the black hole (`eround`, `:62-72` ), and
the appearance at the home base only from `t₀ ≥ 1` (`ESolves`, `:94-95` ). A
terminated agent is never destroyed (`eround` tests the status, `:67` );
harmless: an agent that stops before the appearance cannot report a path to
every later node.

Goal and time: [Kaur2026Black] asks "at least one agent to survive, locate
vBH, and ultimately terminate", the time counted "from the round r at which
the black hole emerges until at least one surviving agent identifies its
location" (§1, p. 4). Lean: `ESolves` with `SSolved`
(`Papers/BlackHoleSyncModel.lean:157-160`): some agent is alive and **every**
alive agent has terminated with a port path to the black hole, and the cost is
the number of rounds after the appearance, uniform over the node and the time
(`EventualCostBound`, `Assemble/BlackHole.lean:478-482` ). Both are stricter
than the paper's, which is harmless for a lower bound and makes an upper bound
harder, not weaker.

Communication: face-to-face only; no whiteboards and no pebbles (the marking
`.none`: every write discarded, `unmark`, `Assemble/BlackHole.lean:336-345` ),
as in the algorithm of [Kaur2026Black] §3 (no node storage, p. 19). NOT
MODELLED: node storage, which the depth-first variant of Remark 3.3 (pp.
26-27, `O(log Δ)` bits per node, `O(m)` rounds) needs; that bound is outside
this variant and stays text. The open question "three agents can solve Ebhs on
arbitrary graphs or not" (§4, p. 27) is answerable here only for the Lean
class (n known, no node storage, simple 2-connected graphs). -/
noncomputable def model_emerging_sync : Model :=
  assemble axes_emerging_sync familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
