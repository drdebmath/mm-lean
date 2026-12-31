module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `async_ring` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Asynchronous agents with whiteboards in a
ring" of the family `black-hole-search`, as the survey records them:
`appearance = initial`, `direction = undirected`, `dynamics = static`,
`faults = none`, `marking = whiteboards`, `topology = ring`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_async_ring : BlackHoleAxes where
  appearance := .initial
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .none
  marking := .whiteboards
  timing := .async
  topology := .ring

/-- The **model** of the variant "Asynchronous agents with whiteboards in a
ring" of the family `black-hole-search`: starting at a safe home base, some
agent survives and every survivor terminates reporting a path to the black
hole, or, for asynchronous agents that know only $n$ on arbitrary graphs, a
walk that avoids the black hole and passes through every other node, in every
fair asynchronous execution, wherever the black hole is
([Dobrev2006Searching], §2.1; `BlackHoleModel.Solved`,
`BlackHoleModel.SolvedCover`; [Dobrev2013Tokens], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
noncomputable def model_async_ring : Model :=
  assemble axes_async_ring familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
