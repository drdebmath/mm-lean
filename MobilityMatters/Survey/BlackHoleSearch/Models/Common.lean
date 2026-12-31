module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **goal** of the family `black-hole-search`: starting at a safe home
base, some agent survives and every survivor terminates reporting a path to
the black hole, or, for asynchronous agents that know only $n$ on arbitrary
graphs, a walk that avoids the black hole and passes through every other node,
in every fair asynchronous execution, wherever the black hole is
([Dobrev2006Searching], §2.1; `BlackHoleModel.Solved`,
`BlackHoleModel.SolvedCover`; [Dobrev2013Tokens], §2).

It is the goal the assembler of the model already has. -/
def familyGoal : BlackHoleGoal := blackHoleGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
