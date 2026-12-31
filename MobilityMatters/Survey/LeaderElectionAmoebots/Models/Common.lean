module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **goal** of the family `leader-election-amoebots`: the particles elect
a leader ([Derakhshandeh2015Leader]), scored by the number of **rounds**.

It is the goal the assembler of the model already has. -/
def familyGoal : MatterGoal := leaderElectionGoal

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
