module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `chauffeuring`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Chauffeuring.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **goal** of the family `chauffeuring`: a robot carries the crashed
robot to one of the exits ([Pattanayak2019Chauffeuring]), scored by the
**competitive ratio**.

The assembler of the model does not have a goal for this family yet, so this
is the smallest adapter for it: the family, and the measure the survey records
(`data/problems/chauffeuring.json`, §measures).
-/
def familyGoal : SearchGoal where
  family := .chauffeuring
  measure := .competitiveRatio

end MobilityMatters.Survey.Chauffeuring.Models
