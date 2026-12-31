module

public import MobilityMatters.Survey.MstAgents.Goal
public import MobilityMatters.Formalization.Claims.MstAgents.Dispersed

@[expose] public section

/-!
# The assumption checks of the family `MstAgents`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.MstAgents.Goal`
namespace MobilityMatters.Survey.MstAgents

open Classical
open MobilityMatters.Goals
open MobilityMatters.Graphs
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The assumptions the survey records for the variant `dispersed` are exactly the
ones of `Claims.mst_agents.assumptions_dispersed`. -/
theorem dispersedAssumptions_eq :
    Claims.mst_agents.assumptions_dispersed =
      [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"),
       ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync")] := by
  rfl

end MobilityMatters.Survey.MstAgents
