module

public import MobilityMatters.Survey.TreasureHunt.Goal
public import MobilityMatters.Formalization.Claims.TreasureHunt.Advice
public import MobilityMatters.Formalization.Claims.TreasureHunt.Finite
public import MobilityMatters.Formalization.Claims.TreasureHunt.InfiniteDegrees
public import MobilityMatters.Formalization.Claims.TreasureHunt.Labelled
public import MobilityMatters.Formalization.Claims.TreasureHunt.Pebbles

@[expose] public section

/-!
# The assumption checks of the family `TreasureHunt`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.TreasureHunt.Goal`
namespace MobilityMatters.Survey.TreasureHunt

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs
variable {V : Type*}

/-- The defaults agree with the assumptions the survey records for the standard
variant `finite`. -/
theorem defaultAssumptions_agrees :
    ("dynamics", "static") ∈ Claims.treasure_hunt.assumptions_finite ∧
      ("direction", "undirected") ∈ Claims.treasure_hunt.assumptions_finite ∧
      ("graph-size", "finite") ∈ Claims.treasure_hunt.assumptions_finite := by
  simp [Claims.treasure_hunt.assumptions_finite]

/-- The assumptions the survey records for the other four variants of the family:
`infinite-degrees` states the dynamics and the direction only (its graph size is
the default `countable`), `labelled` adds the graph size and the node identifiers,
and `advice` and `pebbles` add the kind of help. -/
theorem variantAssumptions_agree :
    (("dynamics", "static") ∈ Claims.treasure_hunt.assumptions_infinite_degrees ∧
      ("direction", "undirected") ∈ Claims.treasure_hunt.assumptions_infinite_degrees) ∧
    (("graph-size", "locally-finite") ∈ Claims.treasure_hunt.assumptions_labelled ∧
      ("node-ids", "labelled") ∈ Claims.treasure_hunt.assumptions_labelled) ∧
    (("help", "advice") ∈ Claims.treasure_hunt.assumptions_advice) ∧
    (("help", "pebbles") ∈ Claims.treasure_hunt.assumptions_pebbles) := by
  simp [Claims.treasure_hunt.assumptions_infinite_degrees,
    Claims.treasure_hunt.assumptions_labelled, Claims.treasure_hunt.assumptions_advice,
    Claims.treasure_hunt.assumptions_pebbles]

end MobilityMatters.Survey.TreasureHunt
