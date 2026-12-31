module

public import MobilityMatters.Survey.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.TreeGlobal

@[expose] public section

/-!
# The assumption checks of the family `CollaborativeExploration`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.CollaborativeExploration.Goal`
namespace MobilityMatters.Survey.CollaborativeExploration

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Goals
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The default assumptions of the family agree with the ones the generated file
records for the standard variant. -/
theorem standardAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.collaborative_exploration.assumptions_tree_global, p ∈ standardAssumptions := by
  intro p hp
  simp only [Claims.collaborative_exploration.assumptions_tree_global, List.mem_cons,
    List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [standardAssumptions]

end MobilityMatters.Survey.CollaborativeExploration
