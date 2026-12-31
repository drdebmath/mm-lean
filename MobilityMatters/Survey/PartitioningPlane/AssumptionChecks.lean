module

public import MobilityMatters.Survey.PartitioningPlane.Goal
public import MobilityMatters.Formalization.Claims.PartitioningPlane

@[expose] public section

/-!
# The assumption checks of the family `PartitioningPlane`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.PartitioningPlane.Goal`
namespace MobilityMatters.Survey.PartitioningPlane

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Formalization (Assumptions)
open MobilityMatters.Goals
open MobilityMatters.Plane (Config P)
open MobilityMatters.Specs
variable {n : ℕ}

/-- The standard values of the family are the assumptions the survey records for
the standard variant `k-epf`, together with the defaults. -/
theorem standardAssumptions_agrees :
    standardAssumptions = Claims.partitioning_plane.assumptions_k_epf ++ defaults := by
  simp [standardAssumptions, Claims.partitioning_plane.assumptions_k_epf, defaults]

/-- The assumptions the survey records for the standard variant `k-epf` are the
ones the family uses: the point robots of the plane, the unlimited visibility, the
transparent robots, the absence of faults, and the agreement on **one axis** --
the *one-axis* frames of [Bhagat2021kCircle], §2, which is the setting in which
the paper characterises the solvable configurations. -/
theorem standardAssumptions_agrees_with_claims :
    ("body", "point") ∈ Claims.partitioning_plane.assumptions_k_epf ∧
      ("visibility", "unlimited") ∈ Claims.partitioning_plane.assumptions_k_epf ∧
      ("opacity", "transparent") ∈ Claims.partitioning_plane.assumptions_k_epf ∧
      ("faults", "none") ∈ Claims.partitioning_plane.assumptions_k_epf ∧
      ("frames", "one-axis") ∈ Claims.partitioning_plane.assumptions_k_epf := by
  simp [Claims.partitioning_plane.assumptions_k_epf]

end MobilityMatters.Survey.PartitioningPlane
