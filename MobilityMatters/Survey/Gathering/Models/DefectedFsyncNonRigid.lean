module

public import MobilityMatters.Survey.Gathering.DefectedPointsView
public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The model of the variant `defected_fsync_non_rigid` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Routed (hub task 818, generator patch note 18882-18883): the adversarial `(n, 2)`-defected view over
points of [Shukla2026Gathering] (§2 p. 5; Thm 4.1 p. 11 is the `(4, 2)` case; source contract hub
task 857), FSYNC rounds, non-rigid moves of at least `δ > 0`, no multiplicity detection, oblivious,
no colours, private similarity frames fixed per robot (reflections allowed), arbitrary starts with
co-location, teams of three robots or more; the row R1 keeps `Bound.exact 4` on the team (the
builder admits every `n ≥ 3` at `K = 2`); the time slot is read only with `Solves`. Sanity facts
(`DefectedPointsView.witness_admitted`, `witness_solves`, `witness_time`, `idle_fails`,
`square_views`) live in `Survey/Gathering/DefectedPointsView.lean`.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **model** of the variant `defected_fsync_non_rigid` of the family `gathering`
(hub task 818). -/
noncomputable def model_defected_fsync_non_rigid : Model :=
  DefectedPointsView.pointsDefectedModel
    [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"),
      ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "transparent"),
      ("scheduler", "fsync"), ("team", "three-plus"), ("view", "points-defected"),
      ("visibility", "unlimited")] (fun _ => 2) 3

/-- The team belongs to the instance. -/
theorem model_defected_fsync_non_rigid_teamAt (u : model_defected_fsync_non_rigid.Algo)
    (w : model_defected_fsync_non_rigid.World) :
    model_defected_fsync_non_rigid.teamAt u w = model_defected_fsync_non_rigid.team w := rfl

end MobilityMatters.Survey.Gathering.Models
