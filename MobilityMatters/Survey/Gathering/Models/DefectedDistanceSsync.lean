module

public import MobilityMatters.Survey.Gathering.DefectedDistanceSsync
public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The model of the variant `defected_distance_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Routed (hub task 816, generator patch note 18874): the distance-based `(n, n - 2)`-defected view of
[Aliberti2025Defected] (Defs. 1-4, Sect. II p. 123; Theorem 2 p. 126 is the `(4, 2)` case), atomic
fair SSYNC rounds, rigid moves, weak multiplicity among the robots seen, oblivious, no colours, a
similarity frame per robot and round (reflections allowed), teams of three robots or more; runtime,
builder and sanity facts (`DefectedDistanceSsyncSanity.class_iff`, `lb_inhabited`, `square_*`,
`tower_*`, stated for `variantModel a` for every `a`) live in
`Survey/Gathering/DefectedDistanceSsync.lean`.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **model** of the variant `defected_distance_ssync` of the family `gathering`
(hub task 816). -/
noncomputable def model_defected_distance_ssync : Model :=
  DefectedSsync.variantModel
    [("body", "point"), ("faults", "none"), ("frames", "none"), ("memory", "oblivious"),
      ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent"),
      ("scheduler", "ssync"), ("team", "three-plus"), ("view", "distance-defected"),
      ("visibility", "unlimited")]

/-- The team belongs to the instance. -/
theorem model_defected_distance_ssync_teamAt (u : model_defected_distance_ssync.Algo)
    (w : model_defected_distance_ssync.World) :
    model_defected_distance_ssync.teamAt u w = model_defected_distance_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
