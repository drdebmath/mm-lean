module

public import MobilityMatters.Assemble.Plane.InitialDiameter
public import MobilityMatters.Survey.NearGathering.Goal

@[expose] public section

/-!
# `Δ₀` of the plane is the diameter of the family `near-gathering` (task #45, step 2a)

NOT GENERATED. The engine's `Assemble.Plane.configDelta0` and the family's
`Survey.NearGathering.diameter` (the `Δ₀` of [Castenow2022Unifying] §2, p.23:6) are the same
quantity, by `rfl` (PROVED). The engine module does not import `Goal.lean`, which imports the
claims.
-/

namespace MobilityMatters.Survey.NearGathering

open MobilityMatters.Plane

/-- The initial Euclidean diameter of the engine is the diameter of the family. -/
theorem configDelta0_eq_diameter {n : ℕ} (c : Config n) :
    MobilityMatters.Assemble.Plane.configDelta0 c = diameter c := rfl

end MobilityMatters.Survey.NearGathering
