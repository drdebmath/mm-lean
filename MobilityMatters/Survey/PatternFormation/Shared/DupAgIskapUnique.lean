module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign

@[expose] public section

/-!
# Compatibility aliases for the shared Pond facts (hub task 7787)

The proofs common to `OneAxisAPF/PondAgreeFinal` and `OneAxisAPF/PondUp` now live in
`PondDesign.lean` as `pondDesign_eq_or_mir`, `pondDesign_IsKap_unique` and
`pondDesign_noAxis`.  This module only imports `PondDesign` and keeps the old public
names as thin applications, so existing references to `IsKap_unique`, `noAxis` and
`dup_eq_or_mir` (in this namespace) still elaborate to the same statements.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

theorem dup_eq_or_mir {a : ℝ} {u v : P} (h1 : u 1 = v 1) (h : |u 0 - a| = |v 0 - a|) :
    u = v ∨ mir a v = u :=
  pondDesign_eq_or_mir h1 h

/-- The `IsKap` witness is unique: two robots with no mirror image in `X` for the axis
`x = a`, each highest and farthest from the axis among those, are the same robot. -/
theorem IsKap_unique {a : ℝ} {X : Finset P} {u v : P} (h1 : IsKap a X u)
    (h2 : IsKap a X v) : u = v :=
  pondDesign_IsKap_unique h1 h2

/-- Without a robot of class 4 (`IsBrk`) no robot is on the middle axis: the highest robot
on the axis would itself be a break robot. -/
theorem noAxis {S : Finset P} (h : ¬ ∃ m, IsBrk S m) : ∀ v ∈ S, v 0 ≠ ax S :=
  pondDesign_noAxis h

end PondDesign
end MobilityMatters.Survey.PatternFormation.OneAxisAPF
