module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body

@[expose] public section

/-!
# Body `fat`

Fat robots: unit discs that may not overlap (`FatConfig`). The sight convention
is selected per variant.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Hub #718, Alsaedi2022Fat §2, Bose2020Fat §2 | `meaning`, `boundaryMeaning` | DEFINED |

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--body--fat.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Body `fat`**. -/
def meaning : Meaning where
  holds := fun c => FatConfig c
  sight := fun c i j => Survey.MutualVisibility.SeesFat c i j

/-- **Body fat with boundary-point sight**. -/
def boundaryMeaning : Meaning :=
  { meaning with sight := fun c i j => SeesFatBoundary c i j }

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
