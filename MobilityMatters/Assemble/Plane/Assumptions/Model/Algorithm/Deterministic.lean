module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm

@[expose] public section

/-!
# Algorithm `deterministic`

A deterministic program does not read its state (`StateBlind`).

The survey's assumption: `site/assumptions/a/mobile-robots-in-the-plane--algorithm--deterministic.html`.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **Algorithm `deterministic`**. -/
def meaning : Meaning where
  holds := @fun axes _ alg => StateBlind (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
  holds_of_stateBlind := fun _ h => h

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
