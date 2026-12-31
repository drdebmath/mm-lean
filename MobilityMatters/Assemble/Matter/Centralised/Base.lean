module

public import MobilityMatters.Assemble.Matter.Core

@[expose] public section

/-!
# Programmable matter: the centralised model, without its axis

The plans of the family `centralised-transformations` (modules on the square grid, moved by a
central controller).  Moved verbatim (full name unchanged) from `Assemble/Matter.lean` on
13 Nov 2026 (the split of the engine by assumption).
-/

namespace MobilityMatters.Assemble.Matter


/-! ## The centralised model: modules on the square grid -/

/-- A **transformation** of the family `centralised-transformations`: the shape
the modules occupy at each step, and the number of steps the transformation
claims.  The plan is not indexed by the instance: the conditions it must satisfy
-- it starts in the start shape, it ends in the target shape, and each step is an
allowed move -- are in the goal of the family. -/
structure CentralPlan where
  /-- the shape the modules occupy at each step -/
  shapes : ℕ → Set (ℤ × ℤ)
  /-- the number of steps the transformation claims -/
  steps : ℕ
end MobilityMatters.Assemble.Matter
