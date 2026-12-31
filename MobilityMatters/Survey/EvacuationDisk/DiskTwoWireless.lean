module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoWireless

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskTwoWireless`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/EvacuationDisk.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `EvacuationDisk.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.EvacuationDisk

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization
variable {k : ℕ}

/-- **Two wireless robots, disk** [Czyzowicz2014Evacuating].  Two robots start at the
centre of the unit disk and both have to reach an unknown exit on its boundary; they
communicate wirelessly.  The survey records the optimal evacuation time
`1 + 2π/3 + √3`. -/
noncomputable def model_disk_two_wireless : Model where
  assumptions := Claims.evacuation.assumptions_disk_two_wireless
  World := OneExit
  Algo := UnitStrategy 2 OneExit OneExit.exits
  goal alg w := TaskAll alg.γ OneExit.exits w
  Solves alg w := GoalAll alg.γ OneExit.exits alg.T w
  team _ := 2
  size _ := 1
  edges _ := 0
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-- The model of the variant `model_disk_two_wireless` carries the assumptions the survey records
for that variant. -/
theorem model_disk_two_wireless_assumptions :
    model_disk_two_wireless.assumptions = Claims.evacuation.assumptions_disk_two_wireless := rfl

/-- **Solving the goal of the variant `model_disk_two_wireless` means meeting its task.** -/
theorem model_disk_two_wireless_solves (alg : model_disk_two_wireless.Algo) (w : OneExit)
    (h : model_disk_two_wireless.Solves alg w) : model_disk_two_wireless.goal alg w :=
  GoalAll.taskAll h

/-- **Statement.**  Two wireless robots evacuate the unit disk in exactly
`1 + 2π/3 + √3` [Czyzowicz2014Evacuating].  Not proved here: the upper bound is the
algorithm that walks to the boundary, splits in two directions and cuts across the
disk on a chord, and the lower bound is the counting argument that finds two
unexplored points of the boundary at arc distance `2π/3`; neither has been
formalised. -/
def stmt_disk_two_wireless_optimal : Prop :=
  OptimalTime
    (fun alg : model_disk_two_wireless.Algo => model_disk_two_wireless.Solves alg)
    (fun alg => alg.T) (1 + 2 * Real.pi / 3 + Real.sqrt 3)

end MobilityMatters.Survey.EvacuationDisk
