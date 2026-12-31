module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskPriorityOne

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskPriorityOne`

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

/-- **Priority evacuation with one servant, disk** [Czyzowicz2018GodSaveQueen]
[Georgiou2025WeightedDisk].  A queen and one servant; the servant is the second
robot. -/
noncomputable def model_disk_priority_one : Model where
  assumptions := Claims.evacuation.assumptions_disk_priority_one
  World := OneExit
  Algo := UnitStrategy 2 OneExit OneExit.exits
  goal alg w := TaskQueen alg.γ OneExit.exits 1 w
  Solves alg w := GoalQueen alg.γ OneExit.exits alg.T 1 w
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

/-- The model of the variant `model_disk_priority_one` carries the assumptions the survey records
for that variant. -/
theorem model_disk_priority_one_assumptions :
    model_disk_priority_one.assumptions = Claims.evacuation.assumptions_disk_priority_one := rfl

/-- **Solving the goal of the variant `model_disk_priority_one` means meeting its task.** -/
theorem model_disk_priority_one_solves (alg : model_disk_priority_one.Algo) (w : OneExit)
    (h : model_disk_priority_one.Solves alg w) : model_disk_priority_one.goal alg w :=
  GoalQueen.taskQueen h

/-- **Statement.**  A queen and one servant evacuate the queen in `4.81854` at most
and `4.56798` at least [Czyzowicz2018GodSaveQueen]
[Georgiou2025WeightedDisk].  Not proved here. -/
def stmt_disk_priority_one_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_priority_one.Algo => model_disk_priority_one.Solves alg)
    (fun alg => alg.T) 4.56798 4.81854

end MobilityMatters.Survey.EvacuationDisk
