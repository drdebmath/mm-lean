module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskPriorityTwo

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskPriorityTwo`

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

/-- **Priority evacuation with two servants, disk** [Czyzowicz2018GodSaveQueen].  A
queen and two servants. -/
noncomputable def model_disk_priority_two : Model where
  assumptions := Claims.evacuation.assumptions_disk_priority_two
  World := OneExit
  Algo := UnitStrategy 3 OneExit OneExit.exits
  goal alg w := TaskQueen alg.γ OneExit.exits 1 w
  Solves alg w := GoalQueen alg.γ OneExit.exits alg.T 1 w
  team _ := 3
  size _ := 1
  edges _ := 0
  degree _ := 2
  agents _ := 3
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-- The model of the variant `model_disk_priority_two` carries the assumptions the survey records
for that variant. -/
theorem model_disk_priority_two_assumptions :
    model_disk_priority_two.assumptions = Claims.evacuation.assumptions_disk_priority_two := rfl

/-- **Solving the goal of the variant `model_disk_priority_two` means meeting its task.** -/
theorem model_disk_priority_two_solves (alg : model_disk_priority_two.Algo) (w : OneExit)
    (h : model_disk_priority_two.Solves alg w) : model_disk_priority_two.goal alg w :=
  GoalQueen.taskQueen h

/-- **Statement.**  A queen and two servants evacuate the queen in `3.8327` at most
and `3.6307` at least [Czyzowicz2018GodSaveQueen].  Not proved here. -/
def stmt_disk_priority_two_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_priority_two.Algo => model_disk_priority_two.Solves alg)
    (fun alg => alg.T) 3.6307 3.8327

end MobilityMatters.Survey.EvacuationDisk
