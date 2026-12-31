module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoSpeeds

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskTwoSpeeds`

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

/-- **Two robots with two different speeds, disk** [Lamprou2020Fast].  The first
robot moves at speed `1` and the second at speed `v ≥ 1`; the speed is part of the
instance, and the robots know it. -/
noncomputable def model_disk_two_speeds : Model where
  assumptions := Claims.evacuation.assumptions_disk_two_speeds
  World := SpeedsInstance
  Algo := SpeedStrategy 2 SpeedsInstance SpeedsInstance.exits SpeedsInstance.speed
  goal alg w := TaskAll alg.γ SpeedsInstance.exits w
  Solves alg w := GoalAll alg.γ SpeedsInstance.exits alg.T w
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

/-- The model of the variant `model_disk_two_speeds` carries the assumptions the survey records
for that variant. -/
theorem model_disk_two_speeds_assumptions :
    model_disk_two_speeds.assumptions = Claims.evacuation.assumptions_disk_two_speeds := rfl

/-- **Solving the goal of the variant `model_disk_two_speeds` means meeting its task.** -/
theorem model_disk_two_speeds_solves (alg : model_disk_two_speeds.Algo) (w : SpeedsInstance)
    (h : model_disk_two_speeds.Solves alg w) : model_disk_two_speeds.goal alg w :=
  GoalAll.taskAll h

end MobilityMatters.Survey.EvacuationDisk
