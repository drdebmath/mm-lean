module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeWireless

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskThreeWireless`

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

/-- **Three wireless robots, disk** [Czyzowicz2014Evacuating].  The survey records
the bounds `4.159 ≤ T < 4.22`. -/
noncomputable def model_disk_three_wireless : Model where
  assumptions := Claims.evacuation.assumptions_disk_three_wireless
  World := OneExit
  Algo := UnitStrategy 3 OneExit OneExit.exits
  goal alg w := TaskAll alg.γ OneExit.exits w
  Solves alg w := GoalAll alg.γ OneExit.exits alg.T w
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

/-- The model of the variant `model_disk_three_wireless` carries the assumptions the survey records
for that variant. -/
theorem model_disk_three_wireless_assumptions :
    model_disk_three_wireless.assumptions = Claims.evacuation.assumptions_disk_three_wireless := rfl

/-- **Solving the goal of the variant `model_disk_three_wireless` means meeting its task.** -/
theorem model_disk_three_wireless_solves (alg : model_disk_three_wireless.Algo) (w : OneExit)
    (h : model_disk_three_wireless.Solves alg w) : model_disk_three_wireless.goal alg w :=
  GoalAll.taskAll h

/-- **Statement.**  Three wireless robots need between `4.159` and `4.22`
[Czyzowicz2014Evacuating].  Not proved here, for the same reason. -/
def stmt_disk_three_wireless_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_three_wireless.Algo => model_disk_three_wireless.Solves alg)
    (fun alg => alg.T) 4.159 4.22

end MobilityMatters.Survey.EvacuationDisk
