module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskManyWireless

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskManyWireless`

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

/-- **Many wireless robots, disk** [Czyzowicz2014Evacuating].  The number of robots
is chosen by the algorithm; the survey records the time `3 + π/k + O(k^{-4/3})`. -/
noncomputable def model_disk_many_wireless : Model where
  assumptions := Claims.evacuation.assumptions_disk_many_wireless
  World := OneExit
  Algo := Σ k : ℕ, UnitStrategy k OneExit OneExit.exits
  goal alg w := TaskAll alg.2.γ OneExit.exits w
  Solves alg w := GoalAll alg.2.γ OneExit.exits alg.2.T w
  team _ := 0
  size _ := 1
  edges _ := 0
  degree _ := 2
  agents alg := alg.1
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.2.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.2.T

/-- The model of the variant `model_disk_many_wireless` carries the assumptions the survey records
for that variant. -/
theorem model_disk_many_wireless_assumptions :
    model_disk_many_wireless.assumptions = Claims.evacuation.assumptions_disk_many_wireless := rfl

/-- **Solving the goal of the variant `model_disk_many_wireless` means meeting its task.** -/
theorem model_disk_many_wireless_solves (alg : model_disk_many_wireless.Algo) (w : OneExit)
    (h : model_disk_many_wireless.Solves alg w) : model_disk_many_wireless.goal alg w :=
  GoalAll.taskAll h

end MobilityMatters.Survey.EvacuationDisk
