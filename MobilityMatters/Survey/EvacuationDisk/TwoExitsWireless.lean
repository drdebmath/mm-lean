module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.TwoExitsWireless

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `TwoExitsWireless`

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

/-- **Two wireless robots, two exits, disk** [Pattanayak2018TwoExits].  Two exits at
unknown positions; every robot has to reach one of them. -/
noncomputable def model_two_exits_wireless : Model where
  assumptions := Claims.evacuation.assumptions_two_exits_wireless
  World := TwoExits
  Algo := UnitStrategy 2 TwoExits TwoExits.exits
  goal alg w := TaskAll alg.γ TwoExits.exits w
  Solves alg w := GoalAll alg.γ TwoExits.exits alg.T w
  team _ := 2
  size _ := 2
  edges _ := 0
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-- The model of the variant `model_two_exits_wireless` carries the assumptions the survey records
for that variant. -/
theorem model_two_exits_wireless_assumptions :
    model_two_exits_wireless.assumptions = Claims.evacuation.assumptions_two_exits_wireless := rfl

/-- **Solving the goal of the variant `model_two_exits_wireless` means meeting its task.** -/
theorem model_two_exits_wireless_solves (alg : model_two_exits_wireless.Algo) (w : TwoExits)
    (h : model_two_exits_wireless.Solves alg w) : model_two_exits_wireless.goal alg w :=
  GoalAll.taskAll h

end MobilityMatters.Survey.EvacuationDisk
