module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskPriority

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskPriority`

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

/-- **Priority evacuation, disk** [Czyzowicz2018Priority].  Only the queen has to
reach the exit; the servants only help her.  The queen is the first robot, and the
number of servants is chosen by the algorithm. -/
noncomputable def model_disk_priority : Model where
  assumptions := Claims.evacuation.assumptions_disk_priority
  World := OneExit
  Algo := Σ k : ℕ, UnitStrategy (k + 1) OneExit OneExit.exits
  goal alg w := TaskQueen alg.2.γ OneExit.exits 0 w
  Solves alg w := GoalQueen alg.2.γ OneExit.exits alg.2.T 0 w
  team _ := 0
  size _ := 1
  edges _ := 0
  degree _ := 2
  agents alg := alg.1 + 1
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.2.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.2.T

/-- The model of the variant `model_disk_priority` carries the assumptions the survey records
for that variant. -/
theorem model_disk_priority_assumptions :
    model_disk_priority.assumptions = Claims.evacuation.assumptions_disk_priority := rfl

/-- **Solving the goal of the variant `model_disk_priority` means meeting its task.** -/
theorem model_disk_priority_solves (alg : model_disk_priority.Algo) (w : OneExit)
    (h : model_disk_priority.Solves alg w) : model_disk_priority.goal alg w :=
  GoalQueen.taskQueen h

end MobilityMatters.Survey.EvacuationDisk
