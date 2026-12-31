module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeByzantine

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskThreeByzantine`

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

/-- **Three wireless robots, one Byzantine fault, disk** [Czyzowicz2017Faulty].  At
most one of the three robots is Byzantine: it may stay silent or report a false exit.
The task ends when the last robot that has not crashed reaches the exit. -/
noncomputable def model_disk_three_byzantine : Model where
  assumptions := Claims.evacuation.assumptions_disk_three_byzantine
  World := OneExit
  Algo := ByzantineStrategy 3 1 OneExit OneExit.exits
  goal alg w := TaskCrash alg.γ OneExit.exits 1 w
  Solves alg w := GoalCrash alg.γ OneExit.exits alg.T 1 w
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

/-- The model of the variant `model_disk_three_byzantine` carries the assumptions the survey records
for that variant. -/
theorem model_disk_three_byzantine_assumptions :
    model_disk_three_byzantine.assumptions = Claims.evacuation.assumptions_disk_three_byzantine := rfl

/-- **Solving the goal of the variant `model_disk_three_byzantine` means meeting its task.** -/
theorem model_disk_three_byzantine_solves (alg : model_disk_three_byzantine.Algo) (w : OneExit)
    (h : model_disk_three_byzantine.Solves alg w) : model_disk_three_byzantine.goal alg w :=
  GoalCrash.taskCrash h

/-- **Statement.**  With one Byzantine robot among three, evacuation takes between
`5.948` and `6.921` [Czyzowicz2017Faulty].  Not proved here. -/
def stmt_disk_three_byzantine_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_three_byzantine.Algo => model_disk_three_byzantine.Solves alg)
    (fun alg => alg.T) 5.948 6.921

end MobilityMatters.Survey.EvacuationDisk
