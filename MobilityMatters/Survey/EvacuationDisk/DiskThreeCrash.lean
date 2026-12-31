module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeCrash

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskThreeCrash`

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

/-- **Three wireless robots, one crash fault, disk** [Czyzowicz2017Faulty].  At most
one of the three robots may crash: it may stop moving, and it may fail to report the
exit.  The task ends when the last robot that has not crashed reaches the exit. -/
noncomputable def model_disk_three_crash : Model where
  assumptions := Claims.evacuation.assumptions_disk_three_crash
  World := OneExit
  Algo := CrashStrategy 3 1 OneExit OneExit.exits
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

/-- The model of the variant `model_disk_three_crash` carries the assumptions the survey records
for that variant. -/
theorem model_disk_three_crash_assumptions :
    model_disk_three_crash.assumptions = Claims.evacuation.assumptions_disk_three_crash := rfl

/-- **Solving the goal of the variant `model_disk_three_crash` means meeting its task.** -/
theorem model_disk_three_crash_solves (alg : model_disk_three_crash.Algo) (w : OneExit)
    (h : model_disk_three_crash.Solves alg w) : model_disk_three_crash.goal alg w :=
  GoalCrash.taskCrash h

/-- **Statement.**  With one crash-faulty robot among three, evacuation takes between
`5.082` and `6.309` [Czyzowicz2017Faulty].  Not proved here. -/
def stmt_disk_three_crash_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_three_crash.Algo => model_disk_three_crash.Solves alg)
    (fun alg => alg.T) 5.082 6.309

end MobilityMatters.Survey.EvacuationDisk
