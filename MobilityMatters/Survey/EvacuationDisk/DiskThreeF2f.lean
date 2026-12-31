module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeF2f

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskThreeF2f`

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

/-- **Three face-to-face robots, disk** [Czyzowicz2014Evacuating].  The survey records
the bounds `4.519 ≤ T ≤ 3 + 2π/3`. -/
noncomputable def model_disk_three_f2f : Model where
  assumptions := Claims.evacuation.assumptions_disk_three_f2f
  World := OneExit
  Algo := F2FStrategy 3 OneExit OneExit.exits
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

/-- The model of the variant `model_disk_three_f2f` carries the assumptions the survey records
for that variant. -/
theorem model_disk_three_f2f_assumptions :
    model_disk_three_f2f.assumptions = Claims.evacuation.assumptions_disk_three_f2f := rfl

/-- **Solving the goal of the variant `model_disk_three_f2f` means meeting its task.** -/
theorem model_disk_three_f2f_solves (alg : model_disk_three_f2f.Algo) (w : OneExit)
    (h : model_disk_three_f2f.Solves alg w) : model_disk_three_f2f.goal alg w :=
  GoalAll.taskAll h

/-- **Statement.**  Three face-to-face robots need between `4.519` and
`3 + 2π/3 ≈ 5.09` [Czyzowicz2014Evacuating].  Not proved here, for the same
reason. -/
def stmt_disk_three_f2f_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_three_f2f.Algo => model_disk_three_f2f.Solves alg)
    (fun alg => alg.T) 4.519 (3 + 2 * Real.pi / 3)

end MobilityMatters.Survey.EvacuationDisk
