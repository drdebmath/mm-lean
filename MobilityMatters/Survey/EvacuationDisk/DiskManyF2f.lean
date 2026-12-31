module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskManyF2f

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskManyF2f`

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

/-- **Many face-to-face robots, disk** [Czyzowicz2014Evacuating].  The number of
robots is chosen by the algorithm; the survey records the time `3 + 2π/k`. -/
noncomputable def model_disk_many_f2f : Model where
  assumptions := Claims.evacuation.assumptions_disk_many_f2f
  World := OneExit
  Algo := Σ k : ℕ, F2FStrategy k OneExit OneExit.exits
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

/-- The model of the variant `model_disk_many_f2f` carries the assumptions the survey records
for that variant. -/
theorem model_disk_many_f2f_assumptions :
    model_disk_many_f2f.assumptions = Claims.evacuation.assumptions_disk_many_f2f := rfl

/-- **Solving the goal of the variant `model_disk_many_f2f` means meeting its task.** -/
theorem model_disk_many_f2f_solves (alg : model_disk_many_f2f.Algo) (w : OneExit)
    (h : model_disk_many_f2f.Solves alg w) : model_disk_many_f2f.goal alg w :=
  GoalAll.taskAll h

end MobilityMatters.Survey.EvacuationDisk
