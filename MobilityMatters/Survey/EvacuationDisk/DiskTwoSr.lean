module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoSr

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `DiskTwoSr`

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

/-- **Two robots, sender/receiver, disk** [Georgiou2022Asymmetric].  The first robot
can only send, the second one can only receive; the message reaches the receiver
instantly. -/
noncomputable def model_disk_two_sr : Model where
  assumptions := Claims.evacuation.assumptions_disk_two_sr
  World := OneExit
  Algo := SRStrategy 2 OneExit OneExit.exits {0}
  goal alg w := TaskAll alg.γ OneExit.exits w
  Solves alg w := GoalAll alg.γ OneExit.exits alg.T w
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

/-- The model of the variant `model_disk_two_sr` carries the assumptions the survey records
for that variant. -/
theorem model_disk_two_sr_assumptions :
    model_disk_two_sr.assumptions = Claims.evacuation.assumptions_disk_two_sr := rfl

/-- **Solving the goal of the variant `model_disk_two_sr` means meeting its task.** -/
theorem model_disk_two_sr_solves (alg : model_disk_two_sr.Algo) (w : OneExit)
    (h : model_disk_two_sr.Solves alg w) : model_disk_two_sr.goal alg w :=
  GoalAll.taskAll h

/-- **Statement.**  With one robot that can only send and one that can only receive,
the evacuation time lies strictly between the wireless and the face-to-face optima,
and `π + 2` suffices [Georgiou2022Asymmetric].  Not proved here. -/
def stmt_disk_two_sr_between : Prop :=
  OptimalTimeBetween
    (fun alg : model_disk_two_sr.Algo => model_disk_two_sr.Solves alg)
    (fun alg => alg.T) (1 + 2 * Real.pi / 3 + Real.sqrt 3) (Real.pi + 2)

end MobilityMatters.Survey.EvacuationDisk
