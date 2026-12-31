module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.FetchTwoWireless

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `FetchTwoWireless`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/EvacuationDisk.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `EvacuationDisk.lean` (`scripts/split_claims_readers.py`).

Superseded by `Assemble/Search/Fetch` (hub task 91). This model has no
wireless information constraint and does not restrict the arc to `[0, π]`.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] §1.1, p. 2 | `model_fetch_two_wireless` | SUPERSEDED |
| Thm. 2.1, p. 6 | `stmt_fetch_two_wireless_optimal` | SUPERSEDED |
-/

namespace MobilityMatters.Survey.EvacuationDisk

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization
variable {k : ℕ}

/-- **Two wireless robots, search-and-fetch, disk** [Georgiou2019SearchFetch].  A
treasure lies at an unknown point of the boundary, at arc distance `α` from the exit;
some robot has to carry the treasure to the exit. -/
noncomputable def model_fetch_two_wireless : Model where
  assumptions := Claims.evacuation.assumptions_fetch_two_wireless
  World := FetchInstance
  Algo := UnitStrategy 2 FetchInstance FetchInstance.exits
  goal alg w := TaskFetch alg.γ FetchInstance.exits (fun w => w.treasure) w
  Solves alg w := GoalFetch alg.γ FetchInstance.exits alg.T (fun w => w.treasure) w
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

/-- The model of the variant `model_fetch_two_wireless` carries the assumptions the survey records
for that variant. -/
theorem model_fetch_two_wireless_assumptions :
    model_fetch_two_wireless.assumptions = Claims.evacuation.assumptions_fetch_two_wireless := rfl

/-- **Solving the goal of the variant `model_fetch_two_wireless` means meeting its task.** -/
theorem model_fetch_two_wireless_solves (alg : model_fetch_two_wireless.Algo) (w : FetchInstance)
    (h : model_fetch_two_wireless.Solves alg w) : model_fetch_two_wireless.goal alg w :=
  GoalFetch.taskFetch h

/-- Superseded legacy statement. It uses the upper expression from
[Georgiou2019SearchFetch] Thm. 2.1 in an optimality claim over all world arcs.
The paper gives a wireless upper bound and leaves the lower bound open. -/
def stmt_fetch_two_wireless_optimal (α : ℝ) : Prop :=
  OptimalTime
    (fun alg : model_fetch_two_wireless.Algo => model_fetch_two_wireless.Solves alg)
    (fun alg => alg.T) (1 + Real.pi - α + 4 * Real.sin (α / 2))

end MobilityMatters.Survey.EvacuationDisk
