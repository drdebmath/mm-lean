module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Formalization.Claims.Evacuation.FetchTwoF2f

@[expose] public section

/-!
# The models of `EvacuationDisk` for the variant `FetchTwoF2f`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/EvacuationDisk.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `EvacuationDisk.lean` (`scripts/split_claims_readers.py`).

Superseded by `Assemble/Search/Fetch` (hub task 91). In this model the arc
parameter has no `[0, π]` constraint, so the chord condition admits both
`α` and `2π - α`. Only exit visits count as news.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] §1.1, p. 2 | `model_fetch_two_f2f` | SUPERSEDED |
| Thms. 3.1 and 4.1 | `stmt_fetch_two_f2f_between` | SUPERSEDED |
-/

namespace MobilityMatters.Survey.EvacuationDisk

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization
variable {k : ℕ}

/-- **Two face-to-face robots, search-and-fetch, disk** [Georgiou2019SearchFetch]. -/
noncomputable def model_fetch_two_f2f : Model where
  assumptions := Claims.evacuation.assumptions_fetch_two_f2f
  World := FetchInstance
  Algo := F2FStrategy 2 FetchInstance FetchInstance.exits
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

/-- The model of the variant `model_fetch_two_f2f` carries the assumptions the survey records
for that variant. -/
theorem model_fetch_two_f2f_assumptions :
    model_fetch_two_f2f.assumptions = Claims.evacuation.assumptions_fetch_two_f2f := rfl

/-- **Solving the goal of the variant `model_fetch_two_f2f` means meeting its task.** -/
theorem model_fetch_two_f2f_solves (alg : model_fetch_two_f2f.Algo) (w : FetchInstance)
    (h : model_fetch_two_f2f.Solves alg w) : model_fetch_two_f2f.goal alg w :=
  GoalFetch.taskFetch h

/-- Superseded legacy statement using the upper expression from
[Georgiou2019SearchFetch] Thm. 3.1 and the first lower branch from Thm. 4.1.
The argument `α` determines the bounds while the worlds range over all arcs. -/
def stmt_fetch_two_f2f_between (α : ℝ) : Prop :=
  OptimalTimeBetween
    (fun alg : model_fetch_two_f2f.Algo => model_fetch_two_f2f.Solves alg)
    (fun alg => alg.T) (1 + Real.pi / 3 + 4 * Real.sin (α / 2))
    (1 + Real.pi - α / 2 + 3 * Real.sin (α / 2))

end MobilityMatters.Survey.EvacuationDisk
