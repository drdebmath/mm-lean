module

public import MobilityMatters.Survey.GatheringGraphs.Goal
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Anonymous
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Byzantine
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Homonymous
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Labelled
public import MobilityMatters.Formalization.Claims.GatheringGraphs.WeakByzantine

@[expose] public section

/-!
# The assumption checks of the family `GatheringGraphs`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.GatheringGraphs.Goal`
namespace MobilityMatters.Survey.GatheringGraphs

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Schedule
open MobilityMatters.Specs
variable {k : ℕ} {V : Type*}

/-- The assumptions the survey records for the five variants of the family: the
`anonymous` variant assumes a static undirected graph, synchronous rounds and no
faults; the `labelled` and the `homonymous` ones add distinct resp. possibly equal
identifiers; the `weak-byzantine` and the `byzantine` ones add `f` weakly resp.
strongly Byzantine agents. -/
theorem variant_assumptions :
    (("dynamics", "static") ∈ Claims.gathering_graphs.assumptions_anonymous) ∧
      (("direction", "undirected") ∈ Claims.gathering_graphs.assumptions_anonymous) ∧
      (("timing", "sync") ∈ Claims.gathering_graphs.assumptions_anonymous) ∧
      (("faults", "none") ∈ Claims.gathering_graphs.assumptions_anonymous) ∧
      (("ids", "unique") ∈ Claims.gathering_graphs.assumptions_labelled) ∧
      (("ids", "homonymous") ∈ Claims.gathering_graphs.assumptions_homonymous) ∧
      (("faults", "weak-byzantine") ∈ Claims.gathering_graphs.assumptions_weak_byzantine) ∧
      (("faults", "strong-byzantine") ∈ Claims.gathering_graphs.assumptions_byzantine) := by
  simp [Claims.gathering_graphs.assumptions_anonymous,
    Claims.gathering_graphs.assumptions_labelled,
    Claims.gathering_graphs.assumptions_homonymous,
    Claims.gathering_graphs.assumptions_weak_byzantine,
    Claims.gathering_graphs.assumptions_byzantine]

end MobilityMatters.Survey.GatheringGraphs
