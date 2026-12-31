module

public import MobilityMatters.Survey.EvacuationLineNative.F2F
public import MobilityMatters.Survey.EvacuationLineNative.Wireless
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeF2f
public import MobilityMatters.Survey.Evacuation.Models.LinePriorityF2f
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct

@[expose] public section

/-! Scope and non-interference of the task-local deadline interpretation.
These are interface invariants, not additional exploration/evacuation results.

Stated over the composed engine (`Compose.assemble axes goal P`, built from the parts `P`) since
task 90 (16 Nov 2026).  The task-local record of the composed engine is
`withDeadline alg (P.goal.deadline P.domain P.speeds alg w)` (the reference engine's
`taskStrategy`).  The reference statements over `Assemble.Search.assemble` are kept, verbatim, in
`Assemble/Search/RestateCheckCleanup.lean` (`<name>_old`), with the checks that relate them to these:
the statements about a fixed variant are equal by `rfl`, and the generic ones are carried across by
`SplitCheck.assemble_eq_compose` and the equality of the deadlines (`deadline_restate`). -/
namespace MobilityMatters.Survey.EvacuationLine.Native.Contract
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The task-local record can differ ONLY in its scalar deadline field. -/
theorem only_deadline (P : Parts) (alg : SearchStrategy) (w : SearchInstance) :
    withDeadline alg (P.goal.deadline P.domain P.speeds alg w) =
      {alg with T := (withDeadline alg (P.goal.deadline P.domain P.speeds alg w)).T} := rfl

/-- Algorithm admissibility is not a per-world correctness filter. -/
theorem algorithm_type (axes : SearchAxes) (goal : SearchGoal) (P : Parts) :
    (assemble axes goal P).Algo = {alg : SearchStrategy // Admissible P alg} := rfl

theorem world_type (axes : SearchAxes) (goal : SearchGoal) (P : Parts) :
    (assemble axes goal P).World = {w : SearchInstance // WellFormed P w} := rfl

theorem original_admission (axes : SearchAxes) (goal : SearchGoal) (P : Parts)
    (a : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).admits a w ↔ w.1.k = a.1.k := Iff.rfl

/-- The measured cost remains a ratio, not the distance-multiplied deadline. -/
theorem original_cost (axes : SearchAxes) (goal : SearchGoal) (P : Parts)
    (h : P.goal.measure = Family.Evacuation.measure) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hd : P.domain.boundaryStart = false) (hr : P.domain.rays = false)
    (a : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).cost a w = a.1.dist.expect (fun _ => a.1.T) := by
  show a.1.dist.expect (fun _ => P.goal.measure P.domain P.speeds a.1 w.1) = _
  rw [h, hs]
  unfold Family.Evacuation.measure
  cases hl : P.domain.line
  · simp only [cond_false, hd, hr]
  · rfl

/-- With distinct speeds on the line the measured ratio is the strategy's `speedBound` at the
speeds of the instance (11 Nov 2026). -/
theorem original_cost_distinct (axes : SearchAxes) (goal : SearchGoal) (P : Parts)
    (h : P.goal.measure = Family.Evacuation.measure) (hd : P.domain = Family.Domain.Line.meaning)
    (hs : P.speeds = Model.Speeds.Distinct.meaning)
    (a : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).cost a w = a.1.dist.expect (fun _ => a.1.speedBound w.1.speeds) := by
  show a.1.dist.expect (fun _ => P.goal.measure P.domain P.speeds a.1 w.1) = _
  rw [h, hd, hs]
  rfl

theorem original_goal (axes : SearchAxes) (goal : SearchGoal) (P : Parts)
    (a : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).goal a w ↔ a.1.k = w.1.k ∧
      P.movement.constrain P.domain.closedFence a.1 w.1 (P.goal.task P.algorithm a.1 w.1) :=
  Iff.rfl

/-- Linear search ALREADY scales distance: do not scale it again. -/
theorem linear_search_unchanged (alg : SearchStrategy) (w : SearchInstance) :
    withDeadline alg (Family.LinearSearch.Goal.Search.meaning.deadline Family.Domain.Line.meaning
      Model.Speeds.Equal.meaning alg w) = alg := rfl

/-- Fixed-radius disk evacuation still uses an absolute deadline. -/
theorem disk_unchanged (alg : SearchStrategy) (w : SearchInstance) :
    withDeadline alg (Models.parts_disk_three_f2f.goal.deadline Models.parts_disk_three_f2f.domain
      Models.parts_disk_three_f2f.speeds alg w) = alg := rfl

/-- Weighted evacuation already has its own scaling rule. -/
theorem weighted_unchanged (alg : SearchStrategy) (w : SearchInstance) :
    withDeadline alg (Family.Evacuation.Goal.Weighted.meaning.deadline Models.parts_line_f2f.domain
      Models.parts_line_f2f.speeds alg w) = alg := rfl

/-- Distinct-speed line evacuation is normalised by the **slowest** robot
[Bampas2019Speeds, Section 2]: the deadline is the ratio times the distance divided by the
smaller of the two speeds of the instance (the goal's `deadline`).  (Until 5 November 2026 the
deadline was left unscaled; the normalisation is now explicit.) -/
theorem distinct_speed_normalised (alg : SearchStrategy) (w : SearchInstance) :
    (withDeadline alg (Models.parts_line_f2f.goal.deadline Models.parts_line_f2f.domain
      Model.Speeds.Distinct.meaning alg w)).T =
      alg.speedBound w.speeds * dist w.start w.hidden / min (w.speeds 0) (w.speeds 1) := rfl

/-- Priority evacuation on the line is a competitive ratio too: the queen's deadline is the
ratio times the distance of the exit [Georgiou2023WeightedLine]. -/
theorem queen_line_scaled (alg : SearchStrategy) (w : SearchInstance) :
    (withDeadline alg (Models.parts_line_priority_f2f.goal.deadline
      Models.parts_line_priority_f2f.domain Models.parts_line_priority_f2f.speeds alg w)).T =
      alg.T * dist w.start w.hidden := rfl

/-- On the star of rays the deadline is the strategy's ratio for the number of rays times the
distance of the exit (hub task 228, EV-rays-deadline, 20 Nov 2026; until then the rays deadline
was the absolute `alg.T`, `rays_unchanged`). -/
theorem rays_scaled (alg : SearchStrategy) (w : SearchInstance) :
    (withDeadline alg (Models.parts_line_f2f.goal.deadline Family.Domain.Rays.meaning
      Models.parts_line_f2f.speeds alg w)).T = alg.raysBound w.rays * dist w.start w.hidden := rfl

#print axioms only_deadline
#print axioms original_cost
#print axioms original_goal
end MobilityMatters.Survey.EvacuationLine.Native.Contract
