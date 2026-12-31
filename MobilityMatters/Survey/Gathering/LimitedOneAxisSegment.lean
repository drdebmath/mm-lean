module

public import MobilityMatters.Survey.Gathering.LimitedClassModels

@[expose] public section

/-!
# The relaxed goal of `gathering/limited_one_axis`: a horizontal segment (task #45, correction (c))

NOT GENERATED. Theorem 1 of [Poudel2021TimeOptimal] (p.4) solves, under one-axis agreement, a
**relaxed** gathering: "all the robots gather ... inside a horizontal line segment of length one
that is not known beforehand" (p.2; p.4: "gathering can be solved in O(D_E) time in the asynchronous
setting, when robots agree on one coordinate axis"). The generated model `model_limited_one_axis`
asks for gathering at a point, which is the variant's open question; the bounds of the paper for
this variant are therefore stated over a sibling model with the relaxed goal (coordinator
correction (c) of 16 Nov 2026). Nothing generated is changed.

* `OnHorizontalSegmentFrom s pos T`: from the time `T` on, every robot lies on one horizontal
  segment of length `s`, the same for all times `≥ T` (it is not fixed in advance: it is chosen by
  the run). Horizontal is perpendicular to the agreed North, the vertical axis (coordinate `1`,
  `Plane.oneAxisFrames`). `SegmentGathers s pos`: from some time on.
* `segmentGoal s`: the goal meaning with that goal on round runs and event runs; the condition on an
  instance is the one of the family `gathering` (connected start at the visibility radius). The
  variant has no faults (`faults = none`), so the goal reads every robot.
* `model_limited_one_axis_segment`: the parts of `limited_one_axis` with the goal
  `segmentGoal squareHalfSide` (the paper's unit segment at viewing range `√10`, rescaled to the
  model's radius `1`, like `squareHalfSide`), on the axes of the variant with the **known unit of
  distance** (`axes_limited_one_axis_known`; p.4 "Robots agree on the unit of distance measure",
  correction (d) of 16 Nov 2026), restricted to the square-confined programs, with `Δ₀`; its
  assumptions are the generated list of the variant, the known unit, the class of programs and the
  goal (`assumptions_limited_one_axis_segment`; `model_limited_one_axis_segment_toModel`, PROVED).
* `squareStart_limited_one_axis_segment`: the starts square-connected at `squareHalfSide`, the class
  of Theorem 1 ("for any initial connected configuration ... with the square connectivity range of
  √2", p.4).

| item | Lean | status |
|---|---|---|
| goal | `OnHorizontalSegmentFrom`, `SegmentGathers`, `segmentGoal` | DEFINED |
| model | `parts_limited_one_axis_segment`, `model_limited_one_axis_segment`, `assumptions_limited_one_axis_segment` | DEFINED |
| class of starts | `squareStart_limited_one_axis_segment` | DEFINED |
| relation | `model_limited_one_axis_segment_assumptions`, `model_limited_one_axis_segment_toModel`, `limited_one_axis_segment_events` | PROVED |
| non-vacuity | `model_limited_one_axis_segment_delta0_unbounded_on` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.ProgramClasses
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-- From the time `T` on, every robot lies on **one horizontal segment of length `s`**: there are
`x` and `y` such that at every time `t ≥ T` every robot has the second coordinate `y` and the first
coordinate in `[x, x + s]`. -/
def OnHorizontalSegmentFrom (s : ℝ) {k : ℕ} (pos : ℕ → Config k) (T : ℕ) : Prop :=
  ∃ x y : ℝ, ∀ t ≥ T, ∀ i, (pos t i) 1 = y ∧ x ≤ (pos t i) 0 ∧ (pos t i) 0 ≤ x + s

/-- The robots **gather on a horizontal segment of length `s`** not fixed in advance: from some time
on they all lie, and stay, on one such segment ([Poudel2021TimeOptimal] p.2, Theorem 1 p.4). -/
def SegmentGathers (s : ℝ) {k : ℕ} (pos : ℕ → Config k) : Prop :=
  ∃ T, OnHorizontalSegmentFrom s pos T

/-- The **goal meaning of the relaxed gathering** on a horizontal segment of length `s`. The
condition on an instance is the family's (`Family.Gathering.Goal.meaning`); the goal is read on
every robot (the variant is fault-free). -/
def segmentGoal (s : ℝ) : Family.Goal.Meaning where
  start := (Family.Gathering.Goal.meaning goal_limited_one_axis).start
  holdsRun _ {_} {k} {_} e _ := SegmentGathers s (fun t (i : Fin k) => (e.conf t i).1.1)
  holdsRunFrom _ {_} {k} {_} e _ T :=
    OnHorizontalSegmentFrom s (fun t (i : Fin k) => (e.conf t i).1.1) T
  holdsEv _ {_} pos _ _ _ := SegmentGathers s pos
  holdsEvFrom _ {_} pos _ _ _ T := OnHorizontalSegmentFrom s pos T

/-- The **parts** of `limited_one_axis` with the relaxed goal. -/
def parts_limited_one_axis_segment : Compose.Parts :=
  { parts_limited_one_axis with goal := segmentGoal squareHalfSide }

/-- The **assumptions of the segment model**: the square-confined list of the variant and the
relaxed goal. -/
def assumptions_limited_one_axis_segment : Assumptions :=
  assumptions_limited_one_axis_square ++ [("goal", "horizontal-segment")]

/-- **The square-confined model of `limited_one_axis` with the relaxed goal** of Theorem 1 of
[Poudel2021TimeOptimal] (p.4), with `Δ₀`. The lower bound `Ω(Δ₀)` of the paper (p.1, 2, 4) for this
variant is stated over it. -/
def model_limited_one_axis_segment : ModelWithDelta0 where
  toModel := { squareModel axes_limited_one_axis_known goal_limited_one_axis
    parts_limited_one_axis_segment rfl squareHalfSide with
    assumptions := assumptions_limited_one_axis_segment }
  delta0 w := worldDelta0 w.1

theorem model_limited_one_axis_segment_assumptions :
    model_limited_one_axis_segment.assumptions = assumptions_limited_one_axis_segment := rfl

/-- The segment model is the composition of the segment parts on the axes of `limited_one_axis`
with the known unit (correction (d)), restricted to the square-confined programs, with the unit,
the class and the goal in the assumptions. -/
theorem model_limited_one_axis_segment_toModel :
    model_limited_one_axis_segment.toModel = { (Compose.composeT
      axes_limited_one_axis_known goal_limited_one_axis parts_limited_one_axis_segment
        rfl).onPrograms
      (fun u : Compose.UniformAlgo (parts_limited_one_axis_segment.readings
        axes_limited_one_axis_known goal_limited_one_axis) goal_limited_one_axis =>
        SquareMove parts_limited_one_axis_segment axes_limited_one_axis_known
          goal_limited_one_axis squareHalfSide u.1) with
      assumptions := assumptions_limited_one_axis_segment } := rfl

/-- The segment model runs on event runs (the class `SquareMove` reads those). -/
theorem limited_one_axis_segment_events :
    (parts_limited_one_axis_segment.readings axes_limited_one_axis_known
      goal_limited_one_axis).events := by
  refine ⟨?_, rfl⟩; show PlaneScheduler.async = .async; rfl

/-- The **square-connected starts** of `model_limited_one_axis_segment` (Theorem 1 of
[Poudel2021TimeOptimal], p.4). -/
def squareStart_limited_one_axis_segment (w : model_limited_one_axis_segment.World) : Prop :=
  SquareConnectedStart squareHalfSide w.1

theorem model_limited_one_axis_segment_delta0_unbounded_on :
    model_limited_one_axis_segment.Delta0UnboundedOn squareStart_limited_one_axis_segment := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    lineConfig_squareConnected k (by omega), hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

end

end MobilityMatters.Survey.Gathering.Models
