module

public import MobilityMatters.Survey.Gathering.LimitedClassModels
public import MobilityMatters.Survey.Gathering.LimitedOneAxisSegment

@[expose] public section

/-!
# Statement preview: the `Δ₀` time bounds of `gathering/limited_compass_rigid`,
`gathering/limited_one_axis` and `gathering/limited_fsync` (task #45, step 2a, 15 Nov 2026;
corrections of 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Gathering/{LimitedCompassRigid,LimitedOneAxis,LimitedFsync}.lean`, namespace
`Claims.gathering`, for the entries the coordinator approved (APPROVAL #45, notes of 15 Nov 2026;
FOLLOW-UP #45 of 16 Nov 2026). They are written here in the namespace `Previews.gathering` so that
they do not clash with the generated names. Each is a statement only: no proof is given (status
STATED ONLY).

The model argument is a `ModelWithDelta0`; `⌈M.delta0 w⌉₊` is `Δ₀` rounded up (approved).
* **The known unit of distance** (correction (d)): the intended models are built on the generated
  axes with `unit := .known` (`axes_*_known`): [Poudel2021TimeOptimal] p.4 "Robots agree on the
  unit of distance measure"; [Castenow2022Unifying] p.23:2, frames only "rotated and inverted",
  and Definition 3 (p.23:8) uses the absolute threshold `c = 1/2`. With the default `variable`
  unit the adversary could rescale frames at every *Look*, which neither paper allows. Since hub
  task #98 (25 Nov 2026) the generated axes have the known unit as well (`PLANE_UNIT_ROUTING`).
* **The class of programs is in the assumption hypothesis** (correction (a)): each row asks for the
  generated list of its variant followed by `("unit", "known")` and `("programs", "square-confined")`
  or `("programs", "hull-confined")` (and, for `limited_one_axis`, `("goal", "horizontal-segment")`),
  the lists of `Survey/Gathering/LimitedClassModels.lean` and
  `Survey/Gathering/LimitedOneAxisSegment.lean`; the unrestricted generated models do not meet it.
* **The class of starts** (correction (b)): the rows of [Poudel2021TimeOptimal] take the parameter
  `instances` (the convention of the generated rows with a class of instances, e.g.
  `Claims.gathering_oblivious_graphs.obligation_optimal_time_hypercube_rr`): the starts
  square-connected at the square connectivity range of p.4 (`SquareConnectedStart squareHalfSide`;
  `squareStart_limited_compass_rigid`, `squareStart_limited_one_axis_segment`). A proof counts only
  bound to that class; the class is inhabited and `Δ₀` is unbounded on it
  (`*_delta0_unbounded_on`, PROVED).
* **The relaxed goal** (correction (c)): the row of `limited_one_axis` is stated over
  `model_limited_one_axis_segment` (all robots eventually lie, and stay, on one horizontal segment
  of length `1/√10`, Theorem 1 p.4), not over the point goal of the generated model.

The intended models and their `intended_model_*_assumptions` (by `rfl`) are at the end.

Time is in epochs ([Poudel2021TimeOptimal] p.6) or rounds ([Castenow2022Unifying], FSYNC, where
an epoch is a round); the model's time is epochs. `Δ₀` is in the model's unit (visibility radius
`1`); the paper's `D_E` (viewing range `√10`) is `√10 · Δ₀`, the same up to a constant.

| entry | source | Lean | status |
|---|---|---|---|
| limited-compass-rigid, lower bound 0 (`Ω(Δ₀)`) | [Poudel2021TimeOptimal] p.1, 2, 4 (asserted as trivial; no theorem) | `obligation_lb_Poudel2021TimeOptimal_limited_compass_rigid_0` | STATED ONLY |
| limited-compass-rigid, optimality time (`Θ(Δ₀)`) | [Poudel2021TimeOptimal] Thm 3 p.21 and the above | `obligation_optimal_time_limited_compass_rigid` | STATED ONLY |
| limited-one-axis, lower bound 0 (`Ω(Δ₀)`, relaxed goal) | [Poudel2021TimeOptimal] p.1, 2, 4 (asserted as trivial; no theorem); goal of Thm 1 p.4 | `obligation_lb_Poudel2021TimeOptimal_limited_one_axis_0` | STATED ONLY |
| limited-fsync, lower bound 0 (`Ω(Δ₀²)`) | [Castenow2022Unifying] Thm 4 p.23:9 (proof App. A.1) | `obligation_lb_Castenow2022Unifying_limited_fsync_0` | STATED ONLY |
| limited-fsync, optimality time (`Θ(Δ₀²)` in the class) | [Castenow2022Unifying] Thm 5 p.23:9 and Thm 4 | `obligation_optimal_time_limited_fsync` | STATED ONLY |
| near-gathering/ssync-disoriented, lower bound 0 and optimality time | — | none | NOT STATED (report-only, APPROVAL D2) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace gathering

/-- **Survey lower bound [Poudel2021TimeOptimal]** on the measure `time`: at least
\\Omega(\\Delta_0). Bottleneck: distance.
Preconditions: `Δ₀` = Euclidean diameter of the initial configuration; called the trivial lower
bound in [Poudel2021TimeOptimal]: a robot moves at most a constant distance per cycle, inside its
axis-aligned `2 × 2` square.
Source: [Poudel2021TimeOptimal] (Information 12:448), **asserted as trivial, no theorem**: p.1
(abstract) "the trivial time lower bound for this problem is Ω(D_E)"; p.2 "Ω(D_E) is the trivial
time lower bound for robots to meet at a single point"; p.4 "the trivial time lower bound for
gathering under limited visibility starting from any initial configuration of N ≥ 1 robots is
Ω(D_E)". `D_E` (p.2) is "the greatest Euclidean distance between any pair of robots"; the moves
inside the square are the paper's model (p.4).
Programs: square-confined (`("programs", "square-confined")`, p.4).
The precondition on the **instances**: the class is a parameter `instances` of the obligation. The
class: the starts square-connected at the square connectivity range of p.4,
`Survey.Gathering.Models.squareStart_limited_compass_rigid` (`SquareConnectedStart
squareHalfSide`), the starts of Theorem 3. A proof counts only bound to that class, with a witness
that it is inhabited (`model_limited_compass_rigid_square_delta0_unbounded_on`).
Intended model: `model_limited_compass_rigid_square`. -/
def obligation_lb_Poudel2021TimeOptimal_limited_compass_rigid_0 (M : ModelWithDelta0)
    (hassumptions :
      M.assumptions = MobilityMatters.Survey.Gathering.Models.assumptions_limited_compass_rigid_square)
    (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => ⌈M.delta0 w⌉₊) instances

/-- **Survey optimality**: the measure `time` of the variant "Limited visibility with a compass,
rigid, ASYNC" is tight. $\\Theta(\\Delta_0)$ epochs.
Upper side: [Poudel2021TimeOptimal] Theorem 3, p.21: with both axes agreed (compass), rigid
moves, ASYNC, from any initial configuration connected at the square connectivity range, the robots
gather at a point in `O(D_E)` epochs; agents and memory left `finite`, no colours, as in the result
row.
Lower side: `obligation_lb_Poudel2021TimeOptimal_limited_compass_rigid_0` (p.1, 2, 4; asserted as
trivial). The paper calls the algorithm "asymptotically time-optimal" (p.1, p.24); it writes no
`Θ`.
Programs: square-confined (`("programs", "square-confined")`, p.4).
The precondition on the **instances**: both sides on the class `instances`, the starts
square-connected at the square connectivity range of p.4,
`Survey.Gathering.Models.squareStart_limited_compass_rigid`, Theorem 3's scope. A proof counts only
bound to that class, with a witness that it is inhabited
(`model_limited_compass_rigid_square_delta0_unbounded_on`).
Intended model: `model_limited_compass_rigid_square`. -/
def obligation_optimal_time_limited_compass_rigid (M : ModelWithDelta0)
    (hassumptions :
      M.assumptions = MobilityMatters.Survey.Gathering.Models.assumptions_limited_compass_rigid_square)
    (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M.toModel instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite)
    (Bound.bigO (fun w => ⌈M.delta0 w⌉₊)) (fun w => ⌈M.delta0 w⌉₊)

/-- **Survey lower bound [Poudel2021TimeOptimal]** on the measure `time`: at least
\\Omega(\\Delta_0). Bottleneck: distance.
Precondition: `Δ₀` = Euclidean diameter of the initial configuration.
Source: [Poudel2021TimeOptimal], **asserted as trivial, no theorem**, p.1, 2 and 4 (as for
`limited_compass_rigid`); p.2: "Ω(D_E) is the trivial time lower bound for robots to meet at a
single point (or to position within a small area)".
Goal: the **relaxed** gathering of Theorem 1 (p.4) under one-axis agreement: all robots eventually
lie, and stay, on one horizontal segment of length one not known beforehand (p.2), `1/√10` at the
model's unit (`("goal", "horizontal-segment")`, `model_limited_one_axis_segment`); not the point
goal of the generated model, which is the variant's open question.
Programs: square-confined (`("programs", "square-confined")`, p.4: the moves inside the `2 × 2`
square are the paper's model, APPROVAL D1).
The precondition on the **instances**: the class is a parameter `instances` of the obligation. The
class: the starts square-connected at the square connectivity range of p.4,
`Survey.Gathering.Models.squareStart_limited_one_axis_segment`, the starts of Theorem 1. A proof
counts only bound to that class, with a witness that it is inhabited
(`model_limited_one_axis_segment_delta0_unbounded_on`).
Intended model: `model_limited_one_axis_segment`. -/
def obligation_lb_Poudel2021TimeOptimal_limited_one_axis_0 (M : ModelWithDelta0)
    (hassumptions :
      M.assumptions = MobilityMatters.Survey.Gathering.Models.assumptions_limited_one_axis_segment)
    (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => ⌈M.delta0 w⌉₊) instances

/-- **Survey lower bound [Castenow2022Unifying]** on the measure `time`: at least
\\Omega(\\Delta_0^2). Bottleneck: locality.
Preconditions: only for protocols that move inside the local convex hull of the neighbourhood;
`Δ₀` = largest initial distance between two robots.
Source: [Castenow2022Unifying] (arXiv:2206.07567v4), Theorem 4, p.23:9 (proof App. A.1, p.23:22):
"There exists an initial configuration such that every discrete gathering protocol P that ensures
target_i^P(t) ∈ hull_i^t for all robots r_i and all rounds t ∈ N0, requires Ω(∆²) rounds to
gather n robots"; FSYNC (p.3); `∆ := diam(0)` (§2, p.23:6).
Programs: hull-confined (`("programs", "hull-confined")`). `HullConfined` quantifies over every
view, not only the views of admitted runs; the extra views come from no admitted run, so Theorem 4
still implies this bound.
Intended model: `model_limited_fsync_hull` (known unit, p.23:2). -/
def obligation_lb_Castenow2022Unifying_limited_fsync_0 (M : ModelWithDelta0)
    (hassumptions :
      M.assumptions = MobilityMatters.Survey.Gathering.Models.assumptions_limited_fsync_hull) :
    Prop :=
  NeedsOmegaTimeT M.toModel (fun w => ⌈M.delta0 w⌉₊ ^ 2)

/-- **Survey optimality**: the measure `time` of the variant "Limited visibility, FSYNC,
disoriented" is tight. Tight within the class of local convex-hull protocols; for arbitrary
protocols only the trivial bound is known.
Upper side: [Castenow2022Unifying] Theorem 5, p.23:9: "Every λ-contracting gathering protocol
gathers all robots in ... ∈ O(∆²) rounds"; a λ-contracting protocol's target is a λ-centred point
of `hull_i^t` (Definition 2, p.23:8), so it is hull-confined; Go-To-The-Center is one (§3.3).
`HullConfined` quantifies over every view, not only the views of admitted runs; a λ-contracting
protocol is defined on every configuration, so it is in the class.
Lower side: `obligation_lb_Castenow2022Unifying_limited_fsync_0` (Theorem 4). Both are stated in
the hull-confined class only (`("programs", "hull-confined")`); the `Ω(Δ₀²)` for every protocol is
the variant's open question.
Intended model: `model_limited_fsync_hull`. -/
def obligation_optimal_time_limited_fsync (M : ModelWithDelta0)
    (hassumptions :
      M.assumptions = MobilityMatters.Survey.Gathering.Models.assumptions_limited_fsync_hull) :
    Prop :=
  ClaimT M.toModel Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.bigO (fun w => ⌈M.delta0 w⌉₊ ^ 2)) ∧
    obligation_lb_Castenow2022Unifying_limited_fsync_0 M hassumptions

/-! ## The intended models meet the assumption hypotheses -/

open MobilityMatters.Survey.Gathering.Models in
theorem intended_model_limited_compass_rigid_square_assumptions :
    model_limited_compass_rigid_square.assumptions = assumptions_limited_compass_rigid_square :=
  rfl

open MobilityMatters.Survey.Gathering.Models in
theorem intended_model_limited_one_axis_segment_assumptions :
    model_limited_one_axis_segment.assumptions = assumptions_limited_one_axis_segment := rfl

open MobilityMatters.Survey.Gathering.Models in
theorem intended_model_limited_fsync_hull_assumptions :
    model_limited_fsync_hull.assumptions = assumptions_limited_fsync_hull := rfl

/-- The unrestricted generated models do **not** meet the class hypotheses: their assumption lists
are the generated ones, without the class of programs (correction (a)). -/
theorem generated_models_not_class :
    MobilityMatters.Survey.Gathering.Models.model_limited_compass_rigid.assumptions ≠
        MobilityMatters.Survey.Gathering.Models.assumptions_limited_compass_rigid_square ∧
      MobilityMatters.Survey.Gathering.Models.model_limited_one_axis.assumptions ≠
        MobilityMatters.Survey.Gathering.Models.assumptions_limited_one_axis_segment ∧
      MobilityMatters.Survey.Gathering.Models.model_limited_fsync.assumptions ≠
        MobilityMatters.Survey.Gathering.Models.assumptions_limited_fsync_hull := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end gathering

end Previews
