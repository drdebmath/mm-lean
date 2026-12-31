module

public import MobilityMatters.Assemble.SegmentSearch.Model

@[expose] public section

/-! GENERATED FILE, by `scripts/formalize.py --family segment-search`.
STATED ONLY: obligations on concrete segment-search models.

[Kranakis2026Segment] §§1–1.1 (pp. 1–2), §3.2 (pp. 9–10) and §4.1 (pp. 15–16).
Labelled robots follow deterministic, 1-Lipschitz trajectories from a simultaneous origin
start in a common frame and clock. Waiting and arbitrarily many turns are allowed.
A stationary target is detected on the closed segment of two linked robots with distinct labels.
All targets in the domain are admitted independently of the trajectory tuple.
On successful targets, the cost is the attained first detection time divided by distance.
A miss fails the solve predicate.
One tuple must work at all positive radii.
For two robots the visibility conventions coincide.
The lower bound is on the three circles of Theorem 3.2,
with a tuple that may use this candidate set. -/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.SegmentSearch

namespace segment_search

section two_unknown

/-- The survey's explicit assumptions; common frame, clock, origin start and segment visibility are family requirements. -/
def assumptions_two_unknown : Assumptions :=
  [("distance", "unknown"), ("faults", "none"), ("robots", "two"), ("speeds", "equal"), ("task", "search")]

/-- [Kranakis2026Segment] Theorem 3.2 (p. 10): the radii 1/8, 1/4 and 1 are
known to the robots. The target circle and target direction are hidden. -/
noncomputable def model_two_unknown_three_circles : Model :=
  modelE .all assumptions_two_unknown

/-- STATED ONLY. Introductory and current best (Theorem 3.1): the robots follow two antipodal logarithmic spirals, so the visible segment is a diameter turning about the origin while it grows; ratio $e^{\\pi\\lambda}\\sqrt{1+\\lambda^2}/\\lambda$, minimised at $\\pi\\lambda^*(1+\\lambda^{*2}) = 1$, $\\lambda^* \\approx 0.2931$. Optimal only within this family of spirals. common coordinate frame and clock; exact spirals from the origin, with infinitely many turns as $t \\to 0$ -/
def obligation_Kranakis2026Segment_two_unknown_0 : Prop :=
  ∃ l : ℝ, 0 < l ∧ Real.pi * l * (1 + l ^ 2) = 1 ∧
    RClaim (modelUnknown .all 2 assumptions_two_unknown) (Bound.exact 2) Bound.finite Bound.finite
      (RBound.atMost (Real.exp (Real.pi * l) * Real.sqrt (1 + l ^ 2) / l))

/-- STATED ONLY. Theorem 3.2 of [Kranakis2026Segment]. Below this ratio, the robot that first reaches the unit circle stays within distance $1/8$ of a line through the origin until then (Lemma 3.7), so the other robot alone must reach the levels $\\pm1/8$, $\\pm1/4$ on the perpendicular line, which forces ratio 4 (Lemma 3.4). It exceeds the known-distance optimum $1+\\sqrt3+\\pi/6$ by $\\sqrt{17}/4 - 1 \\approx 0.031$. deterministic; targets on the three circles of radii $1/8$, $1/4$ and $1$ about the origin; holds even if the robots know these three radii; any two 1-Lipschitz trajectories (no symmetry assumed); scale-invariant: also with circles of radii $1$, $2$, $8$, so it holds when $d \\ge 1$ is promised -/
def obligation_lb_Kranakis2026Segment_two_unknown_0 : Prop :=
  let M := model_two_unknown_three_circles
  ∀ T : M.Algo, (∀ x : M.World, M.Solves T x) →
    ∀ ε : ℝ, 0 < ε → ∃ x : M.World, Real.sqrt 3 + Real.pi / 6 + Real.sqrt 17 / 4 - ε ≤ M.cost T x

/-- The three-circle lower bound implies the unrestricted lower bound by restriction. -/
theorem two_unknown_lower_of_three_circles
    (h : obligation_lb_Kranakis2026Segment_two_unknown_0) :
    RNeeds (modelUnknown .all 2 assumptions_two_unknown) (Real.sqrt 3 + Real.pi / 6 + Real.sqrt 17 / 4) := by
  apply lower_unknown_of_lower_E
  intro T hsol ε hε
  exact h T (fun x => hsol x trivial) ε hε

end two_unknown

end segment_search

end Claims
