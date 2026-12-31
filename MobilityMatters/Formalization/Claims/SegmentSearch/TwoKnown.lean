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
The supplied radius is fixed before choosing the tuple, and its direction is hidden.
For two robots the visibility conventions coincide. -/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.SegmentSearch

namespace segment_search

section two_known

/-- The survey's explicit assumptions; common frame, clock, origin start and segment visibility are family requirements. -/
def assumptions_two_known : Assumptions :=
  [("distance", "known"), ("faults", "none"), ("robots", "two"), ("speeds", "equal"), ("task", "search")]

/-- STATED ONLY. Introductory and current best (Theorem 2.1, Proposition 2.3): robot $\\sigma \\in \\{\\pm1\\}$ walks straight to $(\\sigma d/\\sqrt3, d)$, along the tangent to $(\\sigma\\sqrt3 d/2, d/2)$, along the circle to $(\\sigma d, 0)$, then straight down to $(\\sigma d, -d)$; the last point found is $(0, -d)$. common coordinate frame and clock -/
def obligation_Kranakis2026Segment_two_known_0 : Prop :=
  ∀ d : ℝ, 0 < d →
  RClaim (modelKnown .all 2 d assumptions_two_known) (Bound.exact 2) Bound.finite Bound.finite
    (RBound.atMost (1 + Real.sqrt 3 + Real.pi / 6))

/-- STATED ONLY. Theorem 2.1 with Lemma 2.5 of [Kranakis2026Segment]. deterministic; targets on the circle of radius $d$, $d$ known; any two 1-Lipschitz trajectories; from shoreline search at known distance (Theorem 3 of [Dobrev2020Shoreline]): a robot touches the line tangent at the target no later than the target is seen -/
def obligation_lb_Kranakis2026Segment_two_known_0 : Prop :=
  ∀ d : ℝ, 0 < d →
  let M := modelKnown .all 2 d assumptions_two_known
  ∀ T : M.Algo, (∀ x : M.World, M.Solves T x) →
    ∀ ε : ℝ, 0 < ε → ∃ x : M.World, 1 + Real.sqrt 3 + Real.pi / 6 - ε ≤ M.cost T x

end two_known

end segment_search

end Claims
