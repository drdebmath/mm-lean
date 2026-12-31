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
The polygon upper monitors the cyclic edges. The lower allows all pairs. -/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.SegmentSearch

namespace segment_search

section any_known

/-- The survey's explicit assumptions; common frame, clock, origin start and segment visibility are family requirements. -/
def assumptions_any_known : Assumptions :=
  [("distance", "known"), ("faults", "none"), ("speeds", "equal"), ("task", "search")]

/-- STATED ONLY. The expanding $k$-gon of the unknown-distance setting; it does not use $d$ (Theorem 4.1). common coordinate frame and clock -/
def obligation_Kranakis2026Segment_any_known_0 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
  ∀ d : ℝ, 0 < d →
  RClaim (modelKnown .cyclic k d assumptions_any_known) (Bound.exact k) Bound.finite Bound.finite
    (RBound.atMost (1 / Real.cos (Real.pi / (k : ℝ))))

/-- STATED ONLY. Lemma 4.5 and Theorem 4.1 of [Kranakis2026Segment]; Lemma 4.5 adapts Section 2 of [Acharjee2019Shoreline] to a fixed distance. deterministic; $k \\ge 3$, targets on the circle of radius $d$, $d$ known; for $k \\ge 4$ a direct argument: at any time $T < d/\\cos(\\pi/k)$ some open cone of angle $2\\pi/k$ at the origin holds no robot, and no robot has touched the line tangent to the circle on its bisector; for $k = 3$ from Theorem 1 of [Dobrev2020Shoreline] (shoreline search at known distance, bound 2) -/
def obligation_lb_Kranakis2026Segment_any_known_0 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
  ∀ d : ℝ, 0 < d →
  let M := modelKnown .all k d assumptions_any_known
  ∀ T : M.Algo, (∀ x : M.World, M.Solves T x) →
    ∀ ε : ℝ, 0 < ε → ∃ x : M.World, 1 / Real.cos (Real.pi / (k : ℝ)) - ε ≤ M.cost T x

end any_known

end segment_search

end Claims
