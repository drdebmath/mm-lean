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
The polygon upper monitors the cyclic edges. The lower allows all pairs. -/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Assemble.SegmentSearch

namespace segment_search

section any_unknown

/-- The survey's explicit assumptions; common frame, clock, origin start and segment visibility are family requirements. -/
def assumptions_any_unknown : Assumptions :=
  [("distance", "unknown"), ("faults", "none"), ("speeds", "equal"), ("task", "search")]

/-- STATED ONLY. Introductory and current best (Theorem 4.1, Lemma 4.2): robot $i$ walks straight in direction $2\\pi i/k$; a target at angle $\\varphi$ from the bisector of its sector is found at time $d\\cos\\varphi/\\cos(\\pi/k)$, worst on the bisectors. Does not use $d$. common coordinate frame and clock; only the $k$ segments between cyclic neighbours are monitored -/
def obligation_Kranakis2026Segment_any_unknown_0 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
  RClaim (modelUnknown .cyclic k assumptions_any_unknown) (Bound.exact k) Bound.finite Bound.finite
    (RBound.atMost (1 / Real.cos (Real.pi / (k : ℝ))))

/-- STATED ONLY. Theorem 4.1 with Lemma 4.4 of [Kranakis2026Segment]. deterministic; $k \\ge 3$; holds even when every segment between two robots is visible; from shoreline search at unknown distance: Theorem 2.1 of [Acharjee2019Shoreline] for $k \\ge 4$, Theorem 1 of [Dobrev2020Shoreline] for $k = 3$ -/
def obligation_lb_Kranakis2026Segment_any_unknown_0 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
  let M := modelUnknown .all k assumptions_any_unknown
  ∀ T : M.Algo, (∀ x : M.World, M.Solves T x) →
    ∀ ε : ℝ, 0 < ε → ∃ x : M.World, 1 / Real.cos (Real.pi / (k : ℝ)) - ε ≤ M.cost T x

end any_unknown

end segment_search

end Claims
