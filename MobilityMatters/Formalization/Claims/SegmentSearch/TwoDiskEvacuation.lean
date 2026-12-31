module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-! GENERATED FILE, by `scripts/formalize.py --family segment-search`.
STATED ONLY: obligations over a model `M`; `Bound/SegmentSearch/TwoDiskEvacuation.lean` reads them at `modelEvac` (hub task 351). -/

namespace Claims

open MobilityMatters.Formalization

namespace segment_search

section two_disk_evacuation

/-- The survey's explicit assumptions; common frame, clock, origin start and segment visibility are family requirements. -/
def assumptions_two_disk_evacuation : Assumptions :=
  [("distance", "known"), ("faults", "none"), ("robots", "two"), ("speeds", "equal"), ("task", "evacuation")]

/-- STATED ONLY. Introductory and current best (Theorem 2.2): robot $\\sigma \\in \\{\\pm1\\}$ walks straight to $(\\sigma/\\sqrt3, 1)$, along the tangent to $(\\sigma\\sqrt3/2, 1/2)$, then along the circle to $(0,-1)$; the segment between the robots stays horizontal and sweeps the disk from top to bottom. The worst exits are $(\\pm\\sqrt3/2, -1/2)$, found by one robot while the other is $\\sqrt3$ away. Theorem 3.4: every descending horizontal full-slice sweep (after an initial phase above the horizontal axis, a horizontal segment at a nonincreasing common height from $1$ to $-1$ that covers the whole chord of the circle at that height) needs at least $2\\sqrt3+\\pi/3$; this bound holds only for that class. common coordinate frame and clock -/
def obligation_Kranakis2026Disk_two_disk_evacuation_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_disk_evacuation) : Prop :=
  RClaim M (Bound.exact 2) Bound.finite Bound.finite (RBound.atMost (2 * Real.sqrt 3 + Real.pi / 3))

/-- STATED ONLY.  inherited from search by two robots at known distance $d = 1$ (setting two-known): an evacuation algorithm has seen the exit before both robots reach it; the catalogue's observation; [Kranakis2026Disk] proves no lower bound for all algorithms -/
def obligation_lb_Kranakis2026Segment_two_disk_evacuation_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_disk_evacuation) : Prop :=
  ∀ alg : M.Algo, M.agents alg = 2 → (∀ w, M.admits alg w → M.Solves alg w) → ∀ ε : ℝ, 0 < ε → ∃ w, M.admits alg w ∧ 1 + Real.sqrt 3 + Real.pi / 6 - ε ≤ M.cost alg w

end two_disk_evacuation

end segment_search

end Claims
