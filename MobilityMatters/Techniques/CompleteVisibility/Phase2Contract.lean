module

public import MobilityMatters.Techniques.CompleteVisibility.Clocked

@[expose] public section

/-!
# Phase 2 of complete visibility

The initial polygon and the five configurations prescribed by the scout and anchor
construction in the design for hub task #1945. The rule contracts use only the
opaque coloured view in the robot's current frame.

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `Phase2Layout.state`, `Phase2Realizes` | DEFINED (parabolic arcs) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- An original hull edge, with a unit tangent and the outward unit normal. -/
structure Phase2Edge {k : ℕ} (p : Fin k → P) where
  a : Fin k
  b : Fin k
  u : P
  n : P
  length : ℝ
  length_pos : 0 < length
  unit_u : ‖u‖ = 1
  unit_n : ‖n‖ = 1
  orthogonal : inner ℝ u n = 0
  stop : p b = p a + length • u
  supports : ∀ i, inner ℝ n (p i - p a) ≤ 0
  face : ∀ i, inner ℝ n (p i - p a) = 0 → p i ∈ segment ℝ (p a) (p b)

/-- Coordinate of `z` along the edge: the inner product of the unit tangent `e.u` with `z - p e.a`. It is `0` at `p e.a` and `e.length` at `p e.b`. -/
noncomputable def Phase2Edge.along {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) : ℝ :=
  inner ℝ e.u (z - p e.a)

/-- Signed height of `z` over the edge line: the inner product of the outward unit normal `e.n` with `z - p e.a`. By `supports` every robot has height `≤ 0`; positive values lie outside the original hull. -/
noncomputable def Phase2Edge.height {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) : ℝ :=
  inner ℝ e.n (z - p e.a)

/-- Perpendicular distance to the line through two distinct points. -/
noncomputable def phase2LineDist (a b z : P) : ℝ :=
  dist z (a + (inner ℝ (b - a) (z - a) / ‖b - a‖ ^ 2) • (b - a))

/-- Diameter of a point set: the supremum of the distances between two of its points (with the `Real.sSup` convention, `0` for an empty or unbounded set). -/
noncomputable def phase2Diameter (C : Set P) : ℝ :=
  sSup {d : ℝ | ∃ a ∈ C, ∃ b ∈ C, d = dist a b}

/-- Clearance of a point set: the infimum of the positive distances `phase2LineDist a b z` from a point `z` of `C` to the line through two distinct points `a`, `b` of `C` (with the `Real.sInf` convention, `0` if there is no such positive distance). -/
noncomputable def phase2Clearance (C : Set P) : ℝ :=
  sInf {d : ℝ | 0 < d ∧ ∃ a ∈ C, ∃ b ∈ C, ∃ z ∈ C,
    a ≠ b ∧ d = phase2LineDist a b z}

/-- The corners and edges of the original finite hull, with its common scale and clearance. -/
structure Phase2Layout {k : ℕ} (p : Fin k → P) where
  boundary : OnBoundary k p
  corners : Finset (Fin k)
  corner_iff : ∀ i, i ∈ corners ↔ p i ∉ convexHull ℝ (p '' {j | j ≠ i})
  m : ℕ
  edges : Fin m → Phase2Edge p
  edgeAt : Fin k → Fin m
  ends : ∀ e, (edges e).a ∈ corners ∧ (edges e).b ∈ corners
  corner_on_edge : ∀ e i, i ∈ corners → ((edges e).height (p i) = 0 ↔
    i = (edges e).a ∨ i = (edges e).b)
  unique_edge : ∀ e f, e ≠ f →
    (edges f).height (p (edges e).a) < 0 ∨ (edges f).height (p (edges e).b) < 0
  incident : ∀ i ∈ corners, ∃ e f, e ≠ f ∧
    (edges e).height (p i) = 0 ∧ (edges f).height (p i) = 0
  side : ∀ i ∉ corners, let e := edges (edgeAt i)
    e.height (p i) = 0 ∧ 0 < e.along (p i) ∧ e.along (p i) < e.length
  diameter_pos : 0 < phase2Diameter (p '' (↑corners : Set (Fin k)))
  clearance_pos : 0 < phase2Clearance (p '' (↑corners : Set (Fin k)))
  clearance_le_diameter : phase2Clearance (p '' (↑corners : Set (Fin k))) ≤
    phase2Diameter (p '' (↑corners : Set (Fin k)))
  dist_le_diameter : ∀ i ∈ corners, ∀ j ∈ corners,
    dist (p i) (p j) ≤ phase2Diameter (p '' (↑corners : Set (Fin k)))
  clearance_le_depth : ∀ e i, i ∈ corners → (edges e).height (p i) < 0 →
    phase2Clearance (p '' (↑corners : Set (Fin k))) ≤ -(edges e).height (p i)

/-- The positions of the corners of the original hull, `p '' D.corners`. -/
def Phase2Layout.cornerPoints {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) : Set P :=
  p '' (↑D.corners : Set (Fin k))

/-- The hull edge `D.edges (D.edgeAt i)` assigned to robot `i`; for a side robot (not a corner) it is the edge whose open side contains `p i` (field `side`). -/
def Phase2Layout.sideEdge {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) :
    Phase2Edge p :=
  D.edges (D.edgeAt i)

/-- Neighbours along an original side, before the scouts move. -/
def Phase2Layout.near {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j : Fin k) : Prop :=
  i ≠ j ∧ (D.sideEdge i).height (p j) = 0 ∧ SeesOpaque p i j

/-- A scout is a side robot (not a corner) that is a neighbour (`D.near`) of some corner: it lies on the same side and sees that corner. -/
def Phase2Layout.scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) : Prop :=
  i ∉ D.corners ∧ ∃ j ∈ D.corners, D.near i j

/-- At least one endpoint is adjacent to this side robot after removing the scouts. -/
def Phase2Layout.anchor {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) : Prop :=
  i ∉ D.corners ∧ ¬D.scout i ∧ ∃ j ∈ D.corners, (D.sideEdge i).height (p j) = 0 ∧
    ∀ l, l ≠ i → l ≠ j → ¬D.scout l → p l ∉ openSegment ℝ (p i) (p j)

open Classical in
/-- Height to which scout `i` moves out along the outward normal of its side in round 2. In coordinates of the side edge relative to `p i` (`x j` along the side, `y j` the depth below the edge line), it is the infimum of the distances from `p i` to its neighbours (`D.near i j`) times the infimum, over robots `j` of positive depth, of `y j / (2 * (y j + |x j| + extra j))`, where `extra j` sums `|x j - x l| + |x l|` over the side-robot neighbours `l` of `i`. Each infimum uses the `Real.sInf` convention (`0` on an empty set). -/
noncomputable def Phase2Layout.scoutHeight {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) : ℝ :=
  let e := D.sideEdge i
  let x := fun j => e.along (p j) - e.along (p i)
  let y := fun j => -e.height (p j)
  let extra := fun j => ∑ l : Fin k,
    if D.near i l ∧ l ∉ D.corners then |x j - x l| + |x l| else 0
  sInf {d : ℝ | ∃ j, D.near i j ∧ d = dist (p i) (p j)} *
    sInf {r : ℝ | ∃ j, 0 < y j ∧ r = y j / (2 * (y j + |x j| + extra j))}

/-- Common coefficient of the parabolic arcs: the clearance of the corner points divided by `100` times the square of their diameter. -/
noncomputable def Phase2Layout.coeff {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) : ℝ :=
  phase2Clearance D.cornerPoints / (100 * phase2Diameter D.cornerPoints ^ 2)

/-- Target of side robot `i` on the parabolic arc over its side: `p i` moved along the outward normal by `D.coeff * x * (e.length - x)`, where `x` is the coordinate of `p i` along its side edge `e`. The offset vanishes at both endpoints of the edge. -/
noncomputable def Phase2Layout.arcPoint {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (i : Fin k) : P :=
  let e := D.sideEdge i
  let x := e.along (p i)
  p i + (D.coeff * x * (e.length - x)) • e.n

open Classical in
/-- Prescribed position and colour of robot `i` after round `t` of phase 2. Corners keep their position and colour `0` throughout. Round 0: every robot at `p i` with colour `0`. Round 1: side robots take colour `1`. Round 2: scouts move out by `D.scoutHeight i` along the outward normal with colour `2`; other side robots stay with colour `1`. Round 3: scouts move to `D.arcPoint i`. Round 4: anchors also move to `D.arcPoint i` with colour `3`; the remaining side robots stay with colour `1`. From round 5 on every side robot is at `D.arcPoint i`, and all robots have colour `0`. -/
noncomputable def Phase2Layout.state {k : ℕ} {p : Fin k → P}
    (D : Phase2Layout p) (t : ℕ) (i : Fin k) : P × Fin 4 :=
  match t with
  | 0 => (p i, 0)
  | 1 => (p i, if i ∈ D.corners then 0 else 1)
  | 2 =>
    if i ∈ D.corners then (p i, 0)
    else if D.scout i then (p i + D.scoutHeight i • (D.sideEdge i).n, 2)
    else (p i, 1)
  | 3 =>
    if i ∈ D.corners then (p i, 0)
    else if D.scout i then (D.arcPoint i, 2)
    else (p i, 1)
  | 4 =>
    if i ∈ D.corners then (p i, 0)
    else if D.scout i then (D.arcPoint i, 2)
    else if D.anchor i then (D.arcPoint i, 3)
    else (p i, 1)
  | _ => (if i ∈ D.corners then p i else D.arcPoint i, 0)

/-- A local rule implements one prescribed round in every adversarial similarity frame. -/
def Phase2Realizes (t : ℕ) (rule : CView 4 → P × Fin 4) : Prop :=
  ∀ {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k),
    let result := rule (viewOf F (D.state t) i)
    (F.toGlobal result.1, result.2) = D.state (t + 1) i

/-- Recover the original corner set and the endpoints of the scout's side. -/
def Phase2Decodes (decode : CView 4 → Set P × Set P) : Prop :=
  ∀ {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k),
    D.scout i →
    decode (viewOf F (D.state 2) i) =
      (F.toLocal '' D.cornerPoints, {F.toLocal (p (D.sideEdge i).a), F.toLocal (p (D.sideEdge i).b)})

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
