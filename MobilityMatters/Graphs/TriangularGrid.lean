module

public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Graphs.Robots

@[expose] public section

/-!
# Graphs: the triangular grid

The **triangular grid** of the survey's `network` axis (value `triangular`) is the part
of the infinite triangular lattice -- every node has **six** neighbours, every face is
an equilateral triangle -- that lies on or inside a rectangle with a pair of sides
parallel to a pair of lattice lines: the **rectangle enclosed triangular grid** (RETG)
of [Das2025Triangular], §1--2.  This file defines the finite RETG with `a` columns of
`b` nodes, and the *egocentric* view of a robot on it.

* **The nodes.**  `(c, r)`, the node in the column `c < a` at the height `r < b`;
  the odd columns are shifted up by half a unit.  A node of an even column `c` is
  adjacent to `(c, r ± 1)`, `(c ± 1, r)` and `(c ± 1, r - 1)`; a node of an odd
  column to `(c, r ± 1)`, `(c ± 1, r)` and `(c ± 1, r + 1)`.  The corners have
  degree two or three, and the nodes of the boundary degree three, four or five, as
  in [Das2025Triangular], §1.1.
* **The axial coordinates** `(c, r - ⌊c/2⌋)` make the six neighbours of a node the
  six unit vectors `±(1, 0)`, `±(0, 1)`, `±(1, -1)` of the lattice (`triAxial`).
* **The distance.**  The visibility `φ` of a robot is the graph distance
  (`SimpleGraph.dist`) of the grid, as for every graph of the library
  (`triGraph_connected` says that the grid is connected, so that this distance is
  the length of a shortest path).
* **The local frame.**  The robots have no common sense of direction: a robot
  names a node by its displacement from its own node, written in a frame of the
  adversary's choice.  The frames are the **twelve symmetries of the hexagon**
  (`TriFrame`): the six rotations by multiples of 60 degrees, and the six reflections.
  With **common chirality** the adversary may use the six rotations only.  The names
  are vectors of `ℤ × ℤ`, not nodes of the grid: a robot near the border names
  displacements that no node of the grid has, and the frames are *not* required to be
  symmetries of the finite grid (the finite rectangle has almost none).

The view of `φ = 1` shows the six neighbours of the node, those that exist.
-/

namespace MobilityMatters.Graphs

open MobilityMatters.Common

/-! ## The grid -/

/-- The **axial coordinates** of the node in the column `c` at the height `r`:
`(c, r - ⌊c/2⌋)`.  With them the six neighbours of every node are the six vectors
`±(1,0)`, `±(0,1)`, `±(1,-1)` of the lattice. -/
def triAxial {a b : ℕ} (v : Fin a × Fin b) : ℤ × ℤ :=
  ((v.1.val : ℤ), (v.2.val : ℤ) - ((v.1.val / 2 : ℕ) : ℤ))

/-- The **hexagonal norm** of a lattice vector: the number of edges of a shortest
path of the infinite triangular lattice between the two nodes whose difference
(in axial coordinates) is `v`. -/
def hexNorm (v : ℤ × ℤ) : ℕ := (v.1.natAbs + v.2.natAbs + (v.1 + v.2).natAbs) / 2

/-- **The six neighbours**: the vectors of hexagonal norm one are exactly the six
unit vectors of the triangular lattice. -/
theorem hexNorm_eq_one_iff (v : ℤ × ℤ) :
    hexNorm v = 1 ↔ v ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ)) := by
  obtain ⟨x, y⟩ := v
  simp only [hexNorm, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- The hexagonal norm of the opposite vector is the same. -/
theorem hexNorm_neg (v : ℤ × ℤ) : hexNorm (-v) = hexNorm v := by
  obtain ⟨x, y⟩ := v
  simp only [hexNorm, Prod.neg_mk]
  omega

/-- **The finite triangular grid** (the rectangle enclosed triangular grid) with
`a` columns of `b` nodes: two nodes are adjacent when their axial coordinates differ
by a vector of hexagonal norm one, that is, by one of the six unit vectors of the
triangular lattice. -/
def triGraph (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj u v := hexNorm (triAxial v - triAxial u) = 1
  symm := ⟨fun u v h => by
    have h' : hexNorm (-(triAxial v - triAxial u)) = 1 := by rw [hexNorm_neg]; exact h
    simpa using h'⟩
  loopless := ⟨fun u h => by
    simp [hexNorm] at h⟩

/-- The adjacency of the triangular grid is decidable. -/
instance triGraph_decidableAdj (a b : ℕ) : DecidableRel (triGraph a b).Adj :=
  fun u v => inferInstanceAs (Decidable (hexNorm (triAxial v - triAxial u) = 1))

/-- The axial coordinates are injective: two nodes with the same coordinates are the
same node. -/
theorem triAxial_injective (a b : ℕ) : Function.Injective (triAxial (a := a) (b := b)) := by
  intro u v h
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := u
  obtain ⟨⟨c', hc'⟩, ⟨r', hr'⟩⟩ := v
  simp only [triAxial, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : c = c' := by exact_mod_cast h1
  subst h1'
  have h2' : r = r' := by omega
  subst h2'
  rfl

/-- **The triangular grid is connected**: from every node one walks down the column
to the first row and then along the first row to the corner `(0, 0)`. -/
theorem triGraph_connected {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (triGraph a b).Connected := by
  have : Nonempty (Fin a × Fin b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have key : ∀ x : Fin a × Fin b,
      (triGraph a b).Reachable x (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro x
    refine reachable_of_rank (r := ((⟨0, by omega⟩ : Fin a), (⟨0, by omega⟩ : Fin b)))
      (fun x => x.1.val + x.2.val) ?_ x
    intro x hxne
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    by_cases h2 : x.2.val = 0
    · have h1 : 0 < x.1.val := by
        by_contra hcon
        apply hxne
        apply Prod.ext
        · exact Fin.ext (by show x.1.val = 0; omega)
        · exact Fin.ext (by show x.2.val = 0; omega)
      refine ⟨((⟨x.1.val - 1, by omega⟩ : Fin a), x.2), ?_, ?_⟩
      · show hexNorm (triAxial ((⟨x.1.val - 1, by omega⟩ : Fin a), x.2) - triAxial x) = 1
        simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]
        omega
      · simp only
        omega
    · refine ⟨(x.1, (⟨x.2.val - 1, by omega⟩ : Fin b)), ?_, ?_⟩
      · show hexNorm (triAxial (x.1, (⟨x.2.val - 1, by omega⟩ : Fin b)) - triAxial x) = 1
        simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]
        omega
      · simp only
        omega
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-! ## The frames: the twelve symmetries of the hexagon -/

/-- The **rotation by 60 degrees** of the triangular lattice, in axial coordinates:
it takes the six unit vectors to each other in cyclic order. -/
def triRot (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

/-- The **rotation by -60 degrees**: the inverse of `triRot`. -/
def triRotInv (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, -v.1)

/-- The **reflection** of the triangular lattice that exchanges the two axial
coordinates; it reverses the orientation. -/
def triMirror (v : ℤ × ℤ) : ℤ × ℤ := (v.2, v.1)

/-- A **frame of a robot** on the triangular grid: a symmetry of the hexagon, that
is, a rotation by `turns` times 60 degrees, after a reflection when `mirror` holds.
The adversary gives each robot, in each round, one of the twelve frames. -/
structure TriFrame where
  /-- the number of turns of 60 degrees -/
  turns : Fin 6
  /-- whether the frame reverses the orientation -/
  mirror : Bool
  deriving DecidableEq, Repr

namespace TriFrame

/-- The **local name** of a displacement: the vector the robot sees. -/
def fwd (f : TriFrame) (v : ℤ × ℤ) : ℤ × ℤ :=
  triRot^[f.turns.val] (if f.mirror then triMirror v else v)

/-- The **displacement** a local name stands for. -/
def bwd (f : TriFrame) (v : ℤ × ℤ) : ℤ × ℤ :=
  (if f.mirror then triMirror (triRotInv^[f.turns.val] v) else triRotInv^[f.turns.val] v)

/-- The **identity frame**. -/
def identity : TriFrame := ⟨0, false⟩

/-- The frames that **preserve the orientation**: the six rotations.  These are the
frames of robots that agree on the clockwise direction. -/
def Oriented (f : TriFrame) : Prop := f.mirror = false

theorem triRot_triRotInv (v : ℤ × ℤ) : triRot (triRotInv v) = v := by
  obtain ⟨x, y⟩ := v
  simp [triRot, triRotInv]

theorem triRotInv_triRot (v : ℤ × ℤ) : triRotInv (triRot v) = v := by
  obtain ⟨x, y⟩ := v
  simp [triRot, triRotInv]

theorem triMirror_triMirror (v : ℤ × ℤ) : triMirror (triMirror v) = v := rfl

theorem iterate_inv (n : ℕ) (v : ℤ × ℤ) : triRotInv^[n] (triRot^[n] v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [triRotInv_triRot]
    exact ih v

/-- A frame is a **bijection**: the displacement a local name stands for is
recovered from the name. -/
theorem bwd_fwd (f : TriFrame) (v : ℤ × ℤ) : f.bwd (f.fwd v) = v := by
  unfold bwd fwd
  rw [iterate_inv]
  split <;> simp [triMirror_triMirror]

/-- The frame is a bijection in the other direction as well. -/
theorem fwd_bwd (f : TriFrame) (v : ℤ × ℤ) : f.fwd (f.bwd v) = v := by
  unfold bwd fwd
  have : ∀ n : ℕ, triRot^[n] (triRotInv^[n] v) = v := by
    intro n
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
      exact triRot_triRotInv v
  split
  · simp [triMirror_triMirror, this]
  · simp [this]

/-- A frame fixes the origin: the robot is at the origin of its own frame. -/
theorem fwd_zero (f : TriFrame) : f.fwd 0 = 0 := by
  unfold fwd
  have : ∀ n : ℕ, triRot^[n] (0 : ℤ × ℤ) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  split
  · have h0 : triMirror (0 : ℤ × ℤ) = 0 := rfl
    rw [h0]; exact this _
  · exact this _

/-- A frame **preserves the hexagonal norm**: it is a symmetry of the lattice, so it
takes the unit vectors to the unit vectors. -/
theorem hexNorm_fwd (f : TriFrame) (v : ℤ × ℤ) : hexNorm (f.fwd v) = hexNorm v := by
  have hrot : ∀ n : ℕ, ∀ w : ℤ × ℤ, hexNorm (triRot^[n] w) = hexNorm w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', ← ih w]
      obtain ⟨x, y⟩ := triRot^[n] w
      simp only [triRot, hexNorm]
      omega
  unfold fwd
  rw [hrot]
  split
  · obtain ⟨x, y⟩ := v
    simp only [triMirror, hexNorm]
    omega
  · rfl

end TriFrame

/-! ## The view and the move: the system of the robots on the triangular grid -/

/-- The **egocentric φ-hop view** of the robot `i` on the triangular grid with `a`
columns of `b` nodes, seen through its frame `adv i`.  The robot sees, for each
node within graph distance `φ` of its own node, the multiset of the colours of the
robots standing there, under the *local name* of the node: its displacement from the
robot's own node, written in the robot's frame.  The origin is the robot's own node.
The number of robots on a node is the cardinality of the multiset: strong
multiplicity detection, as on every graph of the library. -/
noncomputable def triView {C ι : Type*} [Fintype ι] [DecidableEq ι] (a b φ : ℕ)
    (adv : ι → TriFrame) (c : ι → (Fin a × Fin b) × C) (i : ι) : HopView (ℤ × ℤ) C where
  visible := {δ | ∃ w : Fin a × Fin b, (triGraph a b).dist (c i).1 w ≤ φ ∧
    (adv i).fwd (triAxial w - triAxial (c i).1) = δ}
  colours := fun δ =>
    ((Finset.univ.filter (fun j => (triGraph a b).dist (c i).1 (c j).1 ≤ φ ∧
      (adv i).fwd (triAxial (c j).1 - triAxial (c i).1) = δ)).val).map (fun j => (c j).2)
  origin := 0

/-- **The robot sees its own node**: the origin is one of the visible names. -/
theorem triView_origin_mem_visible {C ι : Type*} [Fintype ι] [DecidableEq ι] (a b φ : ℕ)
    (adv : ι → TriFrame) (c : ι → (Fin a × Fin b) × C) (i : ι) :
    (triView a b φ adv c i).origin ∈ (triView a b φ adv c i).visible := by
  refine ⟨(c i).1, ?_, ?_⟩
  · simp
  · simp only [triView, sub_self]; exact (adv i).fwd_zero

/-- **The robot reads its own light** at its own node. -/
theorem triView_own_colour_mem {C ι : Type*} [Fintype ι] [DecidableEq ι] (a b φ : ℕ)
    (adv : ι → TriFrame) (c : ι → (Fin a × Fin b) × C) (i : ι) :
    (c i).2 ∈ (triView a b φ adv c i).colours (triView a b φ adv c i).origin := by
  simp only [triView]
  refine Multiset.mem_map.mpr ⟨i, ?_, rfl⟩
  refine Multiset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
  · simp
  · simp only [sub_self]; exact (adv i).fwd_zero

/-- The **system of the luminous robots on the triangular grid** with `a` columns of
`b` nodes: the robots stand on the nodes, the adversary gives every robot a frame in
every round, *Look* is the egocentric φ-hop view (`triView`), and *Move* takes the
robot to the node whose local name the program chose, when that node is a neighbour
of its own node (a step to a name that is no neighbour, or that no node of the grid
has, leaves the robot where it is). -/
noncomputable def triSystem (a b φ : ℕ) (C : Type*) (k : ℕ) : System (Fin k) where
  Pos := Fin a × Fin b
  Light := C
  Snap := HopView (ℤ × ℤ) C
  Act := RobotAct (ℤ × ℤ)
  Adv := Fin k → TriFrame
  look := fun adv c i => triView a b φ adv c i
  move := fun adv c i act =>
    match act with
    | .stay => (c i).1
    | .step δ =>
      open Classical in
      if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (c i).1 w ∧
          (adv i).fwd (triAxial w - triAxial (c i).1) = δ
      then Classical.choose h else (c i).1

end MobilityMatters.Graphs
