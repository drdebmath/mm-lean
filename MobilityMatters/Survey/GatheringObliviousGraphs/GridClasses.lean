module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# The ungatherable starts on finite grids without multiplicity detection (16 Nov 2026)

Task #51, step 2a (APPROVAL #51 (3/3), E6, 15 Nov 2026).  The class of the lower bound of
`gathering-oblivious-graphs/grid-async-blind` ([DAngelo2016Gathering]), defined **natively** on
an `a × b` grid (nodes `Fin a × Fin b`, the first coordinate along the side of length `a`) and
an occupied set `S`.  No engine is assembled here: the generated row takes the class as its
parameter `instances` (`INSTANCE_CLASS`), and a later finite-grid engine binds it to its
starts.  Such an engine must include every SSYNC schedule (the three-occupied case of Theorem 4
fails under FSYNC), and must not be routed as `model_grid_async_blind` unless it is a CORDA
async model (APPROVAL #51 (3/3)).

* **Periodic** ([DAngelo2016Gathering] Definition 1, p.3): `S` is invariant under the rotation
  by 180 degrees about the centre of the grid, or, on a square grid, by 90 degrees.
* **Edge-axis symmetric** (Theorem 2, p.4: "symmetric with respect to an axis passing through
  edges (i.e., dividing the grid into two halves from the even side)"): `S` is invariant under
  the reflection across the axis perpendicular to a side of even length.
* **The class** (`Ungatherable`): `S` is not empty, and either the grid is not odd × odd and
  `S` is periodic or edge-axis symmetric (Theorem 2, in §3.2 "Odd × even grids" and reused in
  §3.3 for even × even grids; odd × odd grids are excluded by Theorem 1, p.3: there every start
  is gatherable, e.g. robots at `(0,0)` and `(2,2)` of the `3 × 3` grid gather at the centre),
  or the grid is `2 × 2` with at least two occupied nodes (Theorem 4, p.6).
  The class asks `S` non-empty: a start has at least one robot.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GridClasses

variable {a b : ℕ}

/-- The rotation by 180 degrees about the centre of the `a × b` grid. -/
def rot180 (p : Fin a × Fin b) : Fin a × Fin b := (p.1.rev, p.2.rev)

/-- The rotation by 90 degrees about the centre of a square grid (`a = b`):
`(x, y) ↦ (y, a - 1 - x)`. -/
def rot90 (h : a = b) (p : Fin a × Fin b) : Fin a × Fin b :=
  (Fin.cast h.symm p.2, Fin.cast h p.1.rev)

/-- The reflection across the axis perpendicular to the side of length `a`:
`(x, y) ↦ (a - 1 - x, y)`. -/
def reflectA (p : Fin a × Fin b) : Fin a × Fin b := (p.1.rev, p.2)

/-- The reflection across the axis perpendicular to the side of length `b`:
`(x, y) ↦ (x, b - 1 - y)`. -/
def reflectB (p : Fin a × Fin b) : Fin a × Fin b := (p.1, p.2.rev)

/-- The occupied set is invariant under the map `f`. -/
def Invariant (f : Fin a × Fin b → Fin a × Fin b) (S : Finset (Fin a × Fin b)) : Prop :=
  ∀ p, p ∈ S ↔ f p ∈ S

instance (f : Fin a × Fin b → Fin a × Fin b) (S : Finset (Fin a × Fin b)) :
    Decidable (Invariant f S) := by
  unfold Invariant; infer_instance

/-- **Periodic** ([DAngelo2016Gathering] Definition 1, p.3). -/
def Periodic (S : Finset (Fin a × Fin b)) : Prop :=
  Invariant rot180 S ∨ ∃ h : a = b, Invariant (rot90 h) S

/-- **Symmetric about an axis through edges** ([DAngelo2016Gathering] Theorem 2, p.4): the axis
is perpendicular to a side of even length. -/
def EdgeAxisSymmetric (S : Finset (Fin a × Fin b)) : Prop :=
  (Even a ∧ Invariant reflectA S) ∨ (Even b ∧ Invariant reflectB S)

/-- **The ungatherable starts** of [DAngelo2016Gathering] Theorems 2 and 4 (with the scope of
Theorem 1): see the module docstring. -/
def Ungatherable (S : Finset (Fin a × Fin b)) : Prop :=
  S.Nonempty ∧
    ((¬ (Odd a ∧ Odd b) ∧ (Periodic S ∨ EdgeAxisSymmetric S)) ∨
      (a = 2 ∧ b = 2 ∧ 2 ≤ S.card))

instance (S : Finset (Fin a × Fin b)) : Decidable (Periodic S) := by
  unfold Periodic; infer_instance

instance (S : Finset (Fin a × Fin b)) : Decidable (EdgeAxisSymmetric S) := by
  unfold EdgeAxisSymmetric; infer_instance

instance (S : Finset (Fin a × Fin b)) : Decidable (Ungatherable S) := by
  unfold Ungatherable; infer_instance

/-! ## Non-vacuity -/

/-- The two ends of the `1 × 2` grid are edge-axis symmetric. -/
theorem ungatherable_one_two :
    Ungatherable (Finset.univ : Finset (Fin 1 × Fin 2)) := by
  refine ⟨Finset.univ_nonempty, Or.inl ⟨by decide, Or.inr (Or.inr ⟨by decide, ?_⟩)⟩⟩
  intro p; simp

/-- Two opposite corners of the `2 × 2` grid. -/
theorem ungatherable_two_two_diagonal :
    Ungatherable ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
  refine ⟨⟨(0, 0), by simp⟩, Or.inr ⟨rfl, rfl, by decide⟩⟩

/-- The class does not contain every start: a single corner of the `2 × 3` grid. -/
theorem not_ungatherable_corner :
    ¬ Ungatherable ({(0, 0)} : Finset (Fin 2 × Fin 3)) := by
  decide

/-- The class is empty on the `3 × 3` grid (Theorem 1: odd × odd grids are excluded). -/
theorem not_ungatherable_odd_odd (S : Finset (Fin 3 × Fin 3)) : ¬ Ungatherable S := by
  rintro ⟨-, ⟨hodd, -⟩ | ⟨h, -⟩⟩
  · exact hodd ⟨by decide, by decide⟩
  · omega

end MobilityMatters.Survey.GatheringObliviousGraphs.GridClasses
