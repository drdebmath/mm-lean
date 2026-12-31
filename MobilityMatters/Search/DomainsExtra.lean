module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import MobilityMatters.Search.Domains

@[expose] public section

/-!
# Search in geometric domains: the values added with the survey version 2026-10-22

The axis values that `Search/Domains.lean` does not have:

* the **domains** `triangle-boundary` and `square-boundary` of the problem `evacuation`:
  the robots start together at a point of the *boundary* of the polygon;
* the **goal** `weighted` of the problem `evacuation`: two robots, a light one and a
  heavy one, and the cost is the weighted average of their arrival times;
* the **movement** axis of the problem `patrolling`: `one-way` (on a closed fence every
  robot moves only counterclockwise) and `two-way` (a robot may reverse at any time).

Every definition carries the `-- atlas:` tag of the value it models; the assembler
(`Assemble/Search.lean`) uses them.
-/

namespace MobilityMatters.Search

open MobilityMatters

/-! ## The polygons whose boundary the robots start on -/

/-- The **doubled signed area** of the triangle `a b c` is not `0`: the three points are
not on a line, so the triangle is non-degenerate. -/
def NondegenerateTriangle (a b c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0

-- atlas: evacuation/domain/triangle-boundary
/-- **A triangle, start on the boundary**: the domain `D` is a (non-degenerate) triangle,
the robots start together at the point `s` of its boundary and the exit `e` is a point of
its boundary.  The survey's value says "the equilateral triangle of unit side unless the
setting names another family", so the triangle is any non-degenerate one; the start is
the instance's (the adversary's), as in every other variant. -/
def TriangleBoundaryExit (D : Set (EuclideanSpace ℝ (Fin 2)))
    (s e : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ a b c, NondegenerateTriangle a b c ∧ D = convexHull ℝ {a, b, c}) ∧
    s ∈ frontier D ∧ e ∈ frontier D

-- atlas: evacuation/domain/square-boundary
/-- **The unit square, start on the boundary**: the robots start together at a point `s`
of the boundary of the unit square (at distance `x ≤ 1/2` from the nearest corner,
which every point of the boundary is) and the exit `e` is a point of the boundary. -/
def SquareBoundaryExit (s e : EuclideanSpace ℝ (Fin 2)) : Prop :=
  SquareExit s ∧ SquareExit e

/-- **The robots of a triangle start in the triangle**: the triangle is compact, so it
contains its boundary. -/
theorem TriangleBoundaryExit.start_mem {D : Set (EuclideanSpace ℝ (Fin 2))}
    {s e : EuclideanSpace ℝ (Fin 2)} (h : TriangleBoundaryExit D s e) : s ∈ D := by
  obtain ⟨⟨a, b, c, _, hD⟩, hs, _⟩ := h
  have hclosed : IsClosed D := by
    rw [hD]
    exact ((Set.toFinite ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull
      ℝ).isClosed
  exact hclosed.frontier_subset hs

/-! ## The weighted goal -/

-- atlas: evacuation/goal/weighted
/-- **Weighted evacuation**: two robots, a light one that reaches the exit (and stays
there) at time `t₁` and a heavy one of known weight `w ≥ 1` that does so at time `t₂`;
the cost is `(t₁ + w t₂) / (1 + w)`. -/
noncomputable def weightedTime (w t₁ t₂ : ℝ) : ℝ := (t₁ + w * t₂) / (1 + w)

/-! ## The direction of movement on a fence -/

/-- The point of the circle of circumference `ℓ` (radius `ℓ / 2π`, centre the origin) at
the angle `θ`. -/
noncomputable def fencePoint (ℓ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ℓ / (2 * Real.pi) * Real.cos θ, ℓ / (2 * Real.pi) * Real.sin θ]

-- atlas: patrolling/movement/one-way
/-- **One-way**: on the closed fence (the circle of circumference `ℓ`) the trajectory `c`
of a robot moves only counterclockwise: its angle `θ` never decreases.  The robot may stop
(`θ` constant on an interval), the convention of Dumitrescu, Ghosh and Tóth and of
Kawamura and Soejima; the speed bound `v_i` is the speed condition of the model. -/
def OneWayMovement (ℓ : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ θ : ℝ → ℝ, MonotoneOn θ (Set.Ici 0) ∧ ∀ t, 0 ≤ t → c t = fencePoint ℓ (θ t)

-- atlas: patrolling/movement/two-way
/-- **Two-way**: a robot moves along the fence in either direction and may reverse at any
time: the only condition is that it stays on the fence `D`. -/
def TwoWayMovement (D : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  ∀ t, 0 ≤ t → c t ∈ D

/-- **A point of the circle is the point at some angle**: a stationary robot on the closed
fence moves one-way. -/
theorem exists_angle_of_mem_sphere {ℓ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (ℓ / (2 * Real.pi))) :
    ∃ θ, p = fencePoint ℓ θ := by
  set ρ := ℓ / (2 * Real.pi) with hρ
  have hnorm : ‖p‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = ρ ^ 2 := by
    have h := EuclideanSpace.norm_eq p
    rw [Fin.sum_univ_two] at h
    have h2 : (‖p‖) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [h, Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← h2, hnorm]
  by_cases hz : p = 0
  · refine ⟨0, ?_⟩
    have hρ0 : ρ = 0 := by rw [← hnorm, hz]; simp
    rw [hz]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [fencePoint, ← hρ, hρ0]
  · -- the complex number `p 0 + p 1 i` is not zero
    set z : ℂ := ⟨p 0, p 1⟩ with hzdef
    have hzne : z ≠ 0 := by
      intro h
      apply hz
      have h0 : p 0 = 0 := by simpa [hzdef] using congrArg Complex.re h
      have h1 : p 1 = 0 := by simpa [hzdef] using congrArg Complex.im h
      apply PiLp.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hzn : ‖z‖ = ρ := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have : z.re * z.re + z.im * z.im = ρ ^ 2 := by
        simp only [hzdef]; nlinarith [hsq]
      rw [this]
      have hρnn : 0 ≤ ρ := by rw [← hnorm]; exact norm_nonneg _
      exact Real.sqrt_sq hρnn
    refine ⟨Complex.arg z, ?_⟩
    have hc := Complex.cos_arg hzne
    have hs := Complex.sin_arg z
    rw [hzn] at hc hs
    have hρne : ρ ≠ 0 := by
      intro h0
      apply hzne
      exact norm_eq_zero.mp (hzn.trans h0)
    apply PiLp.ext
    intro i
    fin_cases i
    · show p 0 = ρ * Real.cos (Complex.arg z)
      rw [hc]; field_simp; rfl
    · show p 1 = ρ * Real.sin (Complex.arg z)
      rw [hs]; field_simp; rfl

end MobilityMatters.Search
