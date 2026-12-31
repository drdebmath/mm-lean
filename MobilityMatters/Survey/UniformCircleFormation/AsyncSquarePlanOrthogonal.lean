module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses

@[expose] public section

/-!
# Mamino square plans: Orthogonal class nominal destinations

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Orthogonal, p. 3 | `orthogonal_plan_exists` | PROVED |

Its conclusion is the corresponding plan of `AsyncSquarePlans.lean`, unfolded; that file imports this one.

Proof: `c` is the common point of the two diagonal segments; `ρ` is the largest distance of a
robot from `c`, positive because distinct robots cannot all be at `c`; robot `i` goes to
`c + (ρ / ‖v i‖) • v i`, where `v i = x i - c`, or `v i = c - x (i + 2)` (the outward direction
opposite the paired robot, nonzero by injectivity) when `x i = c`. The perpendicularity of the
diagonals is not needed for the existence of these destinations.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- The outward direction of robot `i` from `c` is nonzero when the robots are distinct: it is
`x i - c`, or `c - x (i + 2)` (the direction opposite the paired robot) when `x i = c`. -/
theorem orthogonal_dir_ne_zero {x : Config 4} (hx : Function.Injective x) (c : P) (i : Fin 4) :
    (if x i = c then c - x (i + 2) else x i - c) ≠ 0 := by
  have h2 : ∀ j : Fin 4, j + 2 ≠ j := by decide
  split_ifs with h
  · intro h0
    have : x (i + 2) = x i := by rw [h]; exact (sub_eq_zero.mp h0).symm
    exact h2 i (hx this)
  · exact sub_ne_zero.mpr h

open Classical in
/-- Class 1 (Orthogonal) has a plan: for distinct robots whose diagonals `x 0 x 2` and `x 1 x 3`
meet at `c`, every robot has a destination on the circle of radius `ρ` about `c`, where `ρ` is the
largest distance from `c` (positive, since distinct robots are not all at `c`); robot `i` moves
outward along `orthogonal_dir_ne_zero`. The perpendicularity of the diagonals is not used. -/
theorem orthogonal_plan_exists {x : Config 4} (hx : Function.Injective x)
    (h : LabelledClass 1 x) :
    ∃ d : Config 4, ∃ c ∈ segment ℝ (x 0) (x 2), c ∈ segment ℝ (x 1) (x 3) ∧
      ∃ ρ : ℝ, (∀ i, dist (x i) c ≤ ρ) ∧ (∃ i, dist (x i) c = ρ) ∧
        ∀ i, ∃ t : ℝ, 0 < t ∧
          d i = c + t • (if x i = c then c - x (i + 2) else x i - c) ∧ dist (d i) c = ρ := by
  obtain ⟨-, c, hc0, hc1⟩ := h
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => dist (x i) c)
  set ρ := dist (x j) c with hρ
  have hρpos : 0 < ρ := by
    by_contra hneg
    have hz : ∀ i, x i = c := fun i =>
      dist_le_zero.mp (le_trans (hj i) (not_lt.mp hneg))
    have : (0 : Fin 4) = 1 := hx ((hz 0).trans (hz 1).symm)
    exact absurd this (by decide)
  let v : Fin 4 → P := fun i => if x i = c then c - x (i + 2) else x i - c
  have hv : ∀ i, 0 < ‖v i‖ := fun i => norm_pos_iff.mpr (orthogonal_dir_ne_zero hx c i)
  refine ⟨fun i => c + (ρ / ‖v i‖) • v i, c, hc0, hc1, ρ, hj, ⟨j, rfl⟩, fun i => ?_⟩
  refine ⟨ρ / ‖v i‖, div_pos hρpos (hv i), rfl, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hρpos (hv i)), div_mul_cancel₀ _ (hv i).ne']

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
