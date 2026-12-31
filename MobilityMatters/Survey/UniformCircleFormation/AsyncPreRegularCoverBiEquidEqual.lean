module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Centred supporting polygon: points on rays `2π/m` apart are equidistant

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46. Subtask of #1288.

If `T` (`|T| = 2m`) has a marked supporting polygon centred at `o`, two points of `T` on rays from
`o` at angles `θ1 + 2πi/m` and `θ1 + 2πj/m` are at the same distance from `o`. The edge facts are
hypotheses (they are `bce_edge`).

Proof: the marked edge normals have angles `ψ + 2πk/m`; the point at distance `d` on the ray at
angle `θ1 + 2πi/m` has support value `d cos(θ1 + 2πi/m - ψ - 2πk/m)` (`bce_inner_pv`). The point on
ray `j` lies on some marked edge `K` (value `h = ρ cos(π/2m) > 0`); the point on ray `i` lies inside
the edge line `K + (i + mj - j)`, whose angle differs by `2πj` (`bce_arg`), so `di ≤ dj`
(`bce_le`); by symmetry `di = dj`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c) p. 46 | `bce_equal` | PROVED |
| support value of a ray point | `bce_inner_pv` | PROVED (helper) |
| one direction `di ≤ dj` | `bce_le` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The support value of the point at distance `d` on the ray at angle `θ + 2πi/m`. -/
theorem bce_inner_pv (o : P) (d θ φ : ℝ) (m n i k : ℕ) :
    inner ℝ (polyVertex o d θ m i - o) (polyEdgesNormal φ n k) =
      d * Real.cos (θ + 2 * Real.pi * i / m - (φ + Real.pi * (2 * (k : ℝ) + 1) / n)) := by
  have e0 : (polyVertex o d θ m i).ofLp 0 - o.ofLp 0 =
      d * Real.cos (θ + 2 * Real.pi * i / m) := by simp [polyVertex]
  have e1 : (polyVertex o d θ m i).ofLp 1 - o.ofLp 1 =
      d * Real.sin (θ + 2 * Real.pi * i / m) := by simp [polyVertex]
  rw [pfs_nrm, e0, e1, Real.cos_sub]
  ring

/-- One direction of `bce_equal`. -/
theorem bce_le {T : Finset P} {o : P} {ρ φ θ1 : ℝ} {p m : ℕ} (hm : 3 ≤ m)
    (hN : T.card = 2 * m) (hT : IsMarkedSupporting T o ρ φ p)
    (hle : ∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card))
    (hon : ∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card))
    {i j : ℕ} {di dj : ℝ} (hdj : 0 < dj)
    (hi : polyVertex o di θ1 m i ∈ T) (hj : polyVertex o dj θ1 m j ∈ T) : di ≤ dj := by
  obtain ⟨hρ, -, -⟩ := hT
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hcard : (T.card : ℝ) = 2 * m := by rw [hN]; push_cast; ring
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (Real.pi / T.card) := by
    rw [hcard]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / (2 * m) := by positivity
      linarith
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hh : 0 < ρ * Real.cos (Real.pi / T.card) := mul_pos hρ hcos
  obtain ⟨K, hK⟩ := hon _ hj
  have hk := hle _ hi (K + (i + m * j - j))
  rw [bce_inner_pv] at hK hk
  have hjle : j ≤ i + m * j := by nlinarith
  have hcast : (((i + m * j - j : ℕ)) : ℝ) = (i : ℝ) + m * j - j := by
    rw [Nat.cast_sub hjle]; push_cast; ring
  have harg : Real.cos (θ1 + 2 * Real.pi * (i : ℝ) / (m : ℝ) -
      (φ + Real.pi * (2 * (((2 * (K + (i + m * j - j)) + p : ℕ)) : ℝ) + 1) / (T.card : ℝ))) =
      Real.cos (θ1 + 2 * Real.pi * (j : ℝ) / (m : ℝ) -
      (φ + Real.pi * (2 * (((2 * K + p : ℕ)) : ℝ) + 1) / (T.card : ℝ))) := by
    symm
    rw [← Real.cos_sub_nat_mul_two_pi _ j]
    congr 1
    rw [hcard]
    push_cast [hcast]
    field_simp
    ring
  rw [harg] at hk
  set c := Real.cos (θ1 + 2 * Real.pi * (j : ℝ) / (m : ℝ) -
      (φ + Real.pi * (2 * (((2 * K + p : ℕ)) : ℝ) + 1) / (T.card : ℝ))) with hc_def
  have hc : 0 < c := by
    by_contra hc
    have hc : c ≤ 0 := not_lt.mp hc
    have : dj * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdj.le hc
    linarith
  exact le_of_mul_le_mul_right (by linarith) hc

theorem bce_equal {T : Finset P} {o : P} {ρ φ θ1 : ℝ} {p m : ℕ} (hm : 3 ≤ m)
    (hN : T.card = 2 * m) (hT : IsMarkedSupporting T o ρ φ p)
    (hle : ∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card))
    (hon : ∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card))
    {i j : ℕ} {di dj : ℝ} (hdi : 0 < di) (hdj : 0 < dj)
    (hi : polyVertex o di θ1 m i ∈ T) (hj : polyVertex o dj θ1 m j ∈ T) : di = dj := by
  exact le_antisymm (bce_le hm hN hT hle hon hdj hi hj) (bce_le hm hN hT hle hon hdi hj hi)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
