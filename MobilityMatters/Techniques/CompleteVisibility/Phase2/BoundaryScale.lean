module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract

@[expose] public section

/-!
# Phase 2 finite hull: bound diameter and clearance using finite distances

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), §3.3, pp. 339–342 | `phase2_scale_bounds` | PROVED |

Proof (hub task 2070).  For an edge `e`, `p e.b - p e.a = length • u`, so the foot of the
perpendicular from `z` on the line through the ends is `p e.a + ⟪u, z - p e.a⟫ • u`, and in the
plane `z - p e.a - ⟪u, z - p e.a⟫ • u = ⟪n, z - p e.a⟫ • n` (`bs_perp`): the distance to the line
is `|e.height z|` (`bs_lineDist`).  The sets of distances and of positive line distances of the
finite set `C` are finite, so the diameter is an upper bound of the distances (`le_csSup`) and the
clearance is attained (`Set.Nonempty.csInf_mem`), hence positive, below every depth
`-e.height (p i)` (`csInf_le`), and below the diameter since a depth is at most a distance
(Cauchy–Schwarz).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The inner product of two plane vectors `x y : P` is the sum of the products of their two coordinates. -/
theorem bs_inner (x y : P) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

/-- In the plane, a vector orthogonal to a unit normal is a multiple of the unit tangent. -/
theorem bs_perp (n u w : P) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0)
    (hnw : inner ℝ n w = 0) : w = inner ℝ u w • u := by
  have hn2 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [bs_inner] at hn2 hu2 hnu hnw
  have h0 : w.ofLp 0 = inner ℝ u w * u.ofLp 0 := by
    rw [bs_inner]
    linear_combination (-w.ofLp 0) * hu2
      - u.ofLp 1 * (u.ofLp 1 * w.ofLp 0 - u.ofLp 0 * w.ofLp 1) * hn2
      + u.ofLp 1 * (n.ofLp 0 * u.ofLp 1 - n.ofLp 1 * u.ofLp 0) * hnw
      + u.ofLp 1 * (n.ofLp 1 * w.ofLp 0 - n.ofLp 0 * w.ofLp 1) * hnu
  have h1 : w.ofLp 1 = inner ℝ u w * u.ofLp 1 := by
    rw [bs_inner]
    linear_combination (-w.ofLp 1) * hu2
      + u.ofLp 0 * (u.ofLp 1 * w.ofLp 0 - u.ofLp 0 * w.ofLp 1) * hn2
      - u.ofLp 0 * (n.ofLp 0 * u.ofLp 1 - n.ofLp 1 * u.ofLp 0) * hnw
      - u.ofLp 0 * (n.ofLp 1 * w.ofLp 0 - n.ofLp 0 * w.ofLp 1) * hnu
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **The distance to the line of an edge is the absolute height.** -/
theorem bs_lineDist {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) :
    phase2LineDist (p e.a) (p e.b) z = |e.height z| := by
  have hL : e.length ≠ 0 := e.length_pos.ne'
  have hba : p e.b - p e.a = e.length • e.u := by
    rw [e.stop]
    abel
  obtain ⟨w, hw⟩ : ∃ w, z - p e.a = w := ⟨_, rfl⟩
  have hcoef : (inner ℝ (p e.b - p e.a) w / ‖p e.b - p e.a‖ ^ 2) • (p e.b - p e.a) =
      inner ℝ e.u w • e.u := by
    rw [hba, real_inner_smul_left, norm_smul, e.unit_u, mul_one, Real.norm_eq_abs, sq_abs,
      smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hL)]
    ring
  have hnu : inner ℝ e.n e.u = 0 := by rw [real_inner_comm]; exact e.orthogonal
  have hdec : w - inner ℝ e.u w • e.u = inner ℝ e.n w • e.n := by
    have hv : inner ℝ e.n (w - inner ℝ e.n w • e.n) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, e.unit_n]
      ring
    have hrep := bs_perp e.n e.u _ e.unit_n e.unit_u hnu hv
    have hu' : inner ℝ e.u (w - inner ℝ e.n w • e.n) = inner ℝ e.u w := by
      rw [inner_sub_right, real_inner_smul_right, e.orthogonal, mul_zero, sub_zero]
    rw [hu'] at hrep
    rw [← hrep]
    abel
  unfold phase2LineDist Phase2Edge.height
  rw [hw, hcoef, dist_eq_norm, show z - (p e.a + inner ℝ e.u w • e.u) =
    w - inner ℝ e.u w • e.u by rw [← hw]; abel, hdec, norm_smul, e.unit_n, mul_one,
    Real.norm_eq_abs]

/-- **Positive finite scale of a finite point set.** Let `C` be a finite set of points and suppose some edge `e` with both ends in `C` has a point `p i` of `C` strictly below it (`e.height (p i) < 0`). Then the diameter of `C` is positive, the clearance of `C` is positive and at most the diameter, every distance between points of `C` is at most the diameter, and for every edge with both ends in `C` and every point `p i` of `C` strictly below it, the clearance is at most the depth `-e.height (p i)`. -/
theorem phase2_scale_bounds {k : ℕ} {p : Fin k → P} (C : Set P) (hC : C.Finite)
    (hw : ∃ (e : Phase2Edge p) (i : Fin k),
      p e.a ∈ C ∧ p e.b ∈ C ∧ p i ∈ C ∧ e.height (p i) < 0) :
    0 < phase2Diameter C ∧ 0 < phase2Clearance C ∧
      phase2Clearance C ≤ phase2Diameter C ∧
      (∀ a ∈ C, ∀ b ∈ C, dist a b ≤ phase2Diameter C) ∧
      ∀ (e : Phase2Edge p) (i : Fin k), p e.a ∈ C → p e.b ∈ C → p i ∈ C →
        e.height (p i) < 0 → phase2Clearance C ≤ -e.height (p i) := by
  obtain ⟨e0, i0, ha0, hb0, hi0, hh0⟩ := hw
  -- the two finite sets
  have hDfin : {d : ℝ | ∃ a ∈ C, ∃ b ∈ C, d = dist a b}.Finite :=
    (Set.Finite.image2 (fun a b => dist a b) hC hC).subset
      (by rintro d ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩)
  have hKfin : {d : ℝ | 0 < d ∧ ∃ a ∈ C, ∃ b ∈ C, ∃ z ∈ C,
      a ≠ b ∧ d = phase2LineDist a b z}.Finite :=
    ((hC.prod (hC.prod hC)).image (fun x : P × P × P => phase2LineDist x.1 x.2.1 x.2.2)).subset
      (by rintro d ⟨-, a, ha, b, hb, z, hz, -, rfl⟩; exact ⟨(a, b, z), ⟨ha, hb, hz⟩, rfl⟩)
  have hDbdd := hDfin.bddAbove
  have hKbdd : BddBelow {d : ℝ | 0 < d ∧ ∃ a ∈ C, ∃ b ∈ C, ∃ z ∈ C,
      a ≠ b ∧ d = phase2LineDist a b z} := ⟨0, fun d hd => hd.1.le⟩
  -- the ends of an edge are distinct
  have hne : ∀ e : Phase2Edge p, p e.a ≠ p e.b := by
    intro e h
    have hba : p e.b - p e.a = e.length • e.u := by
      rw [e.stop]
      abel
    rw [h, sub_self] at hba
    have := congrArg norm hba
    rw [norm_zero, norm_smul, e.unit_u, mul_one, Real.norm_eq_abs] at this
    exact e.length_pos.ne' (abs_eq_zero.1 this.symm)
  -- a depth is a positive line distance
  have hmemK : ∀ (e : Phase2Edge p) (i : Fin k), p e.a ∈ C → p e.b ∈ C → p i ∈ C →
      e.height (p i) < 0 → -e.height (p i) ∈ {d : ℝ | 0 < d ∧ ∃ a ∈ C, ∃ b ∈ C, ∃ z ∈ C,
        a ≠ b ∧ d = phase2LineDist a b z} := by
    intro e i ha hb hi hh
    refine ⟨by linarith, p e.a, ha, p e.b, hb, p i, hi, hne e, ?_⟩
    rw [bs_lineDist, abs_of_neg hh]
  have hdist : ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ phase2Diameter C := fun a ha b hb =>
    le_csSup hDbdd ⟨a, ha, b, hb, rfl⟩
  have hclear : ∀ (e : Phase2Edge p) (i : Fin k), p e.a ∈ C → p e.b ∈ C → p i ∈ C →
      e.height (p i) < 0 → phase2Clearance C ≤ -e.height (p i) :=
    fun e i ha hb hi hh => csInf_le hKbdd (hmemK e i ha hb hi hh)
  have hcpos : 0 < phase2Clearance C :=
    (Set.Nonempty.csInf_mem ⟨_, hmemK e0 i0 ha0 hb0 hi0 hh0⟩ hKfin).1
  refine ⟨?_, hcpos, ?_, hdist, hclear⟩
  · exact lt_of_lt_of_le (dist_pos.2 (hne e0)) (hdist _ ha0 _ hb0)
  · refine (hclear e0 i0 ha0 hb0 hi0 hh0).trans ?_
    refine le_trans ?_ (hdist _ hi0 _ ha0)
    have hcs := abs_real_inner_le_norm e0.n (p i0 - p e0.a)
    rw [e0.unit_n, one_mul] at hcs
    rw [dist_eq_norm]
    have : -e0.height (p i0) = |inner ℝ e0.n (p i0 - p e0.a)| := by
      show -e0.height (p i0) = |e0.height (p i0)|
      rw [abs_of_neg hh0]
    rw [this]
    exact hcs

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
