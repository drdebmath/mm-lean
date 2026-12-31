module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the six-point circle argument for small gaps

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 p. 51 (n = 6). Subtask of #1173 (`pt3_six`).

The two marked edges containing the antipodal points lie on the far side of the
line through the polygon centre parallel to the third marked edge. An orthogonal
projection estimate on the third edge gives the small-gap contradiction.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 p. 51 (n = 6, α < 60°) | `p6_small` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The unit vector `(cos a, sin a)` in the plane, the direction at angle `a`. -/
def p6sDir (a : ℝ) : P := !₂[Real.cos a, Real.sin a]

/-- The inner product of the vector of length `r` at angle `a` with the unit direction at angle `b` equals `r * cos (a - b)`. -/
private lemma p6s_radial_inner (r a b : ℝ) :
    inner ℝ (!₂[r * Real.cos a, r * Real.sin a] : P) (p6sDir b) =
      r * Real.cos (a - b) := by
  rw [Real.cos_sub]
  simp [p6sDir, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- For a regular hexagon with centre `o` and circumradius `ρ > 0`, if the edge index difference `j - k` is `-4`, `-2` or `2`, every point `z` of edge `j` has non-positive inner product `⟪z - o, n_k⟫` with the outward normal `n_k` of edge `k`. -/
private lemma p6s_other_edge {o z : P} {ρ φ : ℝ} {j k : ℕ}
    (hρ : 0 < ρ) (hjk : (j : ℤ) - k = -4 ∨ (j : ℤ) - k = -2 ∨ (j : ℤ) - k = 2)
    (hz : z ∈ segment ℝ (polyVertex o ρ φ 6 j) (polyVertex o ρ φ 6 (j + 1))) :
    inner ℝ (z - o) (polyEdgesNormal φ 6 k) ≤ 0 := by
  have vertex_bound (i : ℕ) (hi : i = j ∨ i = j + 1) :
      inner ℝ (polyVertex o ρ φ 6 i - o) (polyEdgesNormal φ 6 k) ≤ 0 := by
    rw [polyEdges_value]
    apply mul_nonpos_of_nonneg_of_nonpos hρ.le
    have hc (m : ℤ) (hm : 3 ≤ m) (hm' : m ≤ 9) :
        Real.cos (Real.pi * (m : ℝ) / 6) ≤ 0 := by
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have h9 : (m : ℝ) ≤ 9 := by exact_mod_cast hm'
      exact Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h3)])
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h9)])
    let m : ℤ := 2 * i - 2 * k - 1
    change Real.cos (Real.pi * (m : ℝ) / 6) ≤ 0
    rcases le_or_gt 0 m with hm | hm
    · exact hc m (by omega) (by omega)
    · rw [show Real.pi * (m : ℝ) / 6 = -(Real.pi * ((-m : ℤ) : ℝ) / 6) by push_cast; ring,
        Real.cos_neg]
      exact hc (-m) (by omega) (by omega)
  obtain ⟨s, t, hs, ht, -, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ 6 k) hz
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (vertex_bound j (Or.inl rfl)))
    (mul_nonpos_of_nonneg_of_nonpos ht (vertex_bound (j + 1) (Or.inr rfl)))

/-- Two points `x`, `y` of the same edge of a regular hexagon of circumradius `ρ > 0` differ by at most `ρ` when projected on any unit direction: `⟪x - y, p6sDir θ⟫ ≤ ρ`. -/
private lemma p6s_edge_width {o x y : P} {ρ φ θ : ℝ} {k : ℕ} (hρ : 0 < ρ)
    (hx : x ∈ segment ℝ (polyVertex o ρ φ 6 k) (polyVertex o ρ φ 6 (k + 1)))
    (hy : y ∈ segment ℝ (polyVertex o ρ φ 6 k) (polyVertex o ρ φ 6 (k + 1))) :
    inner ℝ (x - y) (p6sDir θ) ≤ ρ := by
  let u := p6sDir θ
  let a := inner ℝ (polyVertex o ρ φ 6 k - o) u
  let b := inner ℝ (polyVertex o ρ φ 6 (k + 1) - o) u
  let γ := φ + 2 * Real.pi * (k : ℝ) / 6 - θ
  have ha : a = ρ * Real.cos γ := polyEdges_vertex_inner o ρ φ θ 6 k
  have hb : b = ρ * Real.cos (γ + Real.pi / 3) := by
    dsimp [b, u, p6sDir]
    rw [polyEdges_vertex_inner]
    congr 2
    dsimp [γ]
    push_cast
    ring
  have hab : |a - b| ≤ ρ := by
    have hid : Real.cos γ - Real.cos (γ + Real.pi / 3) = Real.sin (γ + Real.pi / 6) := by
      rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
        Real.cos_pi_div_six, Real.sin_pi_div_six]
      ring
    rw [ha, hb, ← mul_sub, hid, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)
  obtain ⟨s, t, hs, ht, hst, -, hX⟩ := polyEdges_segment o u hx
  obtain ⟨v, w, hv, hw, hvw, -, hY⟩ := polyEdges_segment o u hy
  change inner ℝ (x - o) u = s * a + t * b at hX
  change inner ℝ (y - o) u = v * a + w * b at hY
  change inner ℝ (x - y) u ≤ ρ
  rw [show x - y = (x - o) - (y - o) by abel, inner_sub_left, hX, hY]
  have hdiff : s * a + t * b - (v * a + w * b) = (s - v) * (a - b) := by
    linear_combination b * hst - b * hvw
  rw [hdiff]
  calc
    (s - v) * (a - b) ≤ |(s - v) * (a - b)| := le_abs_self _
    _ = |s - v| * |a - b| := abs_mul _ _
    _ ≤ 1 * ρ := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hab (abs_nonneg _) zero_le_one
    _ = ρ := one_mul _

/-- A pair of rays with signed deviation `δ` from opposite directions cannot meet the
same hexagon edge when their common origin is at least one apothem from its line. -/
private lemma p6s_far_edge {o c x y : P} {ρ φ θ δ r s : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s)
    (hδ : |Real.sin δ| < Real.sqrt 3 * Real.cos δ)
    (hc : inner ℝ (c - o) (polyEdgesNormal φ 6 k) ≤ 0)
    (hx : x ∈ segment ℝ (polyVertex o ρ φ 6 k) (polyVertex o ρ φ 6 (k + 1)))
    (hy : y ∈ segment ℝ (polyVertex o ρ φ 6 k) (polyVertex o ρ φ 6 (k + 1)))
    (hX : x = c + !₂[r * Real.cos (θ + δ), r * Real.sin (θ + δ)])
    (hY : y = c + !₂[(-s) * Real.cos (θ - δ), (-s) * Real.sin (θ - δ)]) :
    False := by
  let ν := φ + Real.pi * (2 * (k : ℝ) + 1) / 6
  let u := polyEdgesNormal φ 6 k
  have hu : u = p6sDir ν := rfl
  have support {z : P} (hz : z ∈ segment ℝ (polyVertex o ρ φ 6 k)
      (polyVertex o ρ φ 6 (k + 1))) :
      ρ * (Real.sqrt 3 / 2) ≤ inner ℝ (z - c) u := by
    obtain ⟨a, b, -, -, hab, -, he⟩ := polyEdges_segment o u hz
    have hz' : inner ℝ (z - o) u = ρ * (Real.sqrt 3 / 2) := by
      rw [he, show u = polyEdgesNormal φ 6 k by rfl, polyEdges_left, polyEdges_right,
        ← add_mul, hab, one_mul]
      norm_num [Real.cos_pi_div_six]
    rw [show z - c = (z - o) - (c - o) by abel, inner_sub_left, hz']
    linarith only [show inner ℝ (c - o) u ≤ 0 from hc]
  have project_x (b : ℝ) : inner ℝ (x - c) (p6sDir b) = r * Real.cos (θ + δ - b) := by
    rw [hX, add_sub_cancel_left, p6s_radial_inner]
  have project_y (b : ℝ) : inner ℝ (y - c) (p6sDir b) = (-s) * Real.cos (θ - δ - b) := by
    rw [hY, add_sub_cancel_left, p6s_radial_inner]
  have hwidth := p6s_edge_width (θ := θ) hρ hx hy
  rw [show x - y = (x - c) - (y - c) by abel, inner_sub_left, project_x, project_y,
    show θ + δ - θ = δ by ring, show θ - δ - θ = -δ by ring, Real.cos_neg] at hwidth
  have hwidth' : (r + s) * Real.cos δ ≤ ρ := by linarith
  have hxl := support hx
  have hyl := support hy
  rw [hu, project_x] at hxl
  rw [hu, project_y] at hyl
  have hweight : (r + s) * (ρ * (Real.sqrt 3 / 2)) ≤
      (r * s) * (Real.cos (θ + δ - ν) - Real.cos (θ - δ - ν)) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hxl hs.le)
      (mul_le_mul_of_nonneg_left hyl hr.le)
    convert h using 1 <;> ring
  have hcos : Real.cos (θ + δ - ν) - Real.cos (θ - δ - ν) ≤ 2 * |Real.sin δ| := by
    rw [show θ + δ - ν = (θ - ν) + δ by ring, show θ - δ - ν = (θ - ν) - δ by ring,
      Real.cos_add (θ - ν) δ, Real.cos_sub (θ - ν) δ]
    calc
      _ = -(2 * Real.sin (θ - ν)) * Real.sin δ := by ring
      _ ≤ |-(2 * Real.sin (θ - ν)) * Real.sin δ| := le_abs_self _
      _ = 2 * |Real.sin (θ - ν)| * |Real.sin δ| := by rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |Real.sin δ| := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.abs_sin_le_one (θ - ν)]) (abs_nonneg _)
  have hm := hweight.trans (mul_le_mul_of_nonneg_left hcos (mul_nonneg hr.le hs.le))
  have hprod : 4 * r * s ≤ (r + s) ^ 2 := by nlinarith [sq_nonneg (r - s)]
  have hcancel : ρ * Real.sqrt 3 ≤ (r + s) * |Real.sin δ| := by
    apply le_of_mul_le_mul_left _ (add_pos hr hs)
    have h := mul_le_mul_of_nonneg_right hprod (abs_nonneg (Real.sin δ))
    nlinarith only [hm, h]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hwidth' (Real.sqrt_nonneg _)))
    (calc
      ρ * Real.sqrt 3 ≤ (r + s) * |Real.sin δ| := hcancel
      _ < (r + s) * (Real.sqrt 3 * Real.cos δ) := mul_lt_mul_of_pos_left hδ (add_pos hr hs)
      _ = (r + s) * Real.cos δ * Real.sqrt 3 := by ring)

/-- If `c` is the midpoint of `b` and `e` (as vectors from `o`) and both `b - o` and `e - o` have non-positive inner product with `u`, then so does `c - o`. -/
private lemma p6s_mid_side {o c b e u : P} (hmid : (b - o) + (e - o) = (c - o) + (c - o))
    (hb : inner ℝ (b - o) u ≤ 0) (he : inner ℝ (e - o) u ≤ 0) :
    inner ℝ (c - o) u ≤ 0 := by
  have h := congrArg (fun v => inner ℝ v u) hmid
  simp only [inner_add_left] at h
  linarith

/-- Six-point case (n = 6) of the small-gap argument, [Flocchini2017Uniform] Lemma 5.2.26: for `α < π/3`, six points on rays from `c` at the given angles (two antipodal at radius `R`, the others with radii in `[R/3, R]`) that are marked and supporting a regular hexagon, with the points paired on every second edge in either of the two pairings, lead to a contradiction. -/
theorem p6_small {T : Finset P} {c o xa xb xc xd xe xf : P} {R θ α r1 r2 r3 r4 ρ φ : ℝ} {p : ℕ}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α < Real.pi / 2) (hlt : α < Real.pi / 3)
    (hr1 : R / 3 ≤ r1) (hr1' : r1 ≤ R) (hr2 : R / 3 ≤ r2) (hr2' : r2 ≤ R)
    (hr3 : R / 3 ≤ r3) (hr3' : r3 ≤ R) (hr4 : R / 3 ≤ r4) (hr4' : r4 ≤ R)
    (hxa : xa = c + !₂[r4 * Real.cos (θ - α), r4 * Real.sin (θ - α)])
    (hxb : xb = c + !₂[R * Real.cos θ, R * Real.sin θ])
    (hxc : xc = c + !₂[r1 * Real.cos (θ + α), r1 * Real.sin (θ + α)])
    (hxd : xd = c + !₂[r2 * Real.cos (θ + Real.pi - α), r2 * Real.sin (θ + Real.pi - α)])
    (hxe : xe = c + !₂[R * Real.cos (θ + Real.pi), R * Real.sin (θ + Real.pi)])
    (hxf : xf = c + !₂[r3 * Real.cos (θ + Real.pi + α), r3 * Real.sin (θ + Real.pi + α)])
    (hT : T = {xa, xb, xc, xd, xe, xf}) (hTc : T.card = 6)
    (hsup : IsMarkedSupporting T o ρ φ p)
    (hpair : ∃ j : ℕ,
        (xa ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xb ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xc ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xd ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xe ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)) ∧
          xf ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1))) ∨
        (xb ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xc ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p)) (polyVertex o ρ φ 6 (2 * j + p + 1)) ∧
          xd ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xe ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 2)) (polyVertex o ρ φ 6 (2 * j + p + 2 + 1)) ∧
          xf ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)) ∧
          xa ∈ segment ℝ (polyVertex o ρ φ 6 (2 * j + p + 4)) (polyVertex o ρ φ 6 (2 * j + p + 4 + 1)))) :
    False := by
  rw [hT] at hsup hTc
  simp only [IsMarkedSupporting, hTc] at hsup
  have hρ : 0 < ρ := hsup.1
  have radius_pos {r : ℝ} (hr : r ∈ Set.Icc (R / 3) R) : 0 < r := by
    linarith [hr.1]
  have hr1pos := radius_pos ⟨hr1, hr1'⟩
  have hr2pos := radius_pos ⟨hr2, hr2'⟩
  have hr3pos := radius_pos ⟨hr3, hr3'⟩
  have hr4pos := radius_pos ⟨hr4, hr4'⟩
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le
    (hα1.le.trans (by linarith [Real.pi_pos]))
  have hsmall : |Real.sin α| < Real.sqrt 3 * Real.cos α := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 3 - α by linarith)
      (show Real.pi / 3 - α < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h
    rw [abs_of_nonneg hsin]
    linarith
  have hmid : (xb - o) + (xe - o) = (c - o) + (c - o) := by
    rw [hxb, hxe, Real.cos_add_pi, Real.sin_add_pi]
    ext i
    fin_cases i <;> simp <;> ring
  obtain ⟨j, h | h⟩ := hpair
  · obtain ⟨-, hb, hx, hy, he, -⟩ := h
    have hc : inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * j + p + 2)) ≤ 0 :=
      p6s_mid_side hmid (p6s_other_edge hρ (Or.inr (Or.inl (by omega))) hb)
        (p6s_other_edge hρ (Or.inr (Or.inr (by omega))) he)
    apply p6s_far_edge hρ hr1pos hr2pos hsmall hc hx hy hxc
    rw [hxd, show θ + Real.pi - α = θ - α + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
    congr 1
    ext i
    fin_cases i <;> simp
  · obtain ⟨hb, -, -, he, hy, hx⟩ := h
    have hc : inner ℝ (c - o) (polyEdgesNormal φ 6 (2 * j + p + 4)) ≤ 0 :=
      p6s_mid_side hmid (p6s_other_edge hρ (Or.inl (by omega)) hb)
        (p6s_other_edge hρ (Or.inr (Or.inl (by omega))) he)
    have hsmall' : |Real.sin (-α)| < Real.sqrt 3 * Real.cos (-α) := by
      simpa only [Real.sin_neg, abs_neg, Real.cos_neg] using hsmall
    refine p6s_far_edge (θ := θ) hρ hr4pos hr3pos hsmall' hc hx hy ?_ ?_
    · simpa only [sub_eq_add_neg] using hxa
    · rw [hxf, show θ + Real.pi + α = θ - (-α) + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi]
      congr 1
      ext i
      fin_cases i <;> simp

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
