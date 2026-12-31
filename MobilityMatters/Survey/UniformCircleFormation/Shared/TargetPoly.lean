module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec

@[expose] public section

/-!
# Polar points and regular polygons shared by the target-uniqueness files

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, pp. 25–26 (point-target correspondences, Remark
4.1.13). This module holds, once, the polar point `tpPoint` (the common body of
`naPoint` of `AsyncCircleTargetSymNoAxisPt` and `auPoint` of `AsyncCircleTargetAsymUnique`),
its basic facts, and the two polygon facts `tpPoly_mem` and `tpPoly_step` that both files used
to prove separately. The two files keep their old names as wrappers.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 pp. 25–26, polar points about the centre of `SED` | `tpPoint`, `tpPoint_dist`, `tpPoint_arg`, `tpPoint_of_dist`, `tpPoint_period`, `tpPoint_cw` | DEFINED / PROVED (helpers) |
| §4.1 pp. 25–26, vertices of a regular polygon are the polar points at integer steps | `tpPoly_mem`, `tpPoly_circle` | PROVED (helper) |
| §4.1 pp. 25–26, a regular polygon's clockwise successor is one step away | `tpPoly_step` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The point at polar coordinates `r` and `a` about the centre `c`: `c` shifted by `!₂[r * Real.cos a, r * Real.sin a]`. No hypothesis on `r` or `a` is imposed. -/
noncomputable def tpPoint (c : P) (r a : ℝ) : P :=
  c + !₂[r * Real.cos a, r * Real.sin a]

/-- The squared distance between `x` and `y` is the sum of the squares of the two coordinates of `x - y`. -/
theorem tpDistSq (x y : P) :
    dist x y ^ 2 = ((x - y).ofLp 0)^2 + ((x - y).ofLp 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Under `0 ≤ r`, the point `tpPoint c r a` lies at distance exactly `r` from `c`, for every angle `a`. -/
theorem tpPoint_dist (c : P) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    dist (tpPoint c r a) c = r := by
  apply (pow_left_inj₀ dist_nonneg hr two_ne_zero).1
  rw [tpDistSq]
  simp [tpPoint]
  nlinarith [congrArg (fun t => r^2 * t) (Real.sin_sq_add_cos_sq a)]

/-- Under `0 < r`, the argument of `tpPoint c r a` about `c` is `a` reduced modulo `2 * Real.pi` into `(-Real.pi, Real.pi]`. -/
theorem tpPoint_arg (c : P) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    argAt c (tpPoint c r a) = toIocMod Real.two_pi_pos (-Real.pi) a := by
  unfold argAt
  have : (⟨(tpPoint c r a - c).ofLp 0, (tpPoint c r a - c).ofLp 1⟩ : ℂ) =
      (r : ℂ) * Complex.exp (a * Complex.I) := by
    apply Complex.ext
    · simp [tpPoint, Complex.exp_ofReal_mul_I_re]
    · simp [tpPoint, Complex.exp_ofReal_mul_I_im]
  rw [this, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]

/-- If `dist x c = r`, then `x` is recovered from its own distance and argument about `c`: `tpPoint c r (argAt c x) = x`. -/
theorem tpPoint_of_dist {c x : P} {r : ℝ} (h : dist x c = r) :
    tpPoint c r (argAt c x) = x := by
  let z : ℂ := ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩
  have hz : ‖z‖ = r := by
    change ‖(⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ)‖ = r
    rw [ucf_cplx_norm, ← dist_eq_norm, h]
  have h0 := Complex.norm_mul_cos_arg z
  have h1 := Complex.norm_mul_sin_arg z
  rw [hz] at h0 h1
  change r * Real.cos (argAt c x) = (x - c).ofLp 0 at h0
  change r * Real.sin (argAt c x) = (x - c).ofLp 1 at h1
  ext i
  fin_cases i
  · simp [tpPoint, h0]
  · simp [tpPoint, h1]

/-- `tpPoint` is periodic in its angle with period `2 * Real.pi`: shifting `a` by any integer multiple `k • (2 * Real.pi)` leaves the point unchanged. -/
theorem tpPoint_period (c : P) (r a : ℝ) (k : ℤ) :
    tpPoint c r (a + k • (2 * Real.pi)) = tpPoint c r a := by
  simp [tpPoint, zsmul_eq_mul, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Under `0 < r`, the clockwise angle from `tpPoint c r a` to `tpPoint c r b` about `c` is `a - b` reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. -/
theorem tpPoint_cw (c : P) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    cw c (tpPoint c r a) (tpPoint c r b) = toIcoMod Real.two_pi_pos 0 (a - b) := by
  unfold cw
  rw [tpPoint_arg c hr, tpPoint_arg c hr,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) a,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) b]
  rw [show a - toIocDiv Real.two_pi_pos (-Real.pi) a • (2 * Real.pi) -
      (b - toIocDiv Real.two_pi_pos (-Real.pi) b • (2 * Real.pi)) =
      (a - b) + (toIocDiv Real.two_pi_pos (-Real.pi) b -
        toIocDiv Real.two_pi_pos (-Real.pi) a) • (2 * Real.pi) by rw [sub_zsmul]; abel]
  exact toIcoMod_add_zsmul _ _ _ _

/-- For `0 < n`, a point `x` lies in the vertex set `(Finset.range n).image (polyVertex c r a n)` if and only if `x = tpPoint c r (a + (k : ℝ) * (2 * Real.pi / n))` for some integer `k`. -/
theorem tpPoly_mem {c x : P} {r a : ℝ} {n : ℕ} (hn : 0 < n) :
    x ∈ (Finset.range n).image (polyVertex c r a n) ↔
      ∃ k : ℤ, x = tpPoint c r (a + (k : ℝ) * (2*Real.pi/n)) := by
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨i, ?_⟩
    unfold polyVertex tpPoint
    push_cast
    ring_nf
  · rintro ⟨k, rfl⟩
    let j := (k % (n : ℤ)).toNat
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hj : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
    have hjn : j < n := by have := Int.emod_lt_of_pos k hn'; omega
    refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjn, ?_⟩
    have hk : (k : ℝ) = (j : ℝ) + (n : ℝ) * ((k / (n : ℤ) : ℤ) : ℝ) := by
      have h : k = (j : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
        dsimp [j]
        rw [Int.toNat_of_nonneg hj, add_comm, Int.mul_ediv_add_emod]
      exact_mod_cast h
    have hnR : (n : ℝ) ≠ 0 := by positivity
    change tpPoint c r (a + 2*Real.pi*j/n) = _
    rw [hk, show a + ((j : ℝ) + n * ((k / (n : ℤ) : ℤ) : ℝ)) * (2*Real.pi/n) =
      a + 2*Real.pi*j/n + (k / (n : ℤ)) • (2*Real.pi) by rw [zsmul_eq_mul]; field_simp; ring,
      tpPoint_period]

/-- If `0 ≤ r` and `x` is a vertex of the regular `n`-gon `polyVertex c r a n`, then `dist x c = r`. -/
theorem tpPoly_circle {c x : P} {r a : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) : dist x c = r := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact tpPoint_dist c hr _

/-- If `0 < r`, `2 ≤ n`, the vertex set of the regular `n`-gon has centre `c`, and `x` is one of its vertices, then the clockwise angle from `x` to its clockwise successor `cwNext` in that set, about `c`, is one polygon step `2 * Real.pi / n`. -/
theorem tpPoly_step {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) {x : P}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r a n)) x) = 2*Real.pi/n := by
  set B := (Finset.range n).image (polyVertex c r a n)
  set d := 2*Real.pi/(n : ℝ)
  have hn0 : 0 < n := by omega
  have dn : (n : ℝ)*d = 2*Real.pi := by dsimp [d]; field_simp
  have hd : 0 < d := by positivity
  have hdL : d < 2*Real.pi := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    nlinarith
  obtain ⟨i, hi⟩ := (tpPoly_mem hn0).1 hx
  let y := tpPoint c r (a + ((i - 1 : ℤ) : ℝ)*d)
  have hy : y ∈ B := (tpPoly_mem hn0).2 ⟨i - 1, rfl⟩
  have hxy : cw c x y = d := by
    change cw c x (tpPoint c r (a + ((i - 1 : ℤ) : ℝ)*d)) = d
    rw [hi, tpPoint_cw c hr, show a + (i : ℝ)*d -
      (a + ((i - 1 : ℤ) : ℝ)*d) = d by push_cast; ring, ucf_tm_nonneg hd.le hdL]
  have hself : cw c x x = 0 := by unfold cw; rw [sub_self]; exact ucf_tm_zero
  have hyn : y ≠ x := by rintro rfl; rw [hself] at hxy; linarith
  obtain ⟨hz, hmin⟩ := ucf_next_spec ⟨y, Finset.mem_erase.2 ⟨hyn, hy⟩⟩
  have hle := hmin y (Finset.mem_erase.2 ⟨hyn, hy⟩)
  rw [hc, hxy] at hle
  obtain ⟨hne, hzB⟩ := Finset.mem_erase.1 hz
  have hpos : 0 < cw c x (cwNext B x) := by
    refine lt_of_le_of_ne (ucf_cw_mem _ _ _).1 fun h => hne ?_
    have he := ucf_cw_eq_zero h.symm
    exact (tpPoint_of_dist (tpPoly_circle hr.le hzB)).symm.trans
      ((congrArg (tpPoint c r) he.symm).trans (tpPoint_of_dist (tpPoly_circle hr.le hx)))
  obtain ⟨j, hj⟩ := (tpPoly_mem hn0).1 hzB
  have hex : ∃ k : ℤ, cw c x (cwNext B x) = (k : ℝ)*d := by
    have e := congrArg₂ (cw c) hi hj
    rw [e, tpPoint_cw c hr]
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (a + (i : ℝ)*d - (a + (j : ℝ)*d))]
    refine ⟨i-j-toIcoDiv Real.two_pi_pos 0 (a + (i : ℝ)*d - (a + (j : ℝ)*d))*n, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (toIcoDiv Real.two_pi_pos 0 (a + (i : ℝ)*d - (a + (j : ℝ)*d)) : ℝ) * dn
  obtain ⟨k, hk⟩ := hex
  rw [hk] at hpos hle ⊢
  have h1 : 0 < k := by exact_mod_cast (pos_of_mul_pos_left hpos hd.le)
  have h2 : (k : ℝ) ≤ 1 := by nlinarith
  have hk1 : k = 1 := by
    have : k ≤ 1 := by exact_mod_cast h2
    omega
  simp [hk1]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
