module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialFresh
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialShrink
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrfcCrossZero
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrCrossSelf
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CftSegmentSub

@[expose] public section

/-!
# Half-disk exit, Co-radial phase: the disk is fixed and four classes are excluded on `[t4, t1)`

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5
pp. 59-61, applied at the time `t4` of Lemma 5.3.6 p. 63 (hub #5170, piece A of #5150).

The start `t4` is not frozen, so the path invariant of the frozen Co-radial phase
(`CoRadialPathInvariant`) is not used. Instead `HXDInv r t4 u` is measured against `t4`
(`c`, `R` = centre and radius of `SED` at `t4`):
* no point of a pending leg is the centre;
* a robot on `SEC` at `t4` has not moved and has no pending *Move*;
* every point of the leg of any other robot is strictly inside `SEC`;
* for every diameter direction `v` of `SEC` with robots at both ends (`HXDAnti`), a robot strictly
  on the left of the diameter at `t4` has its whole leg strictly on the left.

It holds at `t4` from the leg classes of `HalfExitAt` (`hxd_base`; an `EarlyRadial` leg stays in
its open main sector, `hxd_cw_side`, and does not cross the centre unless the set is Half-disk,
`hxd_er_away`) and it is kept by every event of a Co-radial configuration (`hxd_step`: a fresh
Look moves radially, stays, or turns by `minGap / 3`, which never reaches another occupied ray,
`hxd_turn_side`). From it the disk is that of `t4` (`hxd_disk`) and, in a Co-radial
configuration, the set is not Central, Half-disk, Pre-regular or Regular (`hxd_classes`: a
Half-disk direction of the later set is a diameter with robots at both ends, `hxd_sed_ray`, so
the set at `t4` was already Half-disk).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 at the Half-disk exit of Lemma 5.3.6 p. 63 (disk fixed, classes excluded) | `half_exit_coRadial_disk_fixed` | PROVED |
| Lemma 5.3.5 pp. 59-61, invariant at `t4` | `hxd_base` | PROVED (helper) |
| Lemma 5.3.5 pp. 59-61, one event of a Co-radial configuration | `hxd_step` | PROVED (helper) |
| Lemma 5.3.5 pp. 59-61, disk and classes from the invariant | `hxd_disk`, `hxd_classes` | PROVED (helper) |
| Lemma 5.3.4 p. 59, an `EarlyRadial` leg stays in its sector | `hxd_cw_side`, `hxd_er_away` | PROVED (helper) |
| `SED`: a closed half-plane holding the set holds a diameter of robots | `hxd_sed_ray` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Linear algebra of `cross` and `dot` -/

/-- If `hst : s + t = 1` and `hq : s • a + t • b = q`, then the displacement from `c` to the affine combination `q` is the same affine combination of the displacements from `c` to `a` and `b`. -/
theorem hxd_seg_sub {c a b q : P} {s t : ℝ} (hst : s + t = 1) (hq : s • a + t • b = q) :
    q - c = s • (a - c) + t • (b - c) := by
  exact ucf_segment_sub hst hq

/-- `cross` is linear in its second argument: for scalars `s` and `t`, `cross v (s • A + t • B)` equals `s * cross v A + t * cross v B`. -/
theorem hxd_cross_comb (v A B : P) (s t : ℝ) :
    cross v (s • A + t • B) = s * cross v A + t * cross v B := by
  unfold cross
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `cross` is linear in its first argument: for scalars `s` and `t`, `cross (s • A + t • B) Y` equals `s * cross A Y + t * cross B Y`. -/
theorem hxd_cross_comb_left (A B Y : P) (s t : ℝ) :
    cross (s • A + t • B) Y = s * cross A Y + t * cross B Y := by
  unfold cross
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `dot` is linear in its second argument: for scalars `s` and `t`, `dot v (s • A + t • B)` equals `s * dot v A + t * dot v B`. -/
theorem hxd_dot_comb (v A B : P) (s t : ℝ) :
    dot v (s • A + t • B) = s * dot v A + t * dot v B := by
  unfold dot
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Negating the first argument negates `cross`: `cross (-v) w = -cross v w`. -/
theorem hxd_cross_neg (v w : P) : cross (-v) w = -cross v w := by
  unfold cross
  simp only [WithLp.ofLp_neg, Pi.neg_apply]
  ring

/-- Negating the first argument negates `dot`: `dot (-v) w = -dot v w`. -/
theorem hxd_dot_neg (v w : P) : dot (-v) w = -dot v w := by
  unfold dot
  simp only [WithLp.ofLp_neg, Pi.neg_apply]
  ring

/-- A vector has zero `cross` with itself: `cross v v = 0`. -/
theorem hxd_cross_self (v : P) : cross v v = 0 := ucf_cross_self v

/-- The `cross` of a vector with the zero vector, as second argument, is zero: `cross v 0 = 0`. -/
theorem hxd_cross_zero (v : P) : cross v 0 = 0 := ucf_cross_zero_right v

/-- The `cross` of the zero vector with a vector, as first argument, is zero: `cross 0 v = 0`. -/
theorem hxd_cross_zero_left (v : P) : cross 0 v = 0 := by
  unfold cross
  simp

/-- The `dot` of a vector with the zero vector, as second argument, is zero: `dot v 0 = 0`. -/
theorem hxd_dot_zero (v : P) : dot v 0 = 0 := by
  unfold dot
  simp

/-- The parallelogram identity for `cross`: `dot v v * cross A y = dot v A * cross v y - cross v A * dot v y`. -/
theorem hxd_par_cross (v A y : P) :
    dot v v * cross A y = dot v A * cross v y - cross v A * dot v y := by
  unfold dot cross
  ring

/-- The parallelogram identity for `dot`: `dot v v * dot A y = dot v A * dot v y + cross v A * cross v y`. -/
theorem hxd_par_dot (v A y : P) :
    dot v v * dot A y = dot v A * dot v y + cross v A * cross v y := by
  unfold dot cross
  ring

theorem hxd_comp_zero {w : P} (h0 : w.ofLp 0 = 0) (h1 : w.ofLp 1 = 0) : w = 0 := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem hxd_dot_self_pos {v : P} (hv : v ≠ 0) : 0 < dot v v := by
  unfold dot
  by_contra h
  have h' := not_lt.1 h
  have h0 : v.ofLp 0 * v.ofLp 0 = 0 :=
    le_antisymm (by nlinarith [mul_self_nonneg (v.ofLp 1)]) (mul_self_nonneg _)
  have h1 : v.ofLp 1 * v.ofLp 1 = 0 :=
    le_antisymm (by nlinarith [mul_self_nonneg (v.ofLp 0)]) (mul_self_nonneg _)
  exact hv (hxd_comp_zero (mul_self_eq_zero.1 h0) (mul_self_eq_zero.1 h1))

/-- In the plane, a vector with zero `cross` and zero `dot` against `v ≠ 0` is zero. -/
theorem hxd_eq_zero {v w : P} (hv : v ≠ 0) (hc : cross v w = 0) (hd : dot v w = 0) : w = 0 := by
  have key := hxd_par_dot v w w
  rw [hc, hd] at key
  have hvv := hxd_dot_self_pos hv
  have hww : dot w w = 0 := by
    have : dot v v * dot w w = 0 := by rw [key]; ring
    exact (mul_eq_zero.1 this).resolve_left hvv.ne'
  by_contra hw
  exact (hxd_dot_self_pos hw).ne' hww

/-- A segment from the strict left of a line through `c` to its closed right meets the line. -/
theorem hxd_seg_cross {v c x q : P} (hx : 0 < cross v (x - c)) (hq : cross v (q - c) ≤ 0) :
    ∃ w ∈ segment ℝ x q, cross v (w - c) = 0 := by
  have hAB : 0 < cross v (x - c) - cross v (q - c) := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = cross v (x - c) / (cross v (x - c) - cross v (q - c)) := ⟨_, rfl⟩
  have hs1 : s * (cross v (x - c) - cross v (q - c)) = cross v (x - c) := by
    rw [hs]; exact div_mul_cancel₀ _ hAB.ne'
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hx.le hAB.le
  have hsle : s ≤ 1 := by rw [hs, div_le_one hAB]; linarith
  refine ⟨(1 - s) • x + s • q, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩, ?_⟩
  rw [hxd_seg_sub (c := c) (show (1 - s) + s = 1 by ring) rfl, hxd_cross_comb]
  linear_combination -hs1

/-- A segment between two points strictly left of a line through `c` stays strictly left. -/
theorem hxd_seg_pos {v c x y q : P} (hx : 0 < cross v (x - c)) (hy : 0 < cross v (y - c))
    (hq : q ∈ segment ℝ x y) : 0 < cross v (q - c) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  rw [hxd_seg_sub (c := c) hst rfl, hxd_cross_comb]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (cross v (x - c)) (cross v (y - c))) hs
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (cross v (x - c)) (cross v (y - c))) ht
  have h3 : 0 < min (cross v (x - c)) (cross v (y - c)) := lt_min hx hy
  have h4 : s * min (cross v (x - c)) (cross v (y - c)) +
      t * min (cross v (x - c)) (cross v (y - c)) = min (cross v (x - c)) (cross v (y - c)) := by
    rw [← add_mul, hst, one_mul]
  linarith

theorem hxd_line_sameRay {v a b : P} {s : ℝ} (ha : cross v a = 0) (hb : cross v b = 0)
    (hsa : 0 < s * dot v a) (hsb : 0 < s * dot v b) : SameRay ℝ a b := by
  refine Or.inr (Or.inr ⟨s * dot v b, s * dot v a, hsb, hsa, ?_⟩)
  unfold cross at ha hb
  unfold dot
  ext k
  fin_cases k
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    linear_combination s * (-(b.ofLp 1)) * ha + s * a.ofLp 1 * hb
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    linear_combination s * b.ofLp 0 * ha - s * a.ofLp 0 * hb

/-- A point on the line of `v` through `c` is on the ray of `a` (direction `v`) or of `b`
(direction `-v`). -/
theorem hxd_line_hit {v c w a b : P} (hv : v ≠ 0) (hw : cross v (w - c) = 0)
    (ha : cross v (a - c) = 0) (ha' : 0 < dot v (a - c))
    (hb : cross v (b - c) = 0) (hb' : dot v (b - c) < 0) :
    SameRay ℝ (w - c) (a - c) ∨ SameRay ℝ (w - c) (b - c) := by
  rcases lt_trichotomy (dot v (w - c)) 0 with h | h | h
  · right
    exact hxd_line_sameRay (s := -1) hw hb (by linarith) (by linarith)
  · left
    rw [hxd_eq_zero hv hw h]
    exact SameRay.zero_left _
  · left
    exact hxd_line_sameRay (s := 1) hw ha (by linarith) (by linarith)

/-! ## Clockwise angles -/

theorem hxd_trig {c x y : P} (hx : x ≠ c) (hy : y ≠ c) :
    ∃ K : ℝ, 0 < K ∧ cross (x - c) (y - c) = -K * Real.sin (cw c x y) ∧
      dot (x - c) (y - c) = K * Real.cos (cw c x y) := by
  obtain ⟨A, B, hA, hB, h1, h2⟩ := cw_cross_dot_trig c x y
  refine ⟨A * B, lt_of_le_of_ne (mul_nonneg hA hB) (fun h0 => ?_), h1, h2⟩
  have hc : cross (x - c) (y - c) = 0 := by rw [h1, ← h0]; ring
  have hd : dot (x - c) (y - c) = 0 := by rw [h2, ← h0]; ring
  exact sub_ne_zero.2 hy (hxd_eq_zero (sub_ne_zero.2 hx) hc hd)

theorem hxd_sin_neg {θ : ℝ} (h0 : 0 ≤ θ) (h : Real.sin θ < 0) : Real.pi < θ := by
  by_contra hle
  exact (Real.sin_nonneg_of_nonneg_of_le_pi h0 (not_lt.1 hle)).not_gt h

theorem hxd_sin_neg_of {θ : ℝ} (h1 : Real.pi < θ) (h2 : θ < 2 * Real.pi) : Real.sin θ < 0 := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

theorem hxd_eq_pi {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi) (hs : Real.sin θ = 0)
    (hc : Real.cos θ < 0) : θ = Real.pi := by
  rcases lt_trichotomy θ Real.pi with h | h | h
  · have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h).1 hs
    rw [this, Real.cos_zero] at hc
    linarith
  · exact h
  · have := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi, hs] at this
    linarith

theorem hxd_cw_self (c x : P) : cw c x x = 0 := by
  unfold cw
  rw [sub_self]
  exact ucf_tm_zero

/-- A point `q` in the open main sector of `x` (of a set holding robots `a`, `b` at both ends of a
diameter of direction `v`) is on the same strict side of the diameter as `x`. -/
theorem hxd_cw_side {c x q a b v : P} (hv : v ≠ 0) (hxc : x ≠ c) (hqc : q ≠ c)
    (hac : a ≠ c) (hbc : b ≠ c)
    (ha : cross v (a - c) = 0) (ha' : 0 < dot v (a - c))
    (hb : cross v (b - c) = 0) (hb' : dot v (b - c) < 0) (hx : 0 < cross v (x - c))
    (hsec : (cw c x q < cw c x a ∧ cw c x q < cw c x b) ∨
      (cw c q x < cw c q a ∧ cw c q x < cw c q b)) : 0 < cross v (q - c) := by
  have hvv := hxd_dot_self_pos hv
  have hAX : 0 < cross (a - c) (x - c) := by
    have h := hxd_par_cross v (a - c) (x - c)
    rw [ha, zero_mul, sub_zero] at h
    have h2 : 0 < dot v v * cross (a - c) (x - c) := by rw [h]; exact mul_pos ha' hx
    exact pos_of_mul_pos_right h2 hvv.le
  obtain ⟨K1, hK1, hcx, -⟩ := hxd_trig hac hxc
  obtain ⟨hθx0, hθx1⟩ := ucf_cw_mem c a x
  have hsx : Real.sin (cw c a x) < 0 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hK1.le hh]
  have hθx := hxd_sin_neg hθx0 hsx
  have hABc : cross (a - c) (b - c) = 0 := by
    have h := hxd_par_cross v (a - c) (b - c)
    rw [ha, hb, mul_zero, zero_mul, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hvv.ne'
  have hABd : dot (a - c) (b - c) < 0 := by
    have h := hxd_par_dot v (a - c) (b - c)
    rw [ha, zero_mul, add_zero] at h
    have h2 : dot v v * dot (a - c) (b - c) < 0 := by
      rw [h]; exact mul_neg_of_pos_of_neg ha' hb'
    exact neg_of_mul_neg_right h2 hvv.le
  obtain ⟨K2, hK2, hcb, hdb⟩ := hxd_trig hac hbc
  obtain ⟨hθb0, hθb1⟩ := ucf_cw_mem c a b
  have hθb : cw c a b = Real.pi := by
    apply hxd_eq_pi hθb0 hθb1
    · have : K2 * Real.sin (cw c a b) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hK2.ne'
    · by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hK2.le hh]
  obtain ⟨K3, hK3, hcq, -⟩ := hxd_trig hac hqc
  obtain ⟨hθq0, hθq1⟩ := ucf_cw_mem c a q
  have hθq : Real.pi < cw c a q := by
    by_contra hle
    push Not at hle
    have haa : cw c a a = 0 := hxd_cw_self c a
    rcases hsec with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [ucf_cw_trans c a x q, ucf_cw_trans c a x a, haa,
        ucf_tm_neg (d := cw c a q - cw c a x) (by linarith) (by linarith),
        ucf_tm_neg (d := 0 - cw c a x) (by linarith) (by linarith)] at h1
      linarith
    · rw [ucf_cw_trans c a q x, ucf_cw_trans c a q b, hθb,
        ucf_tm_nonneg (d := cw c a x - cw c a q) (by linarith) (by linarith),
        ucf_tm_nonneg (d := Real.pi - cw c a q) (by linarith) (by linarith [Real.pi_pos])] at h2
      linarith
  have hsq : Real.sin (cw c a q) < 0 := hxd_sin_neg_of hθq hθq1
  have hAQ : 0 < cross (a - c) (q - c) := by
    rw [hcq]
    nlinarith [mul_pos hK3 (neg_pos.2 hsq)]
  have h := hxd_par_cross v (a - c) (q - c)
  rw [ha, zero_mul, sub_zero] at h
  have h2 : 0 < dot v (a - c) * cross v (q - c) := by rw [← h]; exact mul_pos hvv hAQ
  exact pos_of_mul_pos_right h2 ha'.le

/-- An `EarlyRadial` leg does not meet the centre unless the set is Half-disk: through the centre
the target would be opposite to the robot, and all other robots would lie on one side. -/
theorem hxd_er_away {S : Finset P} {x d : P} (h : EarlyRadial S x d) (hcen : ¬ IsCentral S)
    (hhalf : ¬ IsHalfDisk S) : ∀ y ∈ segment ℝ x d, y ≠ center S := by
  obtain ⟨hxc, hint, q, hq3, hdq, hsec⟩ := h
  have hint' : dist x (center S) < radius S / 3 := hint
  have hqc : q ≠ center S := by
    intro he
    have h1 : dist q (center S) = radius S / 3 := hq3
    rw [he, dist_self] at h1
    linarith [dist_nonneg (x := x) (y := center S)]
  intro y hy hyc
  have hy' : y ∈ segment ℝ x q :=
    (convex_segment x q).segment_subset (left_mem_segment ℝ x q) hdq hy
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hy'
  have h0 : s • (x - center S) + t • (q - center S) = 0 := by
    rw [← hxd_seg_sub hst hsum, hyc, sub_self]
  have hX : x - center S ≠ 0 := sub_ne_zero.2 hxc
  have hQ : q - center S ≠ 0 := sub_ne_zero.2 hqc
  have hs0 : s ≠ 0 := by
    rintro rfl
    have ht1 : t = 1 := by linarith
    rw [ht1, zero_smul, zero_add, one_smul] at h0
    exact hQ h0
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hs1 : s = 1 := by linarith
    rw [hs1, zero_smul, add_zero, one_smul] at h0
    exact hX h0
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hcross : cross (x - center S) (q - center S) = 0 := by
    have h1 := hxd_cross_comb (x - center S) (x - center S) (q - center S) s t
    rw [h0, hxd_cross_zero, hxd_cross_self, mul_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left htpos.ne'
  have hdot : dot (x - center S) (q - center S) < 0 := by
    have h1 := hxd_dot_comb (x - center S) (x - center S) (q - center S) s t
    rw [h0, hxd_dot_zero] at h1
    have hxx := hxd_dot_self_pos hX
    have : t * dot (x - center S) (q - center S) < 0 := by
      nlinarith [mul_pos hspos hxx]
    exact neg_of_mul_neg_right this htpos.le
  obtain ⟨K, hK, hc1, hd1⟩ := hxd_trig hxc hqc
  obtain ⟨hθ0, hθ1⟩ := ucf_cw_mem (center S) x q
  have hθ : cw (center S) x q = Real.pi := by
    apply hxd_eq_pi hθ0 hθ1
    · have : K * Real.sin (cw (center S) x q) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hK.ne'
    · by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hK.le hh]
  have hSc : ∀ e ∈ S, e ≠ center S := by
    intro e he h'
    apply hcen
    unfold IsCentral
    rw [← h']
    exact he
  apply hhalf
  rcases hsec with h1 | h1
  · refine ⟨-(x - center S), neg_ne_zero.2 hX, fun e he => ?_⟩
    rw [hxd_cross_neg]
    by_cases hex : e = x
    · rw [hex, hxd_cross_self, neg_zero]
    · have hlt := h1 e (Finset.mem_erase.2 ⟨hex, he⟩)
      rw [hθ] at hlt
      obtain ⟨K', hK', hce, -⟩ := hxd_trig hxc (hSc e he)
      have hs' := hxd_sin_neg_of hlt (ucf_cw_mem _ x e).2
      nlinarith [mul_pos hK' (neg_pos.2 hs')]
  · refine ⟨x - center S, hX, fun e he => ?_⟩
    by_cases hex : e = x
    · rw [hex, hxd_cross_self]
    · have hlt := h1 e (Finset.mem_erase.2 ⟨hex, he⟩)
      have hqx : cw (center S) q x = Real.pi := by
        rw [ucf_cw_trans (center S) x q x, hxd_cw_self, hθ,
          ucf_tm_neg (d := 0 - Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        ring
      rw [hqx] at hlt
      obtain ⟨K', hK', hce, -⟩ := hxd_trig hqc (hSc e he)
      have hs' := hxd_sin_neg_of hlt (ucf_cw_mem _ q e).2
      have hQE : 0 < cross (q - center S) (e - center S) := by
        rw [hce]
        nlinarith [mul_pos hK' (neg_pos.2 hs')]
      have h2 := hxd_cross_comb_left (x - center S) (q - center S) (e - center S) s t
      rw [h0, hxd_cross_zero_left] at h2
      nlinarith [mul_pos htpos hQE]

/-! ## Diameters of robots and the sides of legs -/

/-- `v` is the direction of a diameter of `SEC(S)` with a point of `S` at each end. -/
def HXDAnti (S : Finset P) (v : P) : Prop :=
  v ≠ 0 ∧ (∃ a ∈ S, OnSEC S a ∧ cross v (a - center S) = 0 ∧ 0 < dot v (a - center S)) ∧
    (∃ b ∈ S, OnSEC S b ∧ cross v (b - center S) = 0 ∧ dot v (b - center S) < 0)

/-- If a set with smallest enclosing disk `(c, R)` and no point at `c` lies in the closed side
`σ * cross v (· - c) ≤ 0`, then a point of `S` on the circle lies on the ray of `v`. -/
theorem hxd_sed_ray {S : Finset P} {c : P} {R : ℝ} (h : IsSED S c R) {v : P} (hv : v ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) (hall : ∀ e ∈ S, σ * cross v (e - c) ≤ 0)
    (hne : ∀ e ∈ S, e ≠ c) :
    ∃ a ∈ S, dist a c = R ∧ cross v (a - c) = 0 ∧ 0 < dot v (a - c) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ e ∈ S, cross v (e - c) ≠ 0 →
      δ ≤ -(σ * cross v (e - c)) := by
    rcases (S.filter fun e => cross v (e - c) ≠ 0).eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun e he hc => ?_⟩
      have : e ∈ S.filter fun e => cross v (e - c) ≠ 0 := Finset.mem_filter.2 ⟨he, hc⟩
      rw [hT] at this
      simp at this
    · obtain ⟨e0, he0, hmin⟩ := (S.filter fun e => cross v (e - c) ≠ 0).exists_min_image
        (fun e => -(σ * cross v (e - c))) hT
      obtain ⟨he0S, he0c⟩ := Finset.mem_filter.1 he0
      refine ⟨-(σ * cross v (e0 - c)), ?_, fun e he hc => hmin e (Finset.mem_filter.2 ⟨he, hc⟩)⟩
      have h1 := hall e0 he0S
      have h2 : σ * cross v (e0 - c) ≠ 0 := mul_ne_zero hσ he0c
      have : σ * cross v (e0 - c) < 0 := lt_of_le_of_ne h1 h2
      linarith
  obtain ⟨M, hM, hMle⟩ : ∃ M > 0, ∀ e ∈ S, |dot v (e - c)| < M := by
    refine ⟨∑ e ∈ S, |dot v (e - c)| + 1, by positivity, fun e he => ?_⟩
    have := Finset.single_le_sum (f := fun e => |dot v (e - c)|) (fun e _ => abs_nonneg _) he
    linarith
  obtain ⟨ε, hεpos, hεM⟩ : ∃ ε > 0, ε * M = δ := ⟨δ / M, div_pos hδ hM, div_mul_cancel₀ _ hM.ne'⟩
  let d : P := σ • (WithLp.toLp 2 ![v.ofLp 1, -v.ofLp 0] : P) - ε • v
  have hdd : ∀ y : P, dot d y = -(σ * cross v y) - ε * dot v y := by
    intro y
    simp [d, dot, cross]
    ring
  apply rif_move h (d := d)
  intro e he hd
  rw [hdd]
  by_cases hc : cross v (e - c) = 0
  · have hdot := hno e he hd hc
    have hdot' : dot v (e - c) ≠ 0 := fun h0 => sub_ne_zero.2 (hne e he) (hxd_eq_zero hv hc h0)
    have : dot v (e - c) < 0 := lt_of_le_of_ne hdot hdot'
    rw [hc, mul_zero, neg_zero, zero_sub]
    nlinarith [mul_pos hεpos (neg_pos.2 this)]
  · have h1 := hδle e he hc
    have h2 := hMle e he
    have h3 : ε * dot v (e - c) < δ := by
      calc ε * dot v (e - c) ≤ ε * |dot v (e - c)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
        _ < ε * M := mul_lt_mul_of_pos_left h2 hεpos
        _ = δ := hεM
    linarith

/-- A leg whose points past its start are co-radial with no other robot keeps the strict side of
every diameter of robots. -/
theorem hxd_free_side {S : Finset P} {x d v : P} (hanti : HXDAnti S v)
    (hfree : ∀ y ∈ segment ℝ x d, y ≠ x → ∀ z ∈ S, z ≠ x →
      ¬ SameRay ℝ (y - center S) (z - center S))
    (hx : 0 < cross v (x - center S)) : ∀ q ∈ segment ℝ x d, 0 < cross v (q - center S) := by
  obtain ⟨hv, ⟨a, ha, -, hac, hadot⟩, ⟨b, hb, -, hbc, hbdot⟩⟩ := hanti
  intro q hq
  by_contra hle
  push Not at hle
  obtain ⟨w, hw, hw0⟩ := hxd_seg_cross hx hle
  have hwx : w ≠ x := by
    rintro rfl
    rw [hw0] at hx
    exact lt_irrefl _ hx
  have hw' : w ∈ segment ℝ x d :=
    (convex_segment x d).segment_subset (left_mem_segment ℝ x d) hq hw
  have hax : a ≠ x := by
    rintro rfl
    rw [hac] at hx
    exact lt_irrefl _ hx
  have hbx : b ≠ x := by
    rintro rfl
    rw [hbc] at hx
    exact lt_irrefl _ hx
  rcases hxd_line_hit hv hw0 hac hadot hbc hbdot with h | h
  · exact hfree w hw' hwx a ha hax h
  · exact hfree w hw' hwx b hb hbx h

/-- An `EarlyRadial` leg keeps the strict side of every diameter of robots. -/
theorem hxd_er_side {S : Finset P} {x d v : P} (hanti : HXDAnti S v) (h : EarlyRadial S x d)
    (hR : 0 < radius S) (hx : 0 < cross v (x - center S)) (hSc : ∀ e ∈ S, e ≠ center S) :
    ∀ q ∈ segment ℝ x d, 0 < cross v (q - center S) := by
  obtain ⟨hv, ⟨a, ha, -, hac, hadot⟩, ⟨b, hb, -, hbc, hbdot⟩⟩ := hanti
  obtain ⟨hxc, -, q0, hq3, hdq, hsec⟩ := h
  have hq0c : q0 ≠ center S := by
    intro he
    have h1 : dist q0 (center S) = radius S / 3 := hq3
    rw [he, dist_self] at h1
    linarith
  have hax : a ≠ x := by
    rintro rfl
    rw [hac] at hx
    exact lt_irrefl _ hx
  have hbx : b ≠ x := by
    rintro rfl
    rw [hbc] at hx
    exact lt_irrefl _ hx
  have haE : a ∈ S.erase x := Finset.mem_erase.2 ⟨hax, ha⟩
  have hbE : b ∈ S.erase x := Finset.mem_erase.2 ⟨hbx, hb⟩
  have hq0 : 0 < cross v (q0 - center S) := by
    apply hxd_cw_side hv hxc hq0c (hSc a ha) (hSc b hb) hac hadot hbc hbdot hx
    rcases hsec with h1 | h1
    · exact Or.inl ⟨h1 a haE, h1 b hbE⟩
    · exact Or.inr ⟨h1 a haE, h1 b hbE⟩
  intro q hq
  exact hxd_seg_pos hx hq0
    ((convex_segment x q0).segment_subset (left_mem_segment ℝ x q0) hdq hq)

/-! ## Moves of a fresh Co-radial Look -/

theorem hxd_radial {c x q : P} {R : ℝ} (hx : x ≠ c) (hR : 0 < R)
    (hq : q ∈ segment ℝ x (c + (R / 3 / dist x c) • (x - c))) :
    ∃ l : ℝ, 0 < l ∧ q - c = l • (x - c) ∧ dist q c ≤ max (dist x c) (R / 3) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := rif_seg_ray hq
  have hd := dist_pos.2 hx
  have hk : 0 < R / 3 / dist x c := div_pos (by linarith) hd
  have hl := rif_pos_comb ha hb hab hk
  refine ⟨_, hl, he, ?_⟩
  have hkd : R / 3 / dist x c * dist x c = R / 3 := div_mul_cancel₀ _ hd.ne'
  rw [dist_eq_norm q c, he, norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← dist_eq_norm x c]
  have h1 : (a + b * (R / 3 / dist x c)) * dist x c = a * dist x c + b * (R / 3) := by
    linear_combination b * hkd
  rw [h1]
  calc a * dist x c + b * (R / 3) ≤ a * max (dist x c) (R / 3) + b * max (dist x c) (R / 3) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max (dist x c) (R / 3) := by rw [← add_mul, hab, one_mul]

theorem hxd_turn_seg {c a d q : P} (ha : a ≠ c) (hq : q ∈ segment ℝ a d)
    (hlt : EuclideanGeometry.angle a c d < Real.pi / 2) :
    q ≠ c ∧ EuclideanGeometry.angle a c q ≤ EuclideanGeometry.angle a c d := by
  obtain ⟨s, t, hs, ht, hst, hq⟩ := hq
  have hu : a - c ≠ 0 := sub_ne_zero.mpr ha
  have hq' : q - c = s • (a - c) + t • (d - c) := hxd_seg_sub hst hq
  have hlt' : InnerProductGeometry.angle (a - c) (d - c) < Real.pi / 2 := hlt
  have huv : 0 < inner ℝ (a - c) (d - c) := lt_of_not_ge
    (fun hh => hlt'.not_ge (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hh))
  have huu : 0 < inner ℝ (a - c) (a - c) := real_inner_self_pos.mpr hu
  have hq0 : q ≠ c := by
    intro he
    have hin : inner ℝ (a - c) (q - c) =
        s * inner ℝ (a - c) (a - c) + t * inner ℝ (a - c) (d - c) := by
      rw [hq', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [he, sub_self, inner_zero_right] at hin
    rcases hs.eq_or_lt with hs0 | hs'
    · have ht' : 0 < t := by linarith
      nlinarith [mul_pos ht' huv, mul_nonneg hs huu.le]
    · nlinarith [mul_pos hs' huu, mul_nonneg ht huv.le]
  have hsplit : EuclideanGeometry.angle a c d =
      EuclideanGeometry.angle a c q + EuclideanGeometry.angle q c d := by
    apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
      (sub_ne_zero.mpr hq0)
    rw [Submodule.mem_span_pair]
    exact ⟨⟨s, hs⟩, ⟨t, ht⟩, hq'.symm⟩
  refine ⟨hq0, ?_⟩
  have hnon : 0 ≤ EuclideanGeometry.angle q c d := EuclideanGeometry.angle_nonneg _ _ _
  linarith

theorem hxd_gap_le_pi (S : Finset P) : minGap S ≤ Real.pi := by
  unfold minGap
  dsimp only
  split
  · rename_i hgap
    have hmem := (Finset.mem_filter.1 (Finset.min'_mem _ hgap)).1
    obtain ⟨⟨a, b⟩, -, hab⟩ := Finset.mem_image.1 hmem
    rw [← hab]
    exact EuclideanGeometry.angle_le_pi a (center S) b
  · exact Real.pi_pos.le

theorem hxd_gap {S : Finset P} {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hpos : 0 < theta S a b) :
    0 < minGap S ∧ minGap S ≤ theta S a b := by
  unfold minGap
  dsimp only
  split
  · rename_i hne
    refine ⟨(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, Finset.min'_le _ _ ?_⟩
    exact Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, hpos⟩
  · rename_i hne
    exact (hne ⟨_, Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, hpos⟩⟩).elim

theorem hxd_turn_away {S : Finset P} {x D : P} (hxc : x ≠ center S)
    (hθ : theta S x D = minGap S / 3) : ∀ q ∈ segment ℝ x D, q ≠ center S := by
  intro q hq
  have hlt : EuclideanGeometry.angle x (center S) D < Real.pi / 2 := by
    have h1 : EuclideanGeometry.angle x (center S) D = minGap S / 3 := hθ
    rw [h1]
    linarith [hxd_gap_le_pi S, Real.pi_pos]
  exact (hxd_turn_seg hxc hq hlt).1

/-- A Co-radial turn by `minGap / 3` keeps the strict side of a diameter of robots. -/
theorem hxd_turn_side {S : Finset P} {x D a b v : P} (hv : v ≠ 0)
    (hxS : x ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hxc : x ≠ center S)
    (hac : cross v (a - center S) = 0) (hadot : 0 < dot v (a - center S))
    (hbc : cross v (b - center S) = 0) (hbdot : dot v (b - center S) < 0)
    (hx : 0 < cross v (x - center S)) (hθ : theta S x D = minGap S / 3) :
    ∀ q ∈ segment ℝ x D, 0 < cross v (q - center S) := by
  intro q hq
  have hlt : EuclideanGeometry.angle x (center S) D < Real.pi / 2 := by
    have h1 : EuclideanGeometry.angle x (center S) D = minGap S / 3 := hθ
    rw [h1]
    linarith [hxd_gap_le_pi S, Real.pi_pos]
  by_contra hle
  push Not at hle
  obtain ⟨w, hw, hw0⟩ := hxd_seg_cross hx hle
  have hw' : w ∈ segment ℝ x D :=
    (convex_segment x D).segment_subset (left_mem_segment ℝ x D) hq hw
  obtain ⟨hwc, hwle⟩ := hxd_turn_seg hxc hw' hlt
  have hoff : ∀ e ∈ S, cross v (e - center S) = 0 → e ≠ center S →
      SameRay ℝ (w - center S) (e - center S) → False := by
    intro e heS hec hecen hray
    obtain ⟨r1, r2, h1, h2, heq⟩ := hray.exists_pos (sub_ne_zero.2 hwc) (sub_ne_zero.2 hecen)
    have hwe : w - center S = (r2 / r1) • (e - center S) := by
      rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    have hang : EuclideanGeometry.angle x (center S) w =
        EuclideanGeometry.angle x (center S) e := by
      change InnerProductGeometry.angle (x - center S) (w - center S) =
        InnerProductGeometry.angle (x - center S) (e - center S)
      rw [hwe, InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos h2 h1)]
    have hθpos : 0 < theta S x e := by
      refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (fun h0 => ?_)
      have h0' : InnerProductGeometry.angle (x - center S) (e - center S) = 0 := h0.symm
      obtain ⟨-, k, hk, hke⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0'
      rw [hke, rif_cross_smul] at hec
      have := mul_pos hk hx
      linarith
    obtain ⟨hg0, hgle⟩ := hxd_gap hxS heS hθpos
    have h1 : theta S x e = EuclideanGeometry.angle x (center S) w := hang.symm
    have h2 : EuclideanGeometry.angle x (center S) D = minGap S / 3 := hθ
    linarith
  have hacen : a ≠ center S := by
    intro h'
    rw [h', sub_self, hxd_dot_zero] at hadot
    exact lt_irrefl _ hadot
  have hbcen : b ≠ center S := by
    intro h'
    rw [h', sub_self, hxd_dot_zero] at hbdot
    exact lt_irrefl _ hbdot
  rcases hxd_line_hit hv hw0 hac hadot hbc hbdot with h | h
  · exact hoff a haS hac hacen h
  · exact hoff b hbS hbc hbcen h

theorem hxd_dest_cases {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S)
    (hcentral : ¬ IsCentral S) (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ D = antiFoot S x ∨ D ∈ turnPts S x (minGap S / 3) := by
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  split_ifs at hD
  · unfold coRadialDest at hD
    split_ifs at hD <;>
      first
      | exact Or.inl (Set.mem_singleton_iff.mp hD)
      | exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hD))
      | exact Or.inr (Or.inr hD)
  · exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- A robot on `SEC` of a Co-radial set (not Regular, Pre-regular, Central or Half-disk) stays:
it is neither inside `SED/3` nor the closest robot of its ray. -/
theorem hxd_dest_sec {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S) (hcentral : ¬ IsCentral S)
    (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S) (hx : x ∈ S) (hsec : OnSEC S x)
    (hR : 0 < radius S) (hD : D ∈ genDest W Fs Cr S x) : D = x := by
  have hs : dist x (center S) = radius S := hsec
  have hnot1 : ¬ InInt3 S x := by
    intro h
    have h' : dist x (center S) < radius S / 3 := h
    rw [hs] at h'
    linarith
  have hnot2 : ¬ ClosestCoRadial S x := by
    rintro ⟨⟨y, hy, hxy⟩, hlt⟩
    have h1 := hlt y hy hxy
    have h2 := (isSED_center ⟨x, hx⟩).1 y hy
    rw [hs] at h1
    linarith
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  split_ifs at hD
  · unfold coRadialDest at hD
    split_ifs at hD <;>
      first
      | exact Set.mem_singleton_iff.mp hD
      | exact absurd ‹¬ IsCoRadialPt S x ∧ InInt3 S x›.2 hnot1
      | exact absurd ‹ClosestCoRadial S x ∧ ¬ InSED3 S x›.1 hnot2
  · exact Set.mem_singleton_iff.mp hD

/-! ## The invariant from `t4` -/

/-- The invariant of the Co-radial phase after the Half-disk exit `t4`, measured against `t4`
(see the module docstring). -/
structure HXDInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 u : ℕ) : Prop where
  away : ∀ j, ∀ q ∈ segment ℝ (r.posAt u j) (pcPend r u j), q ≠ center (cfgAt r t4)
  sec : ∀ j, OnSEC (cfgAt r t4) (r.posAt t4 j) →
    r.posAt u j = r.posAt t4 j ∧ pcPend r u j = r.posAt t4 j
  inner : ∀ j, ¬ OnSEC (cfgAt r t4) (r.posAt t4 j) →
    ∀ q ∈ segment ℝ (r.posAt u j) (pcPend r u j),
      dist q (center (cfgAt r t4)) < radius (cfgAt r t4)
  side : ∀ v, HXDAnti (cfgAt r t4) v → ∀ j,
    0 < cross v (r.posAt t4 j - center (cfgAt r t4)) →
    ∀ q ∈ segment ℝ (r.posAt u j) (pcPend r u j), 0 < cross v (q - center (cfgAt r t4))

/-- The disk at `u` is the disk at `t4`. -/
theorem hxd_disk {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t4 u : ℕ} (h : HXDInv r t4 u) :
    center (cfgAt r u) = center (cfgAt r t4) ∧ radius (cfgAt r u) = radius (cfgAt r t4) := by
  have hne : (cfgAt r t4).Nonempty := ⟨_, rif_mem r t4 ⟨0, by omega⟩⟩
  apply rif_sed_keep hne
  · intro y hy
    obtain ⟨j, rfl⟩ := rif_cfg r u hy
    by_cases hs : OnSEC (cfgAt r t4) (r.posAt t4 j)
    · rw [(h.sec j hs).1]
      exact (show dist (r.posAt t4 j) (center (cfgAt r t4)) = radius (cfgAt r t4) from hs).le
    · exact (h.inner j hs _ (left_mem_segment ℝ _ _)).le
  · intro y hy hs
    obtain ⟨j, rfl⟩ := rif_cfg r t4 hy
    rw [← (h.sec j hs).1]
    exact rif_mem r u j

/-- In a Co-radial configuration the invariant excludes Central, Half-disk, Pre-regular and
Regular. -/
theorem hxd_classes {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t4 u : ℕ} (h : HXDInv r t4 u) (hh4 : ¬ IsHalfDisk (cfgAt r t4))
    (hco : IsCoRadial (cfgAt r u)) :
    ¬ IsCentral (cfgAt r u) ∧ ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧
      ¬ IsRegular (cfgAt r u) := by
  obtain ⟨hc, hR⟩ := hxd_disk hn h
  have hcen : ¬ IsCentral (cfgAt r u) := by
    intro hin
    obtain ⟨j, hj⟩ := rif_cfg r u hin
    exact h.away j _ (left_mem_segment ℝ _ _) (hj.trans hc)
  have hhalf : ¬ IsHalfDisk (cfgAt r u) := by
    rintro ⟨v, hv0, hv⟩
    rw [hc] at hv
    have hne : (cfgAt r u).Nonempty := ⟨_, rif_mem r u ⟨0, by omega⟩⟩
    have hsed : IsSED (cfgAt r u) (center (cfgAt r t4)) (radius (cfgAt r t4)) := by
      have := isSED_center hne
      rwa [hc, hR] at this
    have hawayu : ∀ e ∈ cfgAt r u, e ≠ center (cfgAt r t4) := by
      intro e he
      obtain ⟨j, rfl⟩ := rif_cfg r u he
      exact h.away j _ (left_mem_segment ℝ _ _)
    obtain ⟨a, ha, had, hac, hadot⟩ := hxd_sed_ray hsed hv0 one_ne_zero
      (fun e he => by rw [one_mul]; exact hv e he) hawayu
    obtain ⟨b, hb, hbd, hbc, hbdot⟩ := hxd_sed_ray hsed (neg_ne_zero.2 hv0) (σ := -1)
      (by norm_num) (fun e he => by rw [hxd_cross_neg, neg_one_mul, neg_neg]; exact hv e he)
      hawayu
    have htr : ∀ e ∈ cfgAt r u, dist e (center (cfgAt r t4)) = radius (cfgAt r t4) →
        e ∈ cfgAt r t4 ∧ OnSEC (cfgAt r t4) e := by
      intro e he hd
      obtain ⟨j, rfl⟩ := rif_cfg r u he
      by_cases hs : OnSEC (cfgAt r t4) (r.posAt t4 j)
      · rw [(h.sec j hs).1]
        exact ⟨rif_mem r t4 j, hs⟩
      · exact absurd hd (h.inner j hs _ (left_mem_segment ℝ _ _)).ne
    obtain ⟨ha4, has⟩ := htr a ha had
    obtain ⟨hb4, hbs⟩ := htr b hb hbd
    rw [hxd_cross_neg] at hbc
    rw [hxd_dot_neg] at hbdot
    have hanti : HXDAnti (cfgAt r t4) v :=
      ⟨hv0, ⟨a, ha4, has, hac, hadot⟩, ⟨b, hb4, hbs, by linarith, by linarith⟩⟩
    apply hh4
    refine ⟨v, hv0, fun y hy => ?_⟩
    obtain ⟨j, rfl⟩ := rif_cfg r t4 hy
    by_contra hpos
    push Not at hpos
    exact (not_lt.2 (hv _ (rif_mem r u j))) (h.side v hanti j hpos _ (left_mem_segment ℝ _ _))
  have hcard : 5 ≤ (cfgAt r u).card := by rw [rif_card r (hI u)]; exact hn
  refine ⟨hcen, hhalf, fun hp => coRadial_preRegular_not_coRadial hcard hcen hhalf hp hco, ?_⟩
  intro hreg
  have hall := coRadial_regular_onSEC hcard hreg
  obtain ⟨x, hx, y, hy, hxy, hray⟩ := hco
  apply hxy
  have hxs : dist x (center (cfgAt r u)) = radius (cfgAt r u) := hall x hx
  have hys : dist y (center (cfgAt r u)) = radius (cfgAt r u) := hall y hy
  have he := hray.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hxs, hys])
  exact sub_left_inj.mp he

/-- The invariant at the Half-disk exit `t4`, from the leg classes of `HalfExitAt`. -/
theorem hxd_base {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t4 : ℕ} (hx : HalfExitAt r t4) (hR : 0 < radius (cfgAt r t4)) : HXDInv r t4 t4 := by
  obtain ⟨hcen, hhalf, hcls, -⟩ := hx
  have hSc : ∀ e ∈ cfgAt r t4, e ≠ center (cfgAt r t4) := by
    intro e he h
    apply hcen
    unfold IsCentral
    rw [← h]
    exact he
  have hother : ∀ j, ∃ z ∈ cfgAt r t4, z ≠ r.posAt t4 j := by
    intro j
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ j := by
      by_cases hj : j = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have := congrArg Fin.val (h.trans hj)
        simp at this
      · exact ⟨⟨0, by omega⟩, Ne.symm hj⟩
    exact ⟨_, rif_mem r t4 k, fun h => hk (hI t4 h)⟩
  have hR3 : radius (cfgAt r t4) / 3 < radius (cfgAt r t4) := by linarith
  have key : ∀ j,
      (∀ q ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j), q ≠ center (cfgAt r t4)) ∧
      (OnSEC (cfgAt r t4) (r.posAt t4 j) → pcPend r t4 j = r.posAt t4 j) ∧
      (¬ OnSEC (cfgAt r t4) (r.posAt t4 j) → ∀ q ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j),
        dist q (center (cfgAt r t4)) < radius (cfgAt r t4)) ∧
      (∀ v, HXDAnti (cfgAt r t4) v → 0 < cross v (r.posAt t4 j - center (cfgAt r t4)) →
        ∀ q ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j),
          0 < cross v (q - center (cfgAt r t4))) := by
    intro j
    have hcl := hcls j
    have hxS := rif_mem r t4 j
    obtain ⟨z, hz, hzx⟩ := hother j
    generalize r.posAt t4 j = x at hcl hxS hzx ⊢
    generalize pcPend r t4 j = d at hcl ⊢
    have hxc := hSc x hxS
    have hxR : dist x (center (cfgAt r t4)) ≤ radius (cfgAt r t4) :=
      (isSED_center ⟨x, hxS⟩).1 x hxS
    rcases hcl with hfz | her | ⟨hlat | hinn, -⟩ | href
    · rw [hfz]
      refine ⟨fun q hq => ?_, fun _ => rfl, fun hs q hq => ?_, fun v _ hv q hq => ?_⟩ <;>
        rw [rif_seg_self hq]
      · exact hxc
      · exact lt_of_le_of_ne hxR hs
      · exact hv
    · have hint : dist x (center (cfgAt r t4)) < radius (cfgAt r t4) / 3 := her.2.1
      obtain ⟨q0, hq3, hdq, -⟩ := her.2.2
      have hq3' : dist q0 (center (cfgAt r t4)) = radius (cfgAt r t4) / 3 := hq3
      refine ⟨hxd_er_away her hcen hhalf, fun hs => ?_, fun _ q hq => ?_,
        fun v hv hpos => hxd_er_side hv her hR hpos hSc⟩
      · have : dist x (center (cfgAt r t4)) = radius (cfgAt r t4) := hs
        linarith
      · have hq' := (convex_segment x q0).segment_subset (left_mem_segment ℝ x q0) hdq hq
        have := (convex_ball (center (cfgAt r t4)) (radius (cfgAt r t4))).segment_subset
          (Metric.mem_ball.2 (by linarith)) (Metric.mem_ball.2 (by linarith)) hq'
        exact Metric.mem_ball.1 this
    · obtain ⟨hx3, ⟨q0, hq3, hdq, -⟩, -, hfree⟩ := hlat
      have hx3' : dist x (center (cfgAt r t4)) ≤ radius (cfgAt r t4) / 3 := hx3
      have hq3' : dist q0 (center (cfgAt r t4)) = radius (cfgAt r t4) / 3 := hq3
      refine ⟨fun q hq => ?_, fun hs => ?_, fun _ q hq => ?_,
        fun v hv hpos => hxd_free_side hv hfree hpos⟩
      · by_cases hqx : q = x
        · rw [hqx]
          exact hxc
        · intro hqc
          exact hfree q hq hqx z hz hzx (by rw [hqc, sub_self]; exact SameRay.zero_left _)
      · have : dist x (center (cfgAt r t4)) = radius (cfgAt r t4) := hs
        linarith
      · have hq' := (convex_segment x q0).segment_subset (left_mem_segment ℝ x q0) hdq hq
        have := (convex_closedBall (center (cfgAt r t4)) (radius (cfgAt r t4) / 3)).segment_subset
          (Metric.mem_closedBall.2 hx3') (Metric.mem_closedBall.2 hq3'.le) hq'
        exact lt_of_le_of_lt (Metric.mem_closedBall.1 this) hR3
    · obtain ⟨hx3, hd3, havoid, hfree⟩ := hinn
      have hx3' : dist x (center (cfgAt r t4)) ≤ radius (cfgAt r t4) / 3 := hx3
      have hd3' : dist d (center (cfgAt r t4)) ≤ radius (cfgAt r t4) / 3 := hd3
      refine ⟨havoid, fun hs => ?_, fun _ q hq => ?_,
        fun v hv hpos => hxd_free_side hv hfree hpos⟩
      · have : dist x (center (cfgAt r t4)) = radius (cfgAt r t4) := hs
        linarith
      · have := (convex_closedBall (center (cfgAt r t4)) (radius (cfgAt r t4) / 3)).segment_subset
          (Metric.mem_closedBall.2 hx3') (Metric.mem_closedBall.2 hd3') hq
        exact lt_of_le_of_lt (Metric.mem_closedBall.1 this) hR3
    · obtain ⟨e, he, hex, hes, hray, hd⟩ := href
      have hec := hSc e he
      obtain ⟨r1, r2, h1, h2, heq⟩ := hray.exists_pos (sub_ne_zero.2 hxc) (sub_ne_zero.2 hec)
      have hk : r2 / r1 ≠ 0 := (div_pos h2 h1).ne'
      have hX : x - center (cfgAt r t4) = (r2 / r1) • (e - center (cfgAt r t4)) := by
        rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      have hdx : dist x (center (cfgAt r t4)) = r2 / r1 * dist e (center (cfgAt r t4)) := by
        rw [dist_eq_norm x, hX, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h2 h1),
          ← dist_eq_norm e]
      have hanti : antiFoot (cfgAt r t4) e = center (cfgAt r t4) +
          (radius (cfgAt r t4) / 3 / dist x (center (cfgAt r t4))) •
            (x - center (cfgAt r t4)) := by
        unfold antiFoot
        rw [hdx, hX, smul_smul, div_mul_eq_mul_div, mul_comm (r2 / r1) (dist e _),
          mul_div_mul_right _ _ hk]
      have hrad : ∀ q ∈ segment ℝ x d, ∃ l : ℝ, 0 < l ∧
          q - center (cfgAt r t4) = l • (x - center (cfgAt r t4)) ∧
          dist q (center (cfgAt r t4)) ≤
            max (dist x (center (cfgAt r t4))) (radius (cfgAt r t4) / 3) := by
        intro q hq
        apply hxd_radial hxc hR
        rw [← hanti]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hd hq
      refine ⟨fun q hq => ?_, fun hs => ?_, fun hs q hq => ?_, fun v _ hv q hq => ?_⟩
      · obtain ⟨l, hl, hql, -⟩ := hrad q hq
        intro hqc
        rw [hqc, sub_self] at hql
        exact smul_ne_zero hl.ne' (sub_ne_zero.2 hxc) hql.symm
      · exfalso
        have h1' : dist x (center (cfgAt r t4)) = radius (cfgAt r t4) := hs
        have h2' : dist e (center (cfgAt r t4)) = radius (cfgAt r t4) := hes
        have := hray.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, h1', h2'])
        exact hex (sub_left_inj.mp this).symm
      · obtain ⟨l, -, -, hql⟩ := hrad q hq
        exact hql.trans_lt (max_lt (lt_of_le_of_ne hxR hs) hR3)
      · obtain ⟨l, hl, hql, -⟩ := hrad q hq
        rw [hql, rif_cross_smul]
        exact mul_pos hl hv
  exact ⟨fun j => (key j).1, fun j hs => ⟨rfl, (key j).2.1 hs⟩, fun j => (key j).2.2.1,
    fun v hv j hj => (key j).2.2.2 v hv hj⟩

/-- One event of a Co-radial configuration keeps the invariant. -/
theorem hxd_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hI : ∀ t, Function.Injective (r.posAt t))
    {t4 u : ℕ} (hh4 : ¬ IsHalfDisk (cfgAt r t4)) (hR : 0 < radius (cfgAt r t4))
    (h : HXDInv r t4 u) (hco : IsCoRadial (cfgAt r u)) : HXDInv r t4 (u + 1) := by
  obtain ⟨hc, hRu⟩ := hxd_disk hn h
  obtain ⟨hcen, hhalf, hpre, hreg⟩ := hxd_classes hn hI h hh4 hco
  have per : ∀ j, ∃ T : Set P,
      segment ℝ (r.posAt (u + 1) j) (pcPend r (u + 1) j) ⊆ T ∧
      (∀ q ∈ T, q ≠ center (cfgAt r t4)) ∧
      (¬ OnSEC (cfgAt r t4) (r.posAt t4 j) → ∀ q ∈ T,
        dist q (center (cfgAt r t4)) < radius (cfgAt r t4)) ∧
      (∀ v, HXDAnti (cfgAt r t4) v → 0 < cross v (r.posAt t4 j - center (cfgAt r t4)) →
        ∀ q ∈ T, 0 < cross v (q - center (cfgAt r t4))) ∧
      (OnSEC (cfgAt r t4) (r.posAt t4 j) →
        r.posAt (u + 1) j = r.posAt t4 j ∧ pcPend r (u + 1) j = r.posAt t4 j) := by
    intro j
    by_cases hl : r.ev u = .look j ∧ (r.state u).phase j = .idle
    · obtain ⟨hpos, -, D, hD, τ, hpend⟩ := pc_look hT r u j hl.2 hl.1
      have hsub : segment ℝ (r.posAt (u + 1) j) (pcPend r (u + 1) j) ⊆
          segment ℝ (r.posAt u j) D := by
        rw [hpos, hpend]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
          (stopPoint_mem_segment _ _ _ _)
      have hxc : r.posAt u j ≠ center (cfgAt r t4) := h.away j _ (left_mem_segment ℝ _ _)
      have hxside : ∀ v, HXDAnti (cfgAt r t4) v →
          0 < cross v (r.posAt t4 j - center (cfgAt r t4)) →
          0 < cross v (r.posAt u j - center (cfgAt r t4)) :=
        fun v hv hj => h.side v hv j hj _ (left_mem_segment ℝ _ _)
      by_cases hs : OnSEC (cfgAt r t4) (r.posAt t4 j)
      · have hx4 := (h.sec j hs).1
        have hDx : D = r.posAt u j := by
          refine hxd_dest_sec hreg hpre hcen hhalf hco (rif_mem r u j) ?_
            (by rw [hRu]; exact hR) hD
          show dist (r.posAt u j) (center (cfgAt r u)) = radius (cfgAt r u)
          rw [hc, hRu, hx4]
          exact hs
        refine ⟨segment ℝ (r.posAt u j) D, hsub, ?_, fun hs' => (hs' hs).elim, ?_, fun _ => ?_⟩
        · intro q hq
          rw [hDx] at hq
          rw [rif_seg_self hq]
          exact hxc
        · intro v hv hj q hq
          rw [hDx] at hq
          rw [rif_seg_self hq]
          exact hxside v hv hj
        · refine ⟨hpos.trans hx4, ?_⟩
          have hm : pcPend r (u + 1) j ∈ segment ℝ (r.posAt u j) (r.posAt u j) := by
            rw [hpend, ← hDx]
            exact stopPoint_mem_segment _ _ _ _
          rw [rif_seg_self hm, hx4]
      · have hxR : dist (r.posAt u j) (center (cfgAt r t4)) < radius (cfgAt r t4) :=
          h.inner j hs _ (left_mem_segment ℝ _ _)
        rcases hxd_dest_cases hreg hpre hcen hhalf hco hD with hDx | hDa | hDt
        · refine ⟨_, hsub, fun q hq => ?_, fun _ q hq => ?_, fun v hv hj q hq => ?_,
            fun hs' => (hs hs').elim⟩ <;> rw [hDx] at hq <;> rw [rif_seg_self hq]
          · exact hxc
          · exact hxR
          · exact hxside v hv hj
        · have hDa' : D = center (cfgAt r t4) +
              (radius (cfgAt r t4) / 3 / dist (r.posAt u j) (center (cfgAt r t4))) •
                (r.posAt u j - center (cfgAt r t4)) := by
            rw [hDa]
            unfold antiFoot
            rw [hc, hRu]
          have hrad : ∀ q ∈ segment ℝ (r.posAt u j) D, ∃ l : ℝ, 0 < l ∧
              q - center (cfgAt r t4) = l • (r.posAt u j - center (cfgAt r t4)) ∧
              dist q (center (cfgAt r t4)) ≤
                max (dist (r.posAt u j) (center (cfgAt r t4))) (radius (cfgAt r t4) / 3) := by
            intro q hq
            rw [hDa'] at hq
            exact hxd_radial hxc hR hq
          refine ⟨_, hsub, fun q hq => ?_, fun _ q hq => ?_, fun v hv hj q hq => ?_,
            fun hs' => (hs hs').elim⟩
          · obtain ⟨l, hl, hql, -⟩ := hrad q hq
            intro hqc
            rw [hqc, sub_self] at hql
            exact smul_ne_zero hl.ne' (sub_ne_zero.2 hxc) hql.symm
          · obtain ⟨l, -, -, hql⟩ := hrad q hq
            exact hql.trans_lt (max_lt hxR (by linarith))
          · obtain ⟨l, hl, hql, -⟩ := hrad q hq
            rw [hql, rif_cross_smul]
            exact mul_pos hl (hxside v hv hj)
        · obtain ⟨hD3, hθ⟩ := hDt
          have hD3' : dist D (center (cfgAt r t4)) = radius (cfgAt r t4) / 3 := by
            have h3 : dist D (center (cfgAt r u)) = radius (cfgAt r u) / 3 := hD3
            rwa [hc, hRu] at h3
          have hxcu : r.posAt u j ≠ center (cfgAt r u) := by rw [hc]; exact hxc
          refine ⟨_, hsub, fun q hq => ?_, fun _ q hq => ?_, fun v hv hj q hq => ?_,
            fun hs' => (hs hs').elim⟩
          · have := hxd_turn_away hxcu hθ q hq
            rwa [hc] at this
          · have := (convex_ball (center (cfgAt r t4)) (radius (cfgAt r t4))).segment_subset
              (Metric.mem_ball.2 hxR) (Metric.mem_ball.2 (by rw [hD3']; linarith)) hq
            exact Metric.mem_ball.1 this
          · have hxv := hxside v hv hj
            obtain ⟨hv0, ⟨a, ha4, has, hac, hadot⟩, ⟨b, hb4, hbs, hbc, hbdot⟩⟩ := hv
            obtain ⟨ja, rfl⟩ := rif_cfg r t4 ha4
            obtain ⟨jb, rfl⟩ := rif_cfg r t4 hb4
            have haU : r.posAt t4 ja ∈ cfgAt r u := by
              rw [← (h.sec ja has).1]
              exact rif_mem r u ja
            have hbU : r.posAt t4 jb ∈ cfgAt r u := by
              rw [← (h.sec jb hbs).1]
              exact rif_mem r u jb
            have := hxd_turn_side hv0 (rif_mem r u j) haU hbU hxcu
              (by rw [hc]; exact hac) (by rw [hc]; exact hadot)
              (by rw [hc]; exact hbc) (by rw [hc]; exact hbdot) (by rw [hc]; exact hxv) hθ q hq
            rwa [hc] at this
    · obtain ⟨hpe, hpo⟩ := pc_other r u j hl
      have hsub : segment ℝ (r.posAt (u + 1) j) (pcPend r (u + 1) j) ⊆
          segment ℝ (r.posAt u j) (pcPend r u j) := by
        rw [hpe]
        exact (convex_segment _ _).segment_subset hpo (right_mem_segment ℝ _ _)
      refine ⟨_, hsub, h.away j, h.inner j, fun v hv hj => h.side v hv j hj, fun hs => ?_⟩
      obtain ⟨h1, h2⟩ := h.sec j hs
      rw [h1, h2] at hpo
      exact ⟨rif_seg_self hpo, hpe.trans h2⟩
  refine ⟨fun j q hq => ?_, fun j hs => ?_, fun j hs q hq => ?_, fun v hv j hj q hq => ?_⟩
  · obtain ⟨T, h1, h2, -, -, -⟩ := per j
    exact h2 q (h1 hq)
  · obtain ⟨T, -, -, -, -, h5⟩ := per j
    exact h5 hs
  · obtain ⟨T, h1, -, h3, -, -⟩ := per j
    exact h3 hs q (h1 hq)
  · obtain ⟨T, h1, -, -, h4, -⟩ := per j
    exact h4 v hv hj q (h1 hq)

/-- Disk fixed and the four non-Co-radial classes excluded on `[t4, t1)` for a HalfExitAt start
that stays Co-radial until `t1`. This is the disk-fixed/class-exclusion piece of
`half_exit_coRadial_leave_inner`; the parent assembles it with the leg-target piece. -/
theorem half_exit_coRadial_disk_fixed {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t))
    (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    ∀ u, t4 ≤ u → u ≤ t1 →
      center (cfgAt r u) = center (cfgAt r t4) ∧ radius (cfgAt r u) = radius (cfgAt r t4) ∧
      (u < t1 → ¬ IsCentral (cfgAt r u) ∧ ¬ IsHalfDisk (cfgAt r u) ∧
        ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsRegular (cfgAt r u)) := by
  have hR : 0 < radius (cfgAt r t4) := by
    have hm := rif_mem r t4 ⟨0, by omega⟩
    have hne : r.posAt t4 ⟨0, by omega⟩ ≠ center (cfgAt r t4) := by
      intro h
      apply hx.1
      unfold IsCentral
      rw [← h]
      exact hm
    exact (dist_pos.2 hne).trans_le ((isSED_center ⟨_, hm⟩).1 _ hm)
  have hinv : ∀ k, t4 + k ≤ t1 → HXDInv r t4 (t4 + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact hxd_base hn hI hx hR
    | succ k ih =>
      intro hk
      exact hxd_step hn hT r hI hx.2.1 hR (ih (by omega)) (hco (t4 + k) (by omega) (by omega))
  intro u hu1 hu2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu1
  have hI' := hinv k hu2
  obtain ⟨hc, hRu⟩ := hxd_disk hn hI'
  exact ⟨hc, hRu, fun hlt => hxd_classes hn hI hI' hx.2.1 (hco _ hu1 hlt)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
