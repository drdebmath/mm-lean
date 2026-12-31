module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChxDotPos
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Cs1Disk

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, step (class 1)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #2417 (`centralHalf_inv_step_core`, the step of the Half-disk prefix invariant
`CentralHalfInvCore`, AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_step_class1` | PROVED |
| Half-disk case A turn (class 5) | `centralHalf_step_class1_caseA_turn` | PROVED |
| Half-disk case A radial (class 3) | `centralHalf_step_class1_caseA_radial` | PROVED |
| Half-disk case B on the line (class 3) | `centralHalf_step_class1_caseB_online` | PROVED |
| Half-disk case B off the line (class 4) | `centralHalf_step_class1_caseB_offline` | PROVED |
| Half-disk case C turn (class 5) | `centralHalf_step_class1_caseC` | PROVED |

A non-fresh event shrinks the singleton path (class 1). A fresh Look moves nobody, so the
configuration is unchanged; the destination comes from `halfDiskDest` (the set is not Regular or
Pre-regular since a robot is in `SED/3`), and the five cases of `halfDiskMoves` give classes
3, 4 and 5. The helpers `cs1_*` are run-free plane geometry.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every point of `S` lies in `SED(S)`; an application of the shared `ucf_mem_sed_disk`. -/
theorem cs1_disk {S : Finset P} (hr : 0 < radius S) :
    ∀ x ∈ S, dist x (center S) ≤ radius S :=
  ucf_mem_sed_disk hr

/-- The `cross` product of `v` with a difference splits into the difference of the two `cross` values. -/
theorem cs1_cross_sub (v p q : P) : cross v (p - q) = cross v p - cross v q := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The `dot` product of `v` with a difference splits into the difference of the two `dot` values. -/
theorem cs1_dot_sub (v p q : P) : dot v (p - q) = dot v p - dot v q := by
  simp only [dot, PiLp.sub_apply]; ring

/-- Scalar multiples of `v` by scalars `a` and `b` with `0 < a * b` (so `a` and `b` are nonzero and have the same sign) lie on the same ray. -/
theorem cs1_sr_smul (v : P) {a b : ℝ} (h : 0 < a * b) : SameRay ℝ (a • v) (b • v) := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at h) with ha | ha
  · have hb : b < 0 := by nlinarith
    exact Or.inr (Or.inr ⟨-b, -a, by linarith, by linarith, by rw [smul_smul, smul_smul]; congr 1; ring⟩)
  · have hb : 0 < b := by nlinarith
    exact Or.inr (Or.inr ⟨b, a, hb, ha, by rw [smul_smul, smul_smul, mul_comm]⟩)

/-- Negating the first argument negates the `cross` product. -/
theorem cs1_cross_neg (u p : P) : cross (-u) p = - cross u p := by
  simp only [cross, PiLp.neg_apply]; ring

/-- A nonzero vector `v` has a positive self-`dot` product. -/
theorem cs1_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v :=
  ucf_dot_pos hv

/-- A vector `p` on the line through the origin in direction `v ≠ 0` (i.e. `cross v p = 0`) is the scalar multiple `(dot v p / dot v v) • v` of `v`. -/
theorem cs1_line {v p : P} (hv : v ≠ 0) (hp : cross v p = 0) : p = (dot v p / dot v v) • v := by
  have hvv := cs1_dot_pos hv
  have h0 : p - (dot v p / dot v v) • v = 0 := by
    apply chg_zero_of hv
    · rw [cs1_cross_sub, ch4_cross_smul_right, hp]; simp only [cross]; ring
    · rw [cs1_dot_sub, ch4_dot_smul_right]; field_simp; ring
  exact sub_eq_zero.1 h0

/-- G2: the anchor direction is a nonzero multiple of a principal direction. -/
theorem cs1_par {S : Finset P} {v xa xb : P} (hv : IsPrincipalDir S v) (ha : xa ∈ S)
    (hb : xb ∈ S) (hab : Antipodal S xa xb) (hR : 0 < radius S) :
    ∃ l : ℝ, l ≠ 0 ∧ ∀ p, cross (xa - center S) p = l * cross v p := by
  obtain ⟨hv0, hvS⟩ := hv
  obtain ⟨hae, -, hneg⟩ := hab
  have h1 := hvS xa ha
  have h2 := hvS xb hb
  have h3 : cross v (xa - center S) = - cross v (xb - center S) := by
    rw [hneg, ch4_cross_neg_right]
  have hc : cross v (xa - center S) = 0 := by linarith
  have hxa : xa - center S ≠ 0 := by
    intro h; rw [OnSEC, dist_eq_norm, h, norm_zero] at hae; linarith
  refine ⟨dot v (xa - center S) / dot v v, ?_, fun p => ?_⟩
  · intro h0; apply hxa; rw [cs1_line hv0 hc, h0, zero_smul]
  · conv_lhs => rw [cs1_line hv0 hc]
    rw [ch4_cross_smul_left]

/-- A nonzero vector on the line `v` has a nonzero component along `v`. -/
theorem cs1_dot_ne {v p : P} (hv : v ≠ 0) (hp : cross v p = 0) (hp0 : p ≠ 0) : dot v p ≠ 0 :=
  fun h => hp0 (chg_zero_of hv hp h)

/-- Two vectors on the line `v` with components of the same sign are on one ray. -/
theorem cs1_sr {v p q : P} (hv : v ≠ 0) (hp : cross v p = 0) (hq : cross v q = 0)
    (h : 0 < dot v p * dot v q) : SameRay ℝ p q := by
  have hvv := cs1_dot_pos hv
  rw [cs1_line hv hp, cs1_line hv hq]
  apply cs1_sr_smul
  rw [div_mul_div_comm]
  exact div_pos h (mul_pos hvv hvv)

/-- Same ray: the components along `v` have the same sign. -/
theorem cs1_sr_dot {v p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0) {σ : ℝ}
    (hs : 0 < σ * dot v p) : 0 < σ * dot v q := by
  obtain ⟨r₁, r₂, h1, h2, he⟩ := h.exists_pos hp hq
  have h' := congrArg (dot v) he
  rw [ch4_dot_smul_right, ch4_dot_smul_right] at h'
  have : r₁ * (σ * dot v p) = r₂ * (σ * dot v q) := by linear_combination σ * h'
  by_contra hn
  nlinarith [mul_pos h1 hs, mul_nonpos_iff.2 (Or.inl ⟨h2.le, not_lt.1 hn⟩)]

/-- If nonzero vectors `p` and `q` lie on the same ray and `p` is on the line `v` (`cross v p = 0`), then `q` is on the line `v` as well. -/
theorem cs1_sr_cross {v p q : P} (h : SameRay ℝ p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : cross v p = 0) : cross v q = 0 := by
  obtain ⟨r₁, r₂, h1, h2, he⟩ := h.exists_pos hp hq
  have := congrArg (cross v) he
  rw [ch4_cross_smul_right, ch4_cross_smul_right, hc, mul_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · linarith
  · exact h

/-- Two points of one ray at the same distance from its origin coincide. -/
theorem cs1_eq_of_sr {o p q : P} (h : SameRay ℝ (p - o) (q - o)) (hd : dist p o = dist q o) :
    p = q := by
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact sub_left_injective (h.eq_of_norm_eq hd)

/-- Points `e` and `z`, both different from `center S`, whose displacement vectors from `center S` lie on the same ray make angle `theta S e z = 0` at the centre. -/
theorem cs1_theta_zero {S : Finset P} {e z : P} (h : SameRay ℝ (e - center S) (z - center S))
    (he : e ≠ center S) (hz : z ≠ center S) : theta S e z = 0 := by
  unfold theta EuclideanGeometry.angle
  obtain ⟨r, hr, hre⟩ := h.exists_pos_left (sub_ne_zero.2 he) (sub_ne_zero.2 hz)
  exact InnerProductGeometry.angle_eq_zero_iff.2
    ⟨by simpa [vsub_eq_sub] using sub_ne_zero.2 he, r, hr, by simpa [vsub_eq_sub] using hre.symm⟩

/-- If `a` and `b` have the same sign relative to `σ` (both `σ * a` and `σ * b` are positive), then `a * b` is positive. -/
theorem cs1_same_sign' {σ a b : ℝ} (s1 : 0 < σ * a) (s2 : 0 < σ * b) : 0 < a * b := by
  have h := mul_pos s1 s2
  have e : σ * a * (σ * b) = σ ^ 2 * (a * b) := by ring
  rw [e] at h
  exact pos_of_mul_pos_right h (sq_nonneg σ)

/-- Angle at the centre between two points of the line `v`: `0` or `π`. -/
theorem cs1_theta_line {S : Finset P} {v x y : P} (hv : v ≠ 0) (hx : x ≠ center S)
    (hy : y ≠ center S) (hxl : cross v (x - center S) = 0) (hyl : cross v (y - center S) = 0) :
    (0 < dot v (x - center S) * dot v (y - center S) ∧ theta S x y = 0) ∨
      (dot v (x - center S) * dot v (y - center S) < 0 ∧ theta S x y = Real.pi) := by
  have hx0 := cs1_dot_ne hv hxl (sub_ne_zero.2 hx)
  have hy0 := cs1_dot_ne hv hyl (sub_ne_zero.2 hy)
  rcases lt_or_gt_of_ne (mul_ne_zero hx0 hy0) with h | h
  · right
    refine ⟨h, ?_⟩
    unfold theta EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
    refine InnerProductGeometry.angle_eq_pi_iff.2 ⟨sub_ne_zero.2 hx,
      dot v (y - center S) / dot v (x - center S), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hx0 with h1 | h1
      · exact div_neg_of_pos_of_neg (by nlinarith) h1
      · exact div_neg_of_neg_of_pos (by nlinarith) h1
    · have h0 : y - center S - (dot v (y - center S) / dot v (x - center S)) • (x - center S) = 0 := by
        apply chg_zero_of hv
        · rw [cs1_cross_sub, ch4_cross_smul_right, hxl, hyl]; ring
        · rw [cs1_dot_sub, ch4_dot_smul_right]; field_simp; ring
      exact sub_eq_zero.1 h0
  · left
    exact ⟨h, cs1_theta_zero (cs1_sr hv hxl hyl h) hx hy⟩

/-- Points `e` and `z`, both different from `center S`, on the line `v ≠ 0` and on the same side of `center S` along `v` (both `σ * dot v (· - center S)` positive) make angle `theta S e z = 0` at the centre. -/
theorem cs1_theta_ray0 {S : Finset P} {v e z : P} {σ : ℝ} (hv : v ≠ 0) (he : e ≠ center S)
    (hz : z ≠ center S) (hel : cross v (e - center S) = 0) (hzl : cross v (z - center S) = 0)
    (hes : 0 < σ * dot v (e - center S)) (hzs : 0 < σ * dot v (z - center S)) :
    theta S e z = 0 := by
  rcases cs1_theta_line hv he hz hel hzl with ⟨-, h⟩ | ⟨hn, -⟩
  · exact h
  · have := cs1_same_sign' hes hzs; linarith

/-- A chord whose angle at the centre is not `π` misses the centre. -/
theorem cs1_turn_ne {S : Finset P} {x y q : P} (hx : x ≠ center S) (hy : y ≠ center S)
    (ht : theta S x y ≠ Real.pi) (hq : q ∈ segment ℝ x y) : q ≠ center S := by
  intro hqo
  rw [hqo] at hq
  apply ht
  have hw : Wbtw ℝ x (center S) y := mem_segment_iff_wbtw.1 hq
  exact Sbtw.angle₁₂₃_eq_pi ⟨hw, hx.symm, hy.symm⟩


/-- A point `q` on the segment from `x` to `z` is an affine combination `(1 - β) • (x - o) + β • (z - o)` of the displacements from `o`, for some `β` with `0 ≤ β ≤ 1`; the `cross` product with `u` of `q - o` is the corresponding affine combination of the two endpoint `cross` values. -/
theorem cs1_seg_cross {u o x z q : P} (hq : q ∈ segment ℝ x z) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ q - o = (1 - β) • (x - o) + β • (z - o) ∧
      cross u (q - o) = (1 - β) * cross u (x - o) + β * cross u (z - o) := by
  rw [segment_eq_image'] at hq
  obtain ⟨β, ⟨h0, h1⟩, rfl⟩ := hq
  refine ⟨β, h0, h1, ?_, ?_⟩
  · ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- For `x ≠ center S`, the displacement `antiFoot S x - center S` is a positive scalar multiple `c • (x - center S)` with `0 < c`: `antiFoot S x` lies on the same ray from `center S` as `x`. -/
theorem cs1_antiFoot_ray {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    ∃ c : ℝ, 0 < c ∧ antiFoot S x - center S = c • (x - center S) := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  exact ⟨radius S / 3 / dist x (center S), by positivity, by rw [antiFoot, add_sub_cancel_left]⟩

theorem cs1_antiFoot_dist {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    dist (antiFoot S x) (center S) = radius S / 3 := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  rw [antiFoot, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- A segment inside one open ray misses its origin. -/
theorem cs1_seg_ray_ne {o x z q : P} (hx : x ≠ o) {c : ℝ} (hz : z - o = c • (x - o)) (hc : 0 < c)
    (hq : q ∈ segment ℝ x z) : q ≠ o := by
  obtain ⟨β, h0, h1, he, -⟩ := cs1_seg_cross (u := (0 : P)) (o := o) hq
  rw [hz, smul_smul, ← add_smul] at he
  intro hqo
  rw [hqo, sub_self] at he
  have hpos : 0 < 1 - β + β * c := by
    rcases eq_or_lt_of_le h0 with hb | hb
    · rw [← hb]; norm_num
    · nlinarith [mul_pos hb hc]
  exact hx (sub_eq_zero.1 ((smul_eq_zero.1 he.symm).resolve_left hpos.ne'))

/-- A segment from off the line `v` to a point of the line other than `o` misses `o`. -/
theorem cs1_seg_line_ne {v o x z q : P} (hx : cross v (x - o) ≠ 0) (hz : cross v (z - o) = 0)
    (hzo : z ≠ o) (hq : q ∈ segment ℝ x z) : q ≠ o := by
  obtain ⟨β, h0, h1, he, hc⟩ := cs1_seg_cross (u := v) (o := o) hq
  intro hqo
  rw [hqo, sub_self] at he hc
  rw [hz, mul_zero, add_zero, chx_cross_zero] at hc
  have hb : β = 1 := by
    rcases mul_eq_zero.1 hc.symm with h | h
    · linarith
    · exact absurd h hx
  rw [hb, sub_self, zero_smul, zero_add, one_smul] at he
  exact hzo (sub_eq_zero.1 he.symm)
where
  chx_cross_zero : cross v 0 = 0 := by simp only [cross, PiLp.zero_apply]; ring

theorem cs1_same_sign {σ a b : ℝ} (s1 : 0 < σ * a) (s2 : 0 < σ * b) : 0 < a * b := by
  have h := mul_pos s1 s2
  have e : σ * a * (σ * b) = σ ^ 2 * (a * b) := by ring
  rw [e] at h
  exact pos_of_mul_pos_right h (sq_nonneg σ)

/-- A principal ray with at least three robots has one other than `p` off `SEC`. -/
theorem cs1_third {S : Finset P} {v p : P} {σ : ℝ} (hv : v ≠ 0)
    (hT : 3 ≤ (rayPts S v σ).card) (hp : p ∈ rayPts S v σ) :
    ∃ z ∈ rayPts S v σ, z ≠ p ∧ ¬ OnSEC S z := by
  have h2 : 1 < ((rayPts S v σ).erase p).card := by
    rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨z1, hz1, z2, hz2, h12⟩ := Finset.one_lt_card.1 h2
  obtain ⟨hz1p, hz1T⟩ := Finset.mem_erase.1 hz1
  obtain ⟨hz2p, hz2T⟩ := Finset.mem_erase.1 hz2
  by_cases h1 : OnSEC S z1
  · refine ⟨z2, hz2T, hz2p, fun h2 => h12 ?_⟩
    obtain ⟨-, c1, s1⟩ := Finset.mem_filter.1 hz1T
    obtain ⟨-, c2, s2⟩ := Finset.mem_filter.1 hz2T
    have hd := cs1_same_sign s1 s2
    exact cs1_eq_of_sr (cs1_sr hv c1 c2 hd) (by rw [h1, h2])
  · exact ⟨z1, hz1T, hz1p, h1⟩


/-- A point other than `o` on the line `v` is on one of the two principal rays. -/
theorem cs1_side {v z o : P} (hv : v ≠ 0) (hz : z ≠ o) (hzl : cross v (z - o) = 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : 0 < σ * dot v (z - o) ∨ 0 < -σ * dot v (z - o) := by
  have hd := cs1_dot_ne hv hzl (sub_ne_zero.2 hz)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  rcases lt_or_gt_of_ne (mul_ne_zero hσ0 hd) with h | h
  · right; rw [neg_mul]; linarith
  · left; exact h

/-- A sixty-degree turn from a point of the line `v` ends off the line. -/
theorem cs1_turn_off {S : Finset P} {v xi y : P} (hv : v ≠ 0) (hR : 0 < radius S)
    (hxi : xi ≠ center S) (hxil : cross v (xi - center S) = 0) (hy3 : OnSEC3 S y)
    (hyθ : theta S xi y = Real.pi / 3) : y ≠ center S ∧ cross v (y - center S) ≠ 0 := by
  have hy0 : y ≠ center S := fun h => by
    have := hy3; rw [OnSEC3, h, dist_self] at this; linarith
  refine ⟨hy0, fun hyl => ?_⟩
  rcases cs1_theta_line hv hxi hy0 hxil hyl with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hyθ] at h; linarith [Real.pi_pos]
  · rw [hyθ] at h; linarith [Real.pi_pos]

/-- The side and witness clauses of a class-5 turn whose side of the anchor line is empty. -/
theorem cs1_turn_tail {n : ℕ} {S : Finset P} {x : Fin n → P} {a i : Fin n} {v y : P}
    (pth : Fin n → Set P) (hv : v ≠ 0) {l : ℝ} (hl0 : l ≠ 0)
    (hl : ∀ p, cross (x a - center S) p = l * cross v p) (hR : 0 < radius S)
    (hxi : x i ≠ center S) (hxil : cross v (x i - center S) = 0) (hy3 : OnSEC3 S y)
    (hyθ : theta S (x i) y = Real.pi / 3) (hmemS : ∀ k, x k ∈ S)
    (hSx : ∀ z ∈ S, ∃ k, x k = z)
    (hsd : (0 < cross v (y - center S) ∧ ∀ z ∈ S, cross v (z - center S) ≤ 0) ∨
      ∀ z ∈ S, cross v (z - center S) = 0)
    (hthree : (∀ z ∈ S, cross v (z - center S) = 0) →
      ∃ k, k ≠ i ∧ SameRay ℝ (x k - center S) (x i - center S) ∧ ¬ OnSEC S (x k)) :
    ∃ w : P, (w = x a - center S ∨ w = -(x a - center S)) ∧ 0 < cross w (y - center S) ∧
      ((∃ k, k ≠ i ∧ SameRay ℝ (x k - center S) (x i - center S) ∧ ¬ OnSEC S (x k)) ∨
        ∃ k, cross w (x k - center S) < 0) ∧
      (∀ j k, 0 < cross w (x j - center S) → 0 < cross w (x k - center S) → j = k) ∧
      ∀ j, 0 < cross w (x j - center S) → ∀ q ∈ pth j,
        theta S (antipode S (x i)) q ≤ Real.pi / 3 := by
  obtain ⟨-, hcy⟩ := cs1_turn_off hv hR hxi hxil hy3 hyθ
  obtain ⟨w, hw, κ, hκ0, hκ, hκy⟩ : ∃ w : P, (w = x a - center S ∨ w = -(x a - center S)) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ (∀ p, cross w p = κ * cross v p) ∧ 0 < κ * cross v (y - center S) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hl0 hcy) with h | h
    · exact ⟨-(x a - center S), Or.inr rfl, -l, neg_ne_zero.2 hl0,
        fun p => by rw [cs1_cross_neg, hl]; ring, by rw [neg_mul]; linarith⟩
    · exact ⟨x a - center S, Or.inl rfl, l, hl0, hl, h⟩
  have hwS : ∀ k, cross w (x k - center S) ≤ 0 := by
    intro k
    rw [hκ]
    rcases hsd with ⟨hy, hall⟩ | hall
    · have hκp : 0 < κ := pos_of_mul_pos_left hκy hy.le
      exact mul_nonpos_of_nonneg_of_nonpos hκp.le (hall _ (hmemS k))
    · rw [hall _ (hmemS k), mul_zero]
  refine ⟨w, hw, by rw [hκ]; exact hκy, ?_, fun j k hj => absurd hj (not_lt.2 (hwS j)),
    fun j hj => absurd hj (not_lt.2 (hwS j))⟩
  by_cases hneg : ∃ k, cross w (x k - center S) < 0
  · exact Or.inr hneg
  · left
    push_neg at hneg
    apply hthree
    intro z hz
    obtain ⟨k, rfl⟩ := hSx z hz
    have h0 : cross w (x k - center S) = 0 := le_antisymm (hwS k) (hneg k)
    rw [hκ] at h0
    exact (mul_eq_zero.1 h0).resolve_left hκ0


theorem cs1_seg_on_line {v o x z q : P} (hq : q ∈ segment ℝ x z) (hx : cross v (x - o) = 0)
    (hz : cross v (z - o) = 0) : cross v (q - o) = 0 := by
  obtain ⟨β, -, -, -, hc⟩ := cs1_seg_cross (u := v) (o := o) hq
  rw [hc, hx, hz]; ring

theorem cs1_antiFoot_line {S : Finset P} {v x : P} (hR : 0 < radius S) (hx : x ≠ center S)
    (hxl : cross v (x - center S) = 0) : cross v (antiFoot S x - center S) = 0 := by
  obtain ⟨c, -, hc⟩ := cs1_antiFoot_ray hR hx
  rw [hc, ch4_cross_smul_right, hxl, mul_zero]

/-- A fresh case-A radial transfer (all robots on the principal line, `x i` closest on the dense ray and outside `SED/3`, to `antiFoot (x i)`) puts robot `i` in class 3, with a path missing the centre. -/
theorem centralHalf_step_class1_caseA_radial {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} (hi : path s i = {r.posAt s i})
    (hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hA : HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcard : (rayPts (cfgAt r s) v σ).card < 3)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v (-σ)) (r.posAt s i))
    (hin : ¬ InSED3 (cfgAt r s) (r.posAt s i))
    (hpi : path (s + 1) i ⊆ segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) (r.posAt s i))) :
    let S := cfgAt r s; let x := r.posAt s; let o := center S;
      (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
        path (s + 1) i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
        ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧ ∀ q ∈ path (s + 1) i, q ≠ o := by
  dsimp only at hab ⊢
  obtain ⟨-, hH, hnc, hR, -, -, -, hno0, -⟩ := hinv
  obtain ⟨hanti, -, -, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  have hxo : ∀ k, x k ≠ o := fun k => hno0 k _ (hmem k)
  have hxo' : ∀ k, x k - o ≠ 0 := fun k => sub_ne_zero.2 (hxo k)
  have hinj : Function.Injective x := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hD p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hSx : ∀ z ∈ S, ∃ k, x k = z := fun z hz => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz; exact ⟨k, hk⟩
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := cs1_disk hR
  obtain ⟨l, hl0, hl⟩ := cs1_par hv (hmemS a) (hmemS b) hanti hR
  obtain ⟨hcol, -⟩ := hA
  have hxi_line : cross v (x i - o) = 0 := hcol _ (hmemS i)
  obtain ⟨hiT, hclose⟩ := hcl
  have hiT' := (Finset.mem_filter.1 hiT).2.2
  refine ⟨⟨by rw [hl, hxi_line, mul_zero], hin, hpi, ?_⟩, ?_⟩
  · intro k hk hsr
    have hkT : x k ∈ rayPts S v (-σ) := Finset.mem_filter.2
      ⟨hmemS k, hcol _ (hmemS k), cs1_sr_dot hsr.symm (hxo' i) (hxo' k) hiT'⟩
    rcases lt_or_eq_of_le (hclose _ hkT) with h | h
    · exact h
    · exact absurd (hinj (cs1_eq_of_sr hsr h.symm)) hk
  · intro q hq
    obtain ⟨c, hc, hce⟩ := cs1_antiFoot_ray hR (hxo i)
    exact cs1_seg_ray_ne (hxo i) hce hc (hpi hq)

/-- A fresh case-B transfer by a robot off the principal line (a chord to `antiFoot e`) puts robot `i` in class 4 with anchor `e`, with a path missing the centre. -/
theorem centralHalf_step_class1_caseB_offline {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} (hi : path s i = {r.posAt s i})
    (hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hnA : ¬ HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hno : ∀ z ∈ rayPts (cfgAt r s) v σ, ¬ InSED3 (cfgAt r s) z)
    {e : P} (he : e ∈ rayPts (cfgAt r s) v σ) (heS : OnSEC (cfgAt r s) e)
    (hxe : r.posAt s i ≠ e)
    (hmin : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e (r.posAt s i) ≤ theta (cfgAt r s) e z)
    (htie : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e z = theta (cfgAt r s) e (r.posAt s i) →
      dist (r.posAt s i) (center (cfgAt r s)) ≤ dist z (center (cfgAt r s)))
    (hline : cross v (r.posAt s i - center (cfgAt r s)) ≠ 0)
    (hpi : path (s + 1) i ⊆ segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) e)) :
    let S := cfgAt r s; let x := r.posAt s; let o := center S;
      CentralHalfCaseBCore S x (path (s + 1)) (x a - o) i e ∧ ∀ q ∈ path (s + 1) i, q ≠ o := by
  dsimp only at hab ⊢
  obtain ⟨-, hH, hnc, hR, -, -, -, hno0, -⟩ := hinv
  obtain ⟨hanti, -, -, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  have hxo : ∀ k, x k ≠ o := fun k => hno0 k _ (hmem k)
  have hxo' : ∀ k, x k - o ≠ 0 := fun k => sub_ne_zero.2 (hxo k)
  have hinj : Function.Injective x := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hD p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hSx : ∀ z ∈ S, ∃ k, x k = z := fun z hz => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz; exact ⟨k, hk⟩
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := cs1_disk hR
  obtain ⟨l, hl0, hl⟩ := cs1_par hv (hmemS a) (hmemS b) hanti hR
  obtain ⟨heS', hel, -⟩ := Finset.mem_filter.1 he
  refine ⟨⟨heS', heS, by rw [hl, hel, mul_zero], by rw [hl]; exact mul_ne_zero hl0 hline, hpi,
    fun j _ hje => ⟨hmin _ (hmemS j) hje, htie _ (hmemS j) hje⟩⟩, ?_⟩
  intro q hq
  have he0 : e ≠ o := fun h => by
    have := heS; rw [OnSEC, ← hodef, h, dist_self] at this; linarith
  obtain ⟨c, hc, hce⟩ := cs1_antiFoot_ray hR he0
  have hfl : cross v (antiFoot S e - o) = 0 := by rw [hce, ch4_cross_smul_right, hel, mul_zero]
  have hf0 : antiFoot S e ≠ o := fun h => by
    have := cs1_antiFoot_dist hR he0; rw [← hodef, h, dist_self] at this; linarith
  exact cs1_seg_line_ne hline hfl hf0 (hpi hq)

/-- A fresh case-B transfer by a robot on the principal line (then on the ray of `e`, so `antiFoot e = antiFoot (x i)`) puts robot `i` in class 3, with a path missing the centre. -/
theorem centralHalf_step_class1_caseB_online {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} (hi : path s i = {r.posAt s i})
    (hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hnA : ¬ HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hno : ∀ z ∈ rayPts (cfgAt r s) v σ, ¬ InSED3 (cfgAt r s) z)
    {e : P} (he : e ∈ rayPts (cfgAt r s) v σ) (heS : OnSEC (cfgAt r s) e)
    (hxe : r.posAt s i ≠ e)
    (hmin : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e (r.posAt s i) ≤ theta (cfgAt r s) e z)
    (htie : ∀ z ∈ cfgAt r s, z ≠ e → theta (cfgAt r s) e z = theta (cfgAt r s) e (r.posAt s i) →
      dist (r.posAt s i) (center (cfgAt r s)) ≤ dist z (center (cfgAt r s)))
    (hline : cross v (r.posAt s i - center (cfgAt r s)) = 0)
    (hpi : path (s + 1) i ⊆ segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) e)) :
    let S := cfgAt r s; let x := r.posAt s; let o := center S;
      (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
        path (s + 1) i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
        ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧ ∀ q ∈ path (s + 1) i, q ≠ o := by
  dsimp only at hab ⊢
  obtain ⟨-, hH, hnc, hR, -, -, -, hno0, -⟩ := hinv
  obtain ⟨hanti, -, -, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  have hxo : ∀ k, x k ≠ o := fun k => hno0 k _ (hmem k)
  have hxo' : ∀ k, x k - o ≠ 0 := fun k => sub_ne_zero.2 (hxo k)
  have hinj : Function.Injective x := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hD p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hSx : ∀ z ∈ S, ∃ k, x k = z := fun z hz => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz; exact ⟨k, hk⟩
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := cs1_disk hR
  obtain ⟨l, hl0, hl⟩ := cs1_par hv (hmemS a) (hmemS b) hanti hR
  obtain ⟨heS', hel, hes⟩ := Finset.mem_filter.1 he
  have hv0 : v ≠ 0 := hv.1
  have he0 : e ≠ o := fun h => by
    have := heS; rw [OnSEC, ← hodef, h, dist_self] at this; linarith
  have hS0 : ∀ z ∈ S, z ≠ o := fun z hz => by
    obtain ⟨k, rfl⟩ := hSx z hz; exact hxo k
  have hray : 0 < σ * dot v (x i - o) := by
    rcases cs1_theta_line (S := S) hv0 he0 (hxo i) hel hline with ⟨hpos, -⟩ | ⟨-, hpi'⟩
    · have h := mul_pos hes hpos
      have e' : σ * dot v (e - o) * (dot v (e - o) * dot v (x i - o)) =
          dot v (e - o) ^ 2 * (σ * dot v (x i - o)) := by ring
      rw [e'] at h
      exact pos_of_mul_pos_right h (sq_nonneg _)
    · exfalso
      obtain ⟨z, hzS, hze, hzlt⟩ : ∃ z ∈ S, z ≠ e ∧ theta S e z < Real.pi := by
        by_cases hcol : ∀ z ∈ S, cross v (z - o) = 0
        · have h3 : 3 ≤ (rayPts S v σ).card := by
            by_contra h3; exact hnA ⟨hcol, σ, hσ, by omega⟩
          obtain ⟨z, hzT, hze, -⟩ := cs1_third hv0 h3 he
          obtain ⟨hzS, hzl, hzs⟩ := Finset.mem_filter.1 hzT
          refine ⟨z, hzS, hze, ?_⟩
          rw [cs1_theta_ray0 hv0 he0 (hS0 z hzS) hel hzl hes hzs]; exact Real.pi_pos
        · push_neg at hcol
          obtain ⟨z, hzS, hzl⟩ := hcol
          refine ⟨z, hzS, fun h => hzl (h ▸ hel),
            lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) ?_⟩
          intro hpi_eq
          unfold theta EuclideanGeometry.angle at hpi_eq
          obtain ⟨-, r', -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hpi_eq
          apply hzl
          rw [show z - o = r' • (e - o) from hr, ch4_cross_smul_right, hel, mul_zero]
      have := hmin z hzS hze
      rw [hpi'] at this; linarith
  have hiT : x i ∈ rayPts S v σ := Finset.mem_filter.2 ⟨hmemS i, hline, hray⟩
  have hsrE : SameRay ℝ (e - o) (x i - o) := cs1_sr hv0 hel hline (cs1_same_sign hes hray)
  obtain ⟨t, ht0, ht⟩ := hsrE.exists_pos_left (sub_ne_zero.2 he0) (hxo' i)
  have hde : 0 < dist e o := dist_pos.2 he0
  have hAF : antiFoot S e = antiFoot S (x i) := by
    have hdist : dist (x i) o = t * dist e o := by
      rw [dist_eq_norm, dist_eq_norm, ← ht, norm_smul, Real.norm_of_nonneg ht0.le]
    show o + (radius S / 3 / dist e o) • (e - o) = o + (radius S / 3 / dist (x i) o) • (x i - o)
    rw [hdist, ← ht, smul_smul]
    congr 2
    field_simp
  have hθi : theta S e (x i) = 0 := cs1_theta_ray0 hv0 he0 (hxo i) hel hline hes hray
  refine ⟨⟨by rw [hl, hline, mul_zero], hno _ hiT, by rw [← hAF]; exact hpi, ?_⟩, ?_⟩
  · intro k hk hsr
    by_cases hke : x k = e
    · rw [hke]
      rcases lt_or_eq_of_le (hdisk _ (hmemS i)) with h | h
      · rw [show dist e o = radius S from heS]; exact h
      · exact absurd (cs1_eq_of_sr hsrE.symm (by rw [h]; exact heS.symm)) hxe
    · have hkl : cross v (x k - o) = 0 := cs1_sr_cross hsr.symm (hxo' i) (hxo' k) hline
      have hks : 0 < σ * dot v (x k - o) := cs1_sr_dot hsr.symm (hxo' i) (hxo' k) hray
      have hθk : theta S e (x k) = 0 := cs1_theta_ray0 hv0 he0 (hxo k) hel hkl hes hks
      rcases lt_or_eq_of_le (htie _ (hmemS k) hke (by rw [hθk, hθi])) with h | h
      · exact h
      · exact absurd (hinj (cs1_eq_of_sr hsr h.symm)) hk
  · intro q hq
    obtain ⟨c, hc, hce⟩ := cs1_antiFoot_ray hR (hxo i)
    exact cs1_seg_ray_ne (hxo i) hce hc ((by rw [← hAF]; exact hpi : path (s + 1) i ⊆ _) hq)

/-- A fresh case-C turn (`x i` closest on a principal ray, sixty-degree turn to `y` on `SEC/3`, to the empty side or, when all robots are on the line, to either side) puts robot `i` in class 5, with a path missing the centre. -/
theorem centralHalf_step_class1_caseC {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} (hi : path s i = {r.posAt s i})
    (hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hnA : ¬ HalfCaseA (cfgAt r s) v) (hnB : ¬ HalfCaseB (cfgAt r s) v)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v σ) (r.posAt s i)) {y : P}
    (hy : y ∈ turnPts (cfgAt r s) (r.posAt s i) (Real.pi / 3))
    (hside : 0 < cross v (y - center (cfgAt r s)) ∨
      (cross v (y - center (cfgAt r s)) < 0 ∧ ∀ z ∈ cfgAt r s, 0 ≤ cross v (z - center (cfgAt r s))))
    (hpi : path (s + 1) i ⊆ segment ℝ (r.posAt s i) y) :
    let S := cfgAt r s; let x := r.posAt s; let o := center S;
      (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
        (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
        ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
            ¬ SameRay ℝ (x k - o) (x i - o)) ∨
          ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
            ∀ q ∈ path (s + 1) k, cross (x a - o) (q - o) = 0) ∧
        ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path (s + 1) i ⊆ segment ℝ (x i) y ∧
        ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
          ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
            ∃ k, cross w (x k - o) < 0) ∧
          (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
          ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path (s + 1) j,
            theta S (antipode S (x i)) q ≤ Real.pi / 3) ∧ ∀ q ∈ path (s + 1) i, q ≠ o := by
  dsimp only at hab ⊢
  obtain ⟨-, hH, hnc, hR, -, -, -, hno0, -⟩ := hinv
  obtain ⟨hanti, -, -, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  have hxo : ∀ k, x k ≠ o := fun k => hno0 k _ (hmem k)
  have hxo' : ∀ k, x k - o ≠ 0 := fun k => sub_ne_zero.2 (hxo k)
  have hinj : Function.Injective x := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hD p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hSx : ∀ z ∈ S, ∃ k, x k = z := fun z hz => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz; exact ⟨k, hk⟩
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := cs1_disk hR
  obtain ⟨l, hl0, hl⟩ := cs1_par hv (hmemS a) (hmemS b) hanti hR
  obtain ⟨hiT, hclose⟩ := hcl
  obtain ⟨-, hxil, hiσ⟩ := Finset.mem_filter.1 hiT
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨hy3, hyθ⟩ := hy
  have hS0 : ∀ z ∈ S, z ≠ o := fun z hz => by
    obtain ⟨k, rfl⟩ := hSx z hz; exact hxo k
  have hmiss : ∀ q ∈ path (s + 1) i, q ≠ o := fun q hq =>
    cs1_turn_ne (hxo i) (cs1_turn_off hv0 hR (hxo i) hxil hy3 hyθ).1
      (by rw [hyθ]; intro h; linarith [Real.pi_pos]) (hpi hq)
  have hσn : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hB' : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∃ z ∈ rayPts S v τ, InSED3 S z := by
    intro τ hτ; by_contra hc; push_neg at hc; exact hnB ⟨τ, hτ, hc⟩
  obtain ⟨z0, hz0T, hz0⟩ := hB' σ hσ
  have hin : InSED3 S (x i) := le_trans (hclose _ hz0T) hz0
  obtain ⟨z1, hz1T, hz1⟩ := hB' (-σ) hσn
  obtain ⟨hz1S, hz1l, hz1s⟩ := Finset.mem_filter.1 hz1T
  obtain ⟨k1, rfl⟩ := hSx z1 hz1S
  have hsd : (0 < cross v (y - center S) ∧ ∀ z ∈ S, cross v (z - center S) ≤ 0) ∨
      ∀ z ∈ S, cross v (z - center S) = 0 := by
    rcases hside with h | ⟨-, hall⟩
    · exact Or.inl ⟨h, fun z hz => hv.2 z hz⟩
    · exact Or.inr fun z hz => le_antisymm (hv.2 z hz) (hall z hz)
  have hthree : (∀ z ∈ S, cross v (z - center S) = 0) →
      ∃ k, k ≠ i ∧ SameRay ℝ (x k - center S) (x i - center S) ∧ ¬ OnSEC S (x k) := by
    intro hcol
    have h3 : 3 ≤ (rayPts S v σ).card := by
      by_contra h3; exact hnA ⟨hcol, σ, hσ, by omega⟩
    obtain ⟨z, hzT, hzi, hzn⟩ := cs1_third hv0 h3 hiT
    obtain ⟨hzS, hzl, hzs⟩ := Finset.mem_filter.1 hzT
    obtain ⟨k, rfl⟩ := hSx z hzS
    exact ⟨k, fun h => hzi (h ▸ rfl), cs1_sr hv0 hzl hxil (cs1_same_sign' hzs hiσ), hzn⟩
  refine ⟨⟨by rw [hl, hxil, mul_zero], hin, ?_,
    Or.inl ⟨k1, by rw [hl, hz1l, mul_zero], ?_, ?_⟩, y, hy3, hyθ, hpi,
    cs1_turn_tail (path (s + 1)) hv0 hl0 hl hR (hxo i) hxil hy3 hyθ hmemS hSx hsd hthree⟩, hmiss⟩
  · intro k hk hsr
    have hkT : x k ∈ rayPts S v σ := Finset.mem_filter.2 ⟨hmemS k,
      cs1_sr_cross hsr.symm (hxo' i) (hxo' k) hxil, cs1_sr_dot hsr.symm (hxo' i) (hxo' k) hiσ⟩
    rcases lt_or_eq_of_le (hclose _ hkT) with h | h
    · exact h
    · exact absurd (hinj (cs1_eq_of_sr hsr h.symm)) hk
  · intro hon
    have h1 : dist (x k1) o ≤ radius S / 3 := hz1
    rw [show dist (x k1) o = radius S from hon] at h1; linarith
  · intro hsr
    have := cs1_sr_dot hsr (hxo' k1) (hxo' i) hz1s
    rw [neg_mul] at this; linarith

/-- A fresh case-A turn (all robots on the principal line, `x i` closest on the dense ray and in `SED/3`, sixty-degree turn to `y` on `SEC/3`) puts robot `i` in class 5 (collinear branch of K1; K2 from `n ≥ 5`), with a path missing the centre. -/
theorem centralHalf_step_class1_caseA_turn {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    {i : Fin n} (hi : path s i = {r.posAt s i})
    (hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j))
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hA : HalfCaseA (cfgAt r s) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcard : (rayPts (cfgAt r s) v σ).card < 3)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v (-σ)) (r.posAt s i))
    (hin : InSED3 (cfgAt r s) (r.posAt s i)) {y : P}
    (hy : y ∈ turnPts (cfgAt r s) (r.posAt s i) (Real.pi / 3))
    (hpi : path (s + 1) i ⊆ segment ℝ (r.posAt s i) y) :
    let S := cfgAt r s; let x := r.posAt s; let o := center S;
      (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
        (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
        ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
            ¬ SameRay ℝ (x k - o) (x i - o)) ∨
          ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
            ∀ q ∈ path (s + 1) k, cross (x a - o) (q - o) = 0) ∧
        ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path (s + 1) i ⊆ segment ℝ (x i) y ∧
        ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
          ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
            ∃ k, cross w (x k - o) < 0) ∧
          (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
          ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path (s + 1) j,
            theta S (antipode S (x i)) q ≤ Real.pi / 3) ∧ ∀ q ∈ path (s + 1) i, q ≠ o := by
  dsimp only at hab ⊢
  obtain ⟨-, hH, hnc, hR, -, -, -, hno0, -⟩ := hinv
  obtain ⟨hanti, -, -, -, hcls⟩ := hab
  set S := cfgAt r s with hSdef
  set x := r.posAt s with hxdef
  set o := center S with hodef
  have hxo : ∀ k, x k ≠ o := fun k => hno0 k _ (hmem k)
  have hxo' : ∀ k, x k - o ≠ 0 := fun k => sub_ne_zero.2 (hxo k)
  have hinj : Function.Injective x := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hD p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hSx : ∀ z ∈ S, ∃ k, x k = z := fun z hz => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz; exact ⟨k, hk⟩
  have hdisk : ∀ z ∈ S, dist z o ≤ radius S := cs1_disk hR
  obtain ⟨l, hl0, hl⟩ := cs1_par hv (hmemS a) (hmemS b) hanti hR
  obtain ⟨hcol, -⟩ := hA
  obtain ⟨hiT, hclose⟩ := hcl
  obtain ⟨-, hxil, hiσ⟩ := Finset.mem_filter.1 hiT
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨hy3, hyθ⟩ := hy
  have hS0 : ∀ z ∈ S, z ≠ o := fun z hz => by
    obtain ⟨k, rfl⟩ := hSx z hz; exact hxo k
  have hmiss : ∀ q ∈ path (s + 1) i, q ≠ o := fun q hq =>
    cs1_turn_ne (hxo i) (cs1_turn_off hv0 hR (hxo i) hxil hy3 hyθ).1
      (by rw [hyθ]; intro h; linarith [Real.pi_pos]) (hpi hq)
  have hS5 : 5 ≤ S.card := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hinj
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : S.card = n := h
    omega
  have hsub : S ⊆ rayPts S v σ ∪ rayPts S v (-σ) := by
    intro z hz
    rcases cs1_side hv0 (hS0 z hz) (hcol z hz) hσ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hcol z hz, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hz, hcol z hz, h⟩)
  have h3 : 3 ≤ (rayPts S v (-σ)).card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hsrI : ∀ k, 0 < -σ * dot v (x k - o) → SameRay ℝ (x k - o) (x i - o) := fun k hk =>
    cs1_sr hv0 (hcol _ (hmemS k)) hxil (cs1_same_sign' hk hiσ)
  have hthree : (∀ z ∈ S, cross v (z - center S) = 0) →
      ∃ k, k ≠ i ∧ SameRay ℝ (x k - center S) (x i - center S) ∧ ¬ OnSEC S (x k) := by
    intro _
    obtain ⟨z, hzT, hzi, hzn⟩ := cs1_third hv0 h3 hiT
    obtain ⟨hzS, -, hzs⟩ := Finset.mem_filter.1 hzT
    obtain ⟨k, rfl⟩ := hSx z hzS
    exact ⟨k, fun h => hzi (h ▸ rfl), hsrI k hzs, hzn⟩
  refine ⟨⟨by rw [hl, hxil, mul_zero], hin, ?_, ?_, y, hy3, hyθ, hpi,
    cs1_turn_tail (path (s + 1)) hv0 hl0 hl hR (hxo i) hxil hy3 hyθ hmemS hSx (Or.inr hcol)
      hthree⟩, hmiss⟩
  · intro k hk hsr
    have hkT : x k ∈ rayPts S v (-σ) := Finset.mem_filter.2
      ⟨hmemS k, hcol _ (hmemS k), cs1_sr_dot hsr.symm (hxo' i) (hxo' k) hiσ⟩
    rcases lt_or_eq_of_le (hclose _ hkT) with h | h
    · exact h
    · exact absurd (hinj (cs1_eq_of_sr hsr h.symm)) hk
  · by_cases hm : ∃ z ∈ rayPts S v σ, ¬ OnSEC S z
    · obtain ⟨z, hzT, hzn⟩ := hm
      obtain ⟨hzS, hzl, hzs⟩ := Finset.mem_filter.1 hzT
      obtain ⟨k, rfl⟩ := hSx z hzS
      refine Or.inl ⟨k, by rw [hl, hzl, mul_zero], hzn, fun hsr => ?_⟩
      have := cs1_sr_dot hsr (hxo' k) (hxo' i) hzs
      rw [neg_mul] at hiσ; linarith
    · push_neg at hm
      right
      intro k hk
      have hkl : cross v (x k - o) = 0 := hcol _ (hmemS k)
      refine ⟨by rw [hl, hkl, mul_zero], fun q hq => ?_⟩
      rw [hl]
      have hq' := hsh k hk hq
      suffices h : cross v (q - o) = 0 by rw [h, mul_zero]
      have hfl := cs1_antiFoot_line (v := v) hR (hxo k) hkl
      have hB4 : ¬ ∃ e', CentralHalfCaseBCore S x (path s) (x a - o) k e' := by
        rintro ⟨e', hB⟩; exact hB.2.2.2.1 (by rw [hl, hkl, mul_zero])
      rcases cs1_side hv0 (hxo k) hkl hσ with hks | hks
      · have hon : dist (x k) o = radius S := hm _ (Finset.mem_filter.2 ⟨hmemS k, hkl, hks⟩)
        rcases hcls k with h1 | ⟨-, hint, -⟩ | ⟨-, -, hps, -⟩ | h4 | ⟨-, hin5, -⟩
        · rw [h1] at hq'; rw [Set.mem_singleton_iff.1 hq']; exact hkl
        · exfalso; have h2 : dist (x k) o < radius S / 3 := hint; linarith
        · exact cs1_seg_on_line (hps hq') hkl hfl
        · exact absurd h4 hB4
        · exfalso; have h2 : dist (x k) o ≤ radius S / 3 := hin5; linarith
      · have hsr := hsrI k hks
        rcases hcls k with h1 | ⟨hnc', -, -⟩ | ⟨-, -, hps, -⟩ | h4 | ⟨-, -, hcl5, -⟩
        · rw [h1] at hq'; rw [Set.mem_singleton_iff.1 hq']; exact hkl
        · exact absurd ⟨x i, hmemS i, fun h => hk (hinj h), hsr⟩ hnc'
        · exact cs1_seg_on_line (hps hq') hkl hfl
        · exact absurd h4 hB4
        · exfalso
          have h1 := hcl5 i (Ne.symm hk) hsr.symm
          have h2 := hclose _ (Finset.mem_filter.2 ⟨hmemS k, hkl, hks⟩)
          linarith


/-- A robot of class 1 of the invariant at `s` is in some class at `s + 1` (same anchors), and its
path at `s + 1` misses the centre. -/
theorem centralHalf_step_class1 {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInvCore r path start s) (hhalf : IsHalfDisk (cfgAt r (s + 1)))
    (a b : Fin n)
    (hab : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, path s i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    (hE : (∀ i j, i ≠ j → r.posAt (s + 1) i ≠ r.posAt s i → r.posAt (s + 1) j = r.posAt s j) ∧
      (∀ k i, r.ev s = .look k → r.posAt (s + 1) i = r.posAt s i) ∧
      (∀ i, r.posAt (s + 1) i ≠ r.posAt s i → ∃ y : P, (r.state s).phase i = .moving y ∧
        r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) y))
    (hfr : let S := cfgAt r s; let S' := cfgAt r (s + 1); let x' := r.posAt (s + 1);
        center S' = center S ∧ radius S' = radius S ∧ x' a = r.posAt s a ∧ x' b = r.posAt s b ∧
        path (s + 1) a = {x' a} ∧ path (s + 1) b = {x' b} ∧ Antipodal S' (x' a) (x' b) ∧
        ¬ IsCentral S' ∧ 0 < radius S' ∧ ∃ k, InSED3 S' (x' k))
    (i : Fin n)
    (hi : let S := cfgAt r s; let x := r.posAt s; let o := center S;
      path s i = {x i}) :
    let S := cfgAt r (s + 1); let x := r.posAt (s + 1); let o := center S;
      (path (s + 1) i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path (s + 1) i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            path (s + 1) i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x (path (s + 1)) (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ path (s + 1) k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path (s + 1) i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path (s + 1) j, theta S (antipode S (x i)) q ≤ Real.pi / 3)) ∧
      ∀ q ∈ path (s + 1) i, q ≠ o := by
  intro S0 x0 o0
  obtain ⟨-, hH, hnc, -, -, -, ⟨k0, hk0⟩, hno0, -⟩ := id hinv
  have hDs : ∀ i j, i ≠ j → Disjoint (path s i) (path s j) := hD s le_rfl (by omega)
  have hD1 : ∀ i j, i ≠ j → Disjoint (path (s + 1) i) (path (s + 1) j) := hD (s + 1) (by omega) le_rfl
  have hmem : ∀ k, r.posAt s k ∈ path s k := laws.pos_mem s
  have hxo : r.posAt s i ≠ center (cfgAt r s) := hno0 i _ (hmem i)
  by_cases hf : r.ev s = .look i ∧ (r.state s).phase i = .idle
  swap
  · have hsub := laws.shrink s i hf
    have hx1 : r.posAt (s + 1) i = r.posAt s i := by
      have h1 := hsub (laws.pos_mem (s + 1) i)
      rw [hi] at h1
      exact h1
    have hp1 : path (s + 1) i = {r.posAt (s + 1) i} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (laws.pos_mem (s + 1) i))
      rw [hx1, ← hi]; exact hsub
    refine ⟨Or.inl hp1, ?_⟩
    intro q hq
    rw [hp1, Set.mem_singleton_iff] at hq
    rw [hq, hx1]
    show r.posAt s i ≠ center (cfgAt r (s + 1))
    rw [hfr.1]
    exact hxo
  obtain ⟨hlook, hidle⟩ := hf
  obtain ⟨-, d, hd, hpsub⟩ := laws.fresh s i hidle hlook
  have hx : r.posAt (s + 1) = r.posAt s := funext fun k => hE.2.1 i k hlook
  have hS : cfgAt r (s + 1) = cfgAt r s := by unfold cfgAt; rw [hx]
  have hmem1 : ∀ k, r.posAt s k ∈ path (s + 1) k := fun k => by
    have := laws.pos_mem (s + 1) k; rwa [hx] at this
  have hsh : ∀ k, k ≠ i → path (s + 1) k ⊆ path s k := by
    intro k hk
    refine laws.shrink s k ?_
    rintro ⟨h1, -⟩
    rw [hlook] at h1
    injection h1 with h2
    exact hk h2.symm
  have hseg : ∀ k, ∃ d, path s k = segment ℝ (r.posAt s k) d := by
    intro k
    cases hph : (r.state s).phase k with
    | idle => exact ⟨r.posAt s k, by rw [laws.idle s k hph, segment_same]⟩
    | looked a cf => exact ⟨_, laws.looked s k a cf hph⟩
    | moving d' => exact ⟨d', laws.moving s k d' hph⟩
  have hinj : Function.Injective (r.posAt s) := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.1 (hDs p q hne) (hmem p) (by rw [hpq]; exact hmem q)
  have hS5 : 5 ≤ (cfgAt r s).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hn
  have hmemS : ∀ k, r.posAt s k ∈ cfgAt r s :=
    fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  -- rewrite the goal to the configuration at `s`
  show (path (s + 1) i = {r.posAt (s + 1) i} ∨ _) ∧ _
  simp only [S0, x0, o0, hS, hx]
  have hstay : path (s + 1) i ⊆ segment ℝ (r.posAt s i) (r.posAt s i) →
      path (s + 1) i = {r.posAt s i} := by
    intro h
    rw [segment_same] at h
    exact Set.Subset.antisymm h (Set.singleton_subset_iff.2 (hmem1 i))
  have hmiss : path (s + 1) i = {r.posAt s i} → ∀ q ∈ path (s + 1) i, q ≠ center (cfgAt r s) := by
    intro hp1 q hq
    rw [hp1, Set.mem_singleton_iff] at hq
    rw [hq]; exact hxo
  unfold genDest orStay at hd
  split_ifs at hd with hne
  swap
  · rw [Set.mem_singleton_iff] at hd; rw [hd] at hpsub; exact ⟨Or.inl (hstay hpsub), hmiss (hstay hpsub)⟩
  unfold genStep at hd
  by_cases hReg : IsRegular (cfgAt r s)
  · rw [ite_eq_left hReg, Set.mem_singleton_iff] at hd; rw [hd] at hpsub; exact ⟨Or.inl (hstay hpsub), hmiss (hstay hpsub)⟩
  have hpre : ¬ IsPreRegular (cfgAt r s) := fun hP =>
    preRegular_not_inSED3 hS5 hP _ (hmemS k0) hk0
  rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_left hH] at hd
  obtain ⟨v, hv, hdv⟩ := hd
  unfold halfDiskMoves at hdv
  by_cases hA : HalfCaseA (cfgAt r s) v
  · rw [ite_eq_left hA] at hdv
    obtain ⟨σ, hσ, hcard, hcl, hif⟩ := hdv
    by_cases hin : InSED3 (cfgAt r s) (r.posAt s i)
    · rw [ite_eq_left hin] at hif
      obtain ⟨h1, h2⟩ := centralHalf_step_class1_caseA_turn hn r path start s hmem hseg hDs hinv
        a b hab hi hmem1 hsh hD1 hv hA hσ hcard hcl hin hif hpsub
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h1))), h2⟩
    · rw [ite_eq_right hin] at hif
      rw [hif] at hpsub
      obtain ⟨h1, h2⟩ := centralHalf_step_class1_caseA_radial hn r path start s hmem hseg hDs
        hinv a b hab hi hmem1 hsh hD1 hv hA hσ hcard hcl hin hpsub
      exact ⟨Or.inr (Or.inr (Or.inl h1)), h2⟩
  rw [ite_eq_right hA] at hdv
  by_cases hB : HalfCaseB (cfgAt r s) v
  · rw [ite_eq_left hB] at hdv
    obtain ⟨σ, hσ, hno, e, he, heS, hxe, hmin, htie, rfl⟩ := hdv
    by_cases hl : cross v (r.posAt s i - center (cfgAt r s)) = 0
    · obtain ⟨h1, h2⟩ := centralHalf_step_class1_caseB_online hn r path start s hmem hseg hDs
        hinv a b hab hi hmem1 hsh hD1 hv hA hσ hno he heS hxe hmin htie hl hpsub
      exact ⟨Or.inr (Or.inr (Or.inl h1)), h2⟩
    · obtain ⟨h1, h2⟩ := centralHalf_step_class1_caseB_offline hn r path start s hmem hseg hDs
        hinv a b hab hi hmem1 hsh hD1 hv hA hσ hno he heS hxe hmin htie hl hpsub
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨e, h1⟩))), h2⟩
  rw [ite_eq_right hB] at hdv
  obtain ⟨σ, hσ, hcl, hy, hside⟩ := hdv
  obtain ⟨h1, h2⟩ := centralHalf_step_class1_caseC hn r path start s hmem hseg hDs hinv a b hab
    hi hmem1 hsh hD1 hv hA hB hσ hcl hy hside hpsub
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h1))), h2⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
