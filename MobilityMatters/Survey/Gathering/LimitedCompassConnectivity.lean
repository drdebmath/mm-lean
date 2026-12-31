module

public import MobilityMatters.Survey.Gathering.LimitedCompassDiag
public import MobilityMatters.Survey.Gathering.LimitedCompassEvents
public import MobilityMatters.Survey.Gathering.LimitedCompassGeom
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Limited-compass connectivity, with its geometric helpers folded in

Consolidated on 28 Nov 2026 by the coordinator ruling on task #1812 (import-closure budget): the
seven helper modules `LimitedCompassPlanShape`, `PairOrder`, `PairDistance`, `LookCoincident`,
`LookRight`, `LookBelow` and `GraphStep` are folded into this file in that order, each keeping its
own module docstring and source table. Those seven files are now stubs importing this one; nothing
else imported them.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.1–4.3, 4.5–4.6, pp.157–158 | plan shape and axis bounds (first block) | PROVED (native `flDest`, V = 1, rigid in effect) |
| Flocchini et al. (2005), Lemmas 4.5–4.6, pp.157–158 | pair order and pair distance (second and third blocks) | PROVED |
| Flocchini et al. (2005), Lemmas 4.8–4.12 and Theorem 4.1, pp. 159–164 | visibility_connected (last block) | PROVED (event runs of model_limited_compass; the program moves at most 1, so nonRigid 1 is rigid in effect; pair invariant per event covers pauses; via subtasks #1817–#1823) |
-/

-- from LimitedCompassPlanShape.lean

/-!
# Plan shape and axis bounds

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.1–4.3, 4.5–4.6, pp.157–158 | Lemmas below | PROVED (native `flDest`, V = 1, rigid in effect) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- A pending move goes east and south, with the residual diagonal displacement bounded by the
unit circle through the origin and its point one unit below. -/
def CompassMotion (p q : P) : Prop :=
  p 0 ≤ q 0 ∧ q 1 ≤ p 1 ∧ dist p q ≤ 1 ∧
    (p 0 < q 0 → q 1 < p 1 →
      (q 0 - p 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 2 * (p 1 - q 1) ∧
        p 1 - q 1 ≤ q 0 - p 0)

/-- Two points of the plane with equal coordinates are equal. -/
theorem planShape_ext {x y : P} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The four shapes of the destination: stay, horizontal, vertical, diagonal. -/
theorem planShape_cases (p : P) (S : Finset P) :
    flDest p S = p ∨
    (¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty) ∧ (rightPts p S).Nonempty ∧
      ¬ (belowPts p S).Nonempty ∧ flDest p S 1 = p 1 ∧ p 0 < flDest p S 0) ∨
    (¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty) ∧ ¬ (rightPts p S).Nonempty ∧
      (belowPts p S).Nonempty ∧ flDest p S 0 = p 0 ∧ flDest p S 1 < p 1) ∨
    (∃ e : ℝ, 0 < e ∧ e ≤ Real.sqrt 3 / 2 ∧ flDest p S 0 = p 0 + e ∧
      flDest p S 1 = p 1 + Real.sqrt (1 - e ^ 2) - 1) := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · left; simp [flDest, he]
  by_cases hr : (rightPts p S).Nonempty
  · have hgt : p 0 < (rightPts p S).inf' hr (fun x => x 0) := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      simp only [rightPts, Finset.mem_filter] at hx
      exact hx.2
    by_cases hb : (belowPts p S).Nonempty
    · right; right; right
      refine ⟨min ((rightPts p S).inf' hr (fun x => x 0) - p 0) (Real.sqrt 3 / 2),
        lt_min (by linarith) (by positivity), min_le_right _ _, ?_, ?_⟩
      · rw [flDest, if_neg he, dif_pos hr, if_pos hb]; rfl
      · rw [flDest, if_neg he, dif_pos hr, if_pos hb]; rfl
    · right; left
      refine ⟨he, hr, hb, ?_, ?_⟩
      · rw [flDest, if_neg he, dif_pos hr, if_neg hb]; rfl
      · rw [flDest, if_neg he, dif_pos hr, if_neg hb]; exact hgt
  · by_cases hb : (belowPts p S).Nonempty
    · right; right; left
      refine ⟨he, hr, hb, ?_, ?_⟩
      · rw [flDest, if_neg he, dif_neg hr, dif_pos hb]; rfl
      · rw [flDest, if_neg he, dif_neg hr, dif_pos hb]
        show (belowPts p S).sup' hb (fun x => x 1) < p 1
        rw [Finset.sup'_lt_iff]
        intro x hx
        simp only [belowPts, Finset.mem_filter] at hx
        exact hx.2.2
    · left; simp [flDest, he, hr, hb]

/-- Numeric facts of the diagonal step `e ∈ (0, √3/2]`, `h = 1 - √(1-e²)`. -/
theorem planShape_diag_num {e : ℝ} (he : 0 < e) (he' : e ≤ Real.sqrt 3 / 2) :
    e ^ 2 + (1 - Real.sqrt (1 - e ^ 2)) ^ 2 = 2 * (1 - Real.sqrt (1 - e ^ 2)) ∧
      0 < 1 - Real.sqrt (1 - e ^ 2) ∧ 1 - Real.sqrt (1 - e ^ 2) ≤ e := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3n : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : e ^ 2 ≤ 3 / 4 := by nlinarith
  have hlt1 : e < 1 := by nlinarith
  have hnn : 0 ≤ 1 - e ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt hnn
  refine ⟨by nlinarith, ?_, ?_⟩
  · have : Real.sqrt (1 - e ^ 2) < 1 := by
      have h := Real.sqrt_lt_sqrt hnn (show 1 - e ^ 2 < 1 by nlinarith)
      rwa [Real.sqrt_one] at h
    linarith
  · have h1 : 1 - e ≤ Real.sqrt (1 - e ^ 2) := by
      have : Real.sqrt ((1 - e) ^ 2) ≤ Real.sqrt (1 - e ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith

theorem compass_motion_dest (p : P) (S : Finset P) :
    CompassMotion p (flDest p S) := by
  refine ⟨LimitedCompassGeom.flDest_x_ge p S, ?_, LimitedCompassGeom.dist_flDest_le p S, ?_⟩
  · rcases planShape_cases p S with h | ⟨-, -, -, h1, -⟩ | ⟨-, -, -, -, h1⟩ | ⟨e, he, he', -, h1⟩
    · rw [h]
    · exact h1.le
    · exact h1.le
    · obtain ⟨-, hpos, -⟩ := planShape_diag_num he he'
      rw [h1]; linarith
  · intro hx hy
    rcases planShape_cases p S with h | ⟨-, -, -, h1, -⟩ | ⟨-, -, -, h0, -⟩ | ⟨e, he, he', h0, h1⟩
    · rw [h] at hx; exact absurd hx (lt_irrefl _)
    · rw [h1] at hy; exact absurd hy (lt_irrefl _)
    · rw [h0] at hx; exact absurd hx (lt_irrefl _)
    · obtain ⟨heq, -, hle⟩ := planShape_diag_num he he'
      rw [h0, h1]
      constructor
      · have : p 1 - (p 1 + Real.sqrt (1 - e ^ 2) - 1) = 1 - Real.sqrt (1 - e ^ 2) := by ring
        rw [this, add_sub_cancel_left, heq]
      · linarith

theorem compass_motion_segment {p q x : P} (h : CompassMotion p q)
    (hx : x ∈ segment ℝ p q) :
    p 0 ≤ x 0 ∧ x 1 ≤ p 1 ∧ CompassMotion x q := by
  obtain ⟨h0, h1, hd, hdiag⟩ := h
  have hdx : dist x q ≤ 1 := by
    have := dist_add_dist_of_mem_segment hx
    linarith [dist_nonneg (x := p) (y := x)]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have hc (i : Fin 2) : (a • p + b • q) i = a * p i + b * q i := by simp
  have hb' : b = 1 - a := by linarith
  have ex0 : q 0 - (a • p + b • q) 0 = a * (q 0 - p 0) := by rw [hc, hb']; ring
  have ex1 : (a • p + b • q) 1 - q 1 = a * (p 1 - q 1) := by rw [hc, hb']; ring
  have ep0 : (a • p + b • q) 0 - p 0 = b * (q 0 - p 0) := by rw [hc, hb']; ring
  have ep1 : p 1 - (a • p + b • q) 1 = b * (p 1 - q 1) := by rw [hc, hb']; ring
  have hu : 0 ≤ q 0 - p 0 := by linarith
  have hv : 0 ≤ p 1 - q 1 := by linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, hdx, ?_⟩
  intro hlx hly
  have hxpos : 0 < a * (q 0 - p 0) := by linarith
  have hypos : 0 < a * (p 1 - q 1) := by linarith
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hxpos; exact absurd hxpos (lt_irrefl _)
  have hp0 : p 0 < q 0 := by
    by_contra hn
    have : q 0 - p 0 = 0 := by linarith
    rw [this, mul_zero] at hxpos; exact lt_irrefl _ hxpos
  have hp1 : q 1 < p 1 := by
    by_contra hn
    have : p 1 - q 1 = 0 := by linarith
    rw [this, mul_zero] at hypos; exact lt_irrefl _ hypos
  obtain ⟨hsq, hle⟩ := hdiag hp0 hp1
  have ha1 : a ≤ 1 := by linarith
  rw [ex0, ex1]
  constructor
  · have k1 : a ^ 2 * ((q 0 - p 0) ^ 2 + (p 1 - q 1) ^ 2) ≤ a ^ 2 * (2 * (p 1 - q 1)) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
    have k2 : a ^ 2 * (2 * (p 1 - q 1)) ≤ a * (2 * (p 1 - q 1)) := by
      have : a ^ 2 ≤ a := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  · exact mul_le_mul_of_nonneg_left hle ha

/-- Membership of a visible point in the filtered sets of the program. -/
theorem planShape_near {p q : P} {S : Finset P} (hq : q ∈ S) (hv : dist p q ≤ 1) :
    q ∈ nearPts p S := by
  simp only [nearPts, Finset.mem_filter]
  exact ⟨hq, by rw [dist_comm]; exact hv⟩

theorem compass_dest_blocked {p q : P} {S : Finset P}
    (hq : q ∈ S) (hv : dist p q ≤ 1)
    (h : q 0 < p 0 ∨ (q 0 = p 0 ∧ p 1 < q 1)) :
    flDest p S = p := by
  have hn := planShape_near hq hv
  have he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty := by
    rcases h with h | h
    · exact Or.inl ⟨q, Finset.mem_filter.mpr ⟨hn, h⟩⟩
    · exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨hn, h⟩⟩
  simp [flDest, he]

theorem compass_dest_east_order {p q : P} {S : Finset P}
    (hq : q ∈ S) (hv : dist p q ≤ 1)
    (hx : p 0 < flDest p S 0) (hy : p 1 = flDest p S 1) :
    flDest p S 0 ≤ q 0 ∨ p = q := by
  have hn := planShape_near hq hv
  rcases planShape_cases p S with h | ⟨he, hr, hb, -, -⟩ | ⟨-, -, -, h0, -⟩ |
      ⟨e, he, he', -, h1⟩
  · rw [h] at hx; exact absurd hx (lt_irrefl _)
  · rcases lt_trichotomy (q 0) (p 0) with hq0 | hq0 | hq0
    · exact absurd (Or.inl ⟨q, Finset.mem_filter.mpr ⟨hn, hq0⟩⟩) he
    · rcases lt_trichotomy (q 1) (p 1) with hq1 | hq1 | hq1
      · exact absurd ⟨q, Finset.mem_filter.mpr ⟨hn, hq0, hq1⟩⟩ hb
      · exact Or.inr (planShape_ext hq0.symm hq1.symm)
      · exact absurd (Or.inr ⟨q, Finset.mem_filter.mpr ⟨hn, hq0, hq1⟩⟩) he
    · exact Or.inl (LimitedCompassGeom.flDest_x_le_right p S q hq
        (by rw [dist_comm]; exact hv) hq0)
  · rw [h0] at hx; exact absurd hx (lt_irrefl _)
  · obtain ⟨-, hpos, -⟩ := planShape_diag_num he he'
    rw [h1] at hy; linarith

theorem compass_dest_south_order {p q : P} {S : Finset P}
    (hq : q ∈ S) (hv : dist p q ≤ 1)
    (hy : flDest p S 1 < p 1) (hx : p 0 = flDest p S 0) :
    q 1 ≤ flDest p S 1 ∨ p = q := by
  have hn := planShape_near hq hv
  rcases planShape_cases p S with h | ⟨-, -, -, h1, -⟩ | ⟨he, hr, -, -, -⟩ |
      ⟨e, he, he', h0, -⟩
  · rw [h] at hy; exact absurd hy (lt_irrefl _)
  · rw [h1] at hy; exact absurd hy (lt_irrefl _)
  · rcases lt_trichotomy (q 0) (p 0) with hq0 | hq0 | hq0
    · exact absurd (Or.inl ⟨q, Finset.mem_filter.mpr ⟨hn, hq0⟩⟩) he
    · rcases lt_trichotomy (q 1) (p 1) with hq1 | hq1 | hq1
      · exact Or.inl (LimitedCompassGeom.flDest_y_ge_below p S q hq
          (by rw [dist_comm]; exact hv) hq0 hq1 hx.symm)
      · exact Or.inr (planShape_ext hq0.symm hq1.symm)
      · exact absurd (Or.inr ⟨q, Finset.mem_filter.mpr ⟨hn, hq0, hq1⟩⟩) he
    · exact absurd ⟨q, Finset.mem_filter.mpr ⟨hn, hq0⟩⟩ hr
  · rw [h0] at hx; linarith

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassPairOrder.lean

/-!
# Order during pending horizontal and vertical moves

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.5–4.6 and 4.9–4.10, pp.158–163 | Lemmas below | PROVED (split interface, rigid in effect) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- A pure horizontal or vertical plan remains ordered relative to the partner, except when
it starts at a point shared with a partner that is still advancing diagonally. -/
def CompassRetainsOrder (p a q b : P) : Prop :=
  (p 0 < a 0 → p 1 = a 1 →
    a 0 ≤ q 0 ∨ q 1 < p 1 ∨ (q 1 = p 1 ∧ q 0 < b 0 ∧ b 1 < q 1)) ∧
  (a 1 < p 1 → p 0 = a 0 →
    q 1 ≤ a 1 ∨ p 0 < q 0 ∨ (q 0 = p 0 ∧ q 0 < b 0 ∧ b 1 < q 1))

/-- Coordinates of a point on a segment. -/
private theorem pairOrder_seg {p a x : P} (hx : x ∈ segment ℝ p a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x 0 = p 0 + t * (a 0 - p 0) ∧ x 1 = p 1 + t * (a 1 - p 1) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hc (i : Fin 2) : (u • p + v • a) i = u * p i + v * a i := by simp
  refine ⟨v, hv, by linarith, ?_, ?_⟩
  · rw [hc, show u = 1 - v by linarith]; ring
  · rw [hc, show u = 1 - v by linarith]; ring

theorem compass_pending_diagonal_at_coincidence {p b : P}
    (hm : CompassMotion p b) (ho : CompassRetainsOrder p b p p)
    (hne : b ≠ p) :
    p 0 < b 0 ∧ b 1 < p 1 := by
  obtain ⟨h0, h1, -, -⟩ := hm
  obtain ⟨hE, hS⟩ := ho
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact ⟨h0, h1⟩
    · exfalso
      rcases hE h0 h1.symm with h | h | ⟨-, h, -⟩ <;> linarith
  · rcases h1.lt_or_eq with h1 | h1
    · exfalso
      rcases hS h1 h0 with h | h | ⟨-, h, -⟩ <;> linarith
    · exact absurd (planShape_ext h0.symm h1) hne

theorem compass_pair_order_progress {p a q b x y : P}
    (hp : CompassMotion p a) (hq : CompassMotion q b)
    (hx : x ∈ segment ℝ p a) (hy : y ∈ segment ℝ q b)
    (ho : CompassRetainsOrder p a q b) :
    CompassRetainsOrder x a y b := by
  obtain ⟨hp0, hp1, -, -⟩ := hp
  obtain ⟨hq0, hq1, -, -⟩ := hq
  obtain ⟨t, ht0, ht1, hx0, hx1⟩ := pairOrder_seg hx
  obtain ⟨s, hs0, hs1, hy0, hy1⟩ := pairOrder_seg hy
  obtain ⟨hE, hS⟩ := ho
  have ky0 : 0 ≤ s * (b 0 - q 0) := mul_nonneg hs0 (sub_nonneg.mpr hq0)
  have ky1 : s * (b 1 - q 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr hq1)
  have kx0 : 0 ≤ t * (a 0 - p 0) := mul_nonneg ht0 (sub_nonneg.mpr hp0)
  have kx1 : t * (a 1 - p 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hp1)
  constructor
  · intro hxa hxa1
    have ht : t < 1 := by
      by_contra h
      have h' : t = 1 := by linarith
      rw [h'] at hx0; linarith
    have hpa : p 1 = a 1 := by
      have hm : (1 - t) * (p 1 - a 1) = 0 := by linear_combination hxa1 - hx1
      rcases mul_eq_zero.mp hm with h | h
      · linarith
      · linarith
    have hpx : p 0 < a 0 := by linarith
    have hx1' : x 1 = p 1 := hxa1.trans hpa.symm
    rcases hE hpx hpa with h | h | ⟨h1, h2, h3⟩
    · left; linarith
    · right; left; linarith
    · rcases hs0.lt_or_eq with hs | hs
      · right; left
        have : s * (b 1 - q 1) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
        linarith
      · right; right
        rw [← hs, zero_mul, add_zero] at hy0 hy1
        exact ⟨by linarith, by linarith, by linarith⟩
  · intro hxa hxa0
    have ht : t < 1 := by
      by_contra h
      have h' : t = 1 := by linarith
      rw [h'] at hx1; linarith
    have hpa : p 0 = a 0 := by
      have hm : (1 - t) * (p 0 - a 0) = 0 := by linear_combination hxa0 - hx0
      rcases mul_eq_zero.mp hm with h | h
      · linarith
      · linarith
    have hpx : a 1 < p 1 := by linarith
    have hx0' : x 0 = p 0 := hxa0.trans hpa.symm
    rcases hS hpx hpa with h | h | ⟨h1, h2, h3⟩
    · left; linarith
    · right; left; linarith
    · rcases hs0.lt_or_eq with hs | hs
      · right; left
        have : 0 < s * (b 0 - q 0) := mul_pos hs (by linarith)
        linarith
      · right; right
        rw [← hs, zero_mul, add_zero] at hy0 hy1
        exact ⟨by linarith, by linarith, by linarith⟩

theorem compass_pair_order_look {p q b d : P}
    (hq : CompassMotion q b) (hn : ¬ (p = q ∧ b = q))
    (ho : CompassRetainsOrder q b p p)
    (he : p 0 < d 0 → p 1 = d 1 → d 0 ≤ q 0 ∨ p = q)
    (hs : d 1 < p 1 → p 0 = d 0 → q 1 ≤ d 1 ∨ p = q) :
    CompassRetainsOrder p d q b ∧ CompassRetainsOrder q b p d := by
  have hd : p = q → q 0 < b 0 ∧ b 1 < q 1 := by
    intro hpq
    subst hpq
    exact compass_pending_diagonal_at_coincidence hq ho (fun h => hn ⟨rfl, h⟩)
  obtain ⟨hE, hS⟩ := ho
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h1 h2
    rcases he h1 h2 with h | h
    · exact Or.inl h
    · obtain ⟨h3, h4⟩ := hd h
      exact Or.inr (Or.inr ⟨by rw [h], h3, h4⟩)
  · intro h1 h2
    rcases hs h1 h2 with h | h
    · exact Or.inl h
    · obtain ⟨h3, h4⟩ := hd h
      exact Or.inr (Or.inr ⟨by rw [h], h3, h4⟩)
  · intro h1 h2
    rcases hE h1 h2 with h | h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (lt_irrefl _)
  · intro h1 h2
    rcases hS h1 h2 with h | h | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (lt_irrefl _)

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassPairDistance.lean

/-!
# Distance between current and planned endpoints

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.9–4.11, pp.159–163 | Lemmas below | PROVED (geometric interface lemmas) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- Every endpoint of one robot's current segment lies within range of both endpoints of
its partner's current segment, and the segment directions satisfy the pair order conditions. -/
def CompassProtected (p a q b : P) : Prop :=
  CompassMotion p a ∧ CompassMotion q b ∧
    CompassRetainsOrder p a q b ∧ CompassRetainsOrder q b p a ∧
    dist p q ≤ 1 ∧ dist p b ≤ 1 ∧ dist a q ≤ 1 ∧ dist a b ≤ 1

/-- Closed unit ball convexity: a point on a segment whose endpoints are within range of `c`
is within range of `c`. -/
theorem compass_segment_dist_le {x p a c : P} (hx : x ∈ segment ℝ p a)
    (hp : dist p c ≤ 1) (ha : dist a c ≤ 1) : dist x c ≤ 1 := by
  have h := (convex_closedBall c (1 : ℝ)).segment_subset
    (Metric.mem_closedBall.2 hp) (Metric.mem_closedBall.2 ha) hx
  exact Metric.mem_closedBall.1 h

theorem compass_protected_symm {p a q b : P} :
    CompassProtected p a q b → CompassProtected q b p a := by
  rintro ⟨hm1, hm2, ho1, ho2, d1, d2, d3, d4⟩
  refine ⟨hm2, hm1, ho2, ho1, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm]; exact d1
  · rw [dist_comm]; exact d3
  · rw [dist_comm]; exact d2
  · rw [dist_comm]; exact d4

theorem compass_protected_progress {p a q b x y : P}
    (hp : CompassProtected p a q b)
    (hx : x ∈ segment ℝ p a) (hy : y ∈ segment ℝ q b)
    (hxa : CompassMotion x a) (hyb : CompassMotion y b)
    (horder : CompassRetainsOrder x a y b ∧ CompassRetainsOrder y b x a) :
    CompassProtected x a y b := by
  obtain ⟨_, _, _, _, dpq, dpb, daq, dab⟩ := hp
  have dxq : dist x q ≤ 1 := compass_segment_dist_le hx dpq daq
  have dxb : dist x b ≤ 1 := compass_segment_dist_le hx dpb dab
  have dxy : dist y x ≤ 1 := compass_segment_dist_le hy
    (by rw [dist_comm]; exact dxq) (by rw [dist_comm]; exact dxb)
  have day : dist y a ≤ 1 := compass_segment_dist_le hy
    (by rw [dist_comm]; exact daq) (by rw [dist_comm]; exact dab)
  refine ⟨hxa, hyb, horder.1, horder.2, ?_, dxb, ?_, dab⟩
  · rw [dist_comm]; exact dxy
  · rw [dist_comm]; exact day

theorem compass_protected_look {p q b d : P}
    (hp : CompassProtected p p q b) (hd : CompassMotion p d)
    (horder : CompassRetainsOrder p d q b ∧ CompassRetainsOrder q b p d)
    (hcur : dist d q ≤ 1) (hplan : dist d b ≤ 1) :
    CompassProtected p d q b := by
  obtain ⟨_, hq, _, _, dpq, dpb, _, _⟩ := hp
  exact ⟨hd, hq, horder.1, horder.2, dpq, dpb, hcur, hplan⟩

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassLookCoincident.lean

/-!
# Visibility at coincidence during a diagonal move

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.2–4.4 and 4.9, pp.157–161 | `compass_dest_dist_coincident` | PROVED (geometric lemma, V = 1, moves reach their destination) |

`compass_dest_dist_coincident`: a robot at `p` whose co-located partner has a pending strictly
diagonal move to `b` (`CompassMotion p b`) sees `b` from its own new destination `flDest p S`.
Null, horizontal and vertical destinations lie on the unit segments from `p` east and south,
whose endpoints are in the closed unit ball of `b`; the diagonal destination `p + (e, -h)` with
`e ≥ h ≥ 0`, `e² + h² = 2h`, `h ≤ 1/2` satisfies `dist² ≤ r² + 2h(1 - r) ≤ 1`, `r = dist p b`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

theorem lcc_dist_sq (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  have h : dist x y = Real.sqrt
      (Finset.sum Finset.univ (fun i : Fin 2 => dist (x i) (y i) ^ 2)) :=
    EuclideanSpace.dist_eq x y
  rw [h, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem lcc_coord_le {x y : P} (h : dist x y ≤ 1) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  rw [← lcc_dist_sq]
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem lcc_le_of_coord {x y : P} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1) :
    dist x y ≤ 1 := by
  rw [← lcc_dist_sq] at h
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem lcc_mk0 (a c : ℝ) : (!₂[a, c] : P) 0 = a := rfl

theorem lcc_mk1 (a c : ℝ) : (!₂[a, c] : P) 1 = c := rfl

/-- Axis-parallel destinations: convexity along the unit segments east and south of `p`. -/
theorem lcc_axis_bound {u v t s : ℝ} (h1 : u ^ 2 + v ^ 2 ≤ 1)
    (h2 : u ^ 2 + v ^ 2 ≤ 2 * v) (h3 : v ≤ u) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hts1 : t ^ 2 + s ^ 2 ≤ 1) (hts : t = 0 ∨ s = 0) :
    (t - u) ^ 2 + (s - v) ^ 2 ≤ 1 := by
  rcases hts with rfl | rfl
  · have hs1 : s ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h1),
      mul_nonneg hs (sub_nonneg.mpr h2), mul_nonneg hs (sub_nonneg.mpr hs1)]
  · have ht1 : t ≤ 1 := by nlinarith
    have h4 : u ^ 2 + v ^ 2 ≤ 2 * u := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h1),
      mul_nonneg ht (sub_nonneg.mpr h4), mul_nonneg ht (sub_nonneg.mpr ht1)]

/-- Diagonal destination `p + (e, w - 1)` with `w = √(1 - e²) ≥ 1/2`. -/
theorem lcc_diag_bound {u v e w r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr0 : 0 ≤ r)
    (hr : r ^ 2 = u ^ 2 + v ^ 2) (hr1 : r ≤ 1) (he : 0 ≤ e) (hw : w ^ 2 = 1 - e ^ 2)
    (hw2 : 1 / 2 ≤ w) :
    (e - u) ^ 2 + (v - (1 - w)) ^ 2 ≤ 1 := by
  have hw1 : w ≤ 1 := by nlinarith
  have heh : 1 - w ≤ e := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    nlinarith [mul_le_mul hc.le hc.le he (by linarith : (0 : ℝ) ≤ 1 - w)]
  have huv : r ≤ u + v := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    nlinarith [mul_le_mul hc.le hc.le (by linarith : (0 : ℝ) ≤ u + v) hr0]
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr heh),
    mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr huv),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * w - 1) (sub_nonneg.mpr hr1),
    mul_nonneg hr0 (sub_nonneg.mpr hr1)]

theorem compass_dest_dist_coincident {p b : P} (S : Finset P)
    (hb : CompassMotion p b) (hbx : p 0 < b 0) (hby : b 1 < p 1) :
    dist (flDest p S) b ≤ 1 := by
  obtain ⟨-, -, hpb, hdiag⟩ := hb
  obtain ⟨h2, h3⟩ := hdiag hbx hby
  have hpb2 := lcc_coord_le hpb
  have hu : 0 < b 0 - p 0 := sub_pos.mpr hbx
  have hv : 0 < p 1 - b 1 := sub_pos.mpr hby
  have hdl := LimitedCompassGeom.dist_flDest_le p S
  have hxg := LimitedCompassGeom.flDest_x_ge p S
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · have hd : flDest p S = p := by simp only [flDest, he, ite_true]
    rw [hd]
    exact hpb
  by_cases hr : (rightPts p S).Nonempty
  · by_cases hbn : (belowPts p S).Nonempty
    · simp only [flDest, he, hr, hbn, dite_true, ite_true, ite_false]
      set e := min ((rightPts p S).inf' hr (fun x => x 0) - p 0) (Real.sqrt 3 / 2) with he_def
      have hφ : p 0 ≤ (rightPts p S).inf' hr (fun x => x 0) := by
        apply Finset.le_inf'
        intro y hy
        simp only [rightPts, nearPts, Finset.mem_filter] at hy
        exact hy.2.le
      have he0 : 0 ≤ e := le_min (sub_nonneg.mpr hφ) (by positivity)
      have hle : e ≤ Real.sqrt 3 / 2 := min_le_right _ _
      have hcap : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have he₂ := pow_le_pow_left₀ he0 hle 2
      rw [hcap] at he₂
      have hs : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt (by linarith)
      have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - e ^ 2) := by
        calc
          (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
          _ ≤ Real.sqrt (1 - e ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hr2 : dist p b ^ 2 = (b 0 - p 0) ^ 2 + (p 1 - b 1) ^ 2 := by
        rw [lcc_dist_sq]; ring
      have key := lcc_diag_bound hu hv dist_nonneg hr2 hpb he0 hs hhalf
      apply lcc_le_of_coord
      rw [lcc_mk0, lcc_mk1]
      convert key using 1
      ring
    · have hd : flDest p S = !₂[(rightPts p S).inf' hr (fun x => x 0), p 1] := by
        simp only [flDest, he, hr, hbn, dite_true, dite_false, ite_false]
      rw [hd] at hdl hxg ⊢
      have hc : (p 0 - (rightPts p S).inf' hr (fun x => x 0)) ^ 2 + (p 1 - p 1) ^ 2 ≤ 1 :=
        lcc_coord_le hdl
      replace hxg : p 0 ≤ (rightPts p S).inf' hr (fun x => x 0) := hxg
      have key := lcc_axis_bound (u := b 0 - p 0) (v := p 1 - b 1) (t := (rightPts p S).inf' hr (fun x => x 0) - p 0) (s := 0)
        (by nlinarith) (by nlinarith) (by linarith) (sub_nonneg.mpr hxg) le_rfl
        (by nlinarith) (Or.inr rfl)
      apply lcc_le_of_coord
      rw [lcc_mk0, lcc_mk1]
      convert key using 1
      ring
  · by_cases hbn : (belowPts p S).Nonempty
    · have hd : flDest p S = !₂[p 0, (belowPts p S).sup' hbn (fun x => x 1)] := by
        simp only [flDest, he, hr, hbn, dite_true, dite_false, ite_true, ite_false]
      rw [hd] at hdl ⊢
      have hc : (p 0 - p 0) ^ 2 + (p 1 - (belowPts p S).sup' hbn (fun x => x 1)) ^ 2 ≤ 1 :=
        lcc_coord_le hdl
      have hσ : (belowPts p S).sup' hbn (fun x => x 1) ≤ p 1 := by
        apply Finset.sup'_le
        intro y hy
        simp only [belowPts, nearPts, Finset.mem_filter] at hy
        exact hy.2.2.le
      have key := lcc_axis_bound (u := b 0 - p 0) (v := p 1 - b 1) (t := 0) (s := p 1 - (belowPts p S).sup' hbn (fun x => x 1))
        (by nlinarith) (by nlinarith) (by linarith) le_rfl (sub_nonneg.mpr hσ)
        (by nlinarith) (Or.inl rfl)
      apply lcc_le_of_coord
      rw [lcc_mk0, lcc_mk1]
      convert key using 1
      ring
    · have hd : flDest p S = p := by simp only [flDest, he, hr, hbn, dite_false, ite_false]
      rw [hd]
      exact hpb

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassLookRight.lean

/-!
# Visibility of a right-hand partner

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemma 4.10, pp.162–163 | `compass_dest_dist_right` | PROVED (`V = 1`, moves reach their destination) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

private theorem lookRight_dist_sq (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem lookRight_le_one {d : ℝ} (h0 : 0 ≤ d) (h : d ^ 2 ≤ 1) : d ≤ 1 := by
  nlinarith

theorem compass_dest_dist_right {p q b : P} {S : Finset P}
    (hq : q ∈ S) (hv : dist p q ≤ 1) (hqx : p 0 < q 0)
    (hbx : q 0 ≤ b 0) (hb : dist p b ≤ 1) :
    dist (flDest p S) b ≤ 1 := by
  have hqR : q ∈ rightPts p S := by
    unfold rightPts nearPts
    simp only [Finset.mem_filter]
    exact ⟨⟨hq, by rwa [dist_comm]⟩, hqx⟩
  have hR : (rightPts p S).Nonempty := ⟨q, hqR⟩
  by_cases hL : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · simpa only [flDest, ite_eq_left hL] using hb
  have hmq : (rightPts p S).inf' hR (fun x => x 0) ≤ q 0 := Finset.inf'_le _ hqR
  have hmin : p 0 ≤ (rightPts p S).inf' hR (fun x => x 0) := by
    apply Finset.le_inf'
    intro x hx
    unfold rightPts at hx
    exact (Finset.mem_filter.mp hx).2.le
  have hpb := lookRight_dist_sq p b
  have hpb1 : dist p b ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := p) (y := b)]
  by_cases hS : (belowPts p S).Nonempty
  · set m := (rightPts p S).inf' hR (fun x => x 0) with hm
    set e : ℝ := min (m - p 0) (Real.sqrt 3 / 2) with he
    set y : ℝ := Real.sqrt (1 - e ^ 2) with hy
    have hdest : flDest p S = !₂[p 0 + e, p 1 + y - 1] := by
      simp only [flDest, ite_eq_right hL, dite_eq_left hR, ite_eq_left hS, y, e, m]
    have hcap₀ : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have he₀ : 0 ≤ e := le_min (by linarith) hcap₀
    have heu : e ≤ b 0 - p 0 := (min_le_left _ _).trans (by linarith)
    have hecap : e ≤ Real.sqrt 3 / 2 := min_le_right _ _
    have hcap_sq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have he_sq : e ^ 2 ≤ (3 : ℝ) / 4 := by
      nlinarith only [hcap_sq, mul_nonneg (sub_nonneg.mpr hecap) (add_nonneg hcap₀ he₀)]
    have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
    have hy_sq : y ^ 2 = 1 - e ^ 2 := Real.sq_sqrt (by linarith only [he_sq])
    have hy1 : y ≤ 1 := by nlinarith
    have hvy : b 1 - p 1 ≤ y := by
      by_contra! h
      have hu2 : e ^ 2 ≤ (b 0 - p 0) ^ 2 := by nlinarith
      nlinarith
    have hd := lookRight_dist_sq (!₂[p 0 + e, p 1 + y - 1]) b
    change dist (!₂[p 0 + e, p 1 + y - 1]) b ^ 2 =
      (p 0 + e - b 0) ^ 2 + (p 1 + y - 1 - b 1) ^ 2 at hd
    rw [hdest]
    apply lookRight_le_one dist_nonneg
    have key : (1 - y) * (1 + (b 1 - p 1)) ≤ e * (b 0 - p 0) := by
      have h1 : (1 - y) * (1 + (b 1 - p 1)) ≤ (1 - y) * (1 + y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : e * e ≤ e * (b 0 - p 0) := mul_le_mul_of_nonneg_left heu he₀
      nlinarith
    nlinarith
  · set m := (rightPts p S).inf' hR (fun x => x 0) with hm
    have hdest : flDest p S = !₂[m, p 1] := by
      simp only [flDest, ite_eq_right hL, dite_eq_left hR, ite_eq_right hS, m]
    have hd := lookRight_dist_sq (!₂[m, p 1]) b
    change dist (!₂[m, p 1]) b ^ 2 = (m - b 0) ^ 2 + (p 1 - b 1) ^ 2 at hd
    rw [hdest]
    apply lookRight_le_one dist_nonneg
    nlinarith

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassLookBelow.lean

/-!
# Visibility of a partner below

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.2, 4.4, 4.6, 4.9, pp.157–161 | `compass_dest_dist_below` | PROVED (rigid in effect, `δ = V = 1`) |

`compass_dest_dist_below`: if `p` sees a robot `q` on its own vertical axis strictly below it, then
from the destination `flDest p S` the robot still sees every point `b` within distance 1 of `p`
with `p.x ≤ b.x` and `b.y ≤ q.y`. Cases of `flDest`: staying (trivial); the vertical move to the
nearest point below (`dest.y ≥ q.y ≥ b.y`, so the vertical gap shrinks); the diagonal move
`dest = p + (e, -h)` with `e ≥ h ≥ 0`, `e² + h² = 2h ≤ 1`, where for `b = p + (u, -v)`, `r = |pb|`,
`u + v ≥ r` gives `|dest b|² ≤ r² + 2h(1 - r) ≤ 1`. The horizontal-only case cannot occur since `q`
is below `p`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

private theorem below_dist_sq_coords (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem compass_dest_dist_below {p q b : P} {S : Finset P}
    (hq : q ∈ S) (hv : dist p q ≤ 1) (hqx : q 0 = p 0) (hqy : q 1 < p 1)
    (hbx : p 0 ≤ b 0) (hby : b 1 ≤ q 1) (hb : dist p b ≤ 1) :
    dist (flDest p S) b ≤ 1 := by
  have hqB : q ∈ belowPts p S := by
    simp only [belowPts, nearPts, Finset.mem_filter]
    exact ⟨⟨hq, by rwa [dist_comm]⟩, hqx, hqy⟩
  have hSne : (belowPts p S).Nonempty := ⟨q, hqB⟩
  have hr2 : dist p b ^ 2 = (b 0 - p 0) ^ 2 + (p 1 - b 1) ^ 2 := by
    rw [below_dist_sq_coords]; ring
  have hr0 : 0 ≤ dist p b := dist_nonneg
  have hu0 : 0 ≤ b 0 - p 0 := sub_nonneg.mpr hbx
  have hv0 : 0 ≤ p 1 - b 1 := by linarith
  by_cases hL : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · rw [show flDest p S = p by simp only [flDest, ite_eq_left_of_eq_true _ _ (eq_true hL)]]
    exact hb
  by_cases hR : (rightPts p S).Nonempty
  · let d : ℝ := (rightPts p S).inf' hR (fun x => x 0) - p 0
    let e : ℝ := min d (Real.sqrt 3 / 2)
    let y : ℝ := Real.sqrt (1 - e ^ 2)
    let H : P := !₂[p 0 + e, p 1 + y - 1]
    have hdest : flDest p S = H := by
      simp only [flDest, ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_left_of_eq_true (eq_true hR),
        ite_eq_left_of_eq_true _ _ (eq_true hSne), H, y, e, d]
    have hmin : p 0 ≤ (rightPts p S).inf' hR (fun x => x 0) := by
      apply Finset.le_inf'
      intro x hx
      unfold rightPts at hx
      exact (Finset.mem_filter.mp hx).2.le
    have hd : 0 ≤ d := sub_nonneg.mpr hmin
    have hcap₀ : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have he₀ : 0 ≤ e := le_min hd hcap₀
    have hecap : e ≤ Real.sqrt 3 / 2 := min_le_right _ _
    have hcap_sq : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have he_sq : e ^ 2 ≤ (3 : ℝ) / 4 := by
      nlinarith only [hcap_sq, mul_nonneg (sub_nonneg.mpr hecap) (add_nonneg hcap₀ he₀)]
    have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
    have hy_sq : y ^ 2 = 1 - e ^ 2 := Real.sq_sqrt (by linarith only [he_sq])
    have hyhalf : (1 : ℝ) / 2 ≤ y := by
      by_contra! h
      have hpos : 0 < y + 1 / 2 := by linarith only [hy₀]
      nlinarith only [he_sq, hy_sq, mul_pos (sub_pos.mpr h) hpos]
    have hy1 : y ≤ 1 := by nlinarith only [hy_sq, hy₀, sq_nonneg e]
    have heh : 1 - y ≤ e := by
      by_contra! hc
      nlinarith only [mul_self_lt_mul_self he₀ hc, hy_sq, mul_nonneg hy₀ (sub_nonneg.mpr hy1)]
    have huv : dist p b ≤ (b 0 - p 0) + (p 1 - b 1) := by
      by_contra! hc
      nlinarith only [mul_self_lt_mul_self (add_nonneg hu0 hv0) hc, mul_nonneg hu0 hv0, hr2]
    have hD := below_dist_sq_coords H b
    change dist H b ^ 2 = (p 0 + e - b 0) ^ 2 + (p 1 + y - 1 - b 1) ^ 2 at hD
    have hD1 : dist H b ^ 2 ≤ 1 := by
      nlinarith only [hD, hr2, hy_sq, mul_nonneg hu0 (sub_nonneg.mpr heh),
        mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr huv),
        mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ 2 * y - 1 by linarith only [hyhalf]),
        mul_nonneg hr0 (sub_nonneg.mpr hb)]
    rw [hdest]
    nlinarith only [hD1, dist_nonneg (x := H) (y := b)]
  · let m : ℝ := (belowPts p S).sup' hSne (fun x => x 1)
    have hdest : flDest p S = !₂[p 0, m] := by
      simp only [flDest, ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_right_of_eq_false (eq_false hR),
        dite_eq_left_of_eq_true (eq_true hSne), m]
    have hmq : q 1 ≤ m := Finset.le_sup' (fun x : P => x 1) hqB
    have hmp : m ≤ p 1 := by
      apply Finset.sup'_le
      intro x hx
      simp only [belowPts, nearPts, Finset.mem_filter] at hx
      exact hx.2.2.le
    have hD := below_dist_sq_coords (!₂[p 0, m] : P) b
    change dist (!₂[p 0, m] : P) b ^ 2 = (p 0 - b 0) ^ 2 + (m - b 1) ^ 2 at hD
    have hD1 : dist (!₂[p 0, m] : P) b ^ 2 ≤ 1 := by
      have hb2 : dist p b ^ 2 ≤ 1 := by nlinarith only [hb, hr0]
      nlinarith only [hD, hr2, hb2, mul_nonneg (show (0 : ℝ) ≤ p 1 - m by linarith only [hmp])
        (show (0 : ℝ) ≤ p 1 + m - 2 * b 1 by linarith only [hmp, hmq, hby])]
    rw [hdest]
    nlinarith only [hD1, dist_nonneg (x := (!₂[p 0, m] : P)) (y := b)]

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassGraphStep.lean

/-!
# Protected paths across ready meetings

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.11–4.12, pp.163–164 | `compass_protected_paths_step` | PROVED (abstract one-event connectivity transfer; rigid in effect) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- An `R` path leaving the `E` class of its source has a first edge leaving that class. -/
private theorem exists_crossing_edge {α : Type*} {R E : α → α → Prop} (hE : Equivalence E)
    {i v : α} (hp : Relation.ReflTransGen R i v) (hv : ¬ E i v) :
    ∃ u w, E i u ∧ R u w ∧ ¬ E i w := by
  induction hp with
  | refl => exact (hv (hE.refl i)).elim
  | @tail x y _ hxy ih =>
    by_cases hx : E i x
    · exact ⟨x, y, hx, hxy, hv⟩
    · exact ih hx

theorem compass_protected_paths_step {k : ℕ} {R S E : Fin k → Fin k → Prop}
    (hE : Equivalence E) (hsymm : Symmetric S)
    (hconn : ∀ i j, Relation.ReflTransGen R i j)
    (htransfer : ∀ {i i' j}, E i i' → R i j → R i' j)
    (hkeep : ∀ {i j}, R i j → ¬ E i j → S i j)
    (hwhole : (∀ i j, E i j) → ∀ i j, Relation.ReflTransGen S i j) :
    ∀ i j, Relation.ReflTransGen S i j := by
  by_cases hall : ∀ i j, E i j
  · exact hwhole hall
  simp only [not_forall] at hall
  obtain ⟨a, b, hab⟩ := hall
  have hedge : ∀ i j, R i j → Relation.ReflTransGen S i j := by
    intro i j hij
    by_cases hEij : E i j
    · have hout : ∃ v, ¬ E i v := by
        by_contra hno
        simp only [not_exists, not_not] at hno
        exact hab (hE.trans (hE.symm (hno a)) (hno b))
      obtain ⟨v, hv⟩ := hout
      obtain ⟨u, w, hiu, huw, hiw⟩ := exists_crossing_edge hE (hconn i v) hv
      have hRiw : R i w := htransfer (hE.symm hiu) huw
      have hRjw : R j w := htransfer (hE.trans (hE.symm hiu) hEij) huw
      have hjw : ¬ E j w := fun h => hiw (hE.trans hEij h)
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hkeep hRiw hiw))
        (hsymm (hkeep hRjw hjw))
    · exact Relation.ReflTransGen.single (hkeep hij hEij)
  intro i j
  induction hconn i j with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (hedge _ _ hxy)

end MobilityMatters.Survey.Gathering.LimitedCompassRun

-- from LimitedCompassConnectivity.lean

/-!
# Connectivity in limited-compass event runs

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.8–4.12 and Theorem 4.1, pp. 159–164 | visibility_connected | PROVED (event runs of model_limited_compass; the program moves at most 1, so nonRigid 1 is rigid in effect; pair invariant per event covers pauses; via subtasks #1817–#1823) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- A coordinate test for equality of two points of the plane. -/
private theorem compass_point_eq {p q : P} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

private theorem compass_motion_refl (p : P) : CompassMotion p p := by
  simp [CompassMotion]

private theorem compass_protected_of_ready {p q : P} (h : dist p q ≤ 1) :
    CompassProtected p p q q := by
  exact ⟨compass_motion_refl p, compass_motion_refl q,
    by simp [CompassRetainsOrder], by simp [CompassRetainsOrder], h, h, h, h⟩

/-- A fresh Look preserves the distances to both endpoints of a protected partner's segment.
At coincidence, the order conditions imply that any outstanding partner move is diagonal. -/
private theorem compass_pair_look {p q b : P} {S : Finset P}
    (hp : CompassProtected p p q b) (hq : q ∈ S) (hn : ¬ (p = q ∧ b = q)) :
    CompassProtected p (flDest p S) q b := by
  obtain ⟨_, hbm, _, horder, hv, hb, _, _⟩ := hp
  have hm := compass_motion_dest p S
  have ho := compass_pair_order_look hbm hn horder
    (compass_dest_east_order hq hv) (compass_dest_south_order hq hv)
  have he (w : P) (hw : CompassMotion q w) (hd : dist p w ≤ 1)
      (hdiag : p = q → w ≠ q → q 0 < w 0 ∧ w 1 < q 1) :
      dist (flDest p S) w ≤ 1 := by
    rcases lt_trichotomy (q 0) (p 0) with hx | hx | hx
    · rw [compass_dest_blocked hq hv (Or.inl hx)]
      exact hd
    · rcases lt_trichotomy (q 1) (p 1) with hy | hy | hy
      · exact compass_dest_dist_below hq hv hx hy (hx ▸ hw.1) hw.2.1 hd
      · have hpq := compass_point_eq hx.symm hy.symm
        by_cases hwq : w = q
        · rw [hwq, ← hpq, dist_comm]
          exact hm.2.2.1
        · obtain ⟨h₀, h₁⟩ := hdiag hpq hwq
          exact compass_dest_dist_coincident S (hpq.symm ▸ hw)
            (hpq.symm ▸ h₀) (hpq.symm ▸ h₁)
      · rw [compass_dest_blocked hq hv (Or.inr ⟨hx, hy⟩)]
        exact hd
    · exact compass_dest_dist_right hq hv hx hw.1 hd
  have hcur := he q (compass_motion_refl q) hv (fun _ h => (h rfl).elim)
  have hplan := he b hbm hb (fun hpq hne => by
    subst q
    exact compass_pending_diagonal_at_coincidence hbm horder hne)
  exact compass_protected_look ⟨compass_motion_refl p, hbm, by simp [CompassRetainsOrder],
    horder, hv, hb, hv, hb⟩ hm ho hcur hplan

private theorem compass_look_pos {k : ℕ} {F : Multiset P} (r : Run k F)
    {t : ℕ} {i : Fin k} (hl : r.Looks t i) :
    r.posAt (t + 1) = r.posAt t := by
  funext j
  change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
  rw [hl.1]
  simp only [EState.run, hl.2]

/-- A pair remains protected across an event unless both robots already share a point
with no pending nonzero move. -/
private theorem compass_pair_next {k : ℕ} {F : Multiset P} (r : Run k F)
    (hfr : FramesOK r) (t : ℕ) {i j : Fin k} (hij : i ≠ j)
    (hp : CompassProtected (r.posAt t i) (planned r t i) (r.posAt t j) (planned r t j))
    (hn : ¬ (r.posAt t i = r.posAt t j ∧ Ready r t i ∧ Ready r t j)) :
    CompassProtected (r.posAt (t + 1) i) (planned r (t + 1) i)
      (r.posAt (t + 1) j) (planned r (t + 1) j) := by
  by_cases ha : ∃ a, r.Looks t a
  · obtain ⟨a, ha⟩ := ha
    have hno (v : Fin k) (h : v ≠ a) : ¬ r.Looks t v := by
      intro hv
      exact h (Ev.look.inj (hv.1.symm.trans ha.1))
    have hr : planned r t a = r.posAt t a := by
      rw [planned, ha.2]
    rw [compass_look_pos r ha, planned_succ r hfr t i, planned_succ r hfr t j]
    by_cases hi : i = a
    · subst i
      simp only [ite_eq_left ha, ite_eq_right (hno j hij.symm)]
      exact compass_pair_look (by simpa only [hr] using hp)
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        (fun ⟨he, hj⟩ => hn ⟨he, hr, hj⟩)
    · by_cases hj : j = a
      · subst j
        simp only [ite_eq_right (hno i hi), ite_eq_left ha]
        apply compass_protected_symm
        exact compass_pair_look (by simpa only [hr] using compass_protected_symm hp)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (fun ⟨he, hi'⟩ => hn ⟨he.symm, hi', hr⟩)
      · simpa only [ite_eq_right (hno i hi), ite_eq_right (hno j hj)] using hp
  · have hni : ¬ r.Looks t i := fun hi => ha ⟨i, hi⟩
    have hnj : ¬ r.Looks t j := fun hj => ha ⟨j, hj⟩
    simp only [planned_succ r hfr t i, planned_succ r hfr t j, ite_eq_right hni, ite_eq_right hnj]
    obtain ⟨hmi, hmj, hoi, hoj, hcur, hplanj, hplani, hplans⟩ := hp
    have hsi := pos_succ_segment r t i
    have hsj := pos_succ_segment r t j
    exact compass_protected_progress ⟨hmi, hmj, hoi, hoj, hcur, hplanj, hplani, hplans⟩ hsi hsj
      (compass_motion_segment hmi hsi).2.2 (compass_motion_segment hmj hsj).2.2
      ⟨compass_pair_order_progress hmi hmj hsi hsj hoi,
        compass_pair_order_progress hmj hmi hsj hsi hoj⟩

/-- Identity and ready co-location give the classes through which protected edges can transfer. -/
def compassMeeting {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i j : Fin k) : Prop :=
  i = j ∨ (r.posAt t i = r.posAt t j ∧ Ready r t i ∧ Ready r t j)

private theorem compass_meeting_equiv {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) :
    Equivalence (compassMeeting r t) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro i j (rfl | ⟨h, hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h.symm, hj, hi⟩
  · rintro i j l (rfl | ⟨h, hi, hj⟩) h'
    · exact h'
    · rcases h' with rfl | ⟨h', _, hl⟩
      · exact Or.inr ⟨h, hi, hj⟩
      · exact Or.inr ⟨h.trans h', hi, hl⟩

private theorem compass_uniform_ready {k : ℕ} {F : Multiset P} (r : Run k F)
    (hfr : FramesOK r) (t : ℕ) (p : P)
    (hpos : ∀ i, r.posAt t i = p) (hr : ∀ i, Ready r t i) :
    ∀ j, r.posAt (t + 1) j = p ∧ planned r (t + 1) j = p := by
  intro j
  have hplan : planned r t j = p := (hr j).trans (hpos j)
  have hseg := pos_succ_segment r t j
  rw [hpos j, hplan] at hseg
  have hnext : r.posAt (t + 1) j = p := by simpa using hseg
  refine ⟨hnext, ?_⟩
  rw [planned_succ r hfr]
  by_cases hl : r.Looks t j
  · rw [ite_eq_left hl, hpos j]
    apply LimitedCompassGeom.flDest_alone
    intro x hx _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpos i
  · rw [ite_eq_right hl, hplan]

private theorem compass_paths {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hstart : (Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected) :
    ∀ t i j, Relation.ReflTransGen
      (fun i j => CompassProtected (r.posAt t i) (planned r t i) (r.posAt t j) (planned r t j))
      i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    obtain ⟨w⟩ := hstart.preconnected i j
    induction w with
    | nil => exact .refl
    | @cons i j l hadj w ih =>
      have hadj' := hadj
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj] at hadj'
      have hv : dist (r.posAt 0 i) (r.posAt 0 j) ≤ 1 := by
        rcases hadj'.2 with h | h
        · exact h
        · simpa only [SeesLimited, dist_comm] using h
      have hEdge : CompassProtected (r.posAt 0 i) (planned r 0 i)
          (r.posAt 0 j) (planned r 0 j) :=
        compass_protected_of_ready hv
      exact Relation.ReflTransGen.head (r := fun u v =>
        CompassProtected (r.posAt 0 u) (planned r 0 u) (r.posAt 0 v) (planned r 0 v)) hEdge ih
  | succ t ih =>
    apply compass_protected_paths_step (compass_meeting_equiv r t)
      (fun _ _ h => compass_protected_symm h) ih
    · rintro i i' j (rfl | ⟨h, hi, hi'⟩) hp
      · exact hp
      · have hplan : planned r t i' = planned r t i := hi'.trans (h.symm.trans hi.symm)
        rwa [h.symm, hplan]
    · intro i j hp he
      exact compass_pair_next r hfr t (fun h => he (Or.inl h)) hp
        (fun h => he (Or.inr h))
    · intro hall i j
      by_cases hij : i = j
      · subst j
        exact .refl
      · have hc : r.posAt t i = r.posAt t j ∧ Ready r t i ∧ Ready r t j :=
          (hall i j).resolve_left hij
        have hup := compass_uniform_ready r hfr t (r.posAt t i)
          (fun l => by
            rcases hall l i with rfl | ⟨h, _, _⟩
            · rfl
            · exact h)
          (fun l => by
            rcases hall l i with rfl | ⟨_, h, _⟩
            · exact hc.2.1
            · exact h)
        apply Relation.ReflTransGen.single
        rw [(hup i).1, (hup i).2, (hup j).1, (hup j).2]
        exact compass_protected_of_ready (by simp)

/-- A fair connected-start run has a connected radius-one visibility graph at every event. -/
theorem visibility_connected {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hf : r.Fair) (hstart : (Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected) :
    ∀ t, (Survey.Scattering.visibilityGraph 1 (r.posAt t)).Connected := by
  -- The pair invariant is maintained by each event, so this safety proof also covers pauses.
  have _hfair := hf
  intro t
  refine { nonempty := hstart.nonempty, preconnected := ?_ }
  intro i j
  have h := compass_paths r hfr hstart t i j
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail a b _ hab ih =>
    have hv := hab.2.2.2.2.1
    apply ih.trans
    by_cases he : a = b
    · subst b
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
      exact ⟨he, Or.inl hv⟩

end MobilityMatters.Survey.Gathering.LimitedCompassRun
