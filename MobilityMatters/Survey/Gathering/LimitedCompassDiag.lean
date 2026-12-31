module

public import MobilityMatters.Survey.Gathering.LimitedCompassProgram
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The diagonal move of [Flocchini2005Limited] (Lemma 4.2, p.157)

Hub task #914 split, piece C.  In the diagonal case (`Extreme`, `R ≠ ∅`, `S ≠ ∅`) the destination
`H` is within distance 1 of `A = p - (0,1)` (exactly 1), and every point of the segment `pA` is
within distance 1 of every point of the segment `pH` (triangle `(p, A, H)` with all sides ≤ 1,
Lemma 2.1).
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassDiag
open MobilityMatters MobilityMatters.Plane MobilityMatters.Survey.Gathering.LimitedCompassProgram

private theorem diag_dist_sq_coords (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  first
  | rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  | rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem diag_dist_le_on_segment {x y z w : P} {r : ℝ}
    (hx : dist x z ≤ r) (hy : dist y z ≤ r) (hw : w ∈ segment ℝ x y) :
    dist w z ≤ r := by
  have hconv : Convex ℝ (Metric.closedBall z r) := by
    intro a ha b hb u v hu hv huv
    rw [Metric.mem_closedBall, dist_eq_norm] at ha hb ⊢
    have hsub : u • a + v • b - z = u • (a - z) + v • (b - z) := by
      calc
        u • a + v • b - z = u • a + v • b - (u + v) • z := by
          rw [huv, one_smul]
        _ = _ := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    rw [hsub]
    calc
      ‖u • (a - z) + v • (b - z)‖ ≤ ‖u • (a - z)‖ + ‖v • (b - z)‖ :=
        norm_add_le _ _
      _ = u * ‖a - z‖ + v * ‖b - z‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * r + v * r :=
        add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
      _ = r := by rw [← add_mul, huv, one_mul]
  exact Metric.mem_closedBall.mp
    (hconv.segment_subset (Metric.mem_closedBall.mpr hx) (Metric.mem_closedBall.mpr hy) hw)

theorem diag_parallelogram (p : P) (S : Finset P) (hR : (rightPts p S).Nonempty)
    (hL : ¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty)) (hS : (belowPts p S).Nonempty) :
    dist (flDest p S) !₂[p 0, p 1 - 1] ≤ 1 ∧
      ∀ a ∈ segment ℝ p !₂[p 0, p 1 - 1], ∀ q ∈ segment ℝ p (flDest p S), dist a q ≤ 1 := by
  let d : ℝ := (rightPts p S).inf' hR (fun x => x 0) - p 0
  let e : ℝ := min d (Real.sqrt 3 / 2)
  let y : ℝ := Real.sqrt (1 - e ^ 2)
  let A : P := !₂[p 0, p 1 - 1]
  let H : P := !₂[p 0 + e, p 1 + y - 1]
  have hdest : flDest p S = H := by
    simp only [flDest, if_neg hL, dif_pos hR, if_pos hS, H, y, e, d]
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
  have hHA : dist H A ≤ 1 := by
    have h := diag_dist_sq_coords H A
    change dist H A ^ 2 = (p 0 + e - p 0) ^ 2 +
      (p 1 + y - 1 - (p 1 - 1)) ^ 2 at h
    nlinarith only [h, hy_sq, sq_nonneg (dist H A - 1)]
  have hHp : dist H p ≤ 1 := by
    have h := diag_dist_sq_coords H p
    change dist H p ^ 2 = (p 0 + e - p 0) ^ 2 + (p 1 + y - 1 - p 1) ^ 2 at h
    nlinarith only [h, hy_sq, hyhalf, sq_nonneg (dist H p - 1)]
  have hAp : dist A p ≤ 1 := by
    have h := diag_dist_sq_coords A p
    change dist A p ^ 2 = (p 0 - p 0) ^ 2 + (p 1 - 1 - p 1) ^ 2 at h
    nlinarith only [h, sq_nonneg (dist A p - 1)]
  change dist (flDest p S) A ≤ 1 ∧
    ∀ a ∈ segment ℝ p A, ∀ q ∈ segment ℝ p (flDest p S), dist a q ≤ 1
  rw [hdest]
  refine ⟨hHA, ?_⟩
  intro a ha q hq
  have hap : dist a p ≤ 1 := diag_dist_le_on_segment (by simp) hAp ha
  have hah : dist a H ≤ 1 :=
    diag_dist_le_on_segment
      (by simpa only [dist_comm p H] using hHp)
      (by simpa only [dist_comm A H] using hHA) ha
  rw [dist_comm a q]
  exact diag_dist_le_on_segment
    (by simpa only [dist_comm p a] using hap)
    (by simpa only [dist_comm H a] using hah) hq

end MobilityMatters.Survey.Gathering.LimitedCompassDiag
