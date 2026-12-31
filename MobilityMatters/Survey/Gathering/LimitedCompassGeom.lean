module

public import MobilityMatters.Survey.Gathering.LimitedCompassProgram

@[expose] public section

/-!
# Elementary properties of the destination `flDest` ([Flocchini2005Limited] Lemmas 4.1, 4.5, 4.6)

Hub task #914 split, piece B.  Pure geometry of `LimitedCompassProgram.flDest` (V = 1): every
move has length at most 1 (Lemma 4.1), so the non-rigid stop with minimum step 1 is the
destination itself; no move goes left; no move passes the axis of a robot seen to the right
(Lemma 4.5); a move that stays on the own axis does not pass a robot seen below (Lemma 4.6); the
destination depends only on the points within distance 1; a robot that sees nobody else stays.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassGeom
open MobilityMatters MobilityMatters.Plane MobilityMatters.Survey.Gathering.LimitedCompassProgram

private theorem geom_distance_formula (p q : P) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  have h : dist p q = Real.sqrt
      (Finset.sum Finset.univ (fun i : Fin 2 => dist (p i) (q i) ^ 2)) := by
    first
    | exact EuclideanSpace.dist_eq p q
    | exact PiLp.dist_eq_of_L2 p q
    | exact?
  simpa only [Fin.sum_univ_two, Real.dist_eq, sq_abs] using h

private theorem geom_square_le_one {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : a ^ 2 ≤ 1 := by
  simpa only [one_pow] using (pow_le_pow_left₀ h₀ h₁ 2)

private theorem geom_unit_coordinates (p q : P) (hd : dist p q ≤ 1) :
    q 0 - p 0 ≤ 1 ∧ p 1 - q 1 ≤ 1 := by
  have hs := geom_square_le_one dist_nonneg hd
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [geom_distance_formula]
    exact Real.sq_sqrt (by positivity)
  rw [hsq] at hs
  constructor
  · by_contra! h
    nlinarith only [hs, h, sq_nonneg (p 1 - q 1), sq_nonneg (q 0 - p 0 - 1)]
  · by_contra! h
    nlinarith only [hs, h, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1 - 1)]

private theorem geom_distance_le_one (p q : P)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 1) : dist p q ≤ 1 := by
  rw [geom_distance_formula]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

private theorem geom_right_mem {p x : P} {S : Finset P} :
    x ∈ rightPts p S ↔ (x ∈ S ∧ dist x p ≤ 1) ∧ p 0 < x 0 := by
  simp only [rightPts, nearPts, Finset.mem_filter]

private theorem geom_below_mem {p x : P} {S : Finset P} :
    x ∈ belowPts p S ↔ (x ∈ S ∧ dist x p ≤ 1) ∧ (x 0 = p 0 ∧ x 1 < p 1) := by
  simp only [belowPts, nearPts, Finset.mem_filter]

noncomputable abbrev geomRightAxis (p : P) (S : Finset P)
    (hr : (rightPts p S).Nonempty) : ℝ :=
  (rightPts p S).inf' hr (fun x => x 0)

noncomputable abbrev geomDiagonalStep (p : P) (S : Finset P)
    (hr : (rightPts p S).Nonempty) : ℝ :=
  min (geomRightAxis p S hr - p 0) (Real.sqrt 3 / 2)

private theorem geom_right_axis_gt (p : P) (S : Finset P) (hr : (rightPts p S).Nonempty) :
    p 0 < geomRightAxis p S hr := by
  change p 0 < (rightPts p S).inf' hr (fun x => x 0)
  have h : ∀ x ∈ rightPts p S, p 0 < x 0 := fun _ hx => (geom_right_mem.mp hx).2
  first
  | rw [Finset.lt_inf'_iff]
    exact h
  | exact Finset.lt_inf' _ _ h
  | have he : ∃ x ∈ rightPts p S, (rightPts p S).inf' hr (fun y => y 0) = x 0 := by
      exact?
    obtain ⟨x, hx, heq⟩ := he
    rw [heq]
    exact h x hx

private theorem geom_right_axis_le {p x : P} {S : Finset P} (hr : (rightPts p S).Nonempty)
    (hx : x ∈ rightPts p S) : geomRightAxis p S hr ≤ x 0 := by
  apply Finset.inf'_le <;> assumption

private theorem geom_diagonal_step_pos (p : P) (S : Finset P) (hr : (rightPts p S).Nonempty) :
    0 < geomDiagonalStep p S hr :=
  lt_min_iff.mpr ⟨sub_pos.mpr (geom_right_axis_gt p S hr), by positivity⟩

private theorem geom_horizontal_dist (p : P) (S : Finset P) (hr : (rightPts p S).Nonempty) :
    dist p !₂[geomRightAxis p S hr, p 1] ≤ 1 := by
  obtain ⟨x, hx⟩ := (show ∃ x, x ∈ rightPts p S from hr)
  have hd := (geom_right_mem.mp hx).1.2
  have hdist : dist p x ≤ 1 := by rwa [dist_comm]
  have hcoord := (geom_unit_coordinates p x hdist).1
  have haxis := geom_right_axis_le hr hx
  have h₀ : 0 ≤ geomRightAxis p S hr - p 0 := sub_nonneg.mpr (geom_right_axis_gt p S hr).le
  have h₁ : geomRightAxis p S hr - p 0 ≤ 1 := by linarith only [hcoord, haxis]
  apply geom_distance_le_one
  change (p 0 - geomRightAxis p S hr) ^ 2 + (p 1 - p 1) ^ 2 ≤ 1
  nlinarith only [geom_square_le_one h₀ h₁]

private theorem geom_vertical_dist (p : P) (S : Finset P) (hb : (belowPts p S).Nonempty) :
    dist p !₂[p 0, (belowPts p S).sup' hb (fun x => x 1)] ≤ 1 := by
  obtain ⟨x, hx⟩ := (show ∃ x, x ∈ belowPts p S from hb)
  have hd := (geom_below_mem.mp hx).1.2
  have hdist : dist p x ≤ 1 := by rwa [dist_comm]
  have hcoord := (geom_unit_coordinates p x hdist).2
  have hsup : x 1 ≤ (belowPts p S).sup' hb (fun y => y 1) :=
    Finset.le_sup' (fun y : P => y 1) hx
  have hu : (belowPts p S).sup' hb (fun y => y 1) ≤ p 1 := by
    apply Finset.sup'_le
    intro y hy
    exact (geom_below_mem.mp hy).2.2.le
  have h₀ : 0 ≤ p 1 - (belowPts p S).sup' hb (fun y => y 1) := sub_nonneg.mpr hu
  have h₁ : p 1 - (belowPts p S).sup' hb (fun y => y 1) ≤ 1 := by
    linarith only [hcoord, hsup]
  apply geom_distance_le_one
  change (p 0 - p 0) ^ 2 + (p 1 - (belowPts p S).sup' hb (fun y => y 1)) ^ 2 ≤ 1
  nlinarith only [geom_square_le_one h₀ h₁]

private theorem geom_diagonal_dist (p : P) (e : ℝ) (he : 0 ≤ e)
    (hle : e ≤ Real.sqrt 3 / 2) :
    dist p !₂[p 0 + e, p 1 + Real.sqrt (1 - e ^ 2) - 1] ≤ 1 := by
  have hcap : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  have he₂ := pow_le_pow_left₀ he hle 2
  rw [hcap] at he₂
  have hs : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - e ^ 2) := by
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
      _ ≤ Real.sqrt (1 - e ^ 2) := Real.sqrt_le_sqrt (by linarith)
  apply geom_distance_le_one
  change (p 0 - (p 0 + e)) ^ 2 + (p 1 - (p 1 + Real.sqrt (1 - e ^ 2) - 1)) ^ 2 ≤ 1
  nlinarith only [hs, hhalf]

/-- **Lemma 4.1 of [Flocchini2005Limited]** (V = 1): every destination computed by the
algorithm lies within distance 1 of the robot, `dist p (flDest p S) ≤ 1`.  By cases on the
branches of `flDest`: staying put has length 0; the horizontal move to the nearest axis on the
right, the vertical move to the nearest robot below and the diagonal move (step at most `√3/2`)
each stay in the closed unit disc around `p`.  Used by `stopPoint_flDest`. -/
theorem dist_flDest_le (p : P) (S : Finset P) : dist p (flDest p S) ≤ 1 := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · simp [flDest, he]
  by_cases hr : (rightPts p S).Nonempty
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_pos hr, if_pos hb]
      exact geom_diagonal_dist p (geomDiagonalStep p S hr)
        (geom_diagonal_step_pos p S hr).le (min_le_right _ _)
    · rw [flDest, if_neg he, dif_pos hr, if_neg hb]
      exact geom_horizontal_dist p S hr
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_neg hr, dif_pos hb]
      exact geom_vertical_dist p S hb
    · simp [flDest, he, hr, hb]

/-- With minimum step `δ = 1` the non-rigid stop of a move towards `flDest p S` is the
destination itself, for every adversary fraction `τ`.  Since the move has length at most 1
(`dist_flDest_le`), the robot either reaches the destination or travels exactly the full
distance 1 to it, so the adversary cannot stop it early. -/
theorem stopPoint_flDest (p : P) (S : Finset P) (τ : ℝ) :
    stopPoint p (flDest p S) τ 1 = flDest p S := by
  have hd := dist_flDest_le p S
  generalize flDest p S = q at hd ⊢
  by_cases ht : 1 ≤ τ
  · simp [stopPoint, ht]
  have hstep : ¬ (0 ≤ τ ∧ (1 : ℝ) ≤ τ * dist p q) := by
    rintro ⟨hτ, h⟩
    have hmul : τ * dist p q ≤ τ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hτ
    exact ht (h.trans hmul)
  by_cases hfull : (1 : ℝ) ≤ dist p q
  · have hdist : dist p q = 1 := le_antisymm hd hfull
    have hstop : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ dist p q := ⟨by norm_num, hfull⟩
    simp only [stopPoint, if_neg ht, dif_neg ht, if_neg hstep, dif_neg hstep,
      if_pos hstop, dif_pos hstop]
    simp only [hdist, div_one, one_smul] <;> abel
  · have hstop : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ dist p q) := fun h => hfull h.2
    simp only [stopPoint, if_neg ht, dif_neg ht, if_neg hstep, dif_neg hstep,
      if_neg hstop, dif_neg hstop]

/-- No move goes left: the abscissa of the destination is at least the robot's own,
`p 0 ≤ flDest p S 0`.  Staying and the vertical move keep the abscissa; the horizontal and
diagonal moves increase it (the nearest right axis is strictly to the right and the diagonal step
is positive). -/
theorem flDest_x_ge (p : P) (S : Finset P) : p 0 ≤ flDest p S 0 := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · simp [flDest, he]
  by_cases hr : (rightPts p S).Nonempty
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_pos hr, if_pos hb]
      change p 0 ≤ p 0 + geomDiagonalStep p S hr
      exact le_add_of_nonneg_right (geom_diagonal_step_pos p S hr).le
    · rw [flDest, if_neg he, dif_pos hr, if_neg hb]
      exact (geom_right_axis_gt p S hr).le
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_neg hr, dif_pos hb] <;> exact le_rfl
    · simp [flDest, he, hr, hb]

/-- **Lemma 4.5 of [Flocchini2005Limited]**: a move never passes the axis of a robot seen to
the right.  If `x ∈ S` is within distance 1 of `p` and strictly right of it, then
`flDest p S 0 ≤ x 0`: the horizontal move stops on the nearest right axis, which is at most
`x 0`, and the diagonal step is at most the gap to that axis. -/
theorem flDest_x_le_right (p : P) (S : Finset P) (x : P) (hx : x ∈ S) (hd : dist x p ≤ 1)
    (hr : p 0 < x 0) : flDest p S 0 ≤ x 0 := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · simpa only [flDest, if_pos he] using hr.le
  have hm : x ∈ rightPts p S := geom_right_mem.mpr ⟨⟨hx, hd⟩, hr⟩
  have hR : (rightPts p S).Nonempty := ⟨x, hm⟩
  have haxis := geom_right_axis_le hR hm
  by_cases hb : (belowPts p S).Nonempty
  · rw [flDest, if_neg he, dif_pos hR, if_pos hb]
    change p 0 + geomDiagonalStep p S hR ≤ x 0
    have hstep : geomDiagonalStep p S hR ≤ geomRightAxis p S hR - p 0 := min_le_left _ _
    linarith only [haxis, hstep]
  · rw [flDest, if_neg he, dif_pos hR, if_neg hb]
    exact haxis

/-- **Lemma 4.6 of [Flocchini2005Limited]**: a move that stays on the robot's own axis
(`flDest p S 0 = p 0`) does not pass a robot seen below.  If `x ∈ S` is within distance 1 of
`p`, on its axis and strictly below, then `x 1 ≤ flDest p S 1`.  The hypothesis on the
abscissa rules out the diagonal move (its step is positive); the vertical move goes to the
highest robot below, which is at least as high as `x`. -/
theorem flDest_y_ge_below (p : P) (S : Finset P) (x : P) (hx : x ∈ S) (hd : dist x p ≤ 1)
    (hx0 : x 0 = p 0) (hx1 : x 1 < p 1) (hax : flDest p S 0 = p 0) : x 1 ≤ flDest p S 1 := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · simpa only [flDest, if_pos he] using hx1.le
  have hm : x ∈ belowPts p S := geom_below_mem.mpr ⟨⟨hx, hd⟩, hx0, hx1⟩
  have hb : (belowPts p S).Nonempty := ⟨x, hm⟩
  by_cases hr : (rightPts p S).Nonempty
  · rw [flDest, if_neg he, dif_pos hr, if_pos hb] at hax
    change p 0 + geomDiagonalStep p S hr = p 0 at hax
    linarith only [hax, geom_diagonal_step_pos p S hr]
  · rw [flDest, if_neg he, dif_neg hr, dif_pos hb]
    exact Finset.le_sup' (fun y : P => y 1) hm

/-- Locality of the destination: `flDest p S` depends only on the points of `S` within
distance 1 of `p`.  If `S` and `S'` agree on the closed unit disc around `p`, their circles of
visibility `nearPts` coincide, hence so do all regions and the destination. -/
theorem flDest_far (p : P) (S S' : Finset P)
    (h : ∀ x, dist x p ≤ 1 → (x ∈ S ↔ x ∈ S')) : flDest p S = flDest p S' := by
  have hn : nearPts p S = nearPts p S' := by
    apply Finset.ext
    intro x
    simp only [nearPts, Finset.mem_filter]
    exact ⟨fun ⟨hx, hd⟩ => ⟨(h x hd).mp hx, hd⟩,
      fun ⟨hx, hd⟩ => ⟨(h x hd).mpr hx, hd⟩⟩
  unfold flDest leftPts rightPts belowPts abovePts
  rw [hn]

/-- A robot that sees nobody else stays: if every point of `S` within distance 1 of `p` is
`p` itself, then all four regions (left, right, below, above) are empty and
`flDest p S = p`. -/
theorem flDest_alone (p : P) (S : Finset P) (h : ∀ x ∈ S, dist x p ≤ 1 → x = p) :
    flDest p S = p := by
  have emptyFilter (A : P → Prop) [DecidablePred A] (hp : ¬ A p) :
      ¬ ((nearPts p S).filter A).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [nearPts, Finset.mem_filter] at hx
    obtain ⟨⟨hm, hd⟩, ha⟩ := hx
    rw [h x hm hd] at ha
    exact hp ha
  have hl : ¬ (leftPts p S).Nonempty :=
    emptyFilter (fun x => x 0 < p 0) (lt_irrefl _)
  have hr : ¬ (rightPts p S).Nonempty :=
    emptyFilter (fun x => p 0 < x 0) (lt_irrefl _)
  have hb : ¬ (belowPts p S).Nonempty :=
    emptyFilter (fun x => x 0 = p 0 ∧ x 1 < p 1) (fun hx => lt_irrefl _ hx.2)
  have ha : ¬ (abovePts p S).Nonempty :=
    emptyFilter (fun x => x 0 = p 0 ∧ p 1 < x 1) (fun hx => lt_irrefl _ hx.2)
  simp [flDest, hl, hr, hb, ha]

end MobilityMatters.Survey.Gathering.LimitedCompassGeom
