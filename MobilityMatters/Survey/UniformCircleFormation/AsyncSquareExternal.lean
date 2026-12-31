module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry

@[expose] public section

/-!
# External robots (Mamino2016Square Corollary 3, second and third assertions)

Mamino2016Square §5, Corollary 3. A robot is external when it is not in the interior of its edge of the
square `Q` (body of `Internal` negated). Two external robots are concordant or convergent; three external
robots are pairwise concordant. Bodies of `Concordant`, `Convergent` of `AsyncSquareClasses.lean`.

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square Corollary 3 | `external_two`, `external_three` | PROVED |

In normalized guideline coordinates the only discordant external pair is a robot at or
beyond the negative corner followed by one at or beyond the positive corner of its
own guideline. Their common guide corner is beyond both targets.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareClasses

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry

/-- Half the difference of the projections of `x 1` and `x 3` onto `W x`, i.e. the scale used to normalize coordinates along the guidelines indexed by `0` and `2`. -/
noncomputable def halfA (x : Config 4) : ℝ :=
  (sqDot (x 1) (W x) - sqDot (x 3) (W x)) / 2

/-- Half the difference of the projections of `x 2` and `x 0` onto `quarterTurn (W x)`, i.e. the scale used to normalize coordinates along the guidelines indexed by `1` and `3`. -/
noncomputable def halfB (x : Config 4) : ℝ :=
  (sqDot (x 2) (quarterTurn (W x)) - sqDot (x 0) (quarterTurn (W x))) / 2

/-- For a square labelling `hx : SquareLabelling x`, both normalizing scales are nonzero: `halfA x ≠ 0` and `halfB x ≠ 0`, so division by either scale is legitimate. -/
private theorem halves_ne {x : Config 4} (hx : SquareLabelling x) :
    halfA x ≠ 0 ∧ halfB x ≠ 0 := by
  have ha : sqDot (x 1) (W x) - sqDot (x 3) (W x) ≠ 0 := by
    rw [a13_eq]
    exact hx.2
  exact ⟨div_ne_zero ha two_ne_zero, div_ne_zero (sub_ne_zero.2
    (sub_ne_zero.1 (b02_ne hx)).symm) two_ne_zero⟩

/-- The normalized coordinate of `p` relative to `targetCentre x` along `W x`: the projection of `p - targetCentre x` onto `W x`, divided by `halfA x`. -/
noncomputable def coordA (x : Config 4) (p : P) : ℝ :=
  sqDot (p - targetCentre x) (W x) / halfA x

/-- The normalized coordinate of `p` relative to `targetCentre x` along `quarterTurn (W x)`: the projection of `p - targetCentre x` onto `quarterTurn (W x)`, divided by `halfB x`. -/
noncomputable def coordB (x : Config 4) (p : P) : ℝ :=
  sqDot (p - targetCentre x) (quarterTurn (W x)) / halfB x

/-- The coordinates along successive guidelines are quarter turns of the initial frame. -/
noncomputable def guideCoord (x : Config 4) (p : P) : Fin 4 → ℝ :=
  ![coordA x p, coordB x p, -coordA x p, -coordB x p]

/-- The coordinate of robot `i` on its own guideline: `guideCoord x (x i) i`. -/
noncomputable def robotCoord (x : Config 4) (i : Fin 4) : ℝ :=
  guideCoord x (x i) i

/-- Opposite guidelines have opposite coordinates: the `guideCoord` of `p` at index `i + 2` is the negation of its value at index `i`. -/
private theorem coord_opp (x : Config 4) (p : P) (i : Fin 4) :
    guideCoord x p (i + 2) = -guideCoord x p i := by
  fin_cases i <;> simp [guideCoord, Fin.reduceAdd]

/-- For a square labelling `hx`, the frame coordinates of the robots and vertex targets are fixed: every robot `x i` has coordinate `-1` on the next guideline `i + 1`, every `vertexTarget x i` has coordinate `-1` on `i + 1` and coordinate `0` on `i`. -/
private theorem frame_coords {x : Config 4} (hx : SquareLabelling x) :
    (∀ i, guideCoord x (x i) (i + 1) = -1) ∧
    (∀ i, guideCoord x (vertexTarget x i) (i + 1) = -1) ∧
    (∀ i, guideCoord x (vertexTarget x i) i = 0) := by
  obtain ⟨ha, hb⟩ := halves_ne hx
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots (W_ne hx)
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
  all_goals
    simp [guideCoord, coordA, coordB, Fin.reduceAdd, dot_sub, ← neg_div, ha, hb]
    try first | apply (div_eq_iff ha).2 | apply (div_eq_iff hb).2
    try simp only [halfA, halfB]
    linarith only [c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b]

/-- For a square labelling `hx`, the next robot `x (i + 1)` and its vertex target `vertexTarget x (i + 1)` both have coordinate `1` on guideline `i`. -/
private theorem next_coord {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) :
    guideCoord x (x (i + 1)) i = 1 ∧
    guideCoord x (vertexTarget x (i + 1)) i = 1 := by
  have h : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have hR := (frame_coords hx).1 (i + 1)
  have hT := (frame_coords hx).2.1 (i + 1)
  rw [h, coord_opp] at hR hT
  exact ⟨by linarith, by linarith⟩

/-- For a square labelling `hx`, two points `p` and `q` are equal if their `guideCoord` values agree at both `i` and `i + 1`; these two coordinates separate points. -/
private theorem guideCoord_inj {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) {p q : P}
    (ha : guideCoord x p i = guideCoord x q i)
    (hb : guideCoord x p (i + 1) = guideCoord x q (i + 1)) : p = q := by
  have ha' : coordA x p = coordA x q := by
    fin_cases i <;> simp [guideCoord, Fin.reduceAdd] at ha hb <;> assumption
  have hb' : coordB x p = coordB x q := by
    fin_cases i <;> simp [guideCoord, Fin.reduceAdd] at ha hb <;> assumption
  unfold coordA at ha'
  unfold coordB at hb'
  rw [div_left_inj' (halves_ne hx).1, dot_sub, dot_sub, sub_left_inj] at ha'
  rw [div_left_inj' (halves_ne hx).2, dot_sub, dot_sub, sub_left_inj] at hb'
  exact eq_of_dots (W_ne hx) ha' hb'

/-- The `guideCoord` at index `i` is affine: when `s + t = 1`, the coordinate of the affine combination `s • p + t • q` is `s * guideCoord x p i + t * guideCoord x q i`. -/
private theorem guideCoord_affine (x : Config 4) (p q : P) (i : Fin 4)
    {s t : ℝ} (hst : s + t = 1) :
    guideCoord x (s • p + t • q) i =
      s * guideCoord x p i + t * guideCoord x q i := by
  fin_cases i <;> simp [guideCoord, coordA, coordB, dot_sub, dot_add, dot_smul]
  all_goals
    rw [show t = 1 - s by linarith]
    ring

/-- If `hx : SquareLabelling x`, the indices `i` and `j` are adjacent, `p`, `q` and `r` all share the same coordinate at `j`, and `guideCoord x r i` lies in the segment between the `i`-coordinates of `p` and `q`, then `r` lies in the segment between `p` and `q`. -/
private theorem segment_of_guideCoord {x : Config 4} (hx : SquareLabelling x)
    {p q r : P} {i j : Fin 4} (hij : j = i + 1 ∨ i = j + 1)
    (hp : guideCoord x p j = guideCoord x r j)
    (hq : guideCoord x q j = guideCoord x r j)
    (hr : guideCoord x r i ∈ segment ℝ (guideCoord x p i) (guideCoord x q i)) :
    r ∈ segment ℝ p q := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := hr
  refine ⟨s, t, hs, ht, hst, ?_⟩
  have h_i : guideCoord x (s • p + t • q) i = guideCoord x r i := by
    rw [guideCoord_affine _ _ _ _ hst]
    exact he
  have h_j : guideCoord x (s • p + t • q) j = guideCoord x r j := by
    rw [guideCoord_affine _ _ _ _ hst, hp, hq, ← add_mul, hst, one_mul]
  rcases hij with rfl | rfl
  · exact guideCoord_inj hx i h_i h_j
  · exact guideCoord_inj hx j h_j h_i

private theorem corner_exists {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) :
    ∃ g : P, guideCoord x g i = 1 ∧ guideCoord x g (i + 1) = -1 := by
  let n := sqDot (W x) (W x)
  have hn : n ≠ 0 := (dot_self_pos (W_ne hx)).ne'
  have mk (a b : ℝ) : ∃ g : P, coordA x g = a ∧ coordB x g = b := by
    refine ⟨targetCentre x + (a * halfA x / n) • W x +
      (b * halfB x / n) • quarterTurn (W x), ?_, ?_⟩
    all_goals
      simp only [coordA, coordB, dot_sub, dot_add, dot_smul, dot_qt_self, dot_qt_self',
        dot_qt_qt, mul_zero, add_zero]
      field_simp [(halves_ne hx).1, (halves_ne hx).2, show sqDot (W x) (W x) ≠ 0 from hn]
      ring
  fin_cases i
  · simpa [guideCoord, Fin.reduceAdd] using mk 1 (-1)
  · simpa [guideCoord, Fin.reduceAdd, neg_eq_iff_eq_neg, and_comm] using mk 1 1
  · simpa [guideCoord, Fin.reduceAdd, neg_eq_iff_eq_neg] using mk (-1) 1
  · simpa [guideCoord, Fin.reduceAdd, neg_eq_iff_eq_neg, and_comm] using mk (-1) (-1)

private theorem mem_guide_of_coord {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) (p : P)
    (h : guideCoord x p (i + 1) = guideCoord x (x i) (i + 1)) : p ∈ guide x i := by
  change sqCross (p - x i) (guideDir x i) = 0
  fin_cases i <;>
    simp [guideCoord, coordA, coordB, Fin.reduceAdd, (halves_ne hx).1, (halves_ne hx).2,
      div_left_inj', dot_sub] at h <;>
    simp [sqCross, guideDir_0, guideDir_1, guideDir_2, guideDir_3, dot_qt_left,
      qt_qt, dot_sub] <;> linarith only [h]

private theorem external_sign {x : Config 4} (hx : SquareLabelling x) (i : Fin 4)
    (h : ¬ |sqDot (guideDir x i) (x i - targetCentre x)| <
      |sqDot (guideDir x i) (x (i + 1) - targetCentre x)|) :
    1 ≤ robotCoord x i ∨ robotCoord x i ≤ -1 := by
  have hnext : |guideCoord x (x (i + 1)) i| = 1 := by rw [(next_coord hx i).1, abs_one]
  have hab : ∀ p : P, |guideCoord x p i| =
      |sqDot (guideDir x i) (p - targetCentre x)| /
      (if i = 0 ∨ i = 2 then |halfA x| else |halfB x|) := by
    intro p
    have dot_comm (u v : P) : sqDot u v = sqDot v u := by simp only [dot_eq]; ring
    fin_cases i <;>
      simp [guideCoord, coordA, coordB, guideDir_0, guideDir_1, guideDir_2, guideDir_3,
        abs_div, dot_comm (W x) _, dot_comm (quarterTurn (W x)) _]
  have hd : 0 < (if i = 0 ∨ i = 2 then |halfA x| else |halfB x|) := by
    split_ifs
    · exact abs_pos.2 (halves_ne hx).1
    · exact abs_pos.2 (halves_ne hx).2
  have habs : 1 ≤ |robotCoord x i| := by
    rw [← hnext, robotCoord, hab, hab]
    exact div_le_div_of_nonneg_right (le_of_not_gt h) hd.le
  rwa [le_abs, le_neg] at habs

private theorem frame_det {x : Config 4} (hx : SquareLabelling x) (i : Fin 4)
    (p q r : P) :
    halfA x * halfB x *
      ((guideCoord x q i - guideCoord x p i) *
        (guideCoord x r (i + 1) - guideCoord x p (i + 1)) -
        (guideCoord x q (i + 1) - guideCoord x p (i + 1)) *
          (guideCoord x r i - guideCoord x p i)) =
        sqDot (W x) (W x) * orient p q r := by
  let D (a b c d e f : ℝ) := (c - a) * (f - b) - (d - b) * (e - a)
  change halfA x * halfB x * D _ _ _ _ _ _ = _
  have hD :
      D (guideCoord x p i) (guideCoord x p (i + 1))
        (guideCoord x q i) (guideCoord x q (i + 1))
        (guideCoord x r i) (guideCoord x r (i + 1)) =
      D (coordA x p) (coordB x p) (coordA x q) (coordB x q) (coordA x r) (coordB x r) := by
    fin_cases i <;> simp [guideCoord, Fin.reduceAdd, D] <;> ring
  rw [hD, ← orient_frame]
  simp only [D, coordA, coordB, dot_sub]
  field_simp [(halves_ne hx).1, (halves_ne hx).2]
  ring

private theorem turns_pos {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) :
    0 < (guideCoord x (x (i + 1)) i - guideCoord x (x i) i) *
        (guideCoord x (x (i + 2)) (i + 1) - guideCoord x (x i) (i + 1)) -
        (guideCoord x (x (i + 1)) (i + 1) - guideCoord x (x i) (i + 1)) *
          (guideCoord x (x (i + 2)) i - guideCoord x (x i) i) := by
  have h := frame_det hx i (x i) (x (i + 1)) (x (i + 2))
  have hn := dot_self_pos (W_ne hx)
  obtain ⟨ha, _⟩ := halves_ne hx
  by_cases hp : Pos x
  · have he : halfB x = halfA x := by
      unfold halfA halfB
      linarith only [(rel_pos hp).1]
    have hc : 0 < halfA x * halfB x := by rw [he]; exact mul_self_pos.2 ha
    rw [← mul_pos_iff_of_pos_left hc, h]
    have ho : 0 < orient (x i) (x (i + 1)) (x (i + 2)) := by
      rcases hx.1 with hPos | hNeg
      · exact hPos i
      · exact (not_pos_of_negCyc ⟨hNeg 0, hNeg 1, hNeg 2, hNeg 3⟩ hp).elim
    exact mul_pos hn ho
  · have he : halfB x = -halfA x := by
      unfold halfA halfB
      linarith only [(rel_npos hp).1]
    have hc : halfA x * halfB x < 0 := by
      rw [he, mul_neg]
      exact neg_lt_zero.2 (mul_self_pos.2 ha)
    have ho : orient (x i) (x (i + 1)) (x (i + 2)) < 0 := by
      rcases hx.1 with hPos | hNeg
      · exact (hp (pos_of_posCyc ⟨hPos 0, hPos 1, hPos 2, hPos 3⟩)).elim
      · exact hNeg i
    rw [mul_comm (halfA x * halfB x)] at h
    exact pos_of_mul_neg_left (h.trans_lt (mul_neg_of_pos_of_neg hn ho)) hc.le

private theorem signed_coord {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) :
    sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) =
      (-(halfA x * halfB x) / sqDot (W x) (W x)) * robotCoord x i := by
  have h := frame_det hx i (targetCentre x) (x i) (vertexTarget x i)
  have hzero (j : Fin 4) : guideCoord x (targetCentre x) j = 0 := by
    fin_cases j <;> simp [guideCoord, coordA, coordB]
  rw [hzero, hzero, (frame_coords hx).2.1, (frame_coords hx).2.2] at h
  simp only [sub_zero, mul_zero, mul_neg, mul_one, orient] at h
  rw [robotCoord, div_mul_eq_mul_div, eq_div_iff (dot_self_pos (W_ne hx)).ne']
  linear_combination -h

/-- This corner would be on both pathways. -/
private theorem high_low_adj {x : Config 4} (hx : SquareLabelling x) {i : Fin 4}
    (hi : 1 ≤ robotCoord x i) (hj : robotCoord x (i + 1) ≤ -1) : False := by
  obtain ⟨g, ga, gb⟩ := corner_exists hx i
  have g1 : g ∈ pathway x i := by
    apply segment_of_guideCoord hx (i := i) (j := i + 1) (Or.inl rfl)
    · rw [(frame_coords hx).1, gb]
    · rw [(frame_coords hx).2.1, gb]
    · rw [← robotCoord, (frame_coords hx).2.2, ga, segment_symm,
        segment_eq_Icc (by linarith : 0 ≤ robotCoord x i)]
      exact ⟨zero_le_one, hi⟩
  have g2 : g ∈ pathway x (i + 1) := by
    apply segment_of_guideCoord hx (i := i + 1) (j := i) (Or.inr rfl)
    · rw [(next_coord hx i).1, ga]
    · rw [(next_coord hx i).2, ga]
    · rw [← robotCoord, (frame_coords hx).2.2, gb,
        segment_eq_Icc (by linarith : robotCoord x (i + 1) ≤ 0)]
      exact ⟨hj, by norm_num⟩
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  exact Set.disjoint_left.1 (pathways_disjoint hx hne) g1 g2

/-- The intervening robot is between the corners of its guideline, forcing a nonpositive turn. -/
private theorem high_low_opp {x : Config 4} (hx : SquareLabelling x) {i : Fin 4}
    (hi : 1 ≤ robotCoord x i) (hj : robotCoord x (i + 2) ≤ -1) : False := by
  have hl : -1 < robotCoord x (i + 1) :=
    lt_of_not_ge (high_low_adj hx hi)
  have hr : robotCoord x (i + 1) < 1 := lt_of_not_ge fun h =>
    high_low_adj hx h (by rwa [add_assoc])
  have h := turns_pos hx i
  have hs : guideCoord x (x (i + 2)) (i + 1) = 1 := by
    simpa only [add_assoc, show (1 + 1 : Fin 4) = 2 by rfl] using (next_coord hx (i + 1)).1
  have ht : guideCoord x (x (i + 2)) i = -robotCoord x (i + 2) := by
    rw [robotCoord, coord_opp, neg_neg]
  rw [(next_coord hx i).1, (frame_coords hx).1, hs, ht,
    ← robotCoord, ← robotCoord] at h
  have h1 := mul_nonpos_of_nonpos_of_nonneg (show 1 - robotCoord x i ≤ 0 by linarith)
    (show 0 ≤ 1 - robotCoord x (i + 1) by linarith)
  have h2 := mul_nonneg
    (show -(robotCoord x (i + 2)) - 1 ≥ 0 by linarith)
    (show 0 ≤ robotCoord x (i + 1) + 1 by linarith)
  nlinarith only [h, h1, h2]

private theorem high_low_order {x : Config 4} (hx : SquareLabelling x) {i j : Fin 4}
    (hi : 1 ≤ robotCoord x i) (hj : robotCoord x j ≤ -1) : i = j + 1 := by
  have cases : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by decide
  rcases cases i j with rfl | rfl | rfl | h
  · linarith
  · exact (high_low_adj hx hi hj).elim
  · exact (high_low_opp hx hi hj).elim
  · exact h

private theorem low_high_converges {x : Config 4} (hx : SquareLabelling x) {i : Fin 4}
    (hi : robotCoord x i ≤ -1) (hj : 1 ≤ robotCoord x (i + 1)) :
    ∃ g ∈ guide x i ∩ guide x (i + 1),
      vertexTarget x i ∈ segment ℝ (x i) g ∧
      vertexTarget x (i + 1) ∈ segment ℝ (x (i + 1)) g := by
  obtain ⟨g, ga, gb⟩ := corner_exists hx i
  have gf : guideCoord x g (i + 1 + 1) = -1 := by
    rw [add_assoc, show (1 + 1 : Fin 4) = 2 by rfl, coord_opp, ga]
  refine ⟨g, ⟨mem_guide_of_coord hx i g (gb.trans ((frame_coords hx).1 i).symm),
    mem_guide_of_coord hx (i + 1) g (gf.trans ((frame_coords hx).1 (i + 1)).symm)⟩, ?_, ?_⟩
  · apply segment_of_guideCoord hx (i := i) (j := i + 1) (Or.inl rfl)
    · rw [(frame_coords hx).1, (frame_coords hx).2.1]
    · rw [gb, (frame_coords hx).2.1]
    · rw [← robotCoord, ga, (frame_coords hx).2.2,
        segment_eq_Icc (by linarith : robotCoord x i ≤ 1)]
      exact ⟨by linarith, zero_le_one⟩
  · apply segment_of_guideCoord hx (i := i + 1) (j := i) (Or.inr rfl)
    · rw [(next_coord hx i).1, (next_coord hx i).2]
    · rw [ga, (next_coord hx i).2]
    · rw [← robotCoord, gb, (frame_coords hx).2.2, segment_symm,
        segment_eq_Icc (by linarith : -1 ≤ robotCoord x (i + 1))]
      exact ⟨by norm_num, by linarith⟩

private theorem external_pair_sign {x : Config 4} (hx : SquareLabelling x) {i j : Fin 4}
    (hi : 1 ≤ robotCoord x i ∨ robotCoord x i ≤ -1)
    (hj : 1 ≤ robotCoord x j ∨ robotCoord x j ≤ -1) :
    0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) *
        sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) ∨
      (1 ≤ robotCoord x i ∧ robotCoord x j ≤ -1) ∨
      (robotCoord x i ≤ -1 ∧ 1 ≤ robotCoord x j) := by
  rw [signed_coord hx i, signed_coord hx j, mul_mul_mul_comm]
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Or.inl (mul_nonneg (mul_self_nonneg _) (mul_nonneg (by linarith) (by linarith)))
  · exact Or.inr (Or.inl ⟨hi, hj⟩)
  · exact Or.inr (Or.inr ⟨hi, hj⟩)
  · exact Or.inl (mul_nonneg (mul_self_nonneg _)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))

private theorem external_pair_with_third {x : Config 4} (hx : SquareLabelling x) {i j k : Fin 4}
    (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 1 ≤ robotCoord x i ∨ robotCoord x i ≤ -1)
    (hj : 1 ≤ robotCoord x j ∨ robotCoord x j ≤ -1)
    (hk : 1 ≤ robotCoord x k ∨ robotCoord x k ≤ -1) :
    0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) *
        sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) := by
  rcases external_pair_sign hx hi hj with hc | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact hc
  · have h := high_low_order hx hi hj
    rcases hk with hk | hk
    · exact (hik (h.trans (high_low_order hx hk hj).symm)).elim
    · exact (hjk (add_right_cancel (h.symm.trans (high_low_order hx hi hk)))).elim
  · have h := high_low_order hx hj hi
    rcases hk with hk | hk
    · exact (hjk (h.trans (high_low_order hx hk hi).symm)).elim
    · exact (hik (add_right_cancel (h.symm.trans (high_low_order hx hj hk)))).elim

/-- Corollary 3 for two external robots `i`, `j` of a square labelling `x` (each is not strictly nearer its own guideline than the next robot is). Either the signed turns of their targets about the target centre have a nonnegative product (concordant), or the product is nonpositive and the two guidelines meet at a corner `g` beyond both targets (convergent). Used in `AsyncSquareClasses.lean`. -/
theorem external_two {x : Config 4} (hx : SquareLabelling x) {i j : Fin 4}
    (hi : ¬ |sqDot (guideDir x i) (x i - targetCentre x)| < |sqDot (guideDir x i) (x (i + 1) - targetCentre x)|)
    (hj : ¬ |sqDot (guideDir x j) (x j - targetCentre x)| < |sqDot (guideDir x j) (x (j + 1) - targetCentre x)|) :
    0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) * sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) ∨ (sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) * sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) ≤ 0 ∧ (∃ g ∈ guide x i ∩ guide x j, vertexTarget x i ∈ segment ℝ (x i) g ∧ vertexTarget x j ∈ segment ℝ (x j) g)) := by
  by_cases hc : 0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) *
      sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x)
  · exact Or.inl hc
  refine Or.inr ⟨(le_of_not_ge hc), ?_⟩
  rcases external_pair_sign hx (external_sign hx i hi) (external_sign hx j hj) with h | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact (hc h).elim
  · have he := high_low_order hx hi hj
    subst i
    obtain ⟨g, hg, hj, hi⟩ := low_high_converges hx hj hi
    exact ⟨g, ⟨hg.2, hg.1⟩, hi, hj⟩
  · have he := high_low_order hx hj hi
    subst j
    exact low_high_converges hx hi hj

/-- Corollary 3 for three pairwise distinct external robots of a square labelling: every pair has a nonnegative product of signed target turns about the target centre (pairwise concordant). Used in `AsyncSquareClasses.lean`. -/
theorem external_three {x : Config 4} (hx : SquareLabelling x) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ¬ |sqDot (guideDir x i) (x i - targetCentre x)| < |sqDot (guideDir x i) (x (i + 1) - targetCentre x)|)
    (hj : ¬ |sqDot (guideDir x j) (x j - targetCentre x)| < |sqDot (guideDir x j) (x (j + 1) - targetCentre x)|)
    (hk : ¬ |sqDot (guideDir x k) (x k - targetCentre x)| < |sqDot (guideDir x k) (x (k + 1) - targetCentre x)|) :
    0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) * sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) ∧ 0 ≤ sqCross (x i - targetCentre x) (vertexTarget x i - targetCentre x) * sqCross (x k - targetCentre x) (vertexTarget x k - targetCentre x) ∧ 0 ≤ sqCross (x j - targetCentre x) (vertexTarget x j - targetCentre x) * sqCross (x k - targetCentre x) (vertexTarget x k - targetCentre x) := by
  have hi := external_sign hx i hi
  have hj := external_sign hx j hj
  have hk := external_sign hx k hk
  exact ⟨external_pair_with_third hx hik hjk hi hj hk,
    external_pair_with_third hx hij hjk.symm hi hk hj,
    external_pair_with_third hx hij.symm hik.symm hj hk hi⟩

end MobilityMatters.Survey.UniformCircleFormation.SquareClasses
