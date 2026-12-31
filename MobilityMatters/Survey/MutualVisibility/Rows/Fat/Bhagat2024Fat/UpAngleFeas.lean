module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a positive lean for touching dodgers (#4037)

Feasibility file for the repair of deviation (ix) of `Program` (decision 400).  Nothing in the
program is changed here: `upAngle'` / `upDest'` are the **candidate** replacements.

**Defect.** `Program.upAngle` is `θ/4`, `θ` the least depression of a robot of `awayLowS`; one robot
level with the mover makes it `0` (`upAngle_eq_zero_of_level`), and two touching dodgers on the two
sides of the centre then move in parallel at distance exactly `2` (`ownscratch/lane1/witness_3815b`).

**Candidate.** A robot strictly below the mover keeps its bound `θ`; a level robot at distance `d`
gets the bound `arccos (2/d)`, the largest lean with `d cos α ≥ 2`.  The angle is a quarter of the
least bound, `15°` when `awayLowS` is empty.  Without a level robot on the lean side it *is*
`upAngle` (`upAngle'_eq_upAngle`), and it always lies in `[0, π/8]` (`upAngle'_mem`).

| source / item of #4037 | Lean name | status |
|---|---|---|
| candidate angle and move | `lowGap`, `upAngle'`, `upDest'` | DEFINED |
| old angle is `0` with a level robot; new = old without one | `upAngle_eq_zero_of_level`, `upAngle'_eq_upAngle` | PROVED |
| (a) the angle is `0` exactly when a level robot touches the mover on the lean side | `upAngle'_eq_zero_iff`, `upDest'_lean_pos` | PROVED |
| (a) in that case no positive lean is free of collision | `no_positive_lean` | PROVED |
| (a) radius: `DodgeSel` gives `rad ≥ 5` (from its `FreeS` clause), so no radius hypothesis remains in the dodge results | `rad_of_dodgeSel` | PROVED |
| (a) dodge: `0` only within `2` of the pivot's vertical, so the lean is positive whenever a touching robot is at or across the centre line: no exclusion needed in `DodgeSel` | `dodge_zero`, `dodge_lean_pos` | PROVED |
| (a) mixed pair: an aligner and a level dodger in its view are on different sides of `g`, or the aligner is at `g` (deviation (xv)) | `AlignSelDesign.align_dodge_apart` | PROVED there |
| (a) dodge: two level robots of one half window are not both selected | `dodge_no_pair_same_side` | PROVED |
| (a) alignment: two level robots at most `2` apart are never both selected: no exclusion needed in `AlignSel`, with either angle | `align_no_level_pair` | PROVED (CONDITIONAL: `rad > 2`, not derived from `AlignSel`; `FreeS` on the target side, as the guard of `interRule` asks) |
| (a) alignment from `g`: the lean is positive | `align_centre_lean_pos` | PROVED (CONDITIONAL: `rad > 2`, `T = alignSide p O` with `FreeS`) |
| (b) the leg stays at distance `> 2` from every seen robot at or below the mover, after its start | `upDest'_clear` | PROVED |
| (b) the same for an unseen point at distance `≥ 13/6`, at or below the mover | `upDest'_clear_far` | PROVED |
| (b) clause (h) of the dodge Look, with the new disjunct "the whole leg is at distance `> 2`" | `upDest'_clause`, `upDest'_clause_far` | PROVED |
| (b) the 12 Dec views of #3464/#3465 | `W3464.clear`, `W3464.lean_pos` | PROVED |
| (c) two touching dodgers across the centre line separate strictly | `legs_diverge`, `cross_pair_diverges` | PROVED |
| (c) the views of witness W3815b | `W3815b.legs_separate` | PROVED |
| (d) translation and reflection | `upAngle'_tr`, `upDest'_tr`, `upAngle'_flip`, `upDest'_flip` | PROVED |
| range used by the safety files: rise `h`, sideways shift in `[0, 5/4)` for `h = 3` | `upDest'_y`, `upDest'_shift` | PROVED |

**Source.** [Bhagat2024Fat] p. 87 (inclined direction) takes `R_i` over all visible robots of the half
plane, pivots included; `upAngle'` keeps the restriction to robots at or below the mover
(deviation (ix)) and is therefore still a deviation from the source, but never gives a zero angle
to a pair that moves at the same time.

**Proposed use (decision of the coordinator).** `interRule` takes `upDest'` in the dodge branch only and
keeps `upDest` in the alignment branch: by `align_no_level_pair` two touching level robots are never
selected together by `AlignSel` (with free space on the target side, which the guard of `interRule`
asks), so the zero angle of the alignment move is harmless there and the
accepted alignment clause (`ArrangedInv.LookPart`) is untouched.  The dodge clause (h) gets a fifth
disjunct, `∀ z ∈ segment ℝ p (upDest' …), 2 < dist z q`, because every positive lean turns towards a
level robot of the lean side.

**Pairs of views.** The pair results (`cross_pair_diverges`, `align_no_level_pair`)
take the two views as given: each partner's position is the one in the other's view, and the views place
the pivots alike.  A partner that moved between the two Looks (a stale snapshot) is the business of the
invariant files, not of the angle.

**Not formalised here.** That the legs of *other moving* robots and of robots above the mover are
avoided is the business of the invariant files; they use only `upDest'_y` and `upDest'_shift`.
The views of the witnesses are the explicit sets of the notes; visibility is not recomputed.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.UpAngleFeas

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

noncomputable section

/-! The candidate `lowGap`, `upAngle'`, `upDest'` is in `Program` since the 20:5x ruling (deviation (ix′)). -/

/-! ## Plane facts -/

/-- The coordinate `0` of the plane point `!₂[x, y]` is `x`. -/
theorem v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp
/-- The coordinate `1` of the plane point `!₂[x, y]` is `y`. -/
theorem v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

/-- The squared distance between `x` and `y` is the sum of the squares of the differences of their two coordinates. -/
theorem dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- If the sum of the squared coordinate differences of `x` and `y` exceeds `4`, then `x` and `y` are strictly more than `2` apart. -/
theorem two_lt {x y : P} (h : 4 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) : 2 < dist x y := by
  rw [← dsq] at h
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- If `x` and `y` are at distance at least `2`, then the sum of the squares of their coordinate differences is at least `4`. -/
theorem four_le {x y : P} (h : 2 ≤ dist x y) : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [← dsq]; nlinarith

/-- A real number `T` equal to `1` or to `-1` squares to `1`. -/
theorem pm_sq {T : ℝ} (hT : T = 1 ∨ T = -1) : T * T = 1 := by
  rcases hT with rfl | rfl <;> norm_num

/-- If `sgn a` is nonzero, it is `1` or `-1`, and it has the same sign as `a`, so `sgn a * a` is strictly positive. -/
theorem sgn_cases {a : ℝ} (h : sgn a ≠ 0) : (sgn a = 1 ∨ sgn a = -1) ∧ 0 < sgn a * a := by
  unfold sgn at *
  split_ifs at * with h1 h2
  · exact ⟨Or.inl rfl, by linarith⟩
  · exact ⟨Or.inr rfl, by linarith⟩
  · exact absurd rfl h

/-- The sign `sgn a` is nonzero whenever `a` itself is nonzero. -/
theorem sgn_ne {a : ℝ} (h : a ≠ 0) : sgn a ≠ 0 := by
  unfold sgn
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h1]; norm_num
  · rw [ite_eq_left h1]; norm_num

/-- For a side `s` equal to `1` or `-1`, the `x`-coordinate `pivX O s` of the pivot of that side is the centre `cx O` shifted by `s * rad O`. -/
theorem pivX_eq (O : Finset (P × Col)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pivX O s = cx O + s * rad O := by
  rcases hs with rfl | rfl <;> unfold pivX cx rad <;> norm_num <;> ring

/-- A leg that does not turn towards a point at distance at least `2` leaves it. -/
theorem leg_dot {r s c u v : ℝ} (hr : 0 < r) (hsc : s ^ 2 + c ^ 2 = 1) (hd : 4 ≤ u ^ 2 + v ^ 2)
    (h : u * s + v * c ≤ 0) : 4 < (r * s - u) ^ 2 + (r * c - v) ^ 2 := by
  have e : (r * s - u) ^ 2 + (r * c - v) ^ 2 =
      r ^ 2 * (s ^ 2 + c ^ 2) - 2 * (r * (u * s + v * c)) + (u ^ 2 + v ^ 2) := by ring
  rw [e, hsc]
  have h1 : r * (u * s + v * c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h
  have h2 : 0 < r ^ 2 := by positivity
  linarith

/-- A line at distance more than `2` from a point: every point of it is. -/
theorem leg_cross {s c u v : ℝ} (r : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (h : 2 < u * c - v * s) :
    4 < (r * s - u) ^ 2 + (r * c - v) ^ 2 := by
  have e : (r * s - u) ^ 2 + (r * c - v) ^ 2 =
      ((r * s - u) * s + (r * c - v) * c) ^ 2 + (u * c - v * s) ^ 2 := by
    linear_combination (-((r * s - u) ^ 2 + (r * c - v) ^ 2)) * hsc
  rw [e]
  nlinarith [sq_nonneg ((r * s - u) * s + (r * c - v) * c)]

/-! ## The bounds and the angle -/

/-- The lean bound `lowGap p x` that a robot `x` at or below `p` puts on the lean towards it is nonnegative, in both branches of its definition. -/
theorem lowGap_nonneg (p x : P) : 0 ≤ lowGap p x := by
  unfold lowGap; split_ifs <;> exact Real.arccos_nonneg _

/-- The lean bound `lowGap p x` that a robot `x` at or below `p` puts on the lean towards it is at most `π / 2`, in both branches of its definition. -/
theorem lowGap_le (p x : P) : lowGap p x ≤ Real.pi / 2 := by
  unfold lowGap
  split_ifs
  · exact Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
  · exact Real.arccos_le_pi_div_two.2 (by positivity)

/-- If `x` is strictly below `p` in the second coordinate, then the slope `(x 1 - p 1) / dist x p` is strictly negative: the numerator is negative and the distance is positive, as `x ≠ p`. -/
theorem slope_neg {p x : P} (h : x 1 < p 1) : (x 1 - p 1) / dist x p < 0 := by
  have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ h
  exact div_neg_of_neg_of_pos (by linarith) (dist_pos.2 hne)

/-- If `x` is at or below `p` in the second coordinate (`h`), then the slope `(x 1 - p 1) / dist x p`
of `x` relative to `p` is nonpositive: the numerator is nonpositive and the distance is nonnegative. -/
theorem slope_nonpos {p x : P} (h : x 1 ≤ p 1) : (x 1 - p 1) / dist x p ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg

/-- The lean bound `lowGap p x` is strictly positive when `x` is strictly below `p` (`x 1 < p 1`)
or at distance strictly more than `2` from `p` (`2 < dist x p`): in the first case the depression
branch has a negative slope, and in the second the level branch has `2 / dist x p < 1`. -/
theorem lowGap_pos {p x : P} (h : x 1 < p 1 ∨ 2 < dist x p) : 0 < lowGap p x := by
  unfold lowGap
  split_ifs with h1
  · rw [Real.arccos_pos, Real.sqrt_lt' one_pos]
    have := slope_neg h1
    nlinarith
  · have h2 := h.resolve_left h1
    rw [Real.arccos_pos, div_lt_one (by linarith)]
    exact h2

/-- If `x` is distinct from `p` (`hne`), level with `p` (`h1`), and at distance at most `2` from `p`
(`h2`), then the lean bound `lowGap p x` is `0`: the level branch gives `arccos (2 / dist x p)`
with `2 / dist x p ≥ 1`. -/
theorem lowGap_zero {p x : P} (hne : x ≠ p) (h1 : x 1 = p 1) (h2 : dist x p ≤ 2) :
    lowGap p x = 0 := by
  unfold lowGap
  rw [ite_eq_right (by rw [h1]; exact lt_irrefl _), Real.arccos_eq_zero, le_div_iff₀ (dist_pos.2 hne)]
  linarith

/-- Membership in `awayLowS p O κ` unfolds to the four local conditions: `x ∈ O`, `x.1 ≠ p`,
`κ * (x.1 0 - p 0) ≤ 0` (the robot is away from the side `κ`, or on `p`'s vertical), and
`x.1 1 ≤ p 1` (the robot is at or below `p`). -/
theorem mem_low {p : P} {O : Finset (P × Col)} {κ : ℝ} {x : P × Col} :
    x ∈ awayLowS p O κ ↔ x ∈ O ∧ x.1 ≠ p ∧ κ * (x.1 0 - p 0) ≤ 0 ∧ x.1 1 ≤ p 1 := by
  unfold awayLowS awayS oth
  simp only [Finset.mem_filter, and_assoc]

/-- The candidate angle `upAngle' p O κ` lies in `[0, π / 8]`: a quarter of a `lowGap` bound, which
is at most `π / 2`, or `π / 12` when `awayLowS p O κ` is empty. -/
theorem upAngle'_mem (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle' p O κ ∧ upAngle' p O κ ≤ Real.pi / 8 := by
  have hpi := Real.pi_pos
  unfold upAngle'
  split_ifs with h
  · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' h (fun x => lowGap p x.1)
    rw [hx]
    have h1 := lowGap_nonneg p x.1
    have h2 := lowGap_le p x.1
    constructor <;> linarith
  · constructor <;> linarith

/-- For a robot `x ∈ awayLowS p O κ` (`hx`), the candidate angle `upAngle' p O κ` is at most a
quarter of that robot's own bound `lowGap p x.1`, since `upAngle'` is a quarter of the least such
bound over `awayLowS p O κ`. -/
theorem upAngle'_le {p : P} {O : Finset (P × Col)} {κ : ℝ} {x : P × Col}
    (hx : x ∈ awayLowS p O κ) : upAngle' p O κ ≤ lowGap p x.1 / 4 := by
  have h : (awayLowS p O κ).Nonempty := ⟨x, hx⟩
  unfold upAngle'
  rw [dite_eq_left h]
  have := Finset.inf'_le (fun x : P × Col => lowGap p x.1) hx
  linarith

/-- **(a)** The lean is positive unless a level robot touches the mover on the lean side. -/
theorem upAngle'_pos {p : P} {O : Finset (P × Col)} {κ : ℝ}
    (h : ∀ x ∈ awayLowS p O κ, x.1 1 = p 1 → 2 < dist x.1 p) : 0 < upAngle' p O κ := by
  unfold upAngle'
  split_ifs with hn
  · refine div_pos ?_ (by norm_num)
    rw [Finset.lt_inf'_iff]
    intro x hx
    refine lowGap_pos ?_
    rcases lt_or_eq_of_le (mem_low.1 hx).2.2.2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h x hx h1)
  · linarith [Real.pi_pos]

/-- **(a)** The lean is zero exactly when a level robot of the lean side is at distance `≤ 2`. -/
theorem upAngle'_eq_zero_iff {p : P} {O : Finset (P × Col)} {κ : ℝ} :
    upAngle' p O κ = 0 ↔ ∃ x ∈ awayLowS p O κ, x.1 1 = p 1 ∧ dist x.1 p ≤ 2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd h (upAngle'_pos hc).ne'
  · rintro ⟨x, hx, h1, h2⟩
    have h3 := upAngle'_le hx
    rw [lowGap_zero (mem_low.1 hx).2.1 h1 h2] at h3
    linarith [(upAngle'_mem p O κ).1]

/-- The old angle is zero as soon as a robot of the lean side is level with the mover. -/
theorem upAngle_eq_zero_of_level {p : P} {O : Finset (P × Col)} {κ : ℝ} {x : P × Col}
    (hx : x ∈ awayLowS p O κ) (h1 : x.1 1 = p 1) : upAngle p O κ = 0 := by
  have h : (awayLowS p O κ).Nonempty := ⟨x, hx⟩
  have hs : (awayLowS p O κ).sup' h (fun x => (x.1 1 - p 1) / dist x.1 p) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun y hy => slope_nonpos (mem_low.1 hy).2.2.2
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup' (fun x : P × Col => (x.1 1 - p 1) / dist x.1 p) hx)
      simp only [h1, sub_self, zero_div]
  unfold upAngle
  rw [dite_eq_left h, hs]
  simp

/-- **Without a level robot on the lean side the candidate is the present angle.** -/
theorem upAngle'_eq_upAngle {p : P} {O : Finset (P × Col)} {κ : ℝ}
    (hl : ∀ x ∈ awayLowS p O κ, x.1 1 < p 1) : upAngle' p O κ = upAngle p O κ := by
  unfold upAngle' upAngle
  split_ifs with h
  · congr 1
    have hg : ∀ x ∈ awayLowS p O κ, lowGap p x.1 =
        Real.arccos (Real.sqrt (1 - ((x.1 1 - p 1) / dist x.1 p) ^ 2)) := by
      intro x hx; unfold lowGap; rw [ite_eq_left (hl x hx)]
    obtain ⟨x, hx, hs⟩ := Finset.exists_mem_eq_sup' h (fun x => (x.1 1 - p 1) / dist x.1 p)
    rw [hs]
    apply le_antisymm
    · exact (Finset.inf'_le (fun x : P × Col => lowGap p x.1) hx).trans (hg x hx).le
    · refine Finset.le_inf' _ _ fun y hy => ?_
      rw [hg y hy]
      apply Real.arccos_le_arccos
      apply Real.sqrt_le_sqrt
      have h1 := Finset.le_sup' (fun x : P × Col => (x.1 1 - p 1) / dist x.1 p) hy
      rw [hs] at h1
      have h2 := slope_neg (hl x hx)
      simp only at h1
      nlinarith
  · rfl

/-! ## The move -/

/-- The cosine of the candidate angle `upAngle' p O κ` is strictly positive and its square is at
least `0.853`: the angle lies in `[0, π / 8]` by `upAngle'_mem`, so `2 * upAngle' p O κ ≤ π / 4`. -/
theorem cos_sq (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 < Real.cos (upAngle' p O κ) ∧ (0.853 : ℝ) ≤ Real.cos (upAngle' p O κ) ^ 2 := by
  obtain ⟨h0, h1⟩ := upAngle'_mem p O κ
  have hpi := Real.pi_pos
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
  have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * upAngle' p O κ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [Real.cos_pi_div_four, Real.cos_two_mul] at h2
  have h3 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- The shape of the move: a unit direction `(T s, c)` and a length `ρ`, either vertical or at the
angle `upAngle'`. -/
theorem upDest'_shape (p : P) (O : Finset (P × Col)) (T : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ s c ρ : ℝ, 0 < ρ ∧ s ^ 2 + c ^ 2 = 1 ∧ 0 ≤ s ∧ 0 < c ∧ 0.853 ≤ c ^ 2 ∧ ρ * c = h ∧
      upDest' p O T h 0 = p 0 + T * ρ * s ∧ upDest' p O T h 1 = p 1 + ρ * c ∧
      ((s = 0 ∧ c = 1) ∨ (s = Real.sin (upAngle' p O (-T)) ∧ c = Real.cos (upAngle' p O (-T)))) := by
  obtain ⟨h0, h1⟩ := upAngle'_mem p O (-T)
  obtain ⟨hc, hc2⟩ := cos_sq p O (-T)
  have hpi := Real.pi_pos
  unfold upDest'
  split_ifs with ht
  · exact ⟨_, _, h / Real.cos (upAngle' p O (-T)), div_pos hh hc, Real.sin_sq_add_cos_sq _,
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), hc, hc2, div_mul_cancel₀ _ hc.ne',
      v0 _ _, v1 _ _, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨0, 1, h, hh, by norm_num, le_rfl, one_pos, by norm_num, by ring, by rw [v0]; ring,
      by rw [v1]; ring, Or.inl ⟨rfl, rfl⟩⟩

/-- The second coordinate of the upward move `upDest' p O T h` is `p 1 + h`, for every side `T`
and every positive rise `h` (`hh`): the move rises by exactly `h`, in either branch of its definition. -/
theorem upDest'_y (p : P) (O : Finset (P × Col)) (T : ℝ) {h : ℝ} (hh : 0 < h) :
    upDest' p O T h 1 = p 1 + h := by
  obtain ⟨s, c, ρ, -, -, -, -, -, e, -, h1, -⟩ := upDest'_shape p O T hh
  rw [h1, e]

/-- The sideways shift of a rise by `3`: to the lean side, less than `5/4`. -/
theorem upDest'_shift (p : P) (O : Finset (P × Col)) {T : ℝ} (hT : T = 1 ∨ T = -1) :
    0 ≤ T * (upDest' p O T 3 0 - p 0) ∧ T * (upDest' p O T 3 0 - p 0) < 5 / 4 := by
  obtain ⟨s, c, ρ, hρ, hsc, hs, hc, hc2, e, h0, -, -⟩ :=
    upDest'_shape p O T (show (0 : ℝ) < 3 by norm_num)
  have e1 : T * (upDest' p O T 3 0 - p 0) = ρ * s := by
    rw [h0]; linear_combination (ρ * s) * pm_sq hT
  rw [e1]
  refine ⟨mul_nonneg hρ.le hs, ?_⟩
  have h12 : 12 * s < 5 * c := by nlinarith
  have : ρ * (12 * s) < ρ * (5 * c) := mul_lt_mul_of_pos_left h12 hρ
  nlinarith

/-- **(a)** In the inclined branch a positive angle gives a strictly positive shift. -/
theorem upDest'_lean_pos {p : P} {O : Finset (P × Col)} {T h : ℝ} (hT : T = 1 ∨ T = -1)
    (hh : 0 < h) (ht : ∃ x ∈ touchS p O, T * (x.1 0 - p 0) ≤ 0)
    (ha : 0 < upAngle' p O (-T)) : 0 < T * (upDest' p O T h 0 - p 0) := by
  have hc := (cos_sq p O (-T)).1
  have hs : 0 < Real.sin (upAngle' p O (-T)) :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [(upAngle'_mem p O (-T)).2, Real.pi_pos])
  unfold upDest'
  rw [ite_eq_left ht, v0]
  have e : T * (p 0 + T * (h / Real.cos (upAngle' p O (-T))) * Real.sin (upAngle' p O (-T)) - p 0)
      = h / Real.cos (upAngle' p O (-T)) * Real.sin (upAngle' p O (-T)) := by
    linear_combination (h / Real.cos (upAngle' p O (-T)) * Real.sin (upAngle' p O (-T))) * pm_sq hT
  rw [e]
  positivity

/-! ## (b) Clearance -/

/-- A robot of the lean side: the leg turns away from it, or its line passes it at more than `2`. -/
theorem seen_cases {p : P} {O : Finset (P × Col)} {T : ℝ} (hT : T = 1 ∨ T = -1) {x : P × Col}
    (hx : x ∈ awayLowS p O (-T)) (hd : 2 ≤ dist x.1 p) :
    T * (x.1 0 - p 0) * Real.sin (upAngle' p O (-T)) +
        (x.1 1 - p 1) * Real.cos (upAngle' p O (-T)) ≤ 0 ∨
      2 < T * (x.1 0 - p 0) * Real.cos (upAngle' p O (-T)) -
        (x.1 1 - p 1) * Real.sin (upAngle' p O (-T)) := by
  obtain ⟨-, -, hu, hv⟩ := mem_low.1 hx
  obtain ⟨a0, a1⟩ := upAngle'_mem p O (-T)
  have hle := upAngle'_le hx
  have hg0 := lowGap_nonneg p x.1
  have hg1 := lowGap_le p x.1
  have hpi := Real.pi_pos
  have hD := dsq x.1 p
  have hT2 := pm_sq hT
  generalize upAngle' p O (-T) = α at *
  obtain ⟨u, hu'⟩ : ∃ u, u = T * (x.1 0 - p 0) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = p 1 - x.1 1 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu']; linarith
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨D, hDd⟩ : ∃ D, D = dist x.1 p := ⟨_, rfl⟩
  have hD2 : D ^ 2 = u ^ 2 + m ^ 2 := by
    rw [hDd, hD, hu', hm]; linear_combination (-(x.1 0 - p 0) ^ 2) * hT2
  have hDp : 0 < D := by rw [hDd]; linarith
  rw [← hu', show x.1 1 - p 1 = -m by rw [hm]; ring]
  rcases lt_or_eq_of_le hv with h1 | h1
  · left
    have huD : Real.sqrt (1 - ((x.1 1 - p 1) / dist x.1 p) ^ 2) = u / D := by
      rw [show 1 - ((x.1 1 - p 1) / dist x.1 p) ^ 2 = (u / D) ^ 2 by
        rw [← hDd, show x.1 1 - p 1 = -m by rw [hm]; ring]
        field_simp
        linarith]
      exact Real.sqrt_sq (by positivity)
    have hgap : lowGap p x.1 = Real.arccos (u / D) := by
      unfold lowGap; rw [ite_eq_left h1, huD]
    have huD1 : u / D ≤ 1 := by
      rw [div_le_one hDp]; nlinarith
    have hcos : Real.cos (lowGap p x.1) = u / D := by
      rw [hgap]; exact Real.cos_arccos (by linarith [show 0 ≤ u / D by positivity]) huD1
    have hsin : Real.sin (lowGap p x.1) = m / D := by
      rw [hgap, Real.sin_arccos, show 1 - (u / D) ^ 2 = (m / D) ^ 2 by
        field_simp
        linarith]
      exact Real.sqrt_sq (by positivity)
    have k1 : u / D ≤ Real.cos α := by
      rw [← hcos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) (by linarith)
    have k2 : Real.sin α ≤ m / D := by
      rw [← hsin]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have k3 := mul_le_mul_of_nonneg_left k1 hm0
    have k4 := mul_le_mul_of_nonneg_left k2 hu0
    have k5 : m * (u / D) = u * (m / D) := by ring
    linarith
  · have hm' : m = 0 := by rw [hm, h1]; ring
    have huD : u = D := by
      rw [hm'] at hD2
      nlinarith
    have hgap : lowGap p x.1 = Real.arccos (2 / D) := by
      unfold lowGap; rw [ite_eq_right (by rw [h1]; exact lt_irrefl _), hDd]
    rw [hm']
    rcases eq_or_lt_of_le hg0 with h0 | h0
    · left
      have : α = 0 := by linarith
      rw [this]; simp
    · right
      have h2D : 2 / D ≤ 1 := by rw [div_le_one hDp, hDd]; exact hd
      have hlt : Real.cos (lowGap p x.1) < Real.cos α :=
        Real.cos_lt_cos_of_nonneg_of_le_pi a0 (by linarith) (by linarith)
      rw [hgap, Real.cos_arccos (by linarith [show 0 ≤ 2 / D by positivity]) h2D,
        div_lt_iff₀ hDp] at hlt
      rw [huD]
      linarith

/-- A point at or below the mover at distance at least `13/6`, whatever the view says about it. -/
theorem far_cases {s c u v : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hs : 0 ≤ s) (hc : 0 < c)
    (hc2 : 0.853 ≤ c ^ 2) (hu : 0 ≤ u) (hv : v ≤ 0) (hd : (13 / 6) ^ 2 ≤ u ^ 2 + v ^ 2) :
    u * s + v * c ≤ 0 ∨ 2 < u * c - v * s := by
  by_cases h : u * s + v * c ≤ 0
  · exact Or.inl h
  · right
    push Not at h
    have hvc : 0 ≤ -v * c := mul_nonneg (by linarith) hc.le
    have hvs : 0 ≤ -v * s := mul_nonneg (by linarith) hs
    have huc : 0 ≤ u * c := mul_nonneg hu hc.le
    have e : (u * s + v * c) ^ 2 + (u * c - v * s) ^ 2 = u ^ 2 + v ^ 2 := by
      linear_combination (u ^ 2 + v ^ 2) * hsc
    have h1 : (u * s + v * c) ^ 2 ≤ (u * s) ^ 2 := pow_le_pow_left₀ h.le (by linarith) 2
    have h2 : (u * s) ^ 2 ≤ (u ^ 2 + v ^ 2) * s ^ 2 := by nlinarith [sq_nonneg (v * s)]
    have h3 : (u ^ 2 + v ^ 2) * c ^ 2 ≤ (u * c - v * s) ^ 2 := by
      have : (u ^ 2 + v ^ 2) * s ^ 2 + (u ^ 2 + v ^ 2) * c ^ 2 = u ^ 2 + v ^ 2 := by
        linear_combination (u ^ 2 + v ^ 2) * hsc
      linarith
    have h4 : (13 / 6 : ℝ) ^ 2 * 0.853 ≤ (u ^ 2 + v ^ 2) * c ^ 2 :=
      mul_le_mul hd hc2 (by norm_num) (by positivity)
    by_contra hn
    push Not at hn
    have h5 : (u * c - v * s) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
    norm_num at h4 h5
    linarith

/-- From the two cases to clause (h) with the new disjunct, and to the clearance of the leg. -/
theorem clear_of_cases {p w x : P} {T s c ρ : ℝ} (hT : T = 1 ∨ T = -1) (hρ : 0 < ρ)
    (hsc : s ^ 2 + c ^ 2 = 1) (h0 : w 0 = p 0 + T * ρ * s) (h1 : w 1 = p 1 + ρ * c)
    (hd : 2 ≤ dist x p)
    (h : T * (x 0 - p 0) * s + (x 1 - p 1) * c ≤ 0 ∨
      2 < T * (x 0 - p 0) * c - (x 1 - p 1) * s) :
    ((w 0 - p 0) * (x 0 - p 0) + (w 1 - p 1) * (x 1 - p 1) ≤ 0 ∨
        ∀ z ∈ segment ℝ p w, 2 < dist z x) ∧
      ∀ z ∈ segment ℝ p w, z ≠ p → 2 < dist z x := by
  have hT2 := pm_sq hT
  have key : ∀ b : ℝ, ∀ z : P, z 0 = p 0 + b * (w 0 - p 0) → z 1 = p 1 + b * (w 1 - p 1) →
      (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 =
        (b * ρ * s - T * (x 0 - p 0)) ^ 2 + (b * ρ * c - (x 1 - p 1)) ^ 2 := by
    intro b z z0 z1
    rw [z0, z1, h0, h1]
    linear_combination (b ^ 2 * ρ ^ 2 * s ^ 2 - (x 0 - p 0) ^ 2) * hT2
  have hseg : ∀ z ∈ segment ℝ p w, ∃ b : ℝ, 0 ≤ b ∧ z 0 = p 0 + b * (w 0 - p 0) ∧
      z 1 = p 1 + b * (w 1 - p 1) ∧ (b = 0 → z = p) := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : a = 1 - b := by linarith
    refine ⟨b, hb, ?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rintro rfl; simp
  have hd2 : 4 ≤ (T * (x 0 - p 0)) ^ 2 + (x 1 - p 1) ^ 2 := by
    have := four_le hd
    have e : (T * (x 0 - p 0)) ^ 2 = (x 0 - p 0) ^ 2 := by
      linear_combination ((x 0 - p 0) ^ 2) * hT2
    rw [e]; exact this
  rcases h with h | h
  · refine ⟨Or.inl ?_, ?_⟩
    · have e : (w 0 - p 0) * (x 0 - p 0) + (w 1 - p 1) * (x 1 - p 1) =
          ρ * (T * (x 0 - p 0) * s + (x 1 - p 1) * c) := by rw [h0, h1]; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos hρ.le h
    · intro z hz hne
      obtain ⟨b, hb, z0, z1, hb0⟩ := hseg z hz
      have hbp : 0 < b := lt_of_le_of_ne hb fun e => hne (hb0 e.symm)
      apply two_lt
      rw [key b z z0 z1]
      exact leg_dot (mul_pos hbp hρ) hsc hd2 h
  · have hall : ∀ z ∈ segment ℝ p w, 2 < dist z x := by
      intro z hz
      obtain ⟨b, -, z0, z1, -⟩ := hseg z hz
      apply two_lt
      rw [key b z z0 z1]
      exact leg_cross (b * ρ) hsc h
    exact ⟨Or.inr hall, fun z hz _ => hall z hz⟩

/-- For a side `T` with `T = 1 ∨ T = -1` (`hT`), a positive rise `h` (`hh`), and a seen robot
`x ∈ O` (`hx`) at or below `p` (`hlow`) at distance at least `2` from `p` (`hd`): either the leg
from `p` to `upDest' p O T h` does not turn towards `x` (the dot product of the displacement with
`x.1 - p` is `≤ 0`), or the whole segment is at distance more than `2` from `x.1`; and in any case
every point of the segment other than `p` itself is at distance more than `2` from `x.1`. -/
theorem seen_both {p : P} {O : Finset (P × Col)} {T h : ℝ} (hT : T = 1 ∨ T = -1) (hh : 0 < h)
    {x : P × Col} (hx : x ∈ O) (hlow : x.1 1 ≤ p 1) (hd : 2 ≤ dist x.1 p) :
    ((upDest' p O T h 0 - p 0) * (x.1 0 - p 0) + (upDest' p O T h 1 - p 1) * (x.1 1 - p 1) ≤ 0 ∨
        ∀ z ∈ segment ℝ p (upDest' p O T h), 2 < dist z x.1) ∧
      ∀ z ∈ segment ℝ p (upDest' p O T h), z ≠ p → 2 < dist z x.1 := by
  obtain ⟨s, c, ρ, hρ, hsc, hs, hc, -, -, h0, h1, hcase⟩ := upDest'_shape p O T hh
  refine clear_of_cases hT hρ hsc h0 h1 hd ?_
  have hvc : (x.1 1 - p 1) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  by_cases hu : T * (x.1 0 - p 0) ≤ 0
  · left
    have := mul_nonpos_of_nonpos_of_nonneg hu hs
    linarith
  · push Not at hu
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; linarith
    · have hne : x.1 ≠ p := by
        intro e; rw [e, sub_self, mul_zero] at hu; exact lt_irrefl _ hu
      exact seen_cases hT (mem_low.2 ⟨hx, hne, by linarith, hlow⟩) hd

/-- **(b)** After its start the leg is at distance more than `2` from every seen robot at or below
the mover, in particular from every robot of `awayLowS`. -/
theorem upDest'_clear {p : P} {O : Finset (P × Col)} {T h : ℝ} (hT : T = 1 ∨ T = -1) (hh : 0 < h)
    {x : P × Col} (hx : x ∈ O) (hlow : x.1 1 ≤ p 1) (hd : 2 ≤ dist x.1 p) :
    ∀ z ∈ segment ℝ p (upDest' p O T h), z ≠ p → 2 < dist z x.1 :=
  (seen_both hT hh hx hlow hd).2

/-- **(b)** Clause (h) for a seen robot at rest at or below the mover. -/
theorem upDest'_clause {p : P} {O : Finset (P × Col)} {T h : ℝ} (hT : T = 1 ∨ T = -1) (hh : 0 < h)
    {x : P × Col} (hx : x ∈ O) (hlow : x.1 1 ≤ p 1) (hd : 2 ≤ dist x.1 p) :
    (upDest' p O T h 0 - p 0) * (x.1 0 - p 0) + (upDest' p O T h 1 - p 1) * (x.1 1 - p 1) ≤ 0 ∨
      ∀ z ∈ segment ℝ p (upDest' p O T h), 2 < dist z x.1 :=
  (seen_both hT hh hx hlow hd).1

/-- The unseen-point analogue of `seen_both`: for a side `T` with `T = 1 ∨ T = -1` (`hT`), a
positive rise `h` (`hh`), and a point `x` at or below `p` (`hlow`) at distance at least `13 / 6`
from `p` (`hd`), either the leg from `p` to `upDest' p O T h` does not turn towards `x` (the dot
product of the displacement with `x - p` is `≤ 0`), or the whole segment is at distance more than
`2` from `x`; and in any case every point of the segment other than `p` itself is at distance more
than `2` from `x`. -/
theorem far_both {p x : P} (O : Finset (P × Col)) {T h : ℝ} (hT : T = 1 ∨ T = -1) (hh : 0 < h)
    (hlow : x 1 ≤ p 1) (hd : 13 / 6 ≤ dist x p) :
    ((upDest' p O T h 0 - p 0) * (x 0 - p 0) + (upDest' p O T h 1 - p 1) * (x 1 - p 1) ≤ 0 ∨
        ∀ z ∈ segment ℝ p (upDest' p O T h), 2 < dist z x) ∧
      ∀ z ∈ segment ℝ p (upDest' p O T h), z ≠ p → 2 < dist z x := by
  obtain ⟨s, c, ρ, hρ, hsc, hs, hc, hc2, -, h0, h1, -⟩ := upDest'_shape p O T hh
  refine clear_of_cases hT hρ hsc h0 h1 (by linarith) ?_
  by_cases hu : T * (x 0 - p 0) ≤ 0
  · left
    have h2 := mul_nonpos_of_nonpos_of_nonneg hu hs
    have h3 : (x 1 - p 1) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    linarith
  · push Not at hu
    refine far_cases hsc hs hc hc2 hu.le (by linarith) ?_
    have e : (T * (x 0 - p 0)) ^ 2 + (x 1 - p 1) ^ 2 = dist x p ^ 2 := by
      rw [dsq]; linear_combination ((x 0 - p 0) ^ 2) * pm_sq hT
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) hd 2

/-- **(b)** The same clearance from any point at or below the mover at distance at least `13/6`,
seen or not (two robots closer than `2 √3` always see each other, `PhaseCertLookS1Lead.ld_near_sees`,
so this covers every unseen robot). -/
theorem upDest'_clear_far {p x : P} (O : Finset (P × Col)) {T h : ℝ} (hT : T = 1 ∨ T = -1)
    (hh : 0 < h) (hlow : x 1 ≤ p 1) (hd : 13 / 6 ≤ dist x p) :
    ∀ z ∈ segment ℝ p (upDest' p O T h), z ≠ p → 2 < dist z x :=
  (far_both O hT hh hlow hd).2

/-- **(b)** Clause (h) for a point at or below the mover at distance at least `13/6`. -/
theorem upDest'_clause_far {p x : P} (O : Finset (P × Col)) {T h : ℝ} (hT : T = 1 ∨ T = -1)
    (hh : 0 < h) (hlow : x 1 ≤ p 1) (hd : 13 / 6 ≤ dist x p) :
    (upDest' p O T h 0 - p 0) * (x 0 - p 0) + (upDest' p O T h 1 - p 1) * (x 1 - p 1) ≤ 0 ∨
      ∀ z ∈ segment ℝ p (upDest' p O T h), 2 < dist z x :=
  (far_both O hT hh hlow hd).1

/-- A robot more than `h + 2` above the mover is clear of the leg. -/
theorem upDest'_clear_high {p x : P} (O : Finset (P × Col)) {T h : ℝ} (hh : 0 < h)
    (hx : p 1 + h + 2 < x 1) : ∀ z ∈ segment ℝ p (upDest' p O T h), 2 < dist z x := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  apply two_lt
  have h1 := upDest'_y p O T hh
  have e : (a • p + b • upDest' p O T h) 1 = p 1 + b * h := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h1]; linear_combination (p 1) * hab
  have h2 : b * h ≤ h := by nlinarith
  have h3 : 2 < x 1 - (a • p + b • upDest' p O T h) 1 := by rw [e]; linarith
  nlinarith [sq_nonneg ((a • p + b • upDest' p O T h) 0 - x 0)]

/-! ## (a) When the lean is zero -/

/-- **A level robot touching the mover on the lean side forbids every positive lean**: the points of
a ray leaning to it by any `s > 0` are closer than `2` to it at the start. -/
theorem no_positive_lean {p x : P} {T s c r : ℝ} (hT : T = 1 ∨ T = -1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hx0 : x 0 = p 0 + 2 * T) (hx1 : x 1 = p 1) (hr : 0 < r) (hrs : r < 4 * s) :
    dist (!₂[p 0 + T * r * s, p 1 + r * c] : P) x < 2 := by
  have h := dsq (!₂[p 0 + T * r * s, p 1 + r * c] : P) x
  rw [v0, v1, hx0, hx1] at h
  have e : (p 0 + T * r * s - (p 0 + 2 * T)) ^ 2 + (p 1 + r * c - p 1) ^ 2 =
      4 - r * (4 * s - r) := by
    linear_combination (r ^ 2 * s ^ 2 - 4 * r * s + 4) * pm_sq hT + r ^ 2 * hsc
  rw [e] at h
  have h2 : 0 < r * (4 * s - r) := mul_pos hr (by linarith)
  nlinarith [dist_nonneg (x := (!₂[p 0 + T * r * s, p 1 + r * c] : P)) (y := x)]

/-- A zero lean to the side `T` comes from a seen robot at `p + (2T, 0)`. -/
theorem zero_robot {p : P} {O : Finset (P × Col)} {T : ℝ} (hT : T = 1 ∨ T = -1)
    (hsep : ∀ x ∈ O, x.1 ≠ p → 2 ≤ dist x.1 p) (h : upAngle' p O (-T) = 0) :
    ∃ x ∈ O, x.1 1 = p 1 ∧ T * (x.1 0 - p 0) = 2 := by
  obtain ⟨x, hx, h1, h2⟩ := upAngle'_eq_zero_iff.1 h
  obtain ⟨hO, hne, hu, -⟩ := mem_low.1 hx
  refine ⟨x, hO, h1, ?_⟩
  have h3 := dsq x.1 p
  rw [le_antisymm h2 (hsep x hO hne), h1] at h3
  have h4 : (T * (x.1 0 - p 0)) ^ 2 = 2 ^ 2 := by
    linear_combination ((x.1 0 - p 0) ^ 2) * pm_sq hT - h3
  have h5 : 0 ≤ T * (x.1 0 - p 0) := by linarith
  nlinarith

/-- A seen robot `x ∈ O` (`hx`) level with `p` (`h1`) lies on the secondary line `onSec O` when
`p` is strictly below the pivotal line (`hlow : p 1 < pY O`) and `p` is on the secondary line
(`hsec : p 1 = secY O`). -/
theorem mem_onSec {p : P} {O : Finset (P × Col)} {x : P × Col} (hlow : p 1 < pY O)
    (hsec : p 1 = secY O) (hx : x ∈ O) (h1 : x.1 1 = p 1) : x ∈ onSec O :=
  Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, by rw [h1]; exact hlow⟩, by rw [h1]; exact hsec⟩

/-- The radius `rad O` of the seen configuration `O` is nonnegative: it is `(pxMax O - pxMin O) / 2`,
and the maximum `x`-coordinate is at least the minimum. -/
theorem rad_nonneg (O : Finset (P × Col)) : 0 ≤ rad O := by
  unfold rad pxMax pxMin
  split_ifs with h
  · obtain ⟨x, hx⟩ := id h
    have h1 := Finset.inf'_le (fun x : P × Col => x.1 0) hx
    have h2 := Finset.le_sup' (fun x : P × Col => x.1 0) hx
    linarith
  · norm_num

/-- **Radius premise, derived.** `DodgeSel` contains `FreeS` of the dodger's side, whose first half
`5 ≤ √(rad² - (topY - pY)²)` gives `rad ≥ 5`: the bound `rad > 4` used below is a consequence of the
selection, not an extra hypothesis. -/
theorem rad_of_dodgeSel {p : P} {O : Finset (P × Col)} (hD : DodgeSel p O) : 5 ≤ rad O := by
  obtain ⟨h0, -, -, ⟨hF, -⟩, -⟩ := hD
  obtain ⟨hs, -⟩ := sgn_cases h0
  generalize sgn (p 0 - cx O) = s at *
  unfold arcX at hF
  have e : s * (cx O + s * Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) - cx O) =
      Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    linear_combination (Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2)) * pm_sq hs
  rw [e] at hF
  have h1 : Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) ≤ Real.sqrt (rad O ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (topY O s - pY O)])
  rw [Real.sqrt_sq (rad_nonneg O)] at h1
  linarith

/-- **(a), dodge.** A selected dodger has a zero lean only within `2` of the vertical of the pivot
of its side. -/
theorem dodge_zero {p : P} {O : Finset (P × Col)} (hlow : p 1 < pY O) (hsec : p 1 = secY O)
    (hsep : ∀ x ∈ O, x.1 ≠ p → 2 ≤ dist x.1 p) (hD : DodgeSel p O)
    (h : upAngle' p O (-sgn (p 0 - cx O)) = 0) :
    rad O - 2 ≤ sgn (p 0 - cx O) * (p 0 - cx O) := by
  obtain ⟨h0, -, hnear, -⟩ := hD
  obtain ⟨hs, hpos⟩ := sgn_cases h0
  generalize sgn (p 0 - cx O) = s at *
  obtain ⟨x, hx, h1, h2⟩ := zero_robot hs hsep h
  by_contra hc
  push Not at hc
  have hmem : x ∈ hwin O s := by
    refine Finset.mem_filter.2 ⟨mem_onSec hlow hsec hx h1, ?_, ?_⟩
    · have e : s * (x.1 0 - cx O) = s * (x.1 0 - p 0) + s * (p 0 - cx O) := by ring
      rw [e]; linarith
    · have e : s * (x.1 0 - pivX O s) = s * (x.1 0 - p 0) + s * (p 0 - cx O) - rad O := by
        rw [pivX_eq O hs]; linear_combination (-rad O) * pm_sq hs
      rw [e]; linarith
  have := hnear x hmem
  linarith

/-- **(a), dodge.** When a robot touching a selected dodger is at or across the centre line, the lean
is strictly positive.  No radius hypothesis: `DodgeSel` itself gives `rad ≥ 5` (`rad_of_dodgeSel`).
So the dodgers that can move at the same time as a touching partner always lean, and `DodgeSel` needs
no exclusion. -/
theorem dodge_lean_pos {p : P} {O : Finset (P × Col)} (hlow : p 1 < pY O) (hsec : p 1 = secY O)
    (hsep : ∀ x ∈ O, x.1 ≠ p → 2 ≤ dist x.1 p) (hD : DodgeSel p O)
    {y : P} (hy : dist y p = 2) (hyc : sgn (p 0 - cx O) * (y 0 - cx O) ≤ 0) :
    0 < upAngle' p O (-sgn (p 0 - cx O)) := by
  have hrad := rad_of_dodgeSel hD
  refine lt_of_le_of_ne (upAngle'_mem _ _ _).1 fun h => ?_
  have h1 := dodge_zero hlow hsec hsep hD h.symm
  obtain ⟨hs, -⟩ := sgn_cases hD.1
  generalize sgn (p 0 - cx O) = s at *
  have h2 := dsq y p
  rw [hy] at h2
  have h3 : (s * (p 0 - y 0)) ^ 2 ≤ 2 ^ 2 := by
    have e : (s * (p 0 - y 0)) ^ 2 = (y 0 - p 0) ^ 2 := by
      linear_combination ((y 0 - p 0) ^ 2) * pm_sq hs
    rw [e]; nlinarith [sq_nonneg (y 1 - p 1)]
  have h4 := abs_le.1 (abs_le_of_sq_le_sq h3 (by norm_num))
  have e : s * (p 0 - cx O) = s * (p 0 - y 0) + s * (y 0 - cx O) := by ring
  linarith [h4.2]

/-- **(a), dodge.** Two robots of one half window, each in the other's view, are not both selected. -/
theorem dodge_no_pair_same_side {p y : P} {O O' : Finset (P × Col)} {cp cy : Col}
    (hD : DodgeSel p O) (hD' : DodgeSel y O')
    (hside : sgn (y 0 - cx O') = sgn (p 0 - cx O))
    (hy : (y, cy) ∈ hwin O (sgn (p 0 - cx O))) (hp : (p, cp) ∈ hwin O' (sgn (p 0 - cx O))) :
    y 0 = p 0 := by
  obtain ⟨hs, -⟩ := sgn_cases hD.1
  have h1 := hD.2.2.1 _ hy
  have h2 := hD'.2.2.1
  rw [hside] at h2
  have h3 := h2 _ hp
  simp only at h1 h3
  rcases hs with h | h <;> rw [h] at h1 h3 <;> linarith

/-- **(a), alignment.** Two level robots at most `2` apart, each in the other's view, are not both
selected by `AlignSel` (same centre, `rad > 2`).  So an aligning robot never has a touching level
partner that moves at the same time, whatever its angle is: `AlignSel` needs no exclusion.  `hF` is the
free-space guard of `interRule` (deviation (xi)); since deviation (xiii) `AlignSel` excludes a robot on a
half window only when its side has free space. -/
theorem align_no_level_pair {p y : P} {O O' : Finset (P × Col)} {cp cy : Col}
    (hlow : p 1 < pY O) (hsec : p 1 = secY O) (hlow' : y 1 < pY O') (hsec' : y 1 = secY O')
    (hpO : (p, cp) ∈ O) (hyO : (y, cy) ∈ O) (hpO' : (p, cp) ∈ O')
    (hcx : cx O' = cx O) (hrad : 2 < rad O) (hl : y 1 = p 1) (hne : y 0 ≠ p 0)
    (hd : |y 0 - p 0| ≤ 2) (hA : AlignSel p O) (hA' : AlignSel y O')
    (hF : FreeS O (alignSide p O)) : False := by
  obtain ⟨-, -, hw1, -, hA⟩ := hA
  obtain ⟨-, -, -, -, hA'⟩ := hA'
  rw [hcx] at hA'
  have pO : (p, cp) ∈ onSec O := mem_onSec hlow hsec hpO rfl
  have yO : (y, cy) ∈ onSec O := mem_onSec hlow hsec hyO hl
  have pO' : (p, cp) ∈ onSec O' := mem_onSec hlow' hsec' hpO' hl.symm
  have hwin0 : hwin O (alignSide p O) = ∅ := by
    by_contra hne
    exact hw1 ⟨Finset.nonempty_iff_ne_empty.2 hne, hF⟩
  have hals : alignSide p O = 1 ∨ alignSide p O = -1 := by
    unfold alignSide
    split_ifs with g1 g2
    · exact (sgn_cases g1.1).1
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hA with hp | ⟨hg, hn, -⟩
  · rcases hA' with hy | ⟨hg', -, -⟩
    · exact hne (by rw [hy, hp])
    · have : (p, cp) ∈ gRob O' := Finset.mem_filter.2 ⟨pO', by rw [hcx]; exact hp⟩
      rw [hg'] at this
      exact absurd this (Finset.notMem_empty _)
  · have hpc : p 0 - cx O ≠ 0 := by
      intro h
      have : (p, cp) ∈ gRob O := Finset.mem_filter.2 ⟨pO, by simpa using sub_eq_zero.1 h⟩
      rw [hg] at this
      exact absurd this (Finset.notMem_empty _)
    have hyc : y 0 - cx O ≠ 0 := by
      intro h
      have : (y, cy) ∈ gRob O := Finset.mem_filter.2 ⟨yO, by simpa using sub_eq_zero.1 h⟩
      rw [hg] at this
      exact absurd this (Finset.notMem_empty _)
    have hn' := (hA'.resolve_left fun h => hyc (by rw [h, sub_self])).2.1
    have hsp : sgn (p 0 - cx O) ≠ 0 := sgn_ne hpc
    have hsy : sgn (y 0 - cx O) ≠ 0 := sgn_ne hyc
    obtain ⟨hs, hpp⟩ := sgn_cases hsp
    obtain ⟨hs', hyp⟩ := sgn_cases hsy
    have k1 := hn _ yO
    have k2 := hn' _ pO'
    simp only at k1 k2
    have hab := abs_le.1 hd
    by_cases hss : 0 < sgn (p 0 - cx O) * (y 0 - cx O)
    · have k1 := k1 hss
      have hee : sgn (y 0 - cx O) = sgn (p 0 - cx O) := by
        rcases hs with e | e <;> rcases hs' with e' | e' <;> rw [e] at hss ⊢ <;> rw [e'] at hyp ⊢ <;>
          linarith
      rw [hee] at k2
      have k2 := k2 hpp
      apply hne
      rcases hs with e | e <;> rw [e] at k1 k2 <;> linarith
    · push Not at hss
      have hmem : (p, cp) ∈ hwin O (sgn (p 0 - cx O)) := by
        refine Finset.mem_filter.2 ⟨pO, hpp, ?_⟩
        rw [pivX_eq O hs]
        simp only
        generalize sgn (p 0 - cx O) = s at *
        have e : s * (p 0 - (cx O + s * rad O)) = s * (p 0 - cx O) - rad O := by
          linear_combination (-rad O) * pm_sq hs
        rw [e]
        rcases hs with rfl | rfl <;> linarith [hab.1, hab.2]
      have hmem' : (y, cy) ∈ hwin O (sgn (y 0 - cx O)) := by
        refine Finset.mem_filter.2 ⟨yO, hyp, ?_⟩
        rw [pivX_eq O hs']
        simp only
        have hss' : sgn (y 0 - cx O) = - sgn (p 0 - cx O) := by
          rcases hs with e | e <;> rcases hs' with e' | e' <;> rw [e] at hss hpp ⊢ <;>
            rw [e'] at hyp ⊢ <;> linarith
        rw [hss'] at hyp ⊢
        generalize sgn (p 0 - cx O) = s at *
        rcases hs with rfl | rfl <;> linarith [hab.1, hab.2]
      have hc : alignSide p O = sgn (p 0 - cx O) ∨ alignSide p O = sgn (y 0 - cx O) := by
        rcases hals with g | g <;> rw [g] <;> rcases hs with e | e <;> rcases hs' with e' | e' <;>
          rw [e] at hss hpp ⊢ <;> rw [e'] at hyp ⊢ <;> first | (left; rfl) | (right; rfl) | (exfalso; linarith)
      rcases hc with h | h <;> rw [h] at hwin0
      · rw [hwin0] at hmem; exact absurd hmem (Finset.notMem_empty _)
      · rw [hwin0] at hmem'; exact absurd hmem' (Finset.notMem_empty _)

/-- **(a), alignment from `g`.** The robot at `g` selected by `AlignSel` leans strictly to its
target side `T` (`rad > 2`): the level robots are outside the half window of that side, which has free
space. -/
theorem align_centre_lean_pos {p : P} {O : Finset (P × Col)} {T : ℝ} (hT : T = 1 ∨ T = -1)
    (hlow : p 1 < pY O) (hsec : p 1 = secY O) (hsep : ∀ x ∈ O, x.1 ≠ p → 2 ≤ dist x.1 p)
    (hTA : T = alignSide p O) (hA : AlignSel p O) (hF : FreeS O T) (hg : p 0 = cx O)
    (hrad : 2 < rad O) :
    0 < upAngle' p O (-T) := by
  refine lt_of_le_of_ne (upAngle'_mem _ _ _).1 fun h => ?_
  obtain ⟨x, hx, h1, h2⟩ := zero_robot hT hsep h.symm
  have hw : hwin O T = ∅ := by
    by_contra hne
    have hb : HBlock O T := ⟨Finset.nonempty_iff_ne_empty.2 hne, hF⟩
    exact hA.2.2.1 (hTA ▸ hb)
  have hmem : x ∈ hwin O T := by
    refine Finset.mem_filter.2 ⟨mem_onSec hlow hsec hx h1, ?_, ?_⟩
    · rw [← hg, h2]; norm_num
    · have e : T * (x.1 0 - pivX O T) = T * (x.1 0 - p 0) - rad O := by
        rw [pivX_eq O hT, hg]; linear_combination (-rad O) * pm_sq hT
      rw [e]; linarith
  rw [hw] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-! ## (c) Two touching dodgers across the centre line -/

/-- Two legs leaning strictly apart, from starts at least `2` apart horizontally: they are at distance
more than `2` except when both robots are at their starts. -/
theorem legs_diverge {p q w w' : P} {s : ℝ} (hs : s = 1 ∨ s = -1) (h0 : s * (q 0 - p 0) ≤ -2)
    (hp : 0 < s * (w 0 - p 0)) (hq : 0 < -s * (w' 0 - q 0)) :
    ∀ z ∈ segment ℝ p w, ∀ y ∈ segment ℝ q w', (z = p ∧ y = q) ∨ 2 < dist z y := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ y ⟨a', b', ha', hb', hab', rfl⟩
  obtain rfl : a = 1 - b := by linarith
  obtain rfl : a' = 1 - b' := by linarith
  by_cases h : b = 0 ∧ b' = 0
  · left; obtain ⟨rfl, rfl⟩ := h; simp
  · right
    apply two_lt
    have e : s * (((1 - b) • p + b • w) 0 - ((1 - b') • q + b' • w') 0) =
        -(s * (q 0 - p 0)) + b * (s * (w 0 - p 0)) + b' * (-s * (w' 0 - q 0)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 := mul_nonneg hb hp.le
    have h2 := mul_nonneg hb' hq.le
    have h3 : 2 < s * (((1 - b) • p + b • w) 0 - ((1 - b') • q + b' • w') 0) := by
      rw [e]
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have : 0 < b' := lt_of_le_of_ne hb' fun e' => h ⟨hb0.symm, e'.symm⟩
        have := mul_pos this hq
        linarith
      · have := mul_pos hb0 hp
        linarith
    generalize ((1 - b) • p + b • w) 0 - ((1 - b') • q + b' • w') 0 = g at h3 ⊢
    have h4 : g ^ 2 = (s * g) ^ 2 := by linear_combination (-(g ^ 2)) * pm_sq hs
    rw [h4]
    nlinarith [sq_nonneg (((1 - b) • p + b • w) 1 - ((1 - b') • q + b' • w') 1)]

/-- **(c)** Two level touching robots on the two sides of the centre line, both selected for the
dodge from views that contain the partner: with `upDest'` the legs separate strictly, whatever the
order of the moves. -/
theorem cross_pair_diverges {p q : P} {O O' : Finset (P × Col)} {cp cq : Col}
    (hlow : p 1 < pY O) (hsec : p 1 = secY O) (hlow' : q 1 < pY O') (hsec' : q 1 = secY O')
    (hsep : ∀ x ∈ O, x.1 ≠ p → 2 ≤ dist x.1 p) (hsep' : ∀ x ∈ O', x.1 ≠ q → 2 ≤ dist x.1 q)
    (hD : DodgeSel p O) (hD' : DodgeSel q O') (hcx : cx O' = cx O)
    (hq : (q, cq) ∈ O) (hp : (p, cp) ∈ O')
    (hl : q 1 = p 1) (hd : dist q p = 2)
    (hside : sgn (q 0 - cx O') = -sgn (p 0 - cx O)) :
    ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3),
      ∀ y ∈ segment ℝ q (upDest' q O' (sgn (q 0 - cx O')) 3), (z = p ∧ y = q) ∨ 2 < dist z y := by
  obtain ⟨hs, hpp⟩ := sgn_cases hD.1
  obtain ⟨hs', hqq⟩ := sgn_cases hD'.1
  have hne : q ≠ p := by rintro rfl; rw [dist_self] at hd; norm_num at hd
  have e1 : sgn (p 0 - cx O) * (q 0 - cx O) < 0 := by
    rw [hside, hcx] at hqq; linarith
  have e2 : sgn (q 0 - cx O') * (p 0 - cx O') < 0 := by
    rw [hside, hcx]; linarith
  have hx : sgn (p 0 - cx O) * (q 0 - p 0) = -2 := by
    have h1 := dsq q p
    rw [hd, hl] at h1
    have h2 : sgn (p 0 - cx O) * (q 0 - p 0) < 0 := by
      have : sgn (p 0 - cx O) * (q 0 - p 0) =
        sgn (p 0 - cx O) * (q 0 - cx O) - sgn (p 0 - cx O) * (p 0 - cx O) := by ring
      linarith
    have h3 : (sgn (p 0 - cx O) * (q 0 - p 0)) ^ 2 = 2 ^ 2 := by
      linear_combination ((q 0 - p 0) ^ 2) * pm_sq hs - h1
    nlinarith
  have a1 := dodge_lean_pos hlow hsec hsep hD hd e1.le
  have a2 := dodge_lean_pos hlow' hsec' hsep' hD' (by rw [dist_comm]; exact hd) e2.le
  have t1 : ∃ x ∈ touchS p O, sgn (p 0 - cx O) * (x.1 0 - p 0) ≤ 0 :=
    ⟨(q, cq), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hq, hne⟩, hd⟩, by
      simp only; rw [hx]; norm_num⟩
  have t2 : ∃ x ∈ touchS q O', sgn (q 0 - cx O') * (x.1 0 - q 0) ≤ 0 :=
    ⟨(p, cp), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hp, hne.symm⟩, by rw [dist_comm]; exact hd⟩,
      by simp only; rw [hside]; linarith⟩
  have b1 := upDest'_lean_pos (h := 3) hs (by norm_num) t1 a1
  have b2 := upDest'_lean_pos (h := 3) hs' (by norm_num) t2 a2
  refine legs_diverge hs hx.le b1 ?_
  rw [← hside]
  exact b2

/-! ## (d) Invariance -/

/-! `upAngle'_image`, `upAngle'_tr`, `upDest'_tr` are in `Program`. -/

theorem f0 (σ : ℝ) (x : P) : flipX σ x 0 = σ * x 0 := by simp [flipX]
theorem f1 (σ : ℝ) (x : P) : flipX σ x 1 = x 1 := by simp [flipX]

theorem flip_dist {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : P) :
    dist (flipX σ x) (flipX σ y) = dist x y := by
  have h : dist (flipX σ x) (flipX σ y) ^ 2 = dist x y ^ 2 := by
    rw [dsq, dsq, f0, f0, f1, f1]
    linear_combination ((x 0 - y 0) ^ 2) * pm_sq hσ
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

theorem flip_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : P) : flipX σ x ≠ flipX σ y ↔ x ≠ y := by
  rw [← dist_pos, flip_dist hσ, dist_pos]

theorem awayLowS_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    awayLowS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) (σ * κ) =
      (awayLowS p O κ).image (fun x => (flipX σ x.1, x.2)) := by
  have e : ∀ x : P, σ * κ * (flipX σ x 0 - flipX σ p 0) = κ * (x 0 - p 0) := by
    intro x; rw [f0, f0]; linear_combination (κ * (x 0 - p 0)) * pm_sq hσ
  ext y
  simp only [mem_low, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [e] at h2
    rw [f1, f1] at h3
    exact ⟨x, ⟨hx, (flip_ne hσ _ _).1 h1, h2, h3⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1, h2, h3⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, (flip_ne hσ _ _).2 h1, ?_, ?_⟩
    · simp only; rw [e]; exact h2
    · simp only; rw [f1, f1]; exact h3

/-- **(d)** Reflection invariance: the side is reflected with the view. -/
theorem upAngle'_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    upAngle' (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) (σ * κ) = upAngle' p O κ := by
  refine upAngle'_image (flipX σ) p (awayLowS_flip hσ p O κ) fun x => ?_
  unfold lowGap
  simp only [f1, flip_dist hσ]

open Classical in
/-- **(d)** Reflection equivariance of the move. -/
theorem upDest'_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) (t h : ℝ) :
    upDest' (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) (σ * t) h =
      flipX σ (upDest' p O t h) := by
  have ha : upAngle' (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) (-(σ * t)) =
      upAngle' p O (-t) := by
    rw [← upAngle'_flip hσ p O (-t)]; congr 1; ring
  have ht : (∃ x ∈ touchS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))),
      σ * t * (x.1 0 - flipX σ p 0) ≤ 0) ↔ ∃ x ∈ touchS p O, t * (x.1 0 - p 0) ≤ 0 := by
    have e : ∀ x : P, σ * t * (flipX σ x 0 - flipX σ p 0) = t * (x 0 - p 0) := by
      intro x; rw [f0, f0]; linear_combination (t * (x 0 - p 0)) * pm_sq hσ
    unfold touchS oth
    constructor
    · rintro ⟨y, hy, h2⟩
      obtain ⟨hy, h3⟩ := Finset.mem_filter.1 hy
      obtain ⟨hy, h4⟩ := Finset.mem_filter.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only at h2 h3 h4
      rw [e] at h2
      rw [flip_dist hσ] at h3
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, (flip_ne hσ _ _).1 h4⟩, h3⟩, h2⟩
    · rintro ⟨x, hx, h2⟩
      obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      refine ⟨(flipX σ x.1, x.2), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ hx, (flip_ne hσ _ _).2 h4⟩, ?_⟩, ?_⟩
      · simp only; rw [flip_dist hσ]; exact h3
      · simp only; rw [e]; exact h2
  unfold upDest'
  rw [ha]
  by_cases hc : ∃ x ∈ touchS p O, t * (x.1 0 - p 0) ≤ 0
  · rw [ite_eq_left hc, ite_eq_left (ht.2 hc)]
    ext i
    fin_cases i
    · simp [flipX]; ring
    · simp [flipX]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (ht.1 h)]
    ext i; fin_cases i <;> simp [flipX]

/-! ## The witness views -/

namespace W3464

/-- The view of #3464 (dodge) and #3465 (alignment): mover at `(0,0)`, touching `(-2,0)`, a robot just
below the line at `(2,-1/100)`, pivots `(-14,9)` and `(12,9)`.  The lean side is `+1`. -/
def O : Finset (P × Col) :=
  {(!₂[0, 0], cOff), (!₂[-2, 0], cOff), (!₂[2, -1 / 100], cOff), (!₂[-14, 9], cPivot),
    (!₂[12, 9], cPivot)}

theorem sep {x : P × Col} (hx : x ∈ O) (hne : x.1 ≠ (!₂[0, 0] : P)) :
    2 ≤ dist x.1 (!₂[0, 0] : P) := by
  have key : ∀ a b : ℝ, 4 ≤ a ^ 2 + b ^ 2 → 2 ≤ dist (!₂[a, b] : P) !₂[0, 0] := by
    intro a b h
    have h1 := dsq (!₂[a, b] : P) !₂[0, 0]
    rw [v0, v1, v0, v1, sub_zero, sub_zero] at h1
    nlinarith [dist_nonneg (x := (!₂[a, b] : P)) (y := !₂[0, 0])]
  unfold O at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals exact key _ _ (by norm_num)

/-- **(b)** The leg is at distance more than `2`, after its start, from every robot of the view. -/
theorem clear : ∀ x ∈ O, x.1 ≠ (!₂[0, 0] : P) →
    ∀ z ∈ segment ℝ (!₂[0, 0] : P) (upDest' !₂[0, 0] O 1 3), z ≠ !₂[0, 0] → 2 < dist z x.1 := by
  intro x hx hne z hz hzp
  by_cases hlow : x.1 1 ≤ (!₂[0, 0] : P) 1
  · exact upDest'_clear (Or.inl rfl) (by norm_num) hx hlow (sep hx hne) z hz hzp
  · refine upDest'_clear_high O (T := 1) (by norm_num) ?_ z hz
    unfold O at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    revert hlow
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The lean of that view is still strictly positive. -/
theorem lean_pos : 0 < upAngle' !₂[0, 0] O (-1) := by
  apply upAngle'_pos
  intro x hx h1
  obtain ⟨hx, h2, h3, -⟩ := mem_low.1 hx
  unfold O at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h2
  all_goals revert h1 h3; norm_num

end W3464

namespace W3815b

/-- The robot `l` of `ownscratch/lane1/witness_3815b.lean`. -/
def pL : P := !₂[-1, -10]
/-- The robot `i` of the witness. -/
def pI : P := !₂[1, -10]
/-- The view of `l` at its *Look*. -/
def Ol : Finset (P × Col) :=
  {(!₂[-30, 0], cPivot), (!₂[30, 0], cPivot), (!₂[-35, -10], cOff), (pL, cOff), (pI, cOff)}
/-- The view of `i` at its *Look*. -/
def Oi : Finset (P × Col) :=
  {(!₂[-30, 0], cPivot), (!₂[30, 0], cPivot), (pL, cMv1), (pI, cOff), (!₂[35, -10], cOff)}

theorem pivs_Ol : pivs Ol = {(!₂[-30, 0], cPivot), (!₂[30, 0], cPivot)} := by
  unfold pivs Ol
  simp [Finset.filter_insert, Finset.filter_singleton, pivFam, cPivot, cPrefree, cOff, cFree, cExpansion,
    cPemove, cExpanded]
theorem pivs_Oi : pivs Oi = {(!₂[-30, 0], cPivot), (!₂[30, 0], cPivot)} := by
  unfold pivs Oi
  simp [Finset.filter_insert, Finset.filter_singleton, pivFam, cPivot, cPrefree, cOff, cMv1, cFree,
    cExpansion, cPemove, cExpanded]
theorem sgn_l : sgn (pL 0 - cx Ol) = -1 := by
  have : cx Ol = 0 := by unfold cx pxMin pxMax; rw [pivs_Ol]; norm_num
  rw [this]; norm_num [sgn, pL]
theorem sgn_i : sgn (pI 0 - cx Oi) = 1 := by
  have : cx Oi = 0 := by unfold cx pxMin pxMax; rw [pivs_Oi]; norm_num
  rw [this]; norm_num [sgn, pI]

theorem touch : dist pI pL = 2 := by
  have h := dsq pI pL
  unfold pI pL at *
  rw [v0, v1, v0, v1] at h
  nlinarith [dist_nonneg (x := (!₂[1, -10] : P)) (y := !₂[-1, -10])]

theorem ne : pI ≠ pL := by
  intro h; have := touch; rw [h, dist_self] at this; norm_num at this

theorem angle_l : 0 < upAngle' pL Ol (- -1) := by
  apply upAngle'_pos
  intro x hx h1
  obtain ⟨hx, h2, h3, -⟩ := mem_low.1 hx
  unfold Ol at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num [pL] at h1
  · norm_num [pL] at h1
  · apply two_lt; norm_num [pL]
  · exact absurd rfl h2
  · norm_num [pL, pI] at h3

theorem angle_i : 0 < upAngle' pI Oi (-1) := by
  apply upAngle'_pos
  intro x hx h1
  obtain ⟨hx, h2, h3, -⟩ := mem_low.1 hx
  unfold Oi at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · norm_num [pI] at h1
  · norm_num [pI] at h1
  · norm_num [pL, pI] at h3
  · exact absurd rfl h2
  · apply two_lt; norm_num [pI]

theorem lean_l : 0 < -1 * (upDest' pL Ol (-1) 3 0 - pL 0) := by
  refine upDest'_lean_pos (Or.inr rfl) (by norm_num) ⟨(pI, cOff), ?_, ?_⟩ angle_l
  · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨by unfold Ol; simp, ne⟩, touch⟩
  · norm_num [pL, pI]

theorem lean_i : 0 < 1 * (upDest' pI Oi 1 3 0 - pI 0) := by
  refine upDest'_lean_pos (Or.inl rfl) (by norm_num) ⟨(pL, cMv1), ?_, ?_⟩ angle_i
  · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨by unfold Oi; simp, ne.symm⟩, by
      rw [dist_comm]; exact touch⟩
  · norm_num [pL, pI]

/-- **(c)** On the views of W3815b the two dodge legs are at distance more than `2` except when both
robots are at their starts: the strict clause of `SepAt` holds. -/
theorem legs_separate :
    ∀ z ∈ segment ℝ pI (upDest' pI Oi (sgn (pI 0 - cx Oi)) 3),
      ∀ y ∈ segment ℝ pL (upDest' pL Ol (sgn (pL 0 - cx Ol)) 3), (z = pI ∧ y = pL) ∨ 2 < dist z y := by
  rw [sgn_i, sgn_l]
  exact legs_diverge (Or.inl rfl) (by norm_num [pL, pI]) lean_i lean_l

/-- Clause (h) of `dodge_post` for `j = l` holds through its fourth disjunct. -/
theorem clause_h : ∀ y ∈ segment ℝ pL (upDest' pL Ol (sgn (pL 0 - cx Ol)) 3),
    sgn (pI 0 - cx Oi) * (y 0 - pI 0) ≤ -2 ∧
      0 < sgn (pI 0 - cx Oi) * (upDest' pI Oi (sgn (pI 0 - cx Oi)) 3 0 - pI 0) := by
  rw [sgn_i, sgn_l]
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨?_, lean_i⟩
  have h := lean_l
  obtain rfl : a = 1 - b := by linarith
  have e : ((1 - b) • pL + b • upDest' pL Ol (-1) 3) 0 = pL 0 + b * (upDest' pL Ol (-1) 3 0 - pL 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]
  have h1 := mul_nonneg hb h.le
  have h2 : pL 0 = -1 := by norm_num [pL]
  have h3 : pI 0 = 1 := by norm_num [pI]
  rw [h3]
  nlinarith

end W3815b

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.UpAngleFeas
