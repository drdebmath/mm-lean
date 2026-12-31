module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass2
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass3
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MemRest
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Cautious square formation, class 6 (Flowing): waypoints, moves, reservations

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 p. 4 (Flowing); own repaired program | `squareVocab_way_six` : `WayAt squareVocab 6` | PROVED, no hypothesis |
| own invariant of `AsyncSquarePolicyTwo` | `squareVocab_step_six` : `StepAt squareVocab 6` | PROVED, no hypothesis |
| own invariant of `AsyncSquarePolicyTwo` | `squareVocab_keep_six` : `KeepAt squareVocab 6` | PROVED, no hypothesis |

The rule `FlowingRule` and the invariant `Held` are OUR OWN repaired program and invariant, not the
printed ones. The nominal moves and the classes are those of Mamino2016Square §§3–4, pp. 3–4. The
results are for `squareVocab` only, not for a general vocabulary. No survey row is proved here.
The other classes, `ExitOnce`, `NoStallAt` and `FinishOne` are NOT proved here.

## Coordinates

A Flowing configuration is `fwCfg o u s a b c e` with `a, b, c, e ≥ 0`: robots `0, 1, 2, 3` are at
`(1, a)`, `(b, 1)`, `(-1, c)`, `(e, -1)` in the frame with origin `o`, first axis `u` and second axis
`s • quarterTurn u`, `s = ±1`. The targets are `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)`, so
`a, b, c, e` are the excesses. The configuration is strictly convex when four turns are positive
(`FwCvx`), and its diagonals are orthogonal exactly when `a + b = c + e`. The class is 6 exactly
when no two adjacent robots are finished (`FwZero`) and no thin hexagon fits (`FwThin`).

## Proof

* The rule does not depend on the Flowing labelling (`rule_perm`), and every robot that it moves is
  robot `2` of a suitable labelling (`normal_form`). So one move of robot `2` is enough.
* Robot `2` meets an obstacle exactly when `2 ≤ a * (1 + b)`, robot `3` when `2 ≤ b * (1 + a)`.
* If one robot moves alone (`FwAlone`), it stops at the first class change. The others stay.
* If both `2` and `3` move (`FwBoth`), the class stays 6 until `c + e = a + b`, because a thin
  hexagon with extremes `2`, `3` would have been there before the move (`long_mono`). With
  `a + b < c + e` both stop at the meeting level, so the class changes only when both have arrived.
* After a move the class is at most 6. If it dropped, every robot has its own place booked
  (`self_held`). Only robot `0` unfinished gives Pinwheel; there robot `0` stays by the carried
  reservation `SweepCarry`. Robots `0` and `1` unfinished gives Scissors.
* At class 6 none of the three cases of `Carried` applies (`held_six`), so every reservation is on
  the way to a waypoint.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans

/-! ## Coordinates of the target square -/

/-- The point with coordinates `(α, β)` in the frame with origin `o`, first axis `u` and second
axis `s • quarterTurn u`. -/
noncomputable def fwPt (o u : P) (s α β : ℝ) : P := o + α • u + (s * β) • quarterTurn u

/-- Four robots on the guidelines of the square with targets `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)`.
The signed distances of robots `0, 1, 2, 3` in one sense of rotation are `a, -b, -c, e`. -/
noncomputable def fwCfg (o u : P) (s a b c e : ℝ) : Config 4 :=
  ![fwPt o u s 1 a, fwPt o u s b 1, fwPt o u s (-1) c, fwPt o u s e (-1)]

/-- The four turns at robots `0`, `1`, `2`, `3` are positive. -/
def FwCvx (a b c e : ℝ) : Prop :=
  0 < 2 - b - e + a * (e - b) ∧ 0 < 2 - a - c + b * (c - a) ∧
    0 < 2 + b + e + c * (b - e) ∧ 0 < 2 + a + c + e * (a - c)

section Frame

variable {o u : P} {s : ℝ}

private theorem pt_dot (hs : s * s = 1) (α β α' β' γ δ γ' δ' : ℝ) :
    sqDot (fwPt o u s α β - fwPt o u s α' β') (fwPt o u s γ δ - fwPt o u s γ' δ') =
      sqDot u u * ((α - α') * (γ - γ') + (β - β') * (δ - δ')) := by
  simp only [fwPt, dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1]
  linear_combination (β - β') * (δ - δ') * (u 0 ^ 2 + u 1 ^ 2) * hs

private theorem pt_cross (α β α' β' γ δ γ' δ' : ℝ) :
    sqCross (fwPt o u s α β - fwPt o u s α' β') (fwPt o u s γ δ - fwPt o u s γ' δ') =
      s * sqDot u u * ((α - α') * (δ - δ') - (β - β') * (γ - γ')) := by
  simp only [fwPt, sqCross, dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    qt0, qt1]
  ring

private theorem pt_orient (α β α' β' α'' β'' : ℝ) :
    orient (fwPt o u s α β) (fwPt o u s α' β') (fwPt o u s α'' β'') =
      s * sqDot u u * ((α' - α) * (β'' - β) - (β' - β) * (α'' - α)) := pt_cross _ _ _ _ _ _ _ _

private theorem s_ne (hs : s * s = 1) : s ≠ 0 := by rintro rfl; simp at hs

private theorem pt_inj (hu : u ≠ 0) (hs : s * s = 1) {α β α' β' : ℝ} :
    fwPt o u s α β = fwPt o u s α' β' ↔ α = α' ∧ β = β' := by
  constructor
  · intro h
    have h1 := pt_dot (o := o) (u := u) hs α β α' β' α β α' β'
    rw [h, sub_self, dot_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (dot_self_pos hu).ne'
    constructor <;> nlinarith [sq_nonneg (α - α'), sq_nonneg (β - β')]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pt_surj (hu : u ≠ 0) (hs : s * s = 1) (p : P) :
    ∃ α β, p = fwPt o u s α β := by
  have hN := (dot_self_pos hu).ne'
  refine ⟨sqDot (p - o) u / sqDot u u, s * (sqDot (p - o) (quarterTurn u) / sqDot u u), ?_⟩
  have e : s * (s * (sqDot (p - o) (quarterTurn u) / sqDot u u)) =
      sqDot (p - o) (quarterTurn u) / sqDot u u := by
    rw [← mul_assoc, hs, one_mul]
  unfold fwPt
  rw [e]
  apply eq_of_dots hu
  · rw [dot_add, dot_add, dot_smul, dot_smul, dot_qt_self', dot_sub, div_mul_cancel₀ _ hN]
    ring
  · rw [dot_add, dot_add, dot_smul, dot_smul, dot_qt_self, dot_qt_qt, div_mul_cancel₀ _ hN]
    simp only [dot_sub]
    ring

private theorem pt_line (α β α' β' t : ℝ) : fwPt o u s α β + t • (fwPt o u s α' β' - fwPt o u s α β) =
    fwPt o u s (α + t * (α' - α)) (β + t * (β' - β)) := by
  unfold fwPt; module

private theorem pt_seg {α β α' β' : ℝ} {p : P} :
    p ∈ segment ℝ (fwPt o u s α β) (fwPt o u s α' β') ↔
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = fwPt o u s (α + t * (α' - α)) (β + t * (β' - β)) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, pt_line _ _ _ _ _⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, pt_line _ _ _ _ _⟩

/-- The way of robot `2` from level `c` down to level `m`. -/
private theorem seg_two {c m : ℝ} (h : m ≤ c) {p : P} :
    p ∈ segment ℝ (fwPt o u s (-1) c) (fwPt o u s (-1) m) ↔
      ∃ r, m ≤ r ∧ r ≤ c ∧ p = fwPt o u s (-1) r := by
  rw [pt_seg]
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    refine ⟨c + t * (m - c), ?_, ?_, by rw [sub_self, mul_zero, add_zero]⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · rintro ⟨r, h0, h1, rfl⟩
    rcases h.eq_or_lt with rfl | h
    · obtain rfl := le_antisymm h0 h1
      exact ⟨0, le_rfl, zero_le_one, by simp⟩
    · have hd : (0 : ℝ) < c - m := sub_pos.2 h
      refine ⟨(c - r) / (c - m), div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith), ?_⟩
      congr 1
      · ring
      · field_simp; ring

private theorem pt_dist (hs : s * s = 1) (α β α' β' : ℝ) :
    dist (fwPt o u s α β) (fwPt o u s α' β') =
      √((α - α') ^ 2 + (β - β') ^ 2) * √(sqDot u u) := by
  rw [← Real.sqrt_mul (by positivity), dist_eq_norm, @norm_eq_sqrt_real_inner]
  congr 1
  exact (pt_dot hs _ _ _ _ _ _ _ _).trans (by ring)

variable {a b c e : ℝ}

private theorem cfg_cycle (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) :
    StrictCycle (fwCfg o u s a b c e) := by
  have hN := dot_self_pos hu
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 : orient (fwCfg o u s a b c e 0) (fwCfg o u s a b c e 1) (fwCfg o u s a b c e 2) =
      s * (sqDot u u * (2 - a - c + b * (c - a))) := (pt_orient _ _ _ _ _ _).trans (by ring)
  have e1 : orient (fwCfg o u s a b c e 1) (fwCfg o u s a b c e 2) (fwCfg o u s a b c e 3) =
      s * (sqDot u u * (2 + b + e + c * (b - e))) := (pt_orient _ _ _ _ _ _).trans (by ring)
  have e2 : orient (fwCfg o u s a b c e 2) (fwCfg o u s a b c e 3) (fwCfg o u s a b c e 0) =
      s * (sqDot u u * (2 + a + c + e * (a - c))) := (pt_orient _ _ _ _ _ _).trans (by ring)
  have e3 : orient (fwCfg o u s a b c e 3) (fwCfg o u s a b c e 0) (fwCfg o u s a b c e 1) =
      s * (sqDot u u * (2 - b - e + a * (e - b))) := (pt_orient _ _ _ _ _ _).trans (by ring)
  have p0 := mul_pos hN h0
  have p1 := mul_pos hN h1
  have p2 := mul_pos hN h2
  have p3 := mul_pos hN h3
  refine strictCycle_iff.2 ?_
  unfold PosCyc NegCyc
  rw [e0, e1, e2, e3]
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem cfg_perp (hu : u ≠ 0) (hs : s * s = 1) :
    DiagPerp (fwCfg o u s a b c e) ↔ a + b = c + e := by
  have e0 : sqDot (fwCfg o u s a b c e 2 - fwCfg o u s a b c e 0)
      (fwCfg o u s a b c e 3 - fwCfg o u s a b c e 1) = sqDot u u * (2 * (a + b - (c + e))) :=
    (pt_dot hs _ _ _ _ _ _ _ _).trans (by ring)
  unfold DiagPerp
  rw [e0]
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left (dot_self_pos hu).ne'
    linarith
  · intro h; rw [h]; ring

private theorem cfg_sl (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e) :
    SquareLabelling (fwCfg o u s a b c e) :=
  ⟨cfg_cycle hu hs h, fun h' => hp ((cfg_perp hu hs).1 h')⟩

private theorem cfg_W (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) :
    W (fwCfg o u s a b c e) = (s * (a + b - c - e)) • quarterTurn u := by
  have hN := dot_self_pos hu
  have e3 : orient (fwCfg o u s a b c e 3) (fwCfg o u s a b c e 0) (fwCfg o u s a b c e 1) =
      s * (sqDot u u * (2 - b - e + a * (e - b))) := (pt_orient _ _ _ _ _ _).trans (by ring)
  have p0 := mul_pos hN h.1
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · have hp : Pos (fwCfg o u 1 a b c e) := by
      unfold Pos; rw [cross_pos_eq, e3]; linarith
    rw [W_pos hp]
    change fwPt o u 1 1 a - fwPt o u 1 (-1) c - quarterTurn (fwPt o u 1 e (-1) - fwPt o u 1 b 1) = _
    unfold fwPt
    apply P_ext <;> simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qt0,
      qt1] <;> ring
  · have hp : ¬ Pos (fwCfg o u (-1) a b c e) := by
      unfold Pos; rw [cross_pos_eq, e3]; linarith
    rw [W_npos hp]
    change fwPt o u (-1) 1 a - fwPt o u (-1) (-1) c +
      quarterTurn (fwPt o u (-1) e (-1) - fwPt o u (-1) b 1) = _
    unfold fwPt
    apply P_ext <;> simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qt0,
      qt1] <;> ring

private theorem pt_dots (α β : ℝ) : sqDot (fwPt o u s α β) u = sqDot o u + α * sqDot u u ∧
    sqDot (fwPt o u s α β) (quarterTurn u) = sqDot o (quarterTurn u) + s * β * sqDot u u := by
  unfold fwPt
  rw [dot_add, dot_add, dot_smul, dot_smul, dot_qt_self', dot_add, dot_add, dot_smul, dot_smul,
    dot_qt_self, dot_qt_qt]
  constructor <;> ring

private theorem cfg_vt (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e) :
    targetCentre (fwCfg o u s a b c e) = fwPt o u s 0 0 ∧
    vertexTarget (fwCfg o u s a b c e) 0 = fwPt o u s 1 0 ∧
    vertexTarget (fwCfg o u s a b c e) 1 = fwPt o u s 0 1 ∧
    vertexTarget (fwCfg o u s a b c e) 2 = fwPt o u s (-1) 0 ∧
    vertexTarget (fwCfg o u s a b c e) 3 = fwPt o u s 0 (-1) := by
  have hv := W_ne (cfg_sl (o := o) hu hs h hp)
  have hl : s * (a + b - c - e) ≠ 0 := mul_ne_zero (s_ne hs) fun h' => hp (by linarith)
  obtain ⟨c0, c1, a0, b0, a1, b1, a2, b2, a3, b3⟩ := vt_dots hv
  rw [cfg_W hu hs h] at c0 c1 a0 b0 a1 b1 a2 b2 a3 b3
  simp only [qt_smul, qt_qt, dot_smul_r, dot_neg_r] at c0 c1 a0 b0 a1 b1 a2 b2 a3 b3
  have y0 : fwCfg o u s a b c e 0 = fwPt o u s 1 a := rfl
  have y1 : fwCfg o u s a b c e 1 = fwPt o u s b 1 := rfl
  have y2 : fwCfg o u s a b c e 2 = fwPt o u s (-1) c := rfl
  have y3 : fwCfg o u s a b c e 3 = fwPt o u s e (-1) := rfl
  simp only [y0, y1, y2, y3, (pt_dots _ _).1, (pt_dots _ _).2] at c0 c1 a0 b0 a1 b1 a2 b2 a3 b3
  have fin : ∀ {p : P} {α β : ℝ},
      s * (a + b - c - e) * sqDot p u =
        s * (a + b - c - e) * (sqDot o u + α * sqDot u u) →
      s * (a + b - c - e) * sqDot p (quarterTurn u) =
        s * (a + b - c - e) * (sqDot o (quarterTurn u) + s * β * sqDot u u) →
      p = fwPt o u s α β := fun h1 h2 =>
    eq_of_dots hu ((mul_left_cancel₀ hl h1).trans (pt_dots _ _).1.symm)
      ((mul_left_cancel₀ hl h2).trans (pt_dots _ _).2.symm)
  refine ⟨fin ?_ ?_, fin ?_ ?_, fin ?_ ?_, fin ?_ ?_, fin ?_ ?_⟩ <;> linarith

end Frame

/-- Every square labelling is given by coordinates in the frame of its target square. -/
private theorem cfg_ex {y : Config 4} (hy : SquareLabelling y) :
    ∃ (o u : P) (s a b c e : ℝ), u ≠ 0 ∧ s * s = 1 ∧ y = fwCfg o u s a b c e ∧ FwCvx a b c e ∧
      a + b ≠ c + e := by
  have hv := W_ne hy
  have hN := dot_self_pos hv
  have hA : sqDot (y 1) (W y) - sqDot (y 3) (W y) ≠ 0 := by rw [a13_eq]; exact hy.2
  obtain ⟨c0, c1, -⟩ := vt_dots hv
  obtain ⟨s, hs, hB, hsg⟩ : ∃ s : ℝ, s * s = 1 ∧
      sqDot (y 0) (quarterTurn (W y)) - sqDot (y 2) (quarterTurn (W y)) =
        -(s * (sqDot (y 1) (W y) - sqDot (y 3) (W y))) ∧
      (0 < s * orient (y 0) (y 1) (y 2) ∧ 0 < s * orient (y 1) (y 2) (y 3) ∧
        0 < s * orient (y 2) (y 3) (y 0) ∧ 0 < s * orient (y 3) (y 0) (y 1)) := by
    by_cases hp : Pos y
    · obtain ⟨t0, t1, t2, t3⟩ := posCyc_of_pos hy.1 hp
      refine ⟨1, by norm_num, by rw [(rel_pos hp).1]; ring, ?_⟩
      simp only [one_mul]; exact ⟨t0, t1, t2, t3⟩
    · obtain ⟨t0, t1, t2, t3⟩ := negCyc_of_not_pos hy.1 hp
      refine ⟨-1, by norm_num, by rw [(rel_npos hp).1]; ring, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨A, hAd⟩ : ∃ A, A = (sqDot (y 1) (W y) - sqDot (y 3) (W y)) / 2 := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := by rw [hAd]; exact div_ne_zero hA two_ne_zero
  have hB' : sqDot (y 0) (quarterTurn (W y)) - sqDot (y 2) (quarterTurn (W y)) =
      -(2 * (s * A)) := by rw [hB, hAd]; ring
  have hsA : -(s * A) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (s_ne hs) hA0)
  let u : P := (-(s * A) / sqDot (W y) (W y)) • quarterTurn (W y)
  have hu : u ≠ 0 := smul_ne_zero (div_ne_zero hsA hN.ne') (qt_ne hv)
  have d1 : ∀ α β, sqDot (fwPt (targetCentre y) u s α β) (W y) =
      sqDot (targetCentre y) (W y) + β * A := fun α β => by
    simp only [fwPt, u, dot_add, dot_smul, qt_smul, qt_qt, dot_neg, dot_qt_self']
    field_simp
    linear_combination β * A * sqDot (W y) (W y) * hs
  have d2 : ∀ α β, sqDot (fwPt (targetCentre y) u s α β) (quarterTurn (W y)) =
      sqDot (targetCentre y) (quarterTurn (W y)) + α * -(s * A) := fun α β => by
    simp only [fwPt, u, dot_add, dot_smul, qt_smul, qt_qt, dot_neg, dot_qt_self, dot_qt_qt]
    field_simp
    ring
  have key : ∀ {i : Fin 4} {α β : ℝ}, sqDot (y i) (W y) = sqDot (targetCentre y) (W y) + β * A →
      sqDot (y i) (quarterTurn (W y)) =
        sqDot (targetCentre y) (quarterTurn (W y)) + α * -(s * A) →
      y i = fwPt (targetCentre y) u s α β := fun h1 h2 =>
    eq_of_dots hv (h1.trans (d1 _ _).symm) (h2.trans (d2 _ _).symm)
  have k0 := key (i := 0) (α := 1)
    (β := (sqDot (y 0) (W y) - sqDot (targetCentre y) (W y)) / A)
    (by rw [div_mul_cancel₀ _ hA0]; ring) (by rw [c1]; linarith)
  have k1 := key (i := 1) (β := 1)
    (α := (sqDot (y 1) (quarterTurn (W y)) - sqDot (targetCentre y) (quarterTurn (W y))) /
      -(s * A)) (by rw [c0]; linarith) (by rw [div_mul_cancel₀ _ hsA]; ring)
  have k2 := key (i := 2) (α := -1)
    (β := (sqDot (y 2) (W y) - sqDot (targetCentre y) (W y)) / A)
    (by rw [div_mul_cancel₀ _ hA0]; ring) (by rw [c1]; linarith)
  have k3 := key (i := 3) (β := -1)
    (α := (sqDot (y 3) (quarterTurn (W y)) - sqDot (targetCentre y) (quarterTurn (W y))) /
      -(s * A)) (by rw [c0]; linarith) (by rw [div_mul_cancel₀ _ hsA]; ring)
  generalize (sqDot (y 0) (W y) - sqDot (targetCentre y) (W y)) / A = a at k0
  generalize (sqDot (y 1) (quarterTurn (W y)) - sqDot (targetCentre y) (quarterTurn (W y))) /
    -(s * A) = b at k1
  generalize (sqDot (y 2) (W y) - sqDot (targetCentre y) (W y)) / A = c at k2
  generalize (sqDot (y 3) (quarterTurn (W y)) - sqDot (targetCentre y) (quarterTurn (W y))) /
    -(s * A) = e at k3
  have hM := dot_self_pos hu
  have hyc : y = fwCfg (targetCentre y) u s a b c e := by
    funext i
    fin_cases i
    exacts [k0, k1, k2, k3]
  refine ⟨targetCentre y, u, s, a, b, c, e, hu, hs, hyc, ?_,
    fun h => hy.2 (by rw [hyc]; exact (cfg_perp hu hs).2 h)⟩
  rw [k0, k1, k2, k3] at hsg
  simp only [pt_orient, ← mul_assoc, hs, one_mul] at hsg
  obtain ⟨t0, t1, t2, t3⟩ := hsg
  have t0' := pos_of_mul_pos_right t0 hM.le
  have t1' := pos_of_mul_pos_right t1 hM.le
  have t2' := pos_of_mul_pos_right t2 hM.le
  have t3' := pos_of_mul_pos_right t3 hM.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith


/-! ## Relabelling a strictly convex quadrilateral -/

/-- Two square labellings of the same robots differ by a rotation or a reflection. -/
private theorem square_perm {y : Config 4} (hy : SquareLabelling y) {σ : Fin 4 ≃ Fin 4}
    (hs : SquareLabelling (y ∘ σ)) : (∃ k, ∀ i, σ i = i + k) ∨ ∃ k, ∀ i, σ i = k - i := by
  rcases perm_cases σ with h | h | ⟨a, hA, hB⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hd := diag_neg hs.1
    have hp := side_pos hy.1 a
    simp only [Function.comp_apply] at hd
    rcases hA with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rcases hB with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
      rw [h0, h1, h2, h3] at hd
    · linarith
    · rw [mul_comm] at hd; linarith
    · rw [orient_swap (y a) (y (a + 1)) (y (a + 2)), orient_swap (y a) (y (a + 1)) (y (a + 3)),
        neg_mul_neg] at hd
      linarith
    · rw [orient_swap (y a) (y (a + 1)) (y (a + 2)), orient_swap (y a) (y (a + 1)) (y (a + 3)),
        neg_mul_neg, mul_comm] at hd
      linarith

private theorem opp_index : ∀ k : Fin 4, 2 + k = 0 + k + 2 ∧ k - 2 = k - 0 + 2 := by decide

private theorem centre_perm {y : Config 4} (hy : SquareLabelling y) {σ : Fin 4 ≃ Fin 4}
    (hs : SquareLabelling (y ∘ σ)) : targetCentre (y ∘ σ) = targetCentre y := by
  refine pin_tc_comp hy σ hs ?_
  rcases square_perm hy hs with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, hk]; exact (opp_index k).1
  · rw [hk, hk]; exact (opp_index k).2

private theorem rel_perm {y : Config 4} (hy : SquareLabelling y) {σ : Fin 4 ≃ Fin 4}
    (hs : SquareLabelling (y ∘ σ)) (i j : Fin 4) :
    (Concordant (y ∘ σ) i j ↔ Concordant y (σ i) (σ j)) ∧
    (Convergent (y ∘ σ) i j ↔ Convergent y (σ i) (σ j)) ∧
    (Divergent (y ∘ σ) i j ↔ Divergent y (σ i) (σ j)) := by
  obtain ⟨ht, hg⟩ := (guideline_geometry hy).2 σ hs
  have hd : ∀ i, signedDistance (y ∘ σ) i = signedDistance y (σ i) := SquareThinExit.sd_perm hy hs
  have hc : Convergent (y ∘ σ) i j ↔ Convergent y (σ i) (σ j) := by
    unfold Convergent Discordant
    rw [hd, hd, ht, ht, hg, hg]; rfl
  refine ⟨by unfold Concordant; rw [hd, hd], hc, ?_⟩
  unfold Divergent
  rw [hc]
  unfold Discordant Finished
  rw [hd, hd]

private theorem conv_comm {y : Config 4} {i j : Fin 4} : Convergent y i j ↔ Convergent y j i := by
  unfold Convergent Discordant
  constructor <;> rintro ⟨h, g, ⟨h1, h2⟩, h3, h4⟩ <;>
    exact ⟨by rwa [mul_comm], g, ⟨h2, h1⟩, h4, h3⟩

private theorem div_comm' {y : Config 4} {i j : Fin 4} : Divergent y i j ↔ Divergent y j i := by
  unfold Divergent
  rw [conv_comm, and_comm (a := Finished y i)]
  unfold Discordant
  rw [mul_comm]

/-! ## Signs -/

section Signs

variable {o u : P} {s a b c e : ℝ}

private theorem vseg (hu : u ≠ 0) (hs : s * s = 1) (α x : ℝ) :
    (fwPt o u s α 0 ∈ segment ℝ (fwPt o u s α x) (fwPt o u s α 1) ↔ x ≤ 0) ∧
    (fwPt o u s α 0 ∈ segment ℝ (fwPt o u s α x) (fwPt o u s α (-1)) ↔ 0 ≤ x) ∧
    (fwPt o u s 0 α ∈ segment ℝ (fwPt o u s x α) (fwPt o u s 1 α) ↔ x ≤ 0) ∧
    (fwPt o u s 0 α ∈ segment ℝ (fwPt o u s x α) (fwPt o u s (-1) α) ↔ 0 ≤ x) := by
  have k1 : ∀ x : ℝ, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 = x + t * (1 - x)) ↔ x ≤ 0 := fun x => by
    constructor
    · rintro ⟨t, h0, h1, h⟩
      by_contra hx
      push Not at hx
      nlinarith [mul_nonneg hx.le (sub_nonneg.2 h1)]
    · intro h
      have hd : 0 < 1 - x := by linarith
      exact ⟨-x / (1 - x), div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith), by
        field_simp; ring⟩
  have k2 : ∀ x : ℝ, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 = x + t * (-1 - x)) ↔ 0 ≤ x := fun x => by
    rw [← neg_nonpos, ← k1 (-x)]
    refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  simp only [pt_seg, pt_inj hu hs, sub_self, mul_zero, add_zero, true_and, and_true]
  exact ⟨k1 x, k2 x, k1 x, k2 x⟩

private theorem cfg_sd (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e) :
    signedDistance (fwCfg o u s a b c e) 0 = s * sqDot u u * -a ∧
    signedDistance (fwCfg o u s a b c e) 1 = s * sqDot u u * b ∧
    signedDistance (fwCfg o u s a b c e) 2 = s * sqDot u u * c ∧
    signedDistance (fwCfg o u s a b c e) 3 = s * sqDot u u * -e := by
  obtain ⟨c0, t0, t1, t2, t3⟩ := cfg_vt (o := o) hu hs h hp
  unfold signedDistance
  rw [c0, t0, t1, t2, t3]
  exact ⟨(pt_cross _ _ _ _ _ _ _ _).trans (by ring), (pt_cross _ _ _ _ _ _ _ _).trans (by ring),
    (pt_cross _ _ _ _ _ _ _ _).trans (by ring), (pt_cross _ _ _ _ _ _ _ _).trans (by ring)⟩

private theorem cfg_guide (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e)
    (α β : ℝ) :
    (fwPt o u s α β ∈ guide (fwCfg o u s a b c e) 0 ↔ α = 1) ∧
    (fwPt o u s α β ∈ guide (fwCfg o u s a b c e) 1 ↔ β = 1) ∧
    (fwPt o u s α β ∈ guide (fwCfg o u s a b c e) 2 ↔ α = -1) ∧
    (fwPt o u s α β ∈ guide (fwCfg o u s a b c e) 3 ↔ β = -1) := by
  have hN := (dot_self_pos hu).ne'
  have hl : s * (a + b - c - e) ≠ 0 := mul_ne_zero (s_ne hs) fun h' => hp (by linarith)
  have k1 : ∀ α' β', Parallel (fwPt o u s α β - fwPt o u s α' β')
      ((s * (a + b - c - e)) • quarterTurn u) ↔ α = α' := fun α' β' => by
    unfold Parallel sqCross
    rw [dot_smul_r, dot_qt_qt, dot_sub, (pt_dots _ _).1, (pt_dots _ _).1]
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hl
      have := (mul_eq_zero.1 (show sqDot u u * (α - α') = 0 by linarith)).resolve_left hN
      linarith
    · rintro rfl; ring
  have k2 : ∀ α' β', Parallel (fwPt o u s α β - fwPt o u s α' β')
      (quarterTurn ((s * (a + b - c - e)) • quarterTurn u)) ↔ β = β' := fun α' β' => by
    unfold Parallel sqCross
    rw [dot_qt_qt, dot_smul_r, dot_sub, (pt_dots _ _).2, (pt_dots _ _).2]
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hl
      have := (mul_eq_zero.1 (show s * sqDot u u * (β - β') = 0 by linarith)).resolve_left
        (mul_ne_zero (s_ne hs) hN)
      linarith
    · rintro rfl; ring
  have hW := cfg_W (o := o) hu hs h
  unfold guide
  simp only [Set.mem_ofPred_eq, guideDir_0, guideDir_1, guideDir_2, guideDir_3, hW]
  exact ⟨k1 _ _, k2 _ _, k1 _ _, k2 _ _⟩

private theorem prod_sign (hs : s * s = 1) (x y : ℝ) :
    s * sqDot u u * x * (s * sqDot u u * y) = sqDot u u ^ 2 * (x * y) := by
  linear_combination sqDot u u ^ 2 * x * y * hs

private theorem cfg_disc (hu : u ≠ 0) (hs : s * s = 1) (x y : ℝ) :
    (s * sqDot u u * x * (s * sqDot u u * y) ≤ 0 ↔ x * y ≤ 0) ∧
    (0 ≤ s * sqDot u u * x * (s * sqDot u u * y) ↔ 0 ≤ x * y) := by
  have hN : 0 < sqDot u u ^ 2 := pow_pos (dot_self_pos hu) 2
  rw [prod_sign hs]
  exact ⟨mul_nonpos_iff_pos_imp_nonpos.trans ⟨fun h => h.1 hN, fun h => ⟨fun _ => h, fun _ => hN.le⟩⟩,
    mul_nonneg_iff_of_pos_left hN⟩

private theorem cfg_conv (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e) :
    (Convergent (fwCfg o u s a b c e) 0 1 ↔ a ≤ 0 ∧ b ≤ 0) ∧
    (Convergent (fwCfg o u s a b c e) 1 2 ↔ 0 ≤ b ∧ c ≤ 0) ∧
    (Convergent (fwCfg o u s a b c e) 2 3 ↔ 0 ≤ c ∧ 0 ≤ e) ∧
    (Convergent (fwCfg o u s a b c e) 3 0 ↔ e ≤ 0 ∧ 0 ≤ a) := by
  obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) hu hs h hp
  obtain ⟨c0, t0, t1, t2, t3⟩ := cfg_vt (o := o) hu hs h hp
  have hg := cfg_guide (o := o) hu hs h hp
  have y0 : fwCfg o u s a b c e 0 = fwPt o u s 1 a := rfl
  have y1 : fwCfg o u s a b c e 1 = fwPt o u s b 1 := rfl
  have y2 : fwCfg o u s a b c e 2 = fwPt o u s (-1) c := rfl
  have y3 : fwCfg o u s a b c e 3 = fwPt o u s e (-1) := rfl
  have V := vseg (o := o) hu hs
  unfold Convergent Discordant
  rw [d0, d1, d2, d3, t0, t1, t2, t3, y0, y1, y2, y3]
  simp only [(cfg_disc hu hs _ _).1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨-, g, ⟨g1, g2⟩, h1, h2⟩
    obtain ⟨α, β, rfl⟩ := pt_surj (o := o) hu hs g
    obtain rfl := (hg _ _).1.1 g1
    obtain rfl := (hg _ _).2.1.1 g2
    exact ⟨(V 1 a).1.1 h1, (V 1 b).2.2.1.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fwPt o u s 1 1, ⟨(hg _ _).1.2 rfl, (hg _ _).2.1.2 rfl⟩,
      (V 1 a).1.2 h1, (V 1 b).2.2.1.2 h2⟩
  · rintro ⟨-, g, ⟨g1, g2⟩, h1, h2⟩
    obtain ⟨α, β, rfl⟩ := pt_surj (o := o) hu hs g
    obtain rfl := (hg _ _).2.1.1 g1
    obtain rfl := (hg _ _).2.2.1.1 g2
    exact ⟨(V 1 b).2.2.2.1 h1, (V (-1) c).1.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fwPt o u s (-1) 1, ⟨(hg _ _).2.1.2 rfl, (hg _ _).2.2.1.2 rfl⟩,
      (V 1 b).2.2.2.2 h1, (V (-1) c).1.2 h2⟩
  · rintro ⟨-, g, ⟨g1, g2⟩, h1, h2⟩
    obtain ⟨α, β, rfl⟩ := pt_surj (o := o) hu hs g
    obtain rfl := (hg _ _).2.2.1.1 g1
    obtain rfl := (hg _ _).2.2.2.1 g2
    exact ⟨(V (-1) c).2.1.1 h1, (V (-1) e).2.2.2.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fwPt o u s (-1) (-1), ⟨(hg _ _).2.2.1.2 rfl, (hg _ _).2.2.2.2 rfl⟩,
      (V (-1) c).2.1.2 h1, (V (-1) e).2.2.2.2 h2⟩
  · rintro ⟨-, g, ⟨g1, g2⟩, h1, h2⟩
    obtain ⟨α, β, rfl⟩ := pt_surj (o := o) hu hs g
    obtain rfl := (hg _ _).2.2.2.1 g1
    obtain rfl := (hg _ _).1.1 g2
    exact ⟨(V (-1) e).2.2.1.1 h1, (V 1 a).2.1.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fwPt o u s 1 (-1), ⟨(hg _ _).2.2.2.2 rfl, (hg _ _).1.2 rfl⟩,
      (V (-1) e).2.2.1.2 h1, (V 1 a).2.1.2 h2⟩

private theorem sd_zero (hu : u ≠ 0) (hs : s * s = 1) (x : ℝ) : s * sqDot u u * x = 0 ↔ x = 0 :=
  ⟨fun h => (mul_eq_zero.1 h).resolve_left (mul_ne_zero (s_ne hs) (dot_self_pos hu).ne'),
    fun h => by rw [h, mul_zero]⟩

private theorem div_real {x y : ℝ} : (-x * y ≤ 0 ∧ (¬ (x ≤ 0 ∧ y ≤ 0) ∨ x = 0 ∧ y = 0)) ↔
    0 ≤ x ∧ 0 ≤ y := by
  constructor
  · rintro ⟨h, h1 | ⟨h1, h2⟩⟩
    · rcases le_or_gt x 0 with hx | hx
      · have hy : 0 < y := not_le.1 fun hy => h1 ⟨hx, hy⟩
        exact ⟨by nlinarith, hy.le⟩
      · exact ⟨hx.le, by nlinarith⟩
    · exact ⟨h1.ge, h2.ge⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    by_cases h : x ≤ 0 ∧ y ≤ 0
    · exact Or.inr ⟨le_antisymm h.1 h1, le_antisymm h.2 h2⟩
    · exact Or.inl h

private theorem cfg_div (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (hp : a + b ≠ c + e) :
    (Divergent (fwCfg o u s a b c e) 0 1 ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    (Divergent (fwCfg o u s a b c e) 1 2 ↔ b ≤ 0 ∧ 0 ≤ c) ∧
    (Divergent (fwCfg o u s a b c e) 2 3 ↔ c ≤ 0 ∧ e ≤ 0) ∧
    (Divergent (fwCfg o u s a b c e) 3 0 ↔ 0 ≤ e ∧ a ≤ 0) := by
  obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) hu hs h hp
  obtain ⟨c1, c2, c3, c4⟩ := cfg_conv (o := o) hu hs h hp
  unfold Divergent
  rw [c1, c2, c3, c4]
  unfold Discordant Finished
  rw [d0, d1, d2, d3]
  simp only [(cfg_disc hu hs _ _).1, sd_zero hu hs, neg_eq_zero]
  refine ⟨div_real, ?_, ?_, ?_⟩
  · have := div_real (x := -b) (y := c)
    simp only [neg_neg, neg_nonpos, neg_eq_zero, neg_nonneg] at this
    exact this
  · have := div_real (x := -c) (y := -e)
    simp only [neg_neg, neg_nonpos, neg_eq_zero, neg_nonneg] at this
    exact this
  · have := div_real (x := e) (y := -a)
    simp only [neg_nonpos, neg_eq_zero, neg_nonneg] at this
    rw [← this]

end Signs


/-! ## The class in coordinates -/

/-- `y` is a Flowing configuration with coordinates `a, b, c, e` in the frame `o, u, s`. -/
structure FwAt (y : Config 4) (o u : P) (s a b c e : ℝ) : Prop where
  hu : u ≠ 0
  hs : s * s = 1
  eq : y = fwCfg o u s a b c e
  cvx : FwCvx a b c e
  np : a + b ≠ c + e
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  e0 : 0 ≤ e

/-- Two adjacent robots are at their targets, so a class below Flowing fits. -/
def FwZero (a b c e : ℝ) : Prop := a = 0 ∧ b = 0 ∨ b = 0 ∧ c = 0 ∨ c = 0 ∧ e = 0 ∨ e = 0 ∧ a = 0

/-- Two robots are in the closed thin hexagon of the other two. -/
def FwThin (y : Config 4) : Prop :=
  ∃ σ : Fin 4 ≃ Fin 4, InThin (y (σ 0)) (y (σ 1)) (y (σ 2)) ∧ InThin (y (σ 0)) (y (σ 1)) (y (σ 3))

private theorem fits_le {k : ℕ} {y : Config 4} (h : FitsClass k y) : classOf y ≤ k :=
  not_lt.1 fun h' => not_fits_below y h' h

private theorem fits_lab {k : ℕ} {y : Config 4} (σ : Fin 4 ≃ Fin 4) (h : LabelledClass k (y ∘ σ)) :
    classOf y ≤ k := fits_le ⟨σ, h⟩

private theorem cls_perm (y : Config 4) (σ : Fin 4 ≃ Fin 4) : classOf (y ∘ σ) = classOf y :=
  squareVocab_ok.cls_perm y σ

private theorem fw_of_lab {y : Config 4} (h : LabelledClass 6 y) :
    ∃ o u s a b c e, FwAt y o u s a b c e := by
  obtain ⟨o, u, s, a, b, c, e, hu, hs, rfl, hc, hp⟩ := cfg_ex h.1
  obtain ⟨-, hd, hv⟩ := h
  obtain ⟨a0, b0⟩ := (cfg_div hu hs hc hp).1.1 hd
  obtain ⟨c0, e0⟩ := (cfg_conv hu hs hc hp).2.2.1.1 hv
  exact ⟨o, u, s, a, b, c, e, hu, hs, rfl, hc, hp, a0, b0, c0, e0⟩

section Classes

variable {y : Config 4} {o u : P} {s a b c e : ℝ}

private theorem fw_sl (F : FwAt y o u s a b c e) : SquareLabelling y := by
  rw [F.eq]; exact cfg_sl F.hu F.hs F.cvx F.np

private theorem fw_lab (F : FwAt y o u s a b c e) : LabelledClass 6 y := by
  refine ⟨fw_sl F, ?_, ?_⟩ <;> rw [F.eq]
  · exact (cfg_div F.hu F.hs F.cvx F.np).1.2 ⟨F.a0, F.b0⟩
  · exact (cfg_conv F.hu F.hs F.cvx F.np).2.2.1.2 ⟨F.c0, F.e0⟩

private theorem fw_conv (F : FwAt y o u s a b c e) :
    (Convergent y 0 1 ↔ a = 0 ∧ b = 0) ∧ (Convergent y 1 2 ↔ c = 0) ∧
    (Convergent y 3 0 ↔ e = 0) := by
  obtain ⟨h1, h2, -, h4⟩ := cfg_conv (o := o) F.hu F.hs F.cvx F.np
  rw [← F.eq] at h1 h2 h4
  rw [h1, h2, h4]
  have := F.a0; have := F.b0; have := F.c0; have := F.e0
  refine ⟨⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨h.1.le, h.2.le⟩⟩,
    ⟨fun h => by linarith [h.2], fun h => ⟨F.b0, h.le⟩⟩,
    ⟨fun h => by linarith [h.1], fun h => ⟨h.le, F.a0⟩⟩⟩

private theorem fw_div (F : FwAt y o u s a b c e) :
    (Divergent y 1 2 ↔ b = 0) ∧ (Divergent y 2 3 ↔ c = 0 ∧ e = 0) ∧
    (Divergent y 3 0 ↔ a = 0) := by
  obtain ⟨-, h2, h3, h4⟩ := cfg_div (o := o) F.hu F.hs F.cvx F.np
  rw [← F.eq] at h2 h3 h4
  rw [h2, h3, h4]
  have := F.a0; have := F.b0; have := F.c0; have := F.e0
  refine ⟨⟨fun h => by linarith [h.1], fun h => ⟨h.le, F.c0⟩⟩,
    ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨h.1.le, h.2.le⟩⟩,
    ⟨fun h => by linarith [h.2], fun h => ⟨F.e0, h.le⟩⟩⟩

private theorem fw_conc (F : FwAt y o u s a b c e) (h : ∀ i j, Concordant y i j) :
    e = 0 ∧ a = 0 ∨ b = 0 ∧ c = 0 := by
  obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) F.hu F.hs F.cvx F.np
  rw [← F.eq] at d0 d1 d2 d3
  have h01 := h 0 1
  have h02 := h 0 2
  have h31 := h 3 1
  have h32 := h 3 2
  unfold Concordant at h01 h02 h31 h32
  rw [d0, d1] at h01
  rw [d0, d2] at h02
  rw [d3, d1] at h31
  rw [d3, d2] at h32
  rw [(cfg_disc F.hu F.hs _ _).2] at h01 h02 h31 h32
  have za : 0 < b ∨ 0 < c → a = 0 := by
    rintro (h | h) <;> nlinarith [F.a0]
  have ze : 0 < b ∨ 0 < c → e = 0 := by
    rintro (h | h) <;> nlinarith [F.e0]
  by_cases h' : 0 < b ∨ 0 < c
  · exact Or.inl ⟨ze h', za h'⟩
  · push Not at h'
    exact Or.inr ⟨le_antisymm h'.1 F.b0, le_antisymm h'.2 F.c0⟩

/-- For a relabelling that is again a square labelling, the pairs `0 1` and `2 3` go to two
opposite sides of the quadrilateral. -/
private theorem pair_cases (hy : SquareLabelling y) {σ : Fin 4 ≃ Fin 4}
    (hs : SquareLabelling (y ∘ σ)) {Q R : Fin 4 → Fin 4 → Prop} (hQ : ∀ i j, Q i j → Q j i)
    (hR : ∀ i j, R i j → R j i) (h1 : Q (σ 0) (σ 1)) (h2 : R (σ 2) (σ 3)) :
    ((∀ i, σ i = i) ∨ ∀ i, σ i = 1 - i) ∧ Q 0 1 ∧ R 2 3 ∨ Q 2 3 ∧ R 0 1 ∨ Q 1 2 ∧ R 3 0 ∨
      Q 3 0 ∧ R 1 2 := by
  rcases square_perm hy hs with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk, hk] at h1 h2 <;> fin_cases k
  · exact Or.inl ⟨Or.inl fun i => (hk i).trans (add_zero i), h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hQ _ _ h1, hR _ _ h2⟩))
  · exact Or.inl ⟨Or.inr hk, hQ _ _ h1, hR _ _ h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hQ _ _ h1, hR _ _ h2⟩))
  · exact Or.inr (Or.inl ⟨hQ _ _ h1, hR _ _ h2⟩)

private theorem not_fits_four (F : FwAt y o u s a b c e) (hz : ¬ FwZero a b c e) :
    ¬ FitsClass 4 y := by
  rintro ⟨σ, hs, h⟩
  refine hz ?_
  have := fw_conc F fun i j => by
    have := (rel_perm (fw_sl F) hs (σ.symm i) (σ.symm j)).1.1 (h _ _)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
  unfold FwZero; tauto

private theorem not_fits_five (F : FwAt y o u s a b c e) (hz : ¬ FwZero a b c e) :
    ¬ FitsClass 5 y := by
  rintro ⟨σ, hs, h1, h2⟩
  obtain ⟨d1, d2, d3⟩ := fw_div F
  have := pair_cases (fw_sl F) hs (Q := Divergent y) (R := Divergent y)
    (fun _ _ => div_comm'.1) (fun _ _ => div_comm'.1)
    ((rel_perm (fw_sl F) hs 0 1).2.2.1 h1) ((rel_perm (fw_sl F) hs 2 3).2.2.1 h2)
  rw [d1, d2, d3] at this
  refine hz ?_
  unfold FwZero; tauto

private theorem orient_mix (p q x z : P) {m n : ℝ} (h : m + n = 1) :
    orient p q (m • x + n • z) = m * orient p q x + n * orient p q z := by
  obtain rfl : m = 1 - n := by linarith
  simp only [cv_orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem not_fits_one (hy : SquareLabelling y) : ¬ FitsClass 1 y := by
  rintro ⟨σ, hp, x, hx1, hx2⟩
  rcases perm_cases σ with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨i, hA, hB⟩
  · have : (⇑σ) = fun i => i + k := funext hk
    rw [this] at hp
    exact (compat_rotk hy k).2.2 hp
  · have : (⇑σ) = fun i => k - i := funext hk
    rw [this] at hp
    exact (compat_refl hy k).2.2 hp
  · have hp' := side_pos hy.1 i
    have e1 : x ∈ segment ℝ (y i) (y (i + 1)) := by
      change x ∈ segment ℝ (y (σ 0)) (y (σ 2)) at hx1
      rcases hA with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2] at hx1
      · exact hx1
      · rw [segment_symm]; exact hx1
    have e2 : x ∈ segment ℝ (y (i + 2)) (y (i + 3)) := by
      change x ∈ segment ℝ (y (σ 1)) (y (σ 3)) at hx2
      rcases hB with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2] at hx2
      · exact hx2
      · rw [segment_symm]; exact hx2
    obtain ⟨m, n, hm, hn, hmn, rfl⟩ := e1
    obtain ⟨m', n', hm', hn', hmn', he⟩ := e2
    have z := orient_mix (y i) (y (i + 1)) (y i) (y (i + 1)) hmn
    rw [← he, orient_mix _ _ _ _ hmn'] at z
    have z1 : orient (y i) (y (i + 1)) (y i) = 0 := by simp only [cv_orient_eq]; ring
    have z2 : orient (y i) (y (i + 1)) (y (i + 1)) = 0 := by simp only [cv_orient_eq]; ring
    rw [z1, z2] at z
    generalize orient (y i) (y (i + 1)) (y (i + 2)) = A at z hp'
    generalize orient (y i) (y (i + 1)) (y (i + 3)) = B at z hp'
    have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hp'.ne')
    have hz : m' * A ^ 2 + n' * (A * B) = 0 := by linear_combination A * z
    rcases hm'.eq_or_lt with h | h
    · have : n' = 1 := by linarith
      rw [← h, this] at hz; linarith
    · nlinarith [mul_pos h hA2, mul_nonneg hn' hp'.le]

private theorem not_fits_three (hy : SquareLabelling y) : ¬ FitsClass 3 y := by
  rintro ⟨σ, -, p, hp, h3⟩
  obtain ⟨k, hk⟩ : ∃ k, σ 3 = k + 1 := ⟨σ 3 - 1, by abel⟩
  have hd := diag_neg (compat_rotk hy k).2.1
  change orient (y (0 + k)) (y (2 + k)) (y (1 + k)) * orient (y (0 + k)) (y (2 + k)) (y (3 + k)) < 0
    at hd
  have key : ∀ j, j ≠ σ 3 →
      0 ≤ orient (y (0 + k)) (y (2 + k)) (y j) * orient (y (0 + k)) (y (2 + k)) (y (3 + k)) := by
    intro j hj
    rw [hk] at hj
    have : j = 0 + k ∨ j = 2 + k ∨ j = 3 + k := by
      clear * - hj; revert j k; decide
    rcases this with rfl | rfl | rfl
    · have z1 : orient (y (0 + k)) (y (2 + k)) (y (0 + k)) = 0 := by
        simp only [cv_orient_eq]; ring
      rw [z1, zero_mul]
    · have z1 : orient (y (0 + k)) (y (2 + k)) (y (2 + k)) = 0 := by
        simp only [cv_orient_eq]; ring
      rw [z1, zero_mul]
    · exact mul_self_nonneg _
  have k0 := key _ (σ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  have k1 := key _ (σ.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
  have k2 := key _ (σ.injective.ne (show (2 : Fin 4) ≠ 3 by decide))
  obtain ⟨m, n, hm, hn, hmn, he⟩ := hp
  obtain ⟨m', n', hm', hn', hmn', he'⟩ := h3
  simp only [Function.comp_apply] at he he'
  have h1 : y (1 + k) = m' • y (σ 0) + n' • (m • y (σ 1) + n • y (σ 2)) := by
    rw [he, he', hk, add_comm]
  rw [h1, orient_mix _ _ _ _ hmn', orient_mix _ _ _ _ hmn] at hd
  have p0 := mul_nonneg hm' k0
  have p1 := mul_nonneg (mul_nonneg hn' hm) k1
  have p2 := mul_nonneg (mul_nonneg hn' hn) k2
  nlinarith

private theorem thin_low (hi : Function.Injective y) (h : FwThin y) : classOf y ≤ 5 := by
  obtain ⟨σ, h1, h2⟩ := h
  by_cases hb : ∃ nearA side : Bool, (y ∘ σ) 2 = SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) nearA side ∧
      (y ∘ σ) 3 = SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) (!nearA) side
  · obtain ⟨n, side, b2, b3⟩ := hb
    have hne : (y ∘ σ) 0 ≠ (y ∘ σ) 1 :=
      (hi.comp σ.injective).ne (by decide)
    have ht := SquareThinExit.thin_exit_class _ _ hne side
    cases n
    · have : y ∘ (Equiv.swap (2 : Fin 4) 3).trans σ = ![(y ∘ σ) 0, (y ∘ σ) 1,
          SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) true side, SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) false side] := by
        funext i
        fin_cases i
        exacts [rfl, rfl, b3, b2]
      rw [← this, cls_perm] at ht
      exact ht.le
    · have : y ∘ σ = ![(y ∘ σ) 0, (y ∘ σ) 1,
          SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) true side, SquareClasses.beacon ((y ∘ σ) 0) ((y ∘ σ) 1) false side] := by
        funext i
        fin_cases i
        exacts [rfl, rfl, b2, b3]
      rw [← this, cls_perm] at ht
      exact ht.le
  · exact (fits_lab σ (k := 2) ⟨h1, h2, hb⟩).trans (by norm_num)

private theorem zero_low (F : FwAt y o u s a b c e) (hz : FwZero a b c e) : classOf y ≤ 5 := by
  obtain ⟨d1, d2, d3⟩ := fw_div F
  obtain ⟨hl, h01, -⟩ := fw_lab F
  rcases hz with ⟨ha, hb⟩ | ⟨hb, hc⟩ | h | ⟨he, ha⟩
  · have hr := (rel_perm hl (σ := Equiv.addRight 1) (compat_rotk hl 1).2)
    exact fits_lab (Equiv.addRight 1) ⟨(compat_rotk hl 1).2, (hr 0 1).2.2.2 (d1.2 hb),
      (hr 2 3).2.2.2 (d3.2 ha)⟩
  · refine (fits_le (k := 4) ⟨Equiv.refl _, hl, ?_⟩).trans (by norm_num)
    obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) F.hu F.hs F.cvx F.np
    rw [← F.eq, hb, hc] at *
    have := mul_nonneg F.a0 F.e0
    have := mul_self_nonneg a
    have := mul_self_nonneg e
    intro i j
    change 0 ≤ signedDistance y i * signedDistance y j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, d0, d1, d2, d3] <;>
      rw [(cfg_disc F.hu F.hs _ _).2] <;> nlinarith
  · exact fits_lab (Equiv.refl _) ⟨hl, h01, d2.2 h⟩
  · refine (fits_le (k := 4) ⟨Equiv.refl _, hl, ?_⟩).trans (by norm_num)
    obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) F.hu F.hs F.cvx F.np
    rw [← F.eq, ha, he] at *
    have := mul_nonneg F.b0 F.c0
    have := mul_self_nonneg b
    have := mul_self_nonneg c
    intro i j
    change 0 ≤ signedDistance y i * signedDistance y j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, d0, d1, d2, d3] <;>
      rw [(cfg_disc F.hu F.hs _ _).2] <;> nlinarith

private theorem strict_inj (h : StrictCycle y) : Function.Injective y := by
  have key : ∀ i : Fin 4, y i ≠ y (i + 1) ∧ y i ≠ y (i + 2) := by
    intro i
    have hn : orient (y i) (y (i + 1)) (y (i + 2)) ≠ 0 := by
      rcases h with h | h
      exacts [(h i).ne', (h i).ne]
    constructor <;> intro he <;> apply hn <;> rw [he] <;> simp only [cv_orient_eq] <;> ring
  intro i j hij
  by_contra hne
  have : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by
    clear * - hne; revert i j; decide
  rcases this with rfl | rfl | rfl
  · exact (key i).1 hij
  · exact (key i).2 hij
  · exact (key j).1 hij.symm

private theorem cls_six (F : FwAt y o u s a b c e) :
    classOf y = 6 ↔ ¬ FwZero a b c e ∧ ¬ FwThin y := by
  have hi := strict_inj (fw_sl F).1
  constructor
  · intro h
    exact ⟨fun hz => by have := zero_low F hz; omega, fun ht => by have := thin_low hi ht; omega⟩
  · rintro ⟨hz, ht⟩
    obtain ⟨h1, -, hf⟩ := classOf_valid hi
    have h6 := fits_le (k := 6) ⟨Equiv.refl _, fw_lab F⟩
    generalize classOf y = k at *
    interval_cases k
    · exact absurd hf (not_fits_one (fw_sl F))
    · obtain ⟨σ, h1, h2, -⟩ := hf
      exact absurd ⟨σ, h1, h2⟩ ht
    · exact absurd hf (not_fits_three (fw_sl F))
    · exact absurd hf (not_fits_four F hz)
    · exact absurd hf (not_fits_five F hz)
    · rfl

/-- If the class of a Flowing configuration is 4 or 5, two adjacent robots are at their targets. -/
private theorem zero_of_low (F : FwAt y o u s a b c e) (h : classOf y = 4 ∨ classOf y = 5) :
    FwZero a b c e := by
  by_contra hz
  obtain ⟨-, -, hf⟩ := classOf_valid (strict_inj (fw_sl F).1)
  rcases h with h | h <;> rw [h] at hf
  · exact not_fits_four F hz hf
  · exact not_fits_five F hz hf

end Classes

private theorem low_perp {o u : P} {s a b c e : ℝ} (hu : u ≠ 0) (hs : s * s = 1)
    (h : FwCvx a b c e) (hp : a + b = c + e) : classOf (fwCfg o u s a b c e) ≤ 1 := by
  refine fits_le ⟨Equiv.refl _, (cfg_perp hu hs).2 hp, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact cv_cross_core _ _ _ _ (2 - a - c + b * (c - a)) (2 + b + e + c * (b - e))
    (2 + a + c + e * (a - c)) (2 - b - e + a * (e - b)) (Or.inl ⟨h1, h2, h3, h0⟩) (by ring) (by
      change _ * fwPt o u s 1 a 0 + _ * fwPt o u s (-1) c 0 =
        _ * fwPt o u s b 1 0 + _ * fwPt o u s e (-1) 0
      simp only [fwPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring) (by
      change _ * fwPt o u s 1 a 1 + _ * fwPt o u s (-1) c 1 =
        _ * fwPt o u s b 1 1 + _ * fwPt o u s e (-1) 1
      simp only [fwPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring)

/-- Robot `1` is on the segment between robots `0` and `2`. -/
private theorem low_flat {o u : P} {s a b c e : ℝ} (hu : u ≠ 0) (hs : s * s = 1) (hb : 0 ≤ b)
    (h0 : 0 < 2 - b - e + a * (e - b)) (h1 : 2 - a - c + b * (c - a) = 0)
    (h2 : 0 < 2 + b + e + c * (b - e)) (h3 : 0 < 2 + a + c + e * (a - c)) :
    Function.Injective (fwCfg o u s a b c e) ∧ classOf (fwCfg o u s a b c e) ≤ 3 := by
  constructor
  · intro i j hij
    by_contra hne
    have key : ∀ i j : Fin 4, i < j → fwCfg o u s a b c e i ≠ fwCfg o u s a b c e j := by
      intro i j hlt h
      have h01 : fwPt o u s 1 a ≠ fwPt o u s b 1 := fun h => by
        obtain ⟨rfl, rfl⟩ := (pt_inj hu hs).1 h
        linarith
      have h02 : fwPt o u s 1 a ≠ fwPt o u s (-1) c := fun h => by
        have := ((pt_inj hu hs).1 h).1; norm_num at this
      have h03 : fwPt o u s 1 a ≠ fwPt o u s e (-1) := fun h => by
        obtain ⟨rfl, rfl⟩ := (pt_inj hu hs).1 h
        linarith
      have h12 : fwPt o u s b 1 ≠ fwPt o u s (-1) c := fun h => by
        have := ((pt_inj hu hs).1 h).1; linarith
      have h13 : fwPt o u s b 1 ≠ fwPt o u s e (-1) := fun h => by
        have := ((pt_inj hu hs).1 h).2; norm_num at this
      have h23 : fwPt o u s (-1) c ≠ fwPt o u s e (-1) := fun h => by
        obtain ⟨rfl, rfl⟩ := (pt_inj hu hs).1 h
        linarith
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hlt (by decide)
        | exact h01 h
        | exact h02 h
        | exact h03 h
        | exact h12 h
        | exact h13 h
        | exact h23 h
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key _ _ h hij, key _ _ h hij.symm]
  · obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4 ≃ Fin 4, σ = Equiv.swap 1 3 := ⟨_, rfl⟩
    refine fits_lab σ (k := 3) ?_
    have hN := dot_self_pos hu
    have hs0 := s_ne hs
    have e0 : (fwCfg o u s a b c e ∘ σ) 0 = fwPt o u s 1 a := by rw [hσ]; rfl
    have e1 : (fwCfg o u s a b c e ∘ σ) 1 = fwPt o u s e (-1) := by rw [hσ]; rfl
    have e2 : (fwCfg o u s a b c e ∘ σ) 2 = fwPt o u s (-1) c := by rw [hσ]; rfl
    have e3 : (fwCfg o u s a b c e ∘ σ) 3 = fwPt o u s b 1 := by rw [hσ]; rfl
    change orient _ _ _ ≠ 0 ∧ ∃ p ∈ segment ℝ _ _, _ ∈ segment ℝ _ p
    rw [e0, e1, e2, e3]
    refine ⟨?_, fwPt o u s (-1) c, right_mem_segment ℝ _ _, ?_⟩
    · rw [pt_orient]
      refine mul_ne_zero (mul_ne_zero hs0 hN.ne') ?_
      intro h; linarith
    · rw [pt_seg]
      have hid : (2 + b + e + c * (b - e)) + (2 - b - e + a * (e - b)) =
        2 + a + c + e * (a - c) := by linarith
      refine ⟨(2 - b - e + a * (e - b)) / (2 + a + c + e * (a - c)), div_nonneg h0.le h3.le,
        (div_le_one h3).2 (by linarith), ?_⟩
      congr 1
      · field_simp
        linear_combination (1 - e) * h1
      · field_simp
        linear_combination (a + 1) * h1

/-! ## The thin hexagon in coordinates -/

/-- The conditions of `InThin`, as a relation between the dot product `d`, the square `w` of the
main diagonal and the cross product `h`. -/
def FwHex (d w h : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ w ∧ |h| ≤ thinSin * w ∧ thinCos * |h| ≤ thinSin * d ∧ thinCos * |h| ≤ thinSin * (w - d)

private theorem thin_iff {o u : P} {s : ℝ} (hu : u ≠ 0) (hs : s * s = 1) (α β α' β' α'' β'' : ℝ) :
    InThin (fwPt o u s α β) (fwPt o u s α' β') (fwPt o u s α'' β'') ↔
      FwHex ((α' - α) * (α'' - α) + (β' - β) * (β'' - β))
        ((α' - α) * (α' - α) + (β' - β) * (β' - β))
        ((α' - α) * (β'' - β) - (β' - β) * (α'' - α)) := by
  have hN := dot_self_pos hu
  have ha : ∀ X : ℝ, |s * sqDot u u * X| = sqDot u u * |X| := fun X => by
    rw [abs_mul, abs_mul, abs_of_pos hN]
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  unfold InThin FwHex
  simp only [pt_dot hs, pt_cross, ha]
  exact cf_thin_real hN _ _ _ _ _

private theorem hex_symm {d w h : ℝ} (H : FwHex d w h) : FwHex (w - d) w (-h) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨by linarith, by linarith, by rwa [abs_neg], by rwa [abs_neg], ?_⟩
  rw [abs_neg, sub_sub_cancel]; exact h4

private theorem hex_neg {d w h : ℝ} : FwHex d w (-h) ↔ FwHex d w h := by
  unfold FwHex; rw [abs_neg]

private theorem thin_symm {p q z : P} (h : InThin p q z) : InThin q p z := by
  have e1 : sqDot (p - q) (z - q) = sqDot (q - p) (q - p) - sqDot (q - p) (z - p) := by
    simp only [dot_eq, PiLp.sub_apply]; ring
  have e2 : sqDot (p - q) (p - q) = sqDot (q - p) (q - p) := by
    simp only [dot_eq, PiLp.sub_apply]; ring
  have e3 : sqCross (p - q) (z - q) = -sqCross (q - p) (z - p) := by
    simp only [sqCross, dot_eq, PiLp.sub_apply, qt0, qt1]; ring
  have := hex_symm (d := sqDot (q - p) (z - p)) (w := sqDot (q - p) (q - p))
    (h := sqCross (q - p) (z - p)) h
  rw [← e1, ← e2, ← e3] at this
  exact this

private theorem thin_pairs {y : Config 4} (h : FwThin y) :
    (InThin (y 0) (y 1) (y 2) ∧ InThin (y 0) (y 1) (y 3)) ∨
    (InThin (y 0) (y 2) (y 1) ∧ InThin (y 0) (y 2) (y 3)) ∨
    (InThin (y 0) (y 3) (y 1) ∧ InThin (y 0) (y 3) (y 2)) ∨
    (InThin (y 1) (y 2) (y 0) ∧ InThin (y 1) (y 2) (y 3)) ∨
    (InThin (y 1) (y 3) (y 0) ∧ InThin (y 1) (y 3) (y 2)) ∨
    (InThin (y 2) (y 3) (y 0) ∧ InThin (y 2) (y 3) (y 1)) := by
  obtain ⟨σ, h1, h2⟩ := h
  have h3 := thin_symm h1
  have h4 := thin_symm h2
  rcases SquareThinExit.perm24 σ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;>
    rw [e0, e1, e2] at h1 h3 <;> rw [e0, e1, e3] at h2 h4 <;> with_reducible first
      | exact Or.inl ⟨h1, h2⟩
      | exact Or.inl ⟨h2, h1⟩
      | exact Or.inl ⟨h3, h4⟩
      | exact Or.inl ⟨h4, h3⟩
      | exact Or.inr (Or.inl ⟨h1, h2⟩)
      | exact Or.inr (Or.inl ⟨h2, h1⟩)
      | exact Or.inr (Or.inl ⟨h3, h4⟩)
      | exact Or.inr (Or.inl ⟨h4, h3⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨h4, h3⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h3⟩))))

private theorem cs_ratio : 0 < thinCos ∧ 0 < thinSin ∧ thinSin ≤ 0.489 * thinCos ∧
    0.414 * thinCos ≤ thinSin ∧ thinSin < 0.11 ∧ 0.1035 < thinSin := by
  obtain ⟨h1, h2, h3, h4⟩ := SquareThinExit.cs_bounds
  refine ⟨?_, ?_, ?_, ?_, h4, h3⟩ <;> norm_num at * <;> linarith

private theorem hex_use {d w h : ℝ} (H : FwHex d w h) (h0 : 0 < h) :
    h ≤ 0.489 * d ∧ h ≤ 0.489 * (w - d) ∧ h ≤ 0.11 * w := by
  obtain ⟨c0, s0, r1, -, s1, -⟩ := cs_ratio
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  rw [abs_of_pos h0] at h3 h4 h5
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right r1 h1
    exact le_of_mul_le_mul_left (by linarith) c0
  · have := mul_le_mul_of_nonneg_right r1 (sub_nonneg.2 h2)
    exact le_of_mul_le_mul_left (by linarith) c0
  · have := mul_le_mul_of_nonneg_right s1.le (h1.trans h2)
    linarith

/-- The thin hexagon with extremes `2` and `3`. -/
def FwLong (a b c e : ℝ) : Prop :=
  FwHex (2 * (1 + e) + (1 + c) * (c - a)) ((1 + e) ^ 2 + (1 + c) ^ 2) (2 + a + c + e * (a - c)) ∧
    FwHex ((1 + e) * (1 + b) + c ^ 2 - 1) ((1 + e) ^ 2 + (1 + c) ^ 2) (2 + b + e + c * (b - e))

private theorem hex_congr {d w h d' w' h' : ℝ} (e1 : d = d') (e2 : w = w') (e3 : h = h')
    (H : FwHex d w h) : FwHex d' w' h' := by rwa [← e1, ← e2, ← e3]

private theorem long_swap {a b c e : ℝ} (h : FwLong a b c e) : FwLong b a e c := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨hex_congr (by ring) (by ring) (by ring) (hex_neg.1 (hex_symm h2)),
    hex_congr (by ring) (by ring) (by ring) (hex_neg.1 (hex_symm h1))⟩

private theorem not_01 {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a2 : a < 2) (b2 : b < 2)
    (h : FwHex (2 * (1 - b) + (1 - a) * (c - a)) ((1 - b) ^ 2 + (1 - a) ^ 2)
      (2 - a - c + b * (c - a))) (h1 : 0 < 2 - a - c + b * (c - a)) : False := by
  obtain ⟨-, -, g3⟩ := hex_use h h1
  obtain ⟨g1, g2, -⟩ := h
  have e1 : (2 * (1 - b) + (1 - a) * (c - a)) ^ 2 + (2 - a - c + b * (c - a)) ^ 2 =
    ((1 - b) ^ 2 + (1 - a) ^ 2) * (4 + (c - a) ^ 2) := by ring
  have w2 : (1 - b) ^ 2 + (1 - a) ^ 2 ≤ 2 := by nlinarith
  generalize 2 * (1 - b) + (1 - a) * (c - a) = d at *
  generalize 2 - a - c + b * (c - a) = k at *
  generalize (1 - b) ^ 2 + (1 - a) ^ 2 = w at *
  have hw : 0 < w := by linarith
  nlinarith [mul_nonneg hw.le (sq_nonneg (c - a))]

private theorem not_02 {a c e : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (a2 : a < 2)
    (h : FwHex (2 * (1 - e) - (c - a) * (1 + a)) (4 + (c - a) ^ 2) (2 + a + c + e * (a - c)))
    (h1 : 0 < 2 + a + c + e * (a - c)) : False := by
  obtain ⟨g1, -, -⟩ := hex_use h h1
  rcases le_or_gt a c with hc | hc
  · have h3 : 0 ≤ (c - a) * (1 + a) := mul_nonneg (by linarith) (by linarith)
    have he : e < 1 := by linarith
    nlinarith
  · nlinarith [mul_nonneg e0 (sub_nonneg.2 hc.le), mul_nonneg c0 a0]

private theorem not_12 {b c e : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (b2 : b < 2)
    (h : FwHex ((1 + b) * (b - e) + 2 * (1 - c)) ((1 + b) ^ 2 + (1 - c) ^ 2)
      (2 + b + e + c * (b - e))) (h1 : 0 < 2 + b + e + c * (b - e)) : False := by
  obtain ⟨g1, -, -⟩ := hex_use h h1
  rcases le_or_gt e b with hc | hc
  · nlinarith [mul_nonneg c0 (sub_nonneg.2 hc), mul_nonneg b0 e0]
  · have h3 : 0 ≤ (1 + b) * (e - b) := mul_nonneg (by linarith) (by linarith)
    have hc1 : c < 1 := by nlinarith
    nlinarith

section Long

variable {o u : P} {s a b c e : ℝ}

private theorem thin_long (hu : u ≠ 0) (hs : s * s = 1) (h : FwCvx a b c e) (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (a2 : a < 2) (b2 : b < 2)
    (ht : FwThin (fwCfg o u s a b c e)) : FwLong a b c e := by
  obtain ⟨t0, t1, t2, t3⟩ := h
  have p := thin_pairs ht
  change (InThin (fwPt o u s 1 a) (fwPt o u s b 1) (fwPt o u s (-1) c) ∧
      InThin (fwPt o u s 1 a) (fwPt o u s b 1) (fwPt o u s e (-1))) ∨
    (InThin (fwPt o u s 1 a) (fwPt o u s (-1) c) (fwPt o u s b 1) ∧
      InThin (fwPt o u s 1 a) (fwPt o u s (-1) c) (fwPt o u s e (-1))) ∨
    (InThin (fwPt o u s 1 a) (fwPt o u s e (-1)) (fwPt o u s b 1) ∧
      InThin (fwPt o u s 1 a) (fwPt o u s e (-1)) (fwPt o u s (-1) c)) ∨
    (InThin (fwPt o u s b 1) (fwPt o u s (-1) c) (fwPt o u s 1 a) ∧
      InThin (fwPt o u s b 1) (fwPt o u s (-1) c) (fwPt o u s e (-1))) ∨
    (InThin (fwPt o u s b 1) (fwPt o u s e (-1)) (fwPt o u s 1 a) ∧
      InThin (fwPt o u s b 1) (fwPt o u s e (-1)) (fwPt o u s (-1) c)) ∨
    (InThin (fwPt o u s (-1) c) (fwPt o u s e (-1)) (fwPt o u s 1 a) ∧
      InThin (fwPt o u s (-1) c) (fwPt o u s e (-1)) (fwPt o u s b 1)) at p
  simp only [thin_iff hu hs] at p
  rcases p with ⟨p, -⟩ | ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ | ⟨p, q⟩
  · exact (not_01 a0 b0 a2 b2 (hex_congr (by ring) (by ring) (by ring) p) t1).elim
  · exact (not_02 a0 c0 e0 a2 (hex_congr (by ring) (by ring) (by ring) p) t3).elim
  · exact (not_12 a0 e0 c0 a2 (hex_neg.1 (hex_congr (by ring) (by ring) (by ring) p)) t3).elim
  · exact (not_12 b0 c0 e0 b2 (hex_congr (by ring) (by ring) (by ring) p) t2).elim
  · exact (not_02 b0 e0 c0 b2 (hex_neg.1 (hex_congr (by ring) (by ring) (by ring) p)) t2).elim
  · exact ⟨hex_congr (by ring) (by ring) (by ring) p, hex_congr (by ring) (by ring) (by ring) q⟩

private theorem long_thin (hu : u ≠ 0) (hs : s * s = 1) (h : FwLong a b c e) :
    FwThin (fwCfg o u s a b c e) := by
  refine ⟨Equiv.addRight 2, ?_⟩
  change InThin (fwPt o u s (-1) c) (fwPt o u s e (-1)) (fwPt o u s 1 a) ∧
      InThin (fwPt o u s (-1) c) (fwPt o u s e (-1)) (fwPt o u s b 1)
  rw [thin_iff hu hs, thin_iff hu hs]
  exact ⟨hex_congr (by ring) (by ring) (by ring) h.1, hex_congr (by ring) (by ring) (by ring) h.2⟩

/-- A thin hexagon with extremes `2` and `3` stays one when robot `2` moves outwards. -/
private theorem long_mono {g : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (g0 : 0 ≤ g) (e0 : 0 ≤ e)
    (hab : a * (1 + b) < 2) (b2 : b < 2) (hgc : g ≤ c)
    (g3 : 0 < 2 + a + g + e * (a - g)) (g2 : 0 < 2 + b + e + g * (b - e))
    (c3 : 0 < 2 + a + c + e * (a - c)) (c2 : 0 < 2 + b + e + c * (b - e))
    (h : FwLong a b g e) : FwLong a b c e := by
  have a2 : a < 2 := by linarith [mul_nonneg a0 b0]
  obtain ⟨C0, S0, r1, r2, s1, s2⟩ := cs_ratio
  obtain ⟨H0, H1⟩ := h
  obtain ⟨u1, u2, u3⟩ := hex_use H0 g3
  obtain ⟨v1, v2, v3⟩ := hex_use H1 g2
  obtain ⟨-, -, w1, w2, w3⟩ := H0
  obtain ⟨-, -, z1, z2, z3⟩ := H1
  rw [abs_of_pos g3] at w1 w2 w3
  rw [abs_of_pos g2] at z1 z2 z3
  have lift : ∀ {x X : ℝ}, 0 ≤ X → x ≤ 0.414 * X → thinCos * x ≤ thinSin * X := fun h0 h => by
    have := mul_le_mul_of_nonneg_left h C0.le
    have := mul_le_mul_of_nonneg_right r2 h0
    linarith
  have k1 : thinCos * (1 - e) ≤ thinSin * (1 + 2 * g - a) := by
    rcases lt_or_ge e 1 with he | he
    · have q1 : 2 + a ≤ 0.489 * ((1 + g) * (1 + a)) := by
        linarith [mul_nonneg a0 e0, mul_nonneg g0 (sub_nonneg.2 he.le),
          mul_nonneg e0 (sub_nonneg.2 he.le)]
      have q2 : 2.72 ≤ 1 + g := by
        by_contra hn
        push Not at hn
        linarith [mul_nonneg (sub_nonneg.2 hn.le) (by linarith : 0 ≤ 1 + a)]
      exact lift (by linarith) (by linarith)
    · have q : 0 ≤ 1 + 2 * g - a := by
        by_contra hn
        push Not at hn
        have q1 : 0 ≤ (1 + g) * (a - g) := mul_nonneg (by linarith) (by linarith)
        linarith [mul_nonneg e0 (by linarith : 0 ≤ a - g - 1)]
      have : thinCos * (1 - e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos C0.le (by linarith)
      exact this.trans (mul_nonneg S0.le q)
  have k2 : thinCos * (1 - e) ≤ thinSin * (1 + a) := by
    by_contra hn
    push Not at hn
    have he : e < 1 := by
      by_contra h'
      push Not at h'
      linarith [mul_nonneg S0.le a0, mul_nonneg C0.le (sub_nonneg.2 h')]
    have q1 := mul_nonneg g0 (sub_nonneg.2 hn.le)
    have q2 : thinCos * (2 + a + e * a) ≤ thinSin * (e ^ 2 + a) := by linarith
    have q3 : thinSin * (e ^ 2 + a) ≤ thinSin * (1 + a) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg e0 (sub_nonneg.2 he.le)]) S0.le
    have q4 : thinSin * (1 + a) ≤ thinCos * (1 + a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [mul_nonneg C0.le (mul_nonneg e0 a0)]
  have k3 : 1 - e ≤ thinSin * (2 + 2 * g) := by
    have : 1 - e ≤ 0.207 * (1 + g) := by
      by_contra hn
      push Not at hn
      have he : e < 1 := by linarith
      have q1 := mul_nonneg g0 (sub_nonneg.2 hn.le)
      linarith [mul_nonneg a0 e0, sq_nonneg (g - 1), mul_nonneg e0 (sub_nonneg.2 he.le),
        mul_nonneg g0 g0]
    linarith [mul_nonneg (sub_nonneg.2 s2.le) (by linarith : 0 ≤ 1 + g)]
  have k4 : thinCos * (b - e) ≤ thinSin * 2 := by
    by_contra hn
    push Not at hn
    have he : 0 < b - e := pos_of_mul_pos_right (by linarith) C0.le
    have q1 := mul_nonneg g0 (sub_nonneg.2 hn.le)
    have q2 : 0 ≤ thinSin * ((1 + e) * (b - e)) :=
      mul_nonneg S0.le (mul_nonneg (by linarith) he.le)
    have q3 : thinCos * (2 + b + e) ≤ thinSin * 2 := by linarith
    linarith [mul_nonneg C0.le b0, mul_nonneg C0.le e0]
  have k5 : thinCos * (b - e) ≤ thinSin * (2 * g) := by
    by_contra hn
    push Not at hn
    have he : 0 < b - e := pos_of_mul_pos_right (by linarith [mul_nonneg S0.le g0]) C0.le
    have q1 := mul_nonneg g0 (sub_nonneg.2 hn.le)
    have q2 : thinCos * (2 + b + e) ≤ thinSin * (e + b + e * b) := by
      linarith [mul_nonneg S0.le (sq_nonneg g)]
    have q4 : thinSin * (e + b + e * b) ≤ 0.489 * thinCos * (e + b + e * b) :=
      mul_le_mul_of_nonneg_right r1 (by positivity)
    have q5 : 2 + b + e ≤ 0.489 * (e + b + e * b) :=
      le_of_mul_le_mul_left (by linarith) C0
    linarith [mul_nonneg e0 (sub_nonneg.2 b2.le)]
  have k6 : b - e ≤ thinSin * (2 + 2 * g) := by
    have : b - e ≤ 0.207 * (1 + g) := by
      by_contra hn
      push Not at hn
      have he : e < b := by linarith
      have q1 := mul_nonneg g0 (sub_nonneg.2 hn.le)
      linarith [sq_nonneg (g - 1), mul_nonneg e0 (by linarith : 0 ≤ 2 - e), mul_nonneg g0 g0]
    linarith [mul_nonneg (sub_nonneg.2 s2.le) (by linarith : 0 ≤ 1 + g)]
  have hd := sub_nonneg.2 hgc
  have m1 := mul_nonneg hd (sub_nonneg.2 k1)
  have m2 := mul_nonneg hd (sub_nonneg.2 k2)
  have m3 := mul_nonneg hd (sub_nonneg.2 k3)
  have m4 := mul_nonneg hd (sub_nonneg.2 k4)
  have m5 := mul_nonneg hd (sub_nonneg.2 k5)
  have m6 := mul_nonneg hd (sub_nonneg.2 k6)
  have m7 := mul_nonneg S0.le (mul_nonneg hd hd)
  have fin : ∀ {d w h : ℝ}, 0 < h → h ≤ thinSin * w → thinCos * h ≤ thinSin * d →
      thinCos * h ≤ thinSin * (w - d) → FwHex d w h := fun {d w h} h0 h1 h2 h3 => by
    have q1 : 0 < thinSin * d := (mul_pos C0 h0).trans_le h2
    have q2 : 0 < thinSin * (w - d) := (mul_pos C0 h0).trans_le h3
    have := pos_of_mul_pos_right q2 S0.le
    refine ⟨(pos_of_mul_pos_right q1 S0.le).le, by linarith, ?_, ?_, ?_⟩ <;>
      rwa [abs_of_pos h0]
  refine ⟨fin c3 ?_ ?_ ?_, fin c2 ?_ ?_ ?_⟩
  · linear_combination w1 + m3 + m7
  · linear_combination w2 + m1 + m7
  · linear_combination w3 + m2
  · linear_combination z1 + m6 + m7
  · linear_combination z2 + m5 + m7
  · linear_combination z3 + m4

end Long

/-! ## The rule under relabelling -/

/-- Two opposite robots are at their targets. -/
def FwOpp (y : Config 4) : Prop := (AtTarget y 0 ∧ AtTarget y 2) ∨ (AtTarget y 1 ∧ AtTarget y 3)

/-- Robot `i` is an unfinished robot nearest to its target. -/
def FwNear (y : Config 4) (i : Fin 4) : Prop :=
  ¬ AtTarget y i ∧ ∀ k, ¬ AtTarget y k →
    dist (y i) (vertexTarget y i) ≤ dist (y k) (vertexTarget y k)

private theorem rule_iff {y : Config 4} {i : Fin 4} {w : P} : FlowingRule squareVocab y i w ↔
    (FwOpp y ∧ (FwNear y i ∧ FirstChange squareVocab y i (vertexTarget y i) w ∨
      ¬ FwNear y i ∧ w = y i)) ∨
    (¬ FwOpp y ∧ AtTarget y 0 ∧
      (i = 2 ∧ FirstChange squareVocab y i (vertexTarget y i) w ∨ i ≠ 2 ∧ w = y i)) ∨
    (¬ FwOpp y ∧ ¬ AtTarget y 0 ∧ AtTarget y 1 ∧
      (i = 3 ∧ FirstChange squareVocab y i (vertexTarget y i) w ∨ i ≠ 3 ∧ w = y i)) ∨
    (¬ FwOpp y ∧ ¬ AtTarget y 0 ∧ ¬ AtTarget y 1 ∧
      ((i = 0 ∨ i = 1) ∧ w = y i ∨ i = 2 ∧ FlowPair squareVocab y 2 3 w ∨
        i = 3 ∧ FlowPair squareVocab y 3 2 w)) := Iff.rfl

section Transport

variable {y : Config 4} {σ : Fin 4 ≃ Fin 4}

private theorem tr_vt (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4) :
    vertexTarget (y ∘ σ) i = vertexTarget y (σ i) := ((guideline_geometry hy).2 σ hs).1 i

private theorem tr_at (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4) :
    AtTarget (y ∘ σ) i ↔ AtTarget y (σ i) := by
  unfold AtTarget; rw [tr_vt hy hs]; rfl

private theorem tr_excess (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4) :
    excess (y ∘ σ) i = excess y (σ i) := by
  unfold excess; rw [tr_vt hy hs, centre_perm hy hs]; rfl

private theorem tr_slide (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4)
    (r : ℝ) : slide (y ∘ σ) i r = slide y (σ i) r := by
  unfold slide; rw [tr_vt hy hs, tr_excess hy hs]; rfl

private theorem upd_comp (y : Config 4) (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (q : P) :
    Function.update (y ∘ σ) i q = Function.update y (σ i) q ∘ σ := by
  have := (Function.update_comp_equiv y σ (σ i) q).symm
  rwa [σ.symm_apply_apply] at this

private theorem tr_change {i : Fin 4} {d w : P} :
    FirstChange squareVocab (y ∘ σ) i d w ↔ FirstChange squareVocab y (σ i) d w := by
  unfold FirstChange
  simp only [upd_comp, squareVocab_ok.cls_perm]
  rfl

private theorem tr_near (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4) :
    FwNear (y ∘ σ) i ↔ FwNear y (σ i) := by
  unfold FwNear
  simp only [tr_at hy hs, tr_vt hy hs, Function.comp_apply]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => h _ hk⟩
  have := h (σ.symm k)
  rw [σ.apply_symm_apply] at this
  exact this hk

private theorem tr_opp (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) :
    FwOpp (y ∘ σ) ↔ FwOpp y := by
  unfold FwOpp
  simp only [tr_at hy hs]
  have key : ∀ Q : Fin 4 → Prop, (Q (σ 0) ∧ Q (σ 2) ∨ Q (σ 1) ∧ Q (σ 3)) ↔
      (Q 0 ∧ Q 2 ∨ Q 1 ∧ Q 3) := fun Q => by
    rcases square_perm hy hs with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk, hk, hk, hk] <;> fin_cases k
    · exact Iff.rfl
    · change (Q 1 ∧ Q 3 ∨ Q 2 ∧ Q 0) ↔ _; tauto
    · change (Q 2 ∧ Q 0 ∨ Q 3 ∧ Q 1) ↔ _; tauto
    · change (Q 3 ∧ Q 1 ∨ Q 0 ∧ Q 2) ↔ _; tauto
    · change (Q 0 ∧ Q 2 ∨ Q 3 ∧ Q 1) ↔ _; tauto
    · change (Q 1 ∧ Q 3 ∨ Q 0 ∧ Q 2) ↔ _; tauto
    · change (Q 2 ∧ Q 0 ∨ Q 1 ∧ Q 3) ↔ _; tauto
    · change (Q 3 ∧ Q 1 ∨ Q 2 ∧ Q 0) ↔ _; tauto
  exact key (AtTarget y)

private theorem tr_obs (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (i : Fin 4)
    (p : P) : Obstacle squareVocab (y ∘ σ) i p ↔ Obstacle squareVocab y (σ i) p := by
  have hp : pathway (y ∘ σ) i = pathway y (σ i) := by
    unfold pathway; rw [tr_vt hy hs]; rfl
  have key : ∀ Q : Fin 4 → Fin 4 → Prop,
      (∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Q (σ j) (σ k)) ↔
        ∃ j k : Fin 4, j ≠ k ∧ j ≠ σ i ∧ k ≠ σ i ∧ Q j k := fun Q => by
    constructor
    · rintro ⟨j, k, h1, h2, h3, h4⟩
      exact ⟨σ j, σ k, σ.injective.ne h1, σ.injective.ne h2, σ.injective.ne h3, h4⟩
    · rintro ⟨j, k, h1, h2, h3, h4⟩
      refine ⟨σ.symm j, σ.symm k, σ.symm.injective.ne h1, fun h => h2 ?_, fun h => h3 ?_, ?_⟩
      · rw [← h, σ.apply_symm_apply]
      · rw [← h, σ.apply_symm_apply]
      · rwa [σ.apply_symm_apply, σ.apply_symm_apply]
  change (BlockedAt _ _ _ ∨ HinderedAt _ _ _) ↔ (BlockedAt _ _ _ ∨ HinderedAt _ _ _)
  unfold BlockedAt HinderedAt
  rw [hp]
  exact or_congr (and_congr_right fun _ => key fun j k => p ∈ segment ℝ (y j) (y k))
    (and_congr_right fun _ => key fun j k => Parallel (p - y j) (y k - y j) ∧
      p ∉ segment ℝ (y j) (y k))

private theorem tr_pair (hy : SquareLabelling y) (hs : SquareLabelling (y ∘ σ)) (h0 : σ 0 = 1)
    (h1 : σ 1 = 0) (i j : Fin 4) (w : P) :
    FlowPair squareVocab (y ∘ σ) i j w ↔ FlowPair squareVocab y (σ i) (σ j) w := by
  have hm : meetLevel (y ∘ σ) j = meetLevel y (σ j) := by
    unfold meetLevel
    rw [tr_excess hy hs, tr_excess hy hs, tr_excess hy hs, h0, h1, add_comm (excess y 1)]
  unfold FlowPair
  simp only [hm, tr_excess hy hs, tr_at hy hs, tr_obs hy hs, tr_vt hy hs, tr_slide hy hs,
    tr_change, h0, h1, add_comm (excess y 1), Function.comp_apply]

/-- In class 6 the rule does not depend on the Flowing labelling. -/
private theorem rule_perm (h6 : LabelledClass 6 y) (hc : classOf y = 6)
    (hs : LabelledClass 6 (y ∘ σ)) {i : Fin 4} {w : P}
    (h : FlowingRule squareVocab (y ∘ σ) i w) : FlowingRule squareVocab y (σ i) w := by
  obtain ⟨o, u, s, a, b, c, e, F⟩ := fw_of_lab h6
  have hy := h6.1
  have hs' := hs.1
  rw [rule_iff] at h ⊢
  by_cases ho : FwOpp y
  · have ho' := (tr_opp hy hs').2 ho
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [tr_near hy hs', tr_vt hy hs', tr_change] at h
      exact Or.inl ⟨ho, h⟩
    all_goals exact absurd ho' h
  · have ho' : ¬ FwOpp (y ∘ σ) := fun h => ho ((tr_opp hy hs').1 h)
    have hz := ((cls_six F).1 hc).1
    obtain ⟨c1, c2, c3⟩ := fw_conv F
    obtain ⟨d1, d2, d3⟩ := fw_div F
    have hp := pair_cases hy hs' (Q := Divergent y) (R := Convergent y)
      (fun _ _ => div_comm'.1) (fun _ _ => conv_comm.1)
      ((rel_perm hy hs' 0 1).2.2.1 hs.2.1) ((rel_perm hy hs' 2 3).2.1.1 hs.2.2)
    rw [c1, c2, c3, d1, d2, d3] at hp
    have t0 : a = 0 → AtTarget y 0 := by
      rintro rfl
      unfold AtTarget
      rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.1]; rfl
    have t1 : b = 0 → AtTarget y 1 := by
      rintro rfl
      unfold AtTarget
      rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.2.1]; rfl
    have t2 : c = 0 → AtTarget y 2 := by
      rintro rfl
      unfold AtTarget
      rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.2.2.1]; rfl
    have t3 : e = 0 → AtTarget y 3 := by
      rintro rfl
      unfold AtTarget
      rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.2.2.2]; rfl
    rcases hp with ⟨hp | hp, -⟩ | ⟨-, hp⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : σ = Equiv.refl _ := Equiv.ext hp
      exact h
    · have s0 : σ 0 = 1 := hp 0
      have s1 : σ 1 = 0 := hp 1
      have s2 : σ 2 = 3 := hp 2
      have s3 : σ 3 = 2 := hp 3
      have i0 : i = 0 ↔ σ i = 1 := by rw [← s0, σ.injective.eq_iff]
      have i1 : i = 1 ↔ σ i = 0 := by rw [← s1, σ.injective.eq_iff]
      have i2 : i = 2 ↔ σ i = 3 := by rw [← s2, σ.injective.eq_iff]
      have i3 : i = 3 ↔ σ i = 2 := by rw [← s3, σ.injective.eq_iff]
      have h01 : ¬ (AtTarget y 0 ∧ AtTarget y 1) := by
        rintro ⟨h0, h1⟩
        have : ∀ {α β γ δ : ℝ}, fwPt o u s α β = fwPt o u s γ δ → α = γ ∧ β = δ :=
          fun h => (pt_inj F.hu F.hs).1 h
        unfold AtTarget at h0 h1
        rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.1] at h0
        rw [F.eq, (cfg_vt F.hu F.hs F.cvx F.np).2.2.1] at h1
        exact hz (Or.inl ⟨(this h0).2.symm, (this h1).1.symm⟩)
      simp only [tr_at hy hs', tr_vt hy hs', tr_change, tr_pair hy hs' s0 s1, s0, s1, s2, s3, i0,
        i1, i2, i3, ne_eq, Function.comp_apply] at h
      rcases h with ⟨h, -⟩ | ⟨-, h1, h⟩ | ⟨-, h1, h0, h⟩ | ⟨-, h1, h0, h⟩
      · exact absurd h ho'
      · exact Or.inr (Or.inr (Or.inl ⟨ho, fun h0 => h01 ⟨h0, h1⟩, h1, h⟩))
      · exact Or.inr (Or.inl ⟨ho, h0, h⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, ?_⟩))
        rcases h with ⟨h, hw⟩ | h | h
        exacts [Or.inl ⟨h.symm, hw⟩, Or.inr (Or.inr h), Or.inr (Or.inl h)]
    · exact absurd (Or.inl hp) hz
    · exact absurd (Or.inr ⟨t1 h1, t3 h2⟩) ho
    · exact absurd (Or.inl ⟨t0 h1, t2 h2⟩) ho

private theorem rule_any {x : Config 4} {e τ : Fin 4 ≃ Fin 4} (hc : classOf x = 6)
    (he : LabelledClass 6 (x ∘ e)) (ht : LabelledClass 6 (x ∘ τ)) {i : Fin 4} {w : P}
    (h : FlowingRule squareVocab (x ∘ e) (e.symm i) w) :
    FlowingRule squareVocab (x ∘ τ) (τ.symm i) w := by
  have hx : (x ∘ τ) ∘ (e.trans τ.symm) = x ∘ e := by funext k; simp
  have := rule_perm (y := x ∘ τ) (σ := e.trans τ.symm) (i := e.symm i) (w := w) ht
    ((cls_perm x τ).trans hc) (by rw [hx]; exact he) (by rw [hx]; exact h)
  simpa using this

end Transport

/-! ## The rule in coordinates -/

section Coordinates

variable {y : Config 4} {o u : P} {s a b c e : ℝ}

private theorem fw_pos (F : FwAt y o u s a b c e) : y 0 = fwPt o u s 1 a ∧ y 1 = fwPt o u s b 1 ∧
    y 2 = fwPt o u s (-1) c ∧ y 3 = fwPt o u s e (-1) := by
  rw [F.eq]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fw_vt (F : FwAt y o u s a b c e) : targetCentre y = fwPt o u s 0 0 ∧
    vertexTarget y 0 = fwPt o u s 1 0 ∧ vertexTarget y 1 = fwPt o u s 0 1 ∧
    vertexTarget y 2 = fwPt o u s (-1) 0 ∧ vertexTarget y 3 = fwPt o u s 0 (-1) := by
  rw [F.eq]; exact cfg_vt F.hu F.hs F.cvx F.np

private theorem fw_at (F : FwAt y o u s a b c e) : (AtTarget y 0 ↔ a = 0) ∧
    (AtTarget y 1 ↔ b = 0) ∧ (AtTarget y 2 ↔ c = 0) ∧ (AtTarget y 3 ↔ e = 0) := by
  obtain ⟨p0, p1, p2, p3⟩ := fw_pos F
  obtain ⟨-, t0, t1, t2, t3⟩ := fw_vt F
  unfold AtTarget
  rw [p0, p1, p2, p3, t0, t1, t2, t3]
  simp only [pt_inj F.hu F.hs, true_and, and_true]
  exact ⟨eq_comm, eq_comm, eq_comm, eq_comm⟩

private theorem root_pos (hu : u ≠ 0) : 0 < √(sqDot u u) := Real.sqrt_pos.2 (dot_self_pos hu)

private theorem fw_dist (F : FwAt y o u s a b c e) :
    dist (y 0) (vertexTarget y 0) = a * √(sqDot u u) ∧
    dist (y 1) (vertexTarget y 1) = b * √(sqDot u u) ∧
    dist (y 2) (vertexTarget y 2) = c * √(sqDot u u) ∧
    dist (y 3) (vertexTarget y 3) = e * √(sqDot u u) := by
  obtain ⟨p0, p1, p2, p3⟩ := fw_pos F
  obtain ⟨-, t0, t1, t2, t3⟩ := fw_vt F
  rw [p0, p1, p2, p3, t0, t1, t2, t3]
  simp only [pt_dist F.hs, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, add_zero, Real.sqrt_sq F.a0, Real.sqrt_sq F.b0, Real.sqrt_sq F.c0,
    Real.sqrt_sq F.e0, and_self]

private theorem fw_excess (F : FwAt y o u s a b c e) :
    excess y 0 = a ∧ excess y 1 = b ∧ excess y 2 = c ∧ excess y 3 = e := by
  obtain ⟨d0, d1, d2, d3⟩ := fw_dist F
  obtain ⟨tc, t0, t1, t2, t3⟩ := fw_vt F
  have hr := (root_pos F.hu).ne'
  unfold excess
  rw [d0, d1, d2, d3, tc, t0, t1, t2, t3]
  simp only [pt_dist F.hs]
  generalize √(sqDot u u) = r at hr ⊢
  norm_num [hr]

private theorem fw_slide (F : FwAt y o u s a b c e) (r : ℝ) :
    (c ≠ 0 → slide y 2 r = fwPt o u s (-1) r) ∧ (e ≠ 0 → slide y 3 r = fwPt o u s r (-1)) := by
  obtain ⟨-, -, p2, p3⟩ := fw_pos F
  obtain ⟨-, -, -, t2, t3⟩ := fw_vt F
  obtain ⟨-, -, e2, e3⟩ := fw_excess F
  unfold slide
  rw [p2, p3, t2, t3, e2, e3]
  constructor <;> intro h <;> rw [pt_line] <;> congr 1 <;> field_simp <;> ring

private theorem pt_swap (hs : s * s = 1) (α β : ℝ) :
    fwPt o u s α β = fwPt o (s • quarterTurn u) (-s) β α := by
  unfold fwPt
  rw [qt_smul, qt_qt, smul_neg, smul_neg, smul_smul, smul_smul]
  have : -s * α * s = -α := by linear_combination -α * hs
  rw [this, neg_smul, neg_neg, mul_comm s β]
  abel

/-- The coordinates after exchanging `0` with `1` and `2` with `3`. -/
private theorem fw_swap (F : FwAt y o u s a b c e) :
    FwAt (y ∘ Equiv.subLeft (1 : Fin 4)) o (s • quarterTurn u) (-s) b a e c := by
  have hp : ∀ α β, fwPt o u s α β = fwPt o (s • quarterTurn u) (-s) β α := pt_swap F.hs
  obtain ⟨h0, h1, h2, h3⟩ := F.cvx
  refine ⟨smul_ne_zero (s_ne F.hs) (qt_ne F.hu), by rw [neg_mul_neg]; exact F.hs, ?_,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun h => F.np (by linarith), F.b0, F.a0, F.e0, F.c0⟩
  rw [F.eq]
  funext i
  fin_cases i
  exacts [hp b 1, hp 1 a, hp e (-1), hp (-1) c]

/-- An affine function that is positive at `c` and not at `m < c` has a zero in between. -/
private theorem zero_on {A B c m : ℝ} (hc : 0 < A + B * c) (hm : A + B * m ≤ 0) (h : m ≤ c) :
    ∃ r, m ≤ r ∧ r < c ∧ A + B * r = 0 := by
  have hB : 0 < B := by
    by_contra hB
    push Not at hB
    linarith [mul_le_mul_of_nonpos_left h hB]
  refine ⟨-A / B, (le_div_iff₀ hB).2 (by linarith), (div_lt_iff₀ hB).2 (by linarith), ?_⟩
  field_simp; ring

private theorem obs_two (F : FwAt y o u s a b c e) (hc : 0 < c) :
    (∃ p, Obstacle squareVocab y 2 p) ↔ 2 ≤ a * (1 + b) := by
  obtain ⟨p0, p1, p2, p3⟩ := fw_pos F
  obtain ⟨-, -, -, t2, -⟩ := fw_vt F
  obtain ⟨h0, h1, h2, h3⟩ := F.cvx
  have hN := (dot_self_pos F.hu).ne'
  have a0 := F.a0; have b0 := F.b0; have e0 := F.e0
  have hpar : ∀ α β α' β' γ δ : ℝ, Parallel (fwPt o u s α β - fwPt o u s γ δ)
      (fwPt o u s α' β' - fwPt o u s γ δ) ↔ (α - γ) * (β' - δ) - (β - δ) * (α' - γ) = 0 :=
    fun α β α' β' γ δ => by
      unfold Parallel
      rw [pt_cross]
      exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (mul_ne_zero (s_ne F.hs) hN),
        fun h => by rw [h, mul_zero]⟩
  constructor
  · rintro ⟨p, hp⟩
    have hp' : p ∈ pathway y 2 ∧ ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
        Parallel (p - y j) (y k - y j) := by
      rcases hp with ⟨hp, j, k, h1, h2, h3, h4⟩ | ⟨hp, j, k, h1, h2, h3, h4, -⟩
      · refine ⟨hp, j, k, h1, h2, h3, ?_⟩
        obtain ⟨m, n, -, -, hmn, rfl⟩ := h4
        obtain rfl : m = 1 - n := by linarith
        simp only [Parallel, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      · exact ⟨hp, j, k, h1, h2, h3, h4⟩
    obtain ⟨hp, j, k, hjk, hj, hk, hl⟩ := hp'
    unfold pathway at hp
    rw [p2, t2, seg_two hc.le] at hp
    obtain ⟨r, r0, rc, rfl⟩ := hp
    by_contra hn
    push Not at hn
    have g1 : 0 < 2 - a - r + b * (r - a) := by
      rcases le_total b 1 with h | h
      · linarith [mul_nonneg (sub_nonneg.2 rc) (sub_nonneg.2 h)]
      · linarith [mul_nonneg r0 (sub_nonneg.2 h)]
    have g2 : 0 < 2 + b + e + r * (b - e) := by
      rcases le_total e b with h | h
      · linarith [mul_nonneg r0 (sub_nonneg.2 h)]
      · linarith [mul_nonneg (sub_nonneg.2 rc) (sub_nonneg.2 h)]
    have g3 : 0 < 2 + a + r + e * (a - r) := by
      rcases le_total e 1 with h | h
      · linarith [mul_nonneg r0 (sub_nonneg.2 h), mul_nonneg e0 a0]
      · linarith [mul_nonneg (sub_nonneg.2 rc) (sub_nonneg.2 h)]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hjk
      | exact absurd rfl hj
      | exact absurd rfl hk
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p0, p1, p3, hpar] at hl
         linarith)
  · intro h
    obtain ⟨r, r0, rc, hr⟩ := zero_on (A := 2 - a - b * a) (B := b - 1) (c := c) (m := 0)
      (by linarith) (by linarith) hc.le
    have hp : fwPt o u s (-1) r ∈ pathway y 2 := by
      unfold pathway
      rw [p2, t2, seg_two hc.le]
      exact ⟨r, r0, rc.le, rfl⟩
    refine ⟨fwPt o u s (-1) r, ?_⟩
    by_cases hb : fwPt o u s (-1) r ∈ segment ℝ (y 0) (y 1)
    · exact Or.inl ⟨hp, 0, 1, by decide, by decide, by decide, hb⟩
    · refine Or.inr ⟨hp, 0, 1, by decide, by decide, by decide, ?_, hb⟩
      rw [p0, p1, hpar]
      linarith

private theorem obs_three (F : FwAt y o u s a b c e) (he : 0 < e) :
    (∃ p, Obstacle squareVocab y 3 p) ↔ 2 ≤ b * (1 + a) := by
  rw [← obs_two (fw_swap F) he]
  exact exists_congr fun p => (tr_obs (fw_sl F) (fw_sl (fw_swap F)) 2 p).symm

end Coordinates

/-! ## The first class change on the way of robot `2` -/

section Change

variable {y : Config 4} {o u : P} {s a b c e g : ℝ}

private theorem upd_two : Function.update (fwCfg o u s a b c e) 2 (fwPt o u s (-1) g) =
    fwCfg o u s a b g e := by
  funext i
  fin_cases i <;> simp [fwCfg]

/-- The two turns that robot `2` cannot change on its way. -/
private theorem mid_pos (h : FwCvx a b c e) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e0 : 0 ≤ e) (g0 : 0 ≤ g)
    (gc : g ≤ c) : 0 < 2 + b + e + g * (b - e) ∧ 0 < 2 + a + g + e * (a - g) := by
  obtain ⟨-, -, h2, h3⟩ := h
  constructor
  · rcases le_total e b with h | h
    · linarith [mul_nonneg g0 (sub_nonneg.2 h)]
    · linarith [mul_nonneg (sub_nonneg.2 gc) (sub_nonneg.2 h)]
  · rcases le_total e 1 with h | h
    · linarith [mul_nonneg g0 (sub_nonneg.2 h), mul_nonneg e0 a0]
    · linarith [mul_nonneg (sub_nonneg.2 gc) (sub_nonneg.2 h)]

private theorem cfg_any (hu : u ≠ 0) (hs : s * s = 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (e0 : 0 ≤ e) (h0 : 0 < 2 - b - e + a * (e - b)) (h1 : 0 ≤ 2 - a - c + b * (c - a))
    (h2 : 0 < 2 + b + e + c * (b - e)) (h3 : 0 < 2 + a + c + e * (a - c)) :
    Function.Injective (fwCfg o u s a b c e) ∧ classOf (fwCfg o u s a b c e) ≤ 6 ∧
      (4 ≤ classOf (fwCfg o u s a b c e) → FwAt (fwCfg o u s a b c e) o u s a b c e) := by
  rcases h1.eq_or_lt with h1 | h1
  · obtain ⟨hi, hc⟩ := low_flat (o := o) hu hs b0 h0 h1.symm h2 h3
    exact ⟨hi, by omega, fun h => by omega⟩
  · have cv : FwCvx a b c e := ⟨h0, h1, h2, h3⟩
    refine ⟨strict_inj (cfg_cycle hu hs cv), ?_⟩
    by_cases hp : a + b = c + e
    · have := low_perp (o := o) hu hs cv hp
      exact ⟨by omega, fun h => by omega⟩
    · have F : FwAt (fwCfg o u s a b c e) o u s a b c e := ⟨hu, hs, rfl, cv, hp, a0, b0, c0, e0⟩
      exact ⟨fits_lab (k := 6) (Equiv.refl _) (fw_lab F), fun _ => F⟩

private theorem thin_closed : IsClosed {z : Config 4 | InThin (z 0) (z 1) (z 2)} := by
  have cs : Continuous fun z : Config 4 => sqDot (z 1 - z 0) (z 2 - z 0) := by fun_prop
  have cw : Continuous fun z : Config 4 => sqDot (z 1 - z 0) (z 1 - z 0) := by fun_prop
  have cc : Continuous fun z : Config 4 => |sqCross (z 1 - z 0) (z 2 - z 0)| := by
    simp only [cv_cross_eq, PiLp.sub_apply]
    fun_prop
  exact (isClosed_le continuous_const cs).inter ((isClosed_le cs cw).inter
    ((isClosed_le cc (cw.const_mul thinSin)).inter
      ((isClosed_le (cc.const_mul thinCos) (cs.const_mul thinSin)).inter
        (isClosed_le (cc.const_mul thinCos) ((cw.sub cs).const_mul thinSin)))))

private theorem thin_param (o u : P) (s a b e : ℝ) :
    IsClosed {r : ℝ | FwThin (fwCfg o u s a b r e)} := by
  have hj : ∀ j : Fin 4, Continuous fun r : ℝ => fwCfg o u s a b r e j := fun j => by
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · change Continuous fun r : ℝ => fwPt o u s (-1) r
      unfold fwPt; fun_prop
    · exact continuous_const
  have hc : ∀ f : Fin 4 → Fin 4, Continuous fun r : ℝ => fwCfg o u s a b r e ∘ f := fun f =>
    continuous_pi fun i => hj (f i)
  unfold FwThin
  simp only [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun σ => ?_
  exact (thin_closed.preimage (hc σ)).inter
    (thin_closed.preimage (hc fun i => σ (![0, 1, 3, 2] i)))

private theorem zero_back (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (hg : 0 < g) :
    ¬ FwZero a b g e := by
  have := ((cls_six F).1 h6).1
  unfold FwZero at this ⊢
  have := hg.ne'
  tauto

/-- If the class is 6 beyond `m`, the turn at robot `1` has not changed its sign at `m`. -/
private theorem turn_one (F : FwAt y o u s a b c e) {m : ℝ} (m0 : 0 ≤ m)
    (h : ∀ r, m < r → r ≤ c → classOf (fwCfg o u s a b r e) = 6) (hg : m ≤ g) (gc : g ≤ c) :
    0 ≤ 2 - a - g + b * (g - a) := by
  by_contra hn
  push Not at hn
  obtain ⟨h0, h1, -, -⟩ := F.cvx
  obtain ⟨r, r0, rc, hr⟩ := zero_on (A := 2 - a - b * a) (B := b - 1) (c := c) (m := g)
    (by linarith) (by linarith) gc
  have hne : g ≠ r := by rintro rfl; linarith
  obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 (m0.trans (hg.trans r0)) rc.le
  have := (low_flat (o := o) F.hu F.hs F.b0 h0 (by linarith) h2 h3).2
  rw [h r (hg.trans_lt (lt_of_le_of_ne r0 hne)) rc.le] at this
  omega

private theorem target_two (F : FwAt y o u s a b c e) : y 2 = fwPt o u s (-1) c ∧
    vertexTarget y 2 = fwPt o u s (-1) 0 := ⟨(fw_pos F).2.2.1, (fw_vt F).2.2.2.1⟩

private theorem upd_fw (F : FwAt y o u s a b c e) (g : ℝ) :
    Function.update y 2 (fwPt o u s (-1) g) = fwCfg o u s a b g e := by
  rw [F.eq, upd_two]

private theorem change_two (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (hc : 0 < c) :
    ∃ w, FirstChange squareVocab y 2 (vertexTarget y 2) w := by
  obtain ⟨p2, t2⟩ := target_two F
  obtain ⟨h0, h1, -, -⟩ := F.cvx
  let S : Set ℝ := {r | 2 - a - r + b * (r - a) = 0} ∪ ({r | a + b = r + e} ∪
    ({r | FwThin (fwCfg o u s a b r e)} ∪ {r | r = 0}))
  have hS : IsClosed S := (isClosed_eq (by fun_prop) (by fun_prop)).union
    ((isClosed_eq (by fun_prop) (by fun_prop)).union
      ((thin_param o u s a b e).union (isClosed_eq (by fun_prop) (by fun_prop))))
  obtain ⟨m, ⟨⟨m0, mc⟩, hm⟩, hmax⟩ := (isCompact_Icc.inter_right hS).exists_isGreatest
    (⟨0, ⟨le_rfl, hc.le⟩, Or.inr (Or.inr (Or.inr rfl))⟩ : (Set.Icc 0 c ∩ S).Nonempty)
  have hn : ∀ r, m < r → r ≤ c → r ∉ S := fun r h1 h2 h3 =>
    absurd (hmax ⟨⟨m0.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  have h : ∀ r, m < r → r ≤ c → classOf (fwCfg o u s a b r e) = 6 := by
    intro r hr rc
    have r0 : 0 < r := m0.trans_lt hr
    obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 r0.le rc
    have g1 : 0 < 2 - a - r + b * (r - a) := by
      by_contra hg
      push Not at hg
      obtain ⟨r', h1', h2', h3'⟩ := zero_on (A := 2 - a - b * a) (B := b - 1) (c := c) (m := r)
        (by linarith) (by linarith) rc
      exact hn r' (hr.trans_le h1') h2'.le
        (Or.inl (by rw [Set.mem_ofPred_eq]; linarith))
    have F' : FwAt (fwCfg o u s a b r e) o u s a b r e := ⟨F.hu, F.hs, rfl, ⟨h0, g1, h2, h3⟩,
      fun hh => hn r hr rc (Or.inr (Or.inl hh)), F.a0, F.b0, r0.le, F.e0⟩
    exact (cls_six F').2 ⟨zero_back F h6 r0, fun hh => hn r hr rc (Or.inr (Or.inr (Or.inl hh)))⟩
  refine ⟨fwPt o u s (-1) m, ?_, ?_, ?_⟩
  · rw [p2, t2, seg_two hc.le]
    exact ⟨m, m0, mc, rfl⟩
  · intro q hq hne
    rw [p2, seg_two mc] at hq
    obtain ⟨r, r0, rc, rfl⟩ := hq
    rw [upd_fw F]
    exact (h r (lt_of_le_of_ne r0 fun hh => hne (by rw [hh])) rc).trans h6.symm
  · rw [upd_fw F, t2]
    have g1 := turn_one F m0 h le_rfl mc
    obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 m0 mc
    refine (em (m = 0)).imp (fun h => by rw [h]) fun hm0 => ?_
    change classOf _ ≠ classOf y
    rw [h6]
    intro hh
    have F' := (cfg_any (o := o) F.hu F.hs F.a0 F.b0 m0 F.e0 h0 g1 h2 h3).2.2 (by omega)
    rcases hm with hm | hm | hm | hm
    · exact absurd F'.cvx.2.1 (by rw [Set.mem_ofPred_eq] at hm; rw [hm]; exact lt_irrefl _)
    · exact F'.np hm
    · exact ((cls_six F').1 hh).2 hm
    · exact hm0 hm

/-- The coordinates after exchanging `0` with `2` when `1` and `3` are at their targets. -/
private theorem fw_flip (F : FwAt y o u s a 0 c 0) :
    FwAt (y ∘ Equiv.subLeft (2 : Fin 4)) o ((-1 : ℝ) • u) (-s) c 0 a 0 := by
  have hp : ∀ α β, fwPt o u s α β = fwPt o ((-1 : ℝ) • u) (-s) (-α) β := fun α β => by
    unfold fwPt
    rw [qt_smul]
    module
  obtain ⟨h0, h1, h2, h3⟩ := F.cvx
  refine ⟨smul_ne_zero (by norm_num) F.hu, by rw [neg_mul_neg]; exact F.hs, ?_,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun h => F.np (by linarith), F.c0, F.b0, F.a0, F.e0⟩
  rw [F.eq]
  funext i
  fin_cases i
  · exact (hp (-1) c).trans (by rw [neg_neg]; rfl)
  · exact (hp 0 1).trans (by rw [neg_zero]; rfl)
  · exact hp 1 a
  · exact (hp 0 (-1)).trans (by rw [neg_zero]; rfl)

private theorem opp_iff (F : FwAt y o u s a b c e) :
    FwOpp y ↔ a = 0 ∧ c = 0 ∨ b = 0 ∧ e = 0 := by
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  unfold FwOpp
  rw [t0, t1, t2, t3]

/-- Every robot that the rule can move is robot `2` in a suitable Flowing labelling. -/
private theorem normal_form (F : FwAt y o u s a b c e) (_h6 : classOf y = 6) {i : Fin 4}
    (hi : ¬ AtTarget y i) (h : FwOpp y ∨ i = 2 ∨ i = 3) : ∃ (σ : Fin 4 ≃ Fin 4) (o' u' : P)
      (s' a' b' c' e' : ℝ), FwAt (y ∘ σ) o' u' s' a' b' c' e' ∧ σ 2 = i ∧ 0 < c' := by
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  rw [opp_iff F] at h
  have two : ∀ {y : Config 4} {o u : P} {s a b c e : ℝ}, FwAt y o u s a b c e → a ≠ 0 →
      (a = 0 ∧ c = 0 ∨ b = 0 ∧ e = 0) →
      FwAt (y ∘ Equiv.subLeft (2 : Fin 4)) o ((-1 : ℝ) • u) (-s) c 0 a 0 := by
    intro y o u s a b c e F ha h
    rcases h with h | ⟨rfl, rfl⟩
    · exact absurd h.1 ha
    · exact fw_flip F
  fin_cases i
  · have ha : a ≠ 0 := fun h => hi (t0.2 h)
    exact ⟨Equiv.subLeft 2, _, _, _, _, _, _, _, two F ha (by simpa using h), rfl,
      lt_of_le_of_ne F.a0 ha.symm⟩
  · have hb : b ≠ 0 := fun h => hi (t1.2 h)
    exact ⟨(Equiv.subLeft 2).trans (Equiv.subLeft 1), _, _, _, _, _, _, _,
      two (fw_swap F) hb (Or.symm (by simpa using h)), rfl, lt_of_le_of_ne F.b0 hb.symm⟩
  · have hc : c ≠ 0 := fun h => hi (t2.2 h)
    exact ⟨Equiv.refl _, _, _, _, _, _, _, _, F, rfl, lt_of_le_of_ne F.c0 hc.symm⟩
  · have he : e ≠ 0 := fun h => hi (t3.2 h)
    exact ⟨Equiv.subLeft 1, _, _, _, _, _, _, _, fw_swap F, rfl, lt_of_le_of_ne F.e0 he.symm⟩

private theorem change_any (F : FwAt y o u s a b c e) (h6 : classOf y = 6) {i : Fin 4}
    (hi : ¬ AtTarget y i) (h : FwOpp y ∨ i = 2 ∨ i = 3) :
    ∃ w, FirstChange squareVocab y i (vertexTarget y i) w := by
  obtain ⟨σ, o', u', s', a', b', c', e', F', rfl, hc⟩ := normal_form F h6 hi h
  obtain ⟨w, hw⟩ := change_two F' ((cls_perm y σ).trans h6) hc
  exact ⟨w, by rwa [tr_vt (fw_sl F) (fw_sl F'), tr_change] at hw⟩

private theorem exists_flow (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (i : Fin 4) :
    ∃ w, FlowingRule squareVocab y i w := by
  have pair : ∀ i j : Fin 4, i = 2 ∨ i = 3 → ∃ w, FlowPair squareVocab y i j w := by
    intro i j hij
    unfold FlowPair
    by_cases hi : AtTarget y i
    · exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
    obtain ⟨w, hw⟩ := change_any F h6 hi (Or.inr hij)
    by_cases hj : AtTarget y j
    · exact ⟨w, Or.inr (Or.inl ⟨hi, hj, hw⟩)⟩
    by_cases h1 : ∃ p, Obstacle squareVocab y i p
    · exact ⟨_, Or.inr (Or.inr ⟨hi, hj, Or.inl ⟨h1, rfl⟩⟩)⟩
    push Not at h1
    by_cases h2 : ∃ p, Obstacle squareVocab y j p
    · exact ⟨w, Or.inr (Or.inr ⟨hi, hj, Or.inr (Or.inl ⟨h1, h2, hw⟩)⟩)⟩
    push Not at h2
    rcases lt_or_ge (excess y i + excess y j) (excess y 0 + excess y 1) with h3 | h3
    · exact ⟨_, Or.inr (Or.inr ⟨hi, hj, Or.inr (Or.inr ⟨fun p => ⟨h1 p, h2 p⟩,
        Or.inl ⟨h3, rfl⟩⟩)⟩)⟩
    rcases lt_or_ge (meetLevel y j) (excess y i) with h4 | h4
    · exact ⟨_, Or.inr (Or.inr ⟨hi, hj, Or.inr (Or.inr ⟨fun p => ⟨h1 p, h2 p⟩,
        Or.inr ⟨h3, Or.inl ⟨h4, rfl⟩⟩⟩)⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨hi, hj, Or.inr (Or.inr ⟨fun p => ⟨h1 p, h2 p⟩,
        Or.inr ⟨h3, Or.inr ⟨h4, rfl⟩⟩⟩)⟩)⟩
  simp only [rule_iff]
  by_cases ho : FwOpp y
  · by_cases hn : FwNear y i
    · obtain ⟨w, hw⟩ := change_any F h6 hn.1 (Or.inl ho)
      exact ⟨w, Or.inl ⟨ho, Or.inl ⟨hn, hw⟩⟩⟩
    · exact ⟨_, Or.inl ⟨ho, Or.inr ⟨hn, rfl⟩⟩⟩
  by_cases h0 : AtTarget y 0
  · by_cases hi : i = 2
    · subst hi
      obtain ⟨w, hw⟩ := change_any F h6 (fun h => ho (Or.inl ⟨h0, h⟩)) (Or.inr (Or.inl rfl))
      exact ⟨w, Or.inr (Or.inl ⟨ho, h0, Or.inl ⟨rfl, hw⟩⟩)⟩
    · exact ⟨_, Or.inr (Or.inl ⟨ho, h0, Or.inr ⟨hi, rfl⟩⟩)⟩
  by_cases h1 : AtTarget y 1
  · by_cases hi : i = 3
    · subst hi
      obtain ⟨w, hw⟩ := change_any F h6 (fun h => ho (Or.inr ⟨h1, h⟩)) (Or.inr (Or.inr rfl))
      exact ⟨w, Or.inr (Or.inr (Or.inl ⟨ho, h0, h1, Or.inl ⟨rfl, hw⟩⟩))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨ho, h0, h1, Or.inr ⟨hi, rfl⟩⟩))⟩
  have hi : (i = 0 ∨ i = 1) ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with hi | rfl | rfl
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, Or.inl ⟨hi, rfl⟩⟩))⟩
  · obtain ⟨w, hw⟩ := pair 2 3 (Or.inl rfl)
    exact ⟨w, Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, Or.inr (Or.inl ⟨rfl, hw⟩)⟩))⟩
  · obtain ⟨w, hw⟩ := pair 3 2 (Or.inr rfl)
    exact ⟨w, Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, Or.inr (Or.inr ⟨rfl, hw⟩)⟩))⟩

/-! ## The waypoints of class 6 -/

private theorem pair_mem {i j : Fin 4} {w : P} (h : FlowPair squareVocab y i j w) :
    w = y i ∨ ¬ AtTarget y i ∧ w ∈ segment ℝ (y i) (vertexTarget y i) := by
  have ex0 : ∀ k, 0 ≤ excess y k := fun k => div_nonneg dist_nonneg dist_nonneg
  rcases h with ⟨-, h⟩ | ⟨hi, -, h⟩ | ⟨hi, -, ⟨-, h⟩ | ⟨-, -, h⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨hl, h⟩ | ⟨-, h⟩⟩⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨hi, h.1⟩
  · exact Or.inl h
  · exact Or.inr ⟨hi, h.1⟩
  · exact Or.inr ⟨hi, h ▸ right_mem_segment ℝ _ _⟩
  · refine Or.inr ⟨hi, ?_⟩
    have hm : 0 ≤ meetLevel y j := le_max_of_le_left (by linarith [ex0 0, ex0 1])
    have hp : 0 < excess y i := hm.trans_lt hl
    rw [h, segment_symm, segment_eq_image']
    exact ⟨_, ⟨div_nonneg hm hp.le, (div_le_one hp).2 hl.le⟩, rfl⟩
  · exact Or.inl h

/-- A robot that the rule does not leave at its place. -/
private theorem rule_triv {i : Fin 4} {w : P} (h : FlowingRule squareVocab y i w) :
    w = y i ∨ ¬ AtTarget y i ∧ w ∈ segment ℝ (y i) (vertexTarget y i) ∧
      (FwOpp y ∧ FwNear y i ∨ ¬ FwOpp y ∧ AtTarget y 0 ∧ i = 2 ∨
        ¬ FwOpp y ∧ ¬ AtTarget y 0 ∧ AtTarget y 1 ∧ i = 3 ∨
        ¬ FwOpp y ∧ ¬ AtTarget y 0 ∧ ¬ AtTarget y 1 ∧ (i = 2 ∨ i = 3)) := by
  rw [rule_iff] at h
  rcases h with ⟨ho, ⟨hn, h⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, ⟨rfl, h⟩ | ⟨-, h⟩⟩ |
    ⟨ho, h0, h1, ⟨rfl, h⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, h1, ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · exact Or.inr ⟨hn.1, h.1, Or.inl ⟨ho, hn⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun hh => ho (Or.inl ⟨h0, hh⟩), h.1, Or.inr (Or.inl ⟨ho, h0, rfl⟩)⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun hh => ho (Or.inr ⟨h1, hh⟩), h.1,
      Or.inr (Or.inr (Or.inl ⟨ho, h0, h1, rfl⟩))⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact (pair_mem h).imp id fun hh =>
      ⟨hh.1, hh.2, Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, Or.inl rfl⟩))⟩
  · exact (pair_mem h).imp id fun hh =>
      ⟨hh.1, hh.2, Or.inr (Or.inr (Or.inr ⟨ho, h0, h1, Or.inr rfl⟩))⟩

private theorem finished_iff (F : FwAt y o u s a b c e) (i : Fin 4) :
    Finished y i ↔ AtTarget y i := by
  obtain ⟨d0, d1, d2, d3⟩ := cfg_sd (o := o) F.hu F.hs F.cvx F.np
  rw [← F.eq] at d0 d1 d2 d3
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  unfold Finished
  fin_cases i
  · exact (by rw [d0, sd_zero F.hu F.hs, neg_eq_zero, t0] :
      signedDistance y 0 = 0 ↔ AtTarget y 0)
  · exact (by rw [d1, sd_zero F.hu F.hs, t1] : signedDistance y 1 = 0 ↔ AtTarget y 1)
  · exact (by rw [d2, sd_zero F.hu F.hs, t2] : signedDistance y 2 = 0 ↔ AtTarget y 2)
  · exact (by rw [d3, sd_zero F.hu F.hs, neg_eq_zero, t3] :
      signedDistance y 3 = 0 ↔ AtTarget y 3)

private theorem flow_nominal (hi : Function.Injective y) (F : FwAt y o u s a b c e)
    (h6 : classOf y = 6) {i : Fin 4} {w : P} (h : FlowingRule squareVocab y i w) :
    PaperWaypoint y i w := by
  unfold PaperWaypoint
  rcases rule_triv h with rfl | ⟨-, hw, h⟩
  · obtain ⟨e, d, h1, h2⟩ := paper_plan_exists hi
    refine ⟨e, d, h1, h2, ?_⟩
    rw [h6]
    exact left_mem_segment ℝ _ _
  · rw [h6]
    have only : ∀ i : Fin 4, OnlyMoves y (Function.update y i (vertexTarget y i)) i
        (vertexTarget y i) := fun i =>
      ⟨Function.update_self _ _ _, fun j hj => Function.update_of_ne hj _ _⟩
    suffices hd : ∃ d, FlowingPlan y d ∧ d i = vertexTarget y i by
      obtain ⟨d, h1, h2⟩ := hd
      refine ⟨Equiv.refl _, d, fw_lab F, h1, ?_⟩
      change w ∈ segment ℝ (y i) (d i)
      rwa [h2]
    have fi := finished_iff F
    unfold FwOpp FwNear at h
    simp only [← fi] at h
    rcases h with ⟨ho, hn⟩ | ⟨ho, h0, rfl⟩ | ⟨ho, h0, h1, rfl⟩ | ⟨ho, h0, h1, h⟩
    · refine ⟨_, ?_, Function.update_self i _ y⟩
      unfold FlowingPlan
      rw [ite_eq_left ho]
      exact ⟨i, hn.1, hn.2, only i⟩
    · refine ⟨_, ?_, Function.update_self 2 _ y⟩
      unfold FlowingPlan
      rw [ite_eq_right ho, ite_eq_left h0]
      exact only 2
    · refine ⟨_, ?_, Function.update_self 3 _ y⟩
      unfold FlowingPlan
      rw [ite_eq_right ho, ite_eq_right h0, ite_eq_left h1]
      exact only 3
    · refine ⟨![y 0, y 1, vertexTarget y 2, vertexTarget y 3], ?_, ?_⟩
      · unfold FlowingPlan
        rw [ite_eq_right ho, ite_eq_right h0, ite_eq_right h1]
        refine ⟨rfl, rfl, fun k h2 h3 => ?_⟩
        fin_cases k
        exacts [rfl, rfl, absurd rfl h2, absurd rfl h3]
      · rcases h with rfl | rfl <;> rfl

private theorem way_flow {x : Config 4} (h6 : classOf x = 6) {i : Fin 4} {w : P} :
    Way squareVocab x i w ↔ ∃ e : Fin 4 ≃ Fin 4, LabelledClass 6 (x ∘ e) ∧
      FlowingRule squareVocab (x ∘ e) (e.symm i) w := by
  have hv : squareVocab.cls x = 6 := h6
  unfold Way
  rw [hv]
  exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.2,
    fun h => Or.inr ⟨by decide, h⟩⟩

private theorem label_six {x : Config 4} (hx : Function.Injective x) (h6 : classOf x = 6) :
    ∃ e : Fin 4 ≃ Fin 4, LabelledClass 6 (x ∘ e) := by
  have := (classOf_valid hx).2.2
  rwa [h6] at this

/-- In the Flowing class every robot has a waypoint, and every waypoint is nominal. -/
theorem squareVocab_way_six : WayAt squareVocab 6 := by
  intro x i hx h6
  have h6 : classOf x = 6 := h6
  constructor
  · obtain ⟨σ, hl⟩ := label_six hx h6
    obtain ⟨o, u, s, a, b, c, e, F⟩ := fw_of_lab hl
    obtain ⟨w, hw⟩ := exists_flow F ((cls_perm x σ).trans h6) (σ.symm i)
    exact ⟨w, (way_flow h6).2 ⟨σ, hl, hw⟩⟩
  · intro w hw
    obtain ⟨σ, hl, hr⟩ := (way_flow h6).1 hw
    obtain ⟨o, u, s, a, b, c, e, F⟩ := fw_of_lab hl
    have := squareVocab_ok.nominal_perm x σ _ w
      (flow_nominal (hx.comp σ.injective) F ((cls_perm x σ).trans h6) hr)
    rwa [σ.apply_symm_apply] at this

end Change

/-! ## Robots that stay after a move -/

section Move

variable {y : Config 4} {o u : P} {s a b c e g : ℝ}

private theorem held_of_way {x : Config 4} {i : Fin 4} (h : ∃ w, Way squareVocab x i w) :
    Held squareVocab x i (x i) := by
  obtain ⟨w, hw⟩ := h
  exact Or.inl ⟨w, hw, left_mem_segment ℝ _ _⟩

private theorem held_rule (F : FwAt y o u s a b c e) (h6 : classOf y = 6) {i : Fin 4} {w p : P}
    (h : FlowingRule squareVocab y i w) (hp : p ∈ segment ℝ (y i) w) : Held squareVocab y i p :=
  Or.inl ⟨w, (way_flow h6).2 ⟨Equiv.refl _, fw_lab F, h⟩, hp⟩

/-- Only robot `0` is unfinished: the class is Pinwheel. Robots `1`, `2`, `3` stay by the rule,
and robot `0` stays by the carried reservation `SweepCarry` with partner `2`. -/
private theorem held_four (F : FwAt y o u s a 0 0 0) (ha : 0 < a)
    (hc : classOf y = 4 ∨ classOf y = 5) (i : Fin 4) : Held squareVocab y i (y i) := by
  have hsl := fw_sl F
  obtain ⟨-, d1, d2, d3⟩ := cfg_sd (o := o) F.hu F.hs F.cvx F.np
  rw [← F.eq] at d1 d2 d3
  have z : ∀ k : Fin 4, k ≠ 0 → signedDistance y k = 0 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact d1.trans (mul_zero _)
    · exact d2.trans (mul_zero _)
    · exact d3.trans (by rw [neg_zero, mul_zero])
  have conc : ∀ i j, Concordant y i j := by
    intro i j
    unfold Concordant
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · rw [hi, hj]; exact mul_self_nonneg _
      · rw [z j hj, mul_zero]
    · rw [z i hi, zero_mul]
  have h4 : classOf y = 4 := by
    have := fits_lab (k := 4) (y := y) (Equiv.refl _) ⟨hsl, conc⟩
    omega
  obtain ⟨-, t1, t2, t3⟩ := fw_at F
  have T1 := t1.2 rfl
  have T2 := t2.2 rfl
  have T3 := t3.2 rfl
  by_cases hi : i = 0
  · subst hi
    refine Or.inr (Or.inr ⟨Or.inl h4, Equiv.refl _, hsl, left_mem_segment ℝ _ _, 2, by decide,
      fun k h0 h2 => ?_, fun _ => rfl, fun q hq r hr => Or.inl ?_⟩)
    · fin_cases k
      exacts [absurd rfl h0, T1, absurd rfl h2, T3]
    · have hq : q ∈ segment ℝ (y 0) (y 0) := hq
      have hr : r ∈ segment ℝ (y 2) (vertexTarget y 2) := hr
      rw [T2, segment_same, Set.mem_singleton_iff] at hr
      rw [segment_same, Set.mem_singleton_iff] at hq
      change 4 ≤ classOf (Function.update (Function.update y 0 q) 2 r)
      rw [hq, hr, Function.update_eq_self, Function.update_eq_self, h4]
  · refine held_of_way ⟨y i, Or.inr ⟨by change classOf y ≠ 1; omega, ?_⟩⟩
    have hv : squareVocab.cls y = 4 := h4
    rw [hv]
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4 ≃ Fin 4, σ = Equiv.addRight 1 := ⟨_, rfl⟩
    have hs : SquareLabelling (y ∘ σ) := by rw [hσ]; exact (compat_rotk hsl 1).2
    have s0 : σ 0 = 1 := by rw [hσ]; rfl
    have s1 : σ 1 = 2 := by rw [hσ]; rfl
    have s2 : σ 2 = 3 := by rw [hσ]; rfl
    have s3 : σ 3 = 0 := by rw [hσ]; rfl
    refine ⟨σ, ⟨hs, fun i j => (rel_perm hsl hs i j).1.2 (conc _ _)⟩, ?_,
      Or.inl ⟨(tr_at hsl hs 0).2 (by rwa [s0]), (tr_at hsl hs 2).2 (by rwa [s2]),
        Or.inl ⟨?_, by rw [Function.comp_apply, σ.apply_symm_apply]⟩⟩⟩
    · obtain ⟨p0, p1, p2, p3⟩ := fw_pos F
      simp only [Function.comp_apply, s0, s1, s2, s3]
      rw [p0, p1, p2, p3, pt_dist F.hs, pt_dist F.hs]
      refine mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) (root_pos F.hu)
      nlinarith [mul_pos ha ha]
    · have hh : σ.symm i = 0 ∨ σ.symm i = 2 ∨ σ.symm i = 1 := by
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq, s0, s1, s2]
        fin_cases i
        exacts [absurd rfl hi, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]
      rcases hh with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [h]
        exact Or.inr (Or.inr (Or.inl ((tr_at hsl hs 1).2 (by rwa [s1]))))

/-- Robots `2` and `3` are finished: the class is Scissors, and every robot has a waypoint. -/
private theorem held_five (F : FwAt y o u s a b 0 0) (ha : 0 < a) (hb : 0 < b)
    (hc : classOf y = 4 ∨ classOf y = 5) (i : Fin 4) : Held squareVocab y i (y i) := by
  have hsl := fw_sl F
  have hi := strict_inj hsl.1
  have h5 : classOf y = 5 := by
    refine hc.resolve_left fun h4 => ?_
    have hf := (classOf_valid hi).2.2
    rw [h4] at hf
    obtain ⟨σ, hs, h⟩ := hf
    have := fw_conc F fun i j => by
      have := (rel_perm hsl hs (σ.symm i) (σ.symm j)).1.1 (h _ _)
      rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
    rcases this with h | h
    · exact ha.ne' h.2
    · exact hb.ne' h.1
  have hv : squareVocab.cls y = 5 := h5
  have hl : LabelledClass 5 y := ⟨hsl, (fw_lab F).2.1, (fw_div F).2.1.2 ⟨rfl, rfl⟩⟩
  suffices h : ∃ w, ScissorsRule squareVocab y i w by
    obtain ⟨w, hw⟩ := h
    refine held_of_way ⟨w, Or.inr ⟨by rw [hv]; decide, ?_⟩⟩
    rw [hv]
    exact ⟨Equiv.refl _, hl, hw⟩
  have two : ∃ w, 1 ≤ excess y i ∧ w = vertexTarget y i ∨ excess y i < 1 ∧ w = y i :=
    (le_or_gt 1 (excess y i)).elim (fun h => ⟨_, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨_, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨w, hw⟩ := two
  by_cases h1 : ∃! k, 1 ≤ excess y k
  · exact ⟨w, Or.inl ⟨h1, hw⟩⟩
  by_cases h2 : ∀ k, excess y k < 1 → AtTarget y k
  · exact ⟨w, Or.inr (Or.inl ⟨h1, h2, hw⟩)⟩
  refine ⟨_, Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨?_, rfl⟩⟩)⟩
  obtain ⟨e0, e1, e2, e3⟩ := fw_excess F
  obtain ⟨-, t, -, -⟩ := F.cvx
  have h01 : ¬ (1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨h, h'⟩
    linarith [mul_le_mul h h' zero_le_one F.a0]
  by_contra hn
  push Not at hn
  obtain ⟨k, hk⟩ := hn
  refine h1 ⟨k, hk, fun m hm => ?_⟩
  have big : ∀ m : Fin 4, 1 ≤ excess y m → m = 0 ∧ 1 ≤ a ∨ m = 1 ∧ 1 ≤ b := by
    intro m hm
    fin_cases m
    · exact Or.inl ⟨rfl, e0 ▸ hm⟩
    · exact Or.inr ⟨rfl, e1 ▸ hm⟩
    · have hm : 1 ≤ excess y 2 := hm
      rw [e2] at hm; norm_num at hm
    · have hm : 1 ≤ excess y 3 := hm
      rw [e3] at hm; norm_num at hm
  rcases big k hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases big m hm with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  exacts [rfl, absurd ⟨h, h'⟩ h01, absurd ⟨h', h⟩ h01, rfl]

/-- In the positions that a move of robot `2` can reach, every robot may stay. -/
private theorem self_held (hu : u ≠ 0) (hs : s * s = 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (e0 : 0 ≤ e) (h0 : 0 < 2 - b - e + a * (e - b)) (h1 : 0 ≤ 2 - a - c + b * (c - a))
    (h2 : 0 < 2 + b + e + c * (b - e)) (h3 : 0 < 2 + a + c + e * (a - c))
    (hz : FwZero a b c e → c = 0 ∧ e = 0 ∧ 0 < a) (i : Fin 4) :
    Held squareVocab (fwCfg o u s a b c e) i (fwCfg o u s a b c e i) := by
  obtain ⟨hi, h6, hF⟩ := cfg_any (o := o) hu hs a0 b0 c0 e0 h0 h1 h2 h3
  have h1 := (classOf_valid hi).1
  have low : classOf (fwCfg o u s a b c e) = 4 ∨ classOf (fwCfg o u s a b c e) = 5 →
      Held squareVocab (fwCfg o u s a b c e) i (fwCfg o u s a b c e i) := fun h => by
    have F := hF (by omega)
    obtain ⟨rfl, rfl, ha⟩ := hz (zero_of_low F h)
    rcases b0.eq_or_lt with rfl | hb
    · exact held_four F ha h i
    · exact held_five F ha hb h i
  obtain hk | hk | hk | hk | hk : classOf (fwCfg o u s a b c e) = 1 ∨
      classOf (fwCfg o u s a b c e) = 2 ∨ classOf (fwCfg o u s a b c e) = 3 ∨
      (classOf (fwCfg o u s a b c e) = 4 ∨ classOf (fwCfg o u s a b c e) = 5) ∨
      classOf (fwCfg o u s a b c e) = 6 := by omega
  · obtain ⟨σ, d, hl, hd⟩ := paper_plan_exists hi
    refine held_of_way ⟨d (σ.symm i), Or.inl ⟨hk, σ, d, hl, hd, ?_⟩⟩
    rw [ite_eq_left hk]
  · exact held_of_way (squareVocab_way_two _ i hi hk).1
  · exact held_of_way (squareVocab_way_three _ i hi hk).1
  · exact low hk
  · exact held_of_way (squareVocab_way_six _ i hi hk).1

/-! ## The rule for robot `2`, in coordinates -/

/-- The cases in which robot `2` moves and all other robots stay. -/
def FwAlone (a b c e : ℝ) : Prop :=
  b = 0 ∧ e = 0 ∧ c ≤ a ∨ a = 0 ∧ b ≠ 0 ∨
    a ≠ 0 ∧ b ≠ 0 ∧ (e = 0 ∨ e ≠ 0 ∧ a * (1 + b) < 2 ∧ 2 ≤ b * (1 + a))

/-- The case in which robots `2` and `3` may move at the same time. -/
def FwBoth (a b e : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < e ∧ a * (1 + b) < 2 ∧ b * (1 + a) < 2

private theorem near_dist (F : FwAt y o u s a b c e) {x z : ℝ} :
    x * √(sqDot u u) ≤ z * √(sqDot u u) ↔ x ≤ z := mul_le_mul_iff_left₀ (root_pos F.hu)

private theorem split_two (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (hc : 0 < c) {w : P}
    (h : FlowingRule squareVocab y 2 w) : w = y 2 ∨
      FwAlone a b c e ∧ FirstChange squareVocab y 2 (vertexTarget y 2) w ∨ FwBoth a b e := by
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  obtain ⟨d0, d1, d2, d3⟩ := fw_dist F
  have hz := ((cls_six F).1 h6).1
  have hc' := hc.ne'
  rw [rule_iff, opp_iff F, t0, t1] at h
  rcases h with ⟨ho, ⟨hn, h⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, ⟨-, h⟩ | ⟨-, h⟩⟩ |
    ⟨ho, h0, h1, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, h1, ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩⟩
  · obtain ⟨hb, he⟩ := ho.resolve_left fun h => hc' h.2
    have ha : ¬ AtTarget y 0 := fun h => hz (Or.inl ⟨t0.1 h, hb⟩)
    have := hn.2 0 ha
    rw [d0, d2, near_dist F] at this
    exact Or.inr (Or.inl ⟨Or.inl ⟨hb, he, this⟩, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨h0, fun hb => hz (Or.inl ⟨h0, hb⟩)⟩), h⟩)
  · exact Or.inl h
  · exact absurd h (by decide)
  · exact Or.inl h
  · exact Or.inl h
  · unfold FlowPair at h
    rw [t2, t3] at h
    rcases h with ⟨h, -⟩ | ⟨-, he, h⟩ | ⟨-, he, ⟨-, h⟩ | ⟨n2, n3, h⟩ | ⟨hn, -⟩⟩
    · exact absurd h hc'
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨h0, h1, Or.inl he⟩), h⟩)
    · exact Or.inl h
    · have he' := lt_of_le_of_ne F.e0 (Ne.symm he)
      rw [obs_three F he'] at n3
      rw [← not_exists, obs_two F hc, not_le] at n2
      exact Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨h0, h1, Or.inr ⟨he, n2, n3⟩⟩), h⟩)
    · have he' := lt_of_le_of_ne F.e0 (Ne.symm he)
      have n2 : ¬ ∃ p, Obstacle squareVocab y 2 p := fun ⟨p, hp⟩ => (hn p).1 hp
      have n3 : ¬ ∃ p, Obstacle squareVocab y 3 p := fun ⟨p, hp⟩ => (hn p).2 hp
      rw [obs_two F hc, not_le] at n2
      rw [obs_three F he', not_le] at n3
      exact Or.inr (Or.inr ⟨lt_of_le_of_ne F.a0 (Ne.symm h0), lt_of_le_of_ne F.b0 (Ne.symm h1),
        he', n2, n3⟩)
  · exact absurd h (by decide)

private theorem alone_rule (F : FwAt y o u s a b c e) (hc : 0 < c) (hm : FwAlone a b c e) {w : P}
    (h : FirstChange squareVocab y 2 (vertexTarget y 2) w) : FlowingRule squareVocab y 2 w := by
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  obtain ⟨d0, d1, d2, d3⟩ := fw_dist F
  have hc' := hc.ne'
  rw [rule_iff, opp_iff F, t0, t1]
  rcases hm with ⟨hb, he, hca⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hm⟩
  · refine Or.inl ⟨Or.inr ⟨hb, he⟩, Or.inl ⟨⟨fun h => hc' (t2.1 h), fun k hk => ?_⟩, h⟩⟩
    fin_cases k
    · exact (by rw [d2, d0, near_dist F]; exact hca :
        dist (y 2) (vertexTarget y 2) ≤ dist (y 0) (vertexTarget y 0))
    · exact absurd (t1.2 hb) hk
    · exact le_rfl
    · exact absurd (t3.2 he) hk
  · exact Or.inr (Or.inl ⟨fun h => h.elim (fun h => hc' h.2) fun h => hb h.1, ha,
      Or.inl ⟨rfl, h⟩⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨fun h => h.elim (fun h => hc' h.2) fun h => hb h.1, ha, hb,
      Or.inr (Or.inl ⟨rfl, ?_⟩)⟩))
    unfold FlowPair
    rw [t2, t3]
    rcases hm with he | ⟨he, n2, n3⟩
    · exact Or.inr (Or.inl ⟨hc', he, h⟩)
    · have he' := lt_of_le_of_ne F.e0 (Ne.symm he)
      rw [← not_le, ← obs_two F hc, not_exists] at n2
      rw [← obs_three F he'] at n3
      exact Or.inr (Or.inr ⟨hc', he, Or.inr (Or.inl ⟨n2, n3, h⟩)⟩)

private theorem alone_stay (F : FwAt y o u s a b c e) (hc : 0 < c) (hm : FwAlone a b c e)
    {i : Fin 4} (hi : i ≠ 2) {w : P} (h : FlowingRule squareVocab y i w) : w = y i := by
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  obtain ⟨d0, d1, d2, d3⟩ := fw_dist F
  have hc' := hc.ne'
  rw [rule_iff, opp_iff F, t0, t1] at h
  rcases h with ⟨ho, ⟨hn, h⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, ⟨h, -⟩ | ⟨-, h⟩⟩ |
    ⟨ho, h0, h1, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨ho, h0, h1, ⟨-, h⟩ | ⟨h, -⟩ | ⟨rfl, h⟩⟩
  · obtain ⟨hb, he⟩ := ho.resolve_left fun h => hc' h.2
    exfalso
    have hca : c ≤ a := by
      rcases hm with hm | hm | hm
      exacts [hm.2.2, absurd hb hm.2, absurd hb hm.2.1]
    fin_cases i
    · have : dist (y 0) (vertexTarget y 0) ≤ dist (y 2) (vertexTarget y 2) :=
        hn.2 2 fun h => hc' (t2.1 h)
      rw [d0, d2, near_dist F] at this
      exact F.np (by linarith)
    · exact hn.1 (t1.2 hb)
    · exact hi rfl
    · exact hn.1 (t3.2 he)
  · exact h
  · exact absurd h hi
  · exact h
  · exfalso
    rcases hm with hm | hm | hm
    exacts [ho (Or.inr ⟨h1, hm.2.1⟩), h0 hm.1, hm.2.1 h1]
  · exact h
  · exact h
  · exact absurd h hi
  · unfold FlowPair at h
    rw [t2, t3] at h
    rcases hm with hm | hm | ⟨-, -, hm⟩
    · exact absurd hm.1 h1
    · exact absurd hm.1 h0
    · rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨he, -, h⟩
      · exact h
      · exact absurd h hc'
      · obtain ⟨-, -, n3⟩ := hm.resolve_left he
        rw [← obs_three F (lt_of_le_of_ne F.e0 (Ne.symm he))] at n3
        obtain ⟨p, hp⟩ := n3
        rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        exacts [h, absurd hp (h p), absurd hp (h p).1]

private theorem both_rule (F : FwAt y o u s a b c e) (hc : 0 < c) (hm : FwBoth a b e) (w : P) :
    (FlowingRule squareVocab y 2 w ↔ c + e < a + b ∧ w = fwPt o u s (-1) 0 ∨
      a + b ≤ c + e ∧ (max ((a + b) / 2) (a + b - e) < c ∧
          w = fwPt o u s (-1) (max ((a + b) / 2) (a + b - e)) ∨
        c ≤ max ((a + b) / 2) (a + b - e) ∧ w = y 2)) ∧
    (FlowingRule squareVocab y 3 w ↔ c + e < a + b ∧ w = fwPt o u s 0 (-1) ∨
      a + b ≤ c + e ∧ (max ((a + b) / 2) (a + b - c) < e ∧
          w = fwPt o u s (max ((a + b) / 2) (a + b - c)) (-1) ∨
        e ≤ max ((a + b) / 2) (a + b - c) ∧ w = y 3)) := by
  obtain ⟨ha, hb, he, n2, n3⟩ := hm
  obtain ⟨t0, t1, t2, t3⟩ := fw_at F
  obtain ⟨x0, x1, x2, x3⟩ := fw_excess F
  obtain ⟨-, -, -, v2, v3⟩ := fw_vt F
  rw [← not_le, ← obs_two F hc, not_exists] at n2
  rw [← not_le, ← obs_three F he, not_exists] at n3
  have m2 : meetLevel y 2 = max ((a + b) / 2) (a + b - c) := by unfold meetLevel; rw [x0, x1, x2]
  have m3 : meetLevel y 3 = max ((a + b) / 2) (a + b - e) := by unfold meetLevel; rw [x0, x1, x3]
  have ho : ¬ (a = 0 ∧ c = 0 ∨ b = 0 ∧ e = 0) := fun h =>
    h.elim (fun h => ha.ne' h.1) fun h => hb.ne' h.1
  have s2 := fun r => (fw_slide F r).1 hc.ne'
  have s3 := fun r => (fw_slide F r).2 he.ne'
  constructor
  · rw [rule_iff, opp_iff F, t0, t1]
    unfold FlowPair
    rw [t2, t3, m3, x0, x1, x2, x3, v2, s2]
    have q1 : (2 : Fin 4) ≠ 0 := by decide
    have q2 : (2 : Fin 4) ≠ 1 := by decide
    have q3 : (2 : Fin 4) ≠ 3 := by decide
    simp only [ha.ne', hb.ne', hc.ne', he.ne', q1, q2, q3, n2, n3, false_and, and_false,
      false_or, or_false, not_false_eq_true, true_and, exists_false, forall_const, and_self]
  · rw [rule_iff, opp_iff F, t0, t1]
    unfold FlowPair
    rw [t2, t3, m2, x0, x1, x2, x3, v3, s3]
    have q1 : (3 : Fin 4) ≠ 0 := by decide
    have q2 : (3 : Fin 4) ≠ 1 := by decide
    have q3 : (3 : Fin 4) ≠ 2 := by decide
    simp only [ha.ne', hb.ne', hc.ne', he.ne', q1, q2, q3, n2, n3, false_and, and_false,
      false_or, or_false, not_false_eq_true, true_and, exists_false, forall_const, and_self,
      add_comm e c]

/-! ## Two robots on their way -/

private theorem turn_free (hab : a * (1 + b) < 2) (g0 : 0 ≤ g) (gc : g ≤ c)
    (h : 0 < 2 - a - c + b * (c - a)) : 0 < 2 - a - g + b * (g - a) := by
  rcases le_total b 1 with h' | h'
  · linarith [mul_nonneg (sub_nonneg.2 gc) (sub_nonneg.2 h')]
  · linarith [mul_nonneg g0 (sub_nonneg.2 h')]

/-- Without an obstacle the class stays 6 until the configuration is Orthogonal. -/
private theorem clear_two (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (ha : 0 < a)
    (hb : 0 < b) (hab : a * (1 + b) < 2) (hba : b * (1 + a) < 2) (g0 : 0 ≤ g) (gc : g ≤ c)
    (hg : 0 < g ∨ 0 < e) (hp : a + b ≠ g + e) :
    FwAt (fwCfg o u s a b g e) o u s a b g e ∧ classOf (fwCfg o u s a b g e) = 6 := by
  obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 g0 gc
  have F' : FwAt (fwCfg o u s a b g e) o u s a b g e := ⟨F.hu, F.hs, rfl,
    ⟨F.cvx.1, turn_free hab g0 gc F.cvx.2.1, h2, h3⟩, hp, F.a0, F.b0, g0, F.e0⟩
  have a2 : a < 2 := by linarith [mul_pos ha hb]
  have b2 : b < 2 := by linarith [mul_pos ha hb]
  refine ⟨F', (cls_six F').2 ⟨?_, fun ht => ((cls_six F).1 h6).2 ?_⟩⟩
  · rintro (h | h | h | h)
    · exact ha.ne' h.1
    · exact hb.ne' h.1
    · rcases hg with hg | hg
      exacts [hg.ne' h.1, hg.ne' h.2]
    · exact ha.ne' h.2
  · have := thin_long F.hu F.hs F'.cvx F.a0 F.b0 g0 F.e0 a2 b2 ht
    rw [F.eq]
    exact long_thin F.hu F.hs
      (long_mono F.a0 F.b0 g0 F.e0 hab b2 gc h3 h2 F.cvx.2.2.2 F.cvx.2.2.1 this)

private theorem clear_three (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (ha : 0 < a)
    (hb : 0 < b) (hab : a * (1 + b) < 2) (hba : b * (1 + a) < 2) (g0 : 0 ≤ g) (gc : g ≤ e)
    (hg : 0 < g ∨ 0 < c) (hp : a + b ≠ c + g) :
    classOf (Function.update y 3 (fwPt o u s g (-1))) = 6 := by
  have F' := fw_swap F
  have := (clear_two F' ((cls_perm _ _).trans h6) hb ha hba hab g0 gc hg
    fun h => hp (by linarith)).2
  rw [← upd_fw F', ← pt_swap F.hs, upd_comp, cls_perm] at this
  exact this

private theorem rest_mem {a p q w : P} (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) :
    p ∈ segment ℝ q w :=
  ucf_segment_rest hp hq

/-- A first class change is kept along the way while the class is the same. -/
private theorem change_carry {i : Fin 4} {d w q : P} (hw : FirstChange squareVocab y i d w)
    (hq : q ∈ segment ℝ (y i) w) (hc : classOf (Function.update y i q) = classOf y) :
    FirstChange squareVocab (Function.update y i q) i d w := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hv : squareVocab.cls (Function.update y i q) = squareVocab.cls y := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_self]
    exact rest_mem h1 hq
  · intro r hr hne
    rw [Function.update_self] at hr
    rw [Function.update_idem, hv]
    exact h2 r ((convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _) hr) hne
  · rw [Function.update_idem, hv]
    exact h3

/-! ## One move of robot `2` -/

private theorem move_two (F : FwAt y o u s a b c e) (h6 : classOf y = 6) (hc : 0 < c)
    {w p q : P} (hr : FlowingRule squareVocab y 2 w) (hp : p ∈ segment ℝ (y 2) w)
    (hq : q ∈ segment ℝ (y 2) p) (hne : q ≠ y 2) :
    Function.Injective (Function.update y 2 q) ∧ classOf (Function.update y 2 q) ≤ 6 ∧
      Held squareVocab (Function.update y 2 q) 2 p ∧ ∀ (i : Fin 4) (w' p' : P), i ≠ 2 →
        FlowingRule squareVocab y i w' → p' ∈ segment ℝ (y i) w' →
        Held squareVocab (Function.update y 2 q) i p' := by
  obtain ⟨p2, t2⟩ := target_two F
  have keep : ∀ i : Fin 4, i ≠ 2 → Function.update y 2 q i = y i := fun i hi =>
    Function.update_of_ne hi _ _
  -- the coordinates of `p` and `q`
  have coords : ∀ m, m ≤ c → w = fwPt o u s (-1) m → ∃ n g, m ≤ n ∧ n ≤ g ∧ g < c ∧
      p = fwPt o u s (-1) n ∧ q = fwPt o u s (-1) g := by
    intro m mc hw
    rw [hw, p2, seg_two mc] at hp
    obtain ⟨n, mn, nc, rfl⟩ := hp
    rw [p2, seg_two nc] at hq
    obtain ⟨g, ng, gc, rfl⟩ := hq
    exact ⟨n, g, mn, ng, lt_of_le_of_ne gc fun h => hne (by rw [h, p2]), rfl, rfl⟩
  have wy : w ≠ y 2 := by
    rintro rfl
    rw [segment_same, Set.mem_singleton_iff] at hp
    rw [hp, segment_same, Set.mem_singleton_iff] at hq
    exact hne hq
  rcases (split_two F h6 hc hr).resolve_left wy with ⟨hm, hw⟩ | hm
  · -- robot `2` moves alone
    obtain ⟨m, m0, mc, hwm⟩ : ∃ m, 0 ≤ m ∧ m ≤ c ∧ w = fwPt o u s (-1) m := by
      have := hw.1
      rwa [p2, t2, seg_two hc.le] at this
    obtain ⟨n, g, mn, ng, gc, rfl, rfl⟩ := coords m mc hwm
    have six : ∀ r, m < r → r ≤ c → classOf (fwCfg o u s a b r e) = 6 := by
      intro r hr rc
      have := hw.2.1 (fwPt o u s (-1) r) (by rw [hwm, p2, seg_two mc]; exact ⟨r, hr.le, rc, rfl⟩)
        fun h => hr.ne' ((pt_inj F.hu F.hs).1 (h.trans hwm)).2
      rw [upd_fw F] at this
      exact this.trans h6
    have g0 : 0 ≤ g := m0.trans (mn.trans ng)
    have h1 := turn_one F m0 six (mn.trans ng) gc.le
    obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 g0 gc.le
    have hz : FwZero a b g e → g = 0 ∧ e = 0 ∧ 0 < a := by
      intro h
      have hg : g = 0 := by
        by_contra hg
        exact zero_back F h6 (lt_of_le_of_ne g0 (Ne.symm hg)) h
      have hy := ((cls_six F).1 h6).1
      have ha : a ≠ 0 ∧ e = 0 := by
        unfold FwZero at h hy
        unfold FwAlone at hm
        have := hc.ne'
        tauto
      exact ⟨hg, ha.2, lt_of_le_of_ne F.a0 (Ne.symm ha.1)⟩
    have self := self_held (o := o) F.hu F.hs F.a0 F.b0 g0 F.e0 F.cvx.1 h1 h2 h3 hz
    obtain ⟨hinj, hle, hF⟩ := cfg_any (o := o) F.hu F.hs F.a0 F.b0 g0 F.e0 F.cvx.1 h1 h2 h3
    have hu := upd_fw F g
    refine ⟨by rwa [hu], by rwa [hu], ?_, fun i w' p' hi hr' hp' => ?_⟩
    · by_cases hgn : g = n
      · have := self 2
        rw [← hgn, hu]
        exact this
      · have hg : 0 < g := (m0.trans mn).trans_lt (lt_of_le_of_ne ng (Ne.symm hgn))
        have h6' := six g (mn.trans_lt (lt_of_le_of_ne ng (Ne.symm hgn))) gc.le
        have F' := hF (by omega)
        have hqw : fwPt o u s (-1) g ∈ segment ℝ (y 2) w := by
          rw [hwm, p2, seg_two mc]; exact ⟨g, mn.trans ng, gc.le, rfl⟩
        have hw' := change_carry hw hqw (by rw [hu, h6', h6])
        rw [hu] at hw' ⊢
        rw [t2, ← (target_two F').2] at hw'
        have hm' : FwAlone a b g e := by
          rcases hm with ⟨h1, h2, h3⟩ | hm
          exacts [Or.inl ⟨h1, h2, gc.le.trans h3⟩, Or.inr hm]
        refine held_rule F' h6' (alone_rule F' hg hm' hw') ?_
        rw [(target_two F').1, hwm, seg_two (mn.trans ng)]
        exact ⟨n, mn, ng, rfl⟩
    · rw [alone_stay F hc hm hi hr', segment_same, Set.mem_singleton_iff] at hp'
      have := self i
      rw [← hu, keep i hi] at this
      rwa [hp']
  · -- robots `2` and `3` may move together
    have hm' := hm
    obtain ⟨ha, hb, he, hab, hba⟩ := hm'
    have stay : ∀ {i : Fin 4} {w' : P}, i ≠ 2 → i ≠ 3 → FlowingRule squareVocab y i w' →
        w' = y i := by
      intro i w' h2 h3 h
      rcases rule_triv h with h | ⟨hi, -, h⟩
      · exact h
      · obtain ⟨-, -, -, -⟩ := fw_at F
        exfalso
        have ho : ¬ FwOpp y := by
          rw [opp_iff F]
          exact fun h => h.elim (fun h => ha.ne' h.1) fun h => hb.ne' h.1
        tauto
    -- everything that does not depend on the waypoint
    have general : ∀ g, 0 ≤ g → g < c →
        Function.Injective (fwCfg o u s a b g e) ∧ classOf (fwCfg o u s a b g e) ≤ 6 ∧
        ∀ i, Held squareVocab (fwCfg o u s a b g e) i (fwCfg o u s a b g e i) := by
      intro g g0 gc
      have h1 := (turn_free hab g0 gc.le F.cvx.2.1).le
      obtain ⟨h2, h3⟩ := mid_pos F.cvx F.a0 F.b0 F.e0 g0 gc.le
      obtain ⟨hinj, hle, -⟩ :=
        cfg_any (o := o) F.hu F.hs F.a0 F.b0 g0 F.e0 F.cvx.1 h1 h2 h3
      refine ⟨hinj, hle, self_held F.hu F.hs F.a0 F.b0 g0 F.e0 F.cvx.1 h1 h2 h3 ?_⟩
      rintro (h | h | h | h)
      exacts [absurd h.1 ha.ne', absurd h.1 hb.ne', absurd h.2 he.ne', absurd h.1 he.ne']
    have p3 := (fw_pos F).2.2.2
    rcases ((both_rule F hc hm w).1.1 hr) with ⟨hlt, hw⟩ | ⟨hge, ⟨hL, hw⟩ | ⟨-, hw⟩⟩
    · -- the convergent pair arrives first
      obtain ⟨n, g, n0, ng, gc, rfl, rfl⟩ := coords 0 hc.le hw
      have g0 := n0.trans ng
      obtain ⟨hinj, hle, self⟩ := general g g0 gc
      obtain ⟨F', h6'⟩ := clear_two F h6 ha hb hab hba g0 gc.le (Or.inr he) (by linarith)
      have hu := upd_fw F g
      refine ⟨by rwa [hu], by rwa [hu], ?_, fun i w' p' hi hr' hp' => ?_⟩
      · rcases g0.eq_or_lt with hg | hg
        · have hn : n = g := by linarith
          have := self 2
          rw [hn, hu]
          exact this
        · rw [hu]
          refine held_rule F' h6' ((both_rule F' hg hm _).1.2 (Or.inl ⟨by linarith, rfl⟩)) ?_
          rw [(target_two F').1, seg_two g0]
          exact ⟨n, n0, ng, rfl⟩
      · by_cases h3 : i = 3
        · subst h3
          have hw' : w' = fwPt o u s 0 (-1) := by
            rcases (both_rule F hc hm w').2.1 hr' with h | h
            · exact h.2
            · linarith [h.1]
          rw [hw', p3] at hp'
          rw [hu]
          refine held_rule F' h6' ?_ (w := fwPt o u s 0 (-1)) hp'
          rcases g0.eq_or_lt with hg | hg
          · subst hg
            obtain ⟨s0, s1, s2, s3⟩ := fw_at F'
            have v3 := (fw_vt F').2.2.2.2
            rw [rule_iff, opp_iff F', s0, s1]
            refine Or.inr (Or.inr (Or.inr ⟨fun h => h.elim (fun h => ha.ne' h.1) fun h =>
              hb.ne' h.1, ha.ne', hb.ne', Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl
                ⟨fun h => he.ne' (s3.1 h), s2.2 rfl, ?_⟩)⟩)⟩))
            rw [v3]
            refine ⟨right_mem_segment ℝ _ _, fun r hr hne => ?_, Or.inl rfl⟩
            change r ∈ segment ℝ (fwPt o u s e (-1)) (fwPt o u s 0 (-1)) at hr
            rw [pt_swap F.hs, pt_swap F.hs, seg_two he.le] at hr
            obtain ⟨k, k0, ke, rfl⟩ := hr
            rw [← pt_swap F.hs] at hne ⊢
            have hk : 0 < k := lt_of_le_of_ne k0 fun h => hne (by rw [← h])
            exact (clear_three F' h6' ha hb hab hba k0 ke (Or.inl hk) (by linarith)).trans
              h6'.symm
          · exact (both_rule F' hg hm _).2.2 (Or.inl ⟨by linarith, rfl⟩)
        · rw [stay hi h3 hr', segment_same, Set.mem_singleton_iff] at hp'
          have := self i
          rw [← hu, keep i hi] at this
          rwa [hp']
    · -- the configuration becomes Orthogonal first
      obtain ⟨n, g, n0, ng, gc, rfl, rfl⟩ := coords _ hL.le hw
      have L1 : (a + b) / 2 ≤ n := (le_max_left _ _).trans n0
      have L2 : a + b - e ≤ n := (le_max_right _ _).trans n0
      have hg : 0 < g := by linarith
      obtain ⟨hinj, hle, self⟩ := general g hg.le gc
      have hu := upd_fw F g
      refine ⟨by rwa [hu], by rwa [hu], ?_, fun i w' p' hi hr' hp' => ?_⟩
      · rcases ng.eq_or_lt with hgn | hgn
        · have := self 2
          rw [hgn, hu]
          exact this
        · obtain ⟨F', h6'⟩ := clear_two F h6 ha hb hab hba hg.le gc.le (Or.inr he)
            (by linarith)
          rw [hu]
          refine held_rule F' h6' ((both_rule F' hg hm _).1.2
            (Or.inr ⟨by linarith, Or.inl ⟨n0.trans_lt hgn, rfl⟩⟩)) ?_
          rw [(target_two F').1, seg_two (n0.trans ng)]
          exact ⟨n, n0, ng, rfl⟩
      · have here : p' = y i → Held squareVocab (Function.update y 2 (fwPt o u s (-1) g)) i p' :=
          fun h => by
            have := self i
            rw [← hu, keep i hi] at this
            rwa [h]
        by_cases h3 : i = 3
        · subst h3
          rcases (both_rule F hc hm w').2.1 hr' with h | ⟨-, ⟨h, hw'⟩ | ⟨-, hw'⟩⟩
          · linarith [h.1]
          · have M : ∀ r, (a + b) / 2 ≤ r → max ((a + b) / 2) (a + b - r) = (a + b) / 2 :=
              fun r hr => max_eq_left (by linarith)
            rw [M c (by linarith)] at h hw'
            obtain ⟨F', h6'⟩ := clear_two F h6 ha hb hab hba hg.le gc.le (Or.inr he)
              (by linarith)
            rw [hu]
            refine held_rule F' h6' ((both_rule F' hg hm w').2.2 (Or.inr ⟨by linarith, Or.inl ?_⟩))
              (by rw [p3] at hp'; exact hp')
            rw [M g (by linarith)]
            exact ⟨h, hw'⟩
          · refine here ?_
            rwa [hw', segment_same, Set.mem_singleton_iff] at hp'
        · refine here ?_
          rwa [stay hi h3 hr', segment_same, Set.mem_singleton_iff] at hp'
    · exact absurd hw wy

end Move

/-! ## The three theorems for class 6 -/

private theorem held_perm (x : Config 4) (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (p : P)
    (h : Held squareVocab (x ∘ σ) i p) : Held squareVocab x (σ i) p := by
  rcases h with ⟨w, hw, hp⟩ | h
  · exact Or.inl ⟨w, way_perm squareVocab_ok x σ i w hw, hp⟩
  · right
    unfold Carried at h ⊢
    rw [squareVocab_ok.cls_perm] at h
    rcases h with ⟨h2, e, hl, h⟩ | ⟨h4, e, hs, h⟩
    · refine Or.inl ⟨h2, e.trans σ, hl, ?_⟩
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
    · refine Or.inr ⟨h4, e.trans σ, hs, ?_⟩
      have he : (e.trans σ).symm (σ i) = e.symm i := by simp
      rw [he]
      exact h

/-- No reservation is carried at a position of class 6. -/
private theorem held_six {x : Config 4} (h6 : classOf x = 6) {i : Fin 4} {p : P}
    (h : Held squareVocab x i p) : ∃ w, Way squareVocab x i w ∧ p ∈ segment ℝ (x i) w := by
  refine h.resolve_right ?_
  have hv : squareVocab.cls x = 6 := h6
  unfold Carried
  rw [hv]
  rintro (⟨h, -⟩ | ⟨h | h, -⟩) <;> exact absurd h (by decide)

private theorem move_six {x : Config 4} {j : Fin 4} {p q : P} (hx : Function.Injective x)
    (h6 : classOf x = 6) (hp : Held squareVocab x j p) (hq : q ∈ segment ℝ (x j) p) :
    Function.Injective (Function.update x j q) ∧ classOf (Function.update x j q) ≤ 6 ∧
      Held squareVocab (Function.update x j q) j p ∧ ∀ (i : Fin 4) (p' : P), i ≠ j →
        Held squareVocab x i p' → Held squareVocab (Function.update x j q) i p' := by
  by_cases hne : q = x j
  · rw [hne, Function.update_eq_self]
    exact ⟨hx, h6.le, hp, fun i p' _ h => h⟩
  obtain ⟨w, hw, hpw⟩ := held_six h6 hp
  obtain ⟨σ, hl, hr⟩ := (way_flow h6).1 hw
  obtain ⟨o, u, s, a, b, c, e, F⟩ := fw_of_lab hl
  have hj : (x ∘ σ) (σ.symm j) = x j := by rw [Function.comp_apply, σ.apply_symm_apply]
  have h6' : classOf (x ∘ σ) = 6 := (cls_perm x σ).trans h6
  obtain ⟨hi, hmv⟩ : ¬ AtTarget (x ∘ σ) (σ.symm j) ∧
      (FwOpp (x ∘ σ) ∨ σ.symm j = 2 ∨ σ.symm j = 3) := by
    rcases rule_triv hr with h | ⟨h, -, h'⟩
    · rw [h, hj, segment_same, Set.mem_singleton_iff] at hpw
      rw [hpw, segment_same, Set.mem_singleton_iff] at hq
      exact absurd hq hne
    · exact ⟨h, by tauto⟩
  obtain ⟨ρ, o', u', s', a', b', c', e', F', hρ, hc⟩ := normal_form F h6' hi hmv
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 4 ≃ Fin 4, τ = ρ.trans σ := ⟨_, rfl⟩
  have F' : FwAt (x ∘ τ) o' u' s' a' b' c' e' := by rw [hτ]; exact F'
  have t2 : τ 2 = j := by
    rw [hτ, Equiv.trans_apply, hρ, σ.apply_symm_apply]
  have ts : τ.symm j = 2 := by rw [Equiv.symm_apply_eq, t2]
  have y2 : (x ∘ τ) 2 = x j := by rw [Function.comp_apply, t2]
  have rule : ∀ {i : Fin 4} {w : P}, Way squareVocab x i w →
      FlowingRule squareVocab (x ∘ τ) (τ.symm i) w := fun h => by
    obtain ⟨σ', hl', hr'⟩ := (way_flow h6).1 h
    exact rule_any h6 hl' (fw_lab F') hr'
  have hr2 := rule hw
  rw [ts] at hr2
  obtain ⟨h1, h2, h3, h4⟩ := move_two F' ((cls_perm x τ).trans h6) hc hr2
    (by rwa [y2]) (by rwa [y2]) (by rwa [y2])
  have hu : Function.update (x ∘ τ) 2 q = Function.update x j q ∘ τ := by rw [upd_comp, t2]
  rw [hu] at h1 h2 h3 h4
  refine ⟨?_, by rwa [cls_perm] at h2, ?_, fun i p' hij h => ?_⟩
  · have := h1.comp τ.symm.injective
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  · have := held_perm _ τ 2 p h3
    rwa [t2] at this
  · obtain ⟨w', hw', hp'⟩ := held_six h6 h
    have := held_perm _ τ _ p' (h4 (τ.symm i) w' p'
      (fun h => hij (by rw [← τ.apply_symm_apply i, h, t2])) (rule hw')
      (by rwa [Function.comp_apply, τ.apply_symm_apply]))
    rwa [τ.apply_symm_apply] at this

/-- In the Flowing class a held move causes no collision, and the class does not rise. -/
theorem squareVocab_step_six : StepAt squareVocab 6 := by
  intro x j p q hx h6 hp hq
  obtain ⟨h1, h2, -⟩ := move_six hx h6 hp hq
  exact ⟨h1, Or.inl h2⟩

/-- In the Flowing class a held move keeps the reservations of all robots held. -/
theorem squareVocab_keep_six : KeepAt squareVocab 6 := by
  intro x j p q hx h6 hp hq
  obtain ⟨-, -, h1, h2⟩ := move_six hx h6 hp hq
  exact ⟨h1, h2⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
