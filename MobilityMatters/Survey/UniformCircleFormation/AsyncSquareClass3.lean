module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareVocab
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MemRest
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: the Non-Convex class of the cautious policy

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves the three proof tasks of class 3 for the
intended vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule; nominal move of Mamino2016Square §4, Non-convex, p. 4 | `squareVocab_way_three` : `WayAt squareVocab 3` | PROVED | none beyond those in `WayAt` (distinct positions, class 3) |
| own invariant #6923 | `squareVocab_step_three` : `StepAt squareVocab 3` | PROVED | none beyond those in `StepAt` (distinct positions, class 3, `Held`, a point of the booked segment) |
| own invariant #6923 | `squareVocab_keep_three` : `KeepAt squareVocab 3` | PROVED | none beyond those in `KeepAt` (as `StepAt`, and `Held` for the other robot) |

## Proof

Robots `0`, `1`, `2` form a nondegenerate triangle that contains robot `3`, the inner robot.

* `inner_unique`: the inner robot does not depend on the labelling, and the altitude feet and
  the stop at the first class change do not depend on the names of the other three robots. So only
  the inner robot moves (`way_rule`).
* The way to a foot stays in the triangle and avoids its vertices (`ThreeIn`). So the positions stay
  distinct and the class is at most 3 (`fits_three`).
* `exists_change`: a first class change exists. At the foot the class is Orthogonal. The points of
  the way where the class is 1 or 2 form a closed set: two adjacent beacons and the two extremes
  are in convex position, so the exception in the Thin Hexagon class does not occur (`fits_two`).
* While the class is 3 the nearest foot stays nearest and the stop is the same (`move_rule`).
* When the class changes, the inner robot is at its booked point. Each robot then needs only some
  waypoint. In class 2 the inner robot is off the main diagonal (`off_diagonal`), because the class
  would have changed before. So it is on the side of its partner, where `InnerWay` always allows a
  waypoint (`way_after`).
* `Carried` has three cases, a rest of a Thin escape, a haven move begun at a tie, and a
  `SweepCarry`. The first two need class 2 and the third needs class 4 or 5, so none occurs in
  class 3 (`held_three`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans

/-! ## Points of a triangle other than its vertices -/

/-- `q` is a point of the closed triangle `A B C` other than a vertex. -/
def ThreeIn (A B C q : P) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ a < 1 ∧ b < 1 ∧ c < 1 ∧
    q = a • A + b • B + c • C

private theorem in_swap {A B C q : P} : ThreeIn A B C q → ThreeIn B A C q := by
  rintro ⟨a, b, c, ha, hb, hc, hs, a1, b1, c1, rfl⟩
  exact ⟨b, a, c, hb, ha, hc, by linarith, b1, a1, c1, by module⟩

private theorem in_rot {A B C q : P} : ThreeIn A B C q → ThreeIn B C A q := by
  rintro ⟨a, b, c, ha, hb, hc, hs, a1, b1, c1, rfl⟩
  exact ⟨b, c, a, hb, hc, ha, by linarith, b1, c1, a1, by module⟩

theorem in_convex {A B C p q r : P} (hp : ThreeIn A B C p) (hq : ThreeIn A B C q)
    (hr : r ∈ segment ℝ p q) : ThreeIn A B C r := by
  obtain ⟨a, b, c, ha, hb, hc, hs, a1, b1, c1, rfl⟩ := hp
  obtain ⟨a', b', c', ha', hb', hc', hs', a1', b1', c1', rfl⟩ := hq
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hr
  have key : ∀ {s t : ℝ}, s < 1 → t < 1 → u * s + v * t < 1 := fun h h' =>
    (convex_Iio (𝕜 := ℝ) (1 : ℝ)) h h' hu hv huv
  refine ⟨u * a + v * a', u * b + v * b', u * c + v * c', by positivity, by positivity,
    by positivity, ?_, key a1 a1', key b1 b1', key c1 c1', by module⟩
  linear_combination u * hs + v * hs' + huv

private theorem in_orient {A B C q : P} (h : ThreeIn A B C q) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ orient A B q = c * orient A B C := by
  obtain ⟨a, b, c, ha, hb, hc, hs, a1, b1, c1, rfl⟩ := h
  refine ⟨c, hc, c1, ?_⟩
  obtain rfl : a = 1 - b - c := by linarith
  simp only [cv_orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem in_dot {A B C q : P} (d o : P) (h : ThreeIn A B C q) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      sqDot d (q - o) = a * sqDot d (A - o) + b * sqDot d (B - o) + c * sqDot d (C - o) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, -, -, -, rfl⟩ := h
  refine ⟨a, b, c, ha, hb, hc, hs, ?_⟩
  obtain rfl : a = 1 - b - c := by linarith
  simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `q` can be the place of the inner robot of the triangle `0 1 2`. -/
def ThreeAt (y : Config 4) (q : P) : Prop :=
  orient (y 0) (y 1) (y 2) ≠ 0 ∧ ThreeIn (y 0) (y 1) (y 2) q

private theorem three_cases : ∀ m n k : Fin 4, m ≠ n → k ≠ m → k ≠ n → m ≠ 3 → n ≠ 3 → k ≠ 3 →
    (m = 0 ∧ n = 1 ∧ k = 2) ∨ (m = 1 ∧ n = 0 ∧ k = 2) ∨ (m = 1 ∧ n = 2 ∧ k = 0) ∨
    (m = 2 ∧ n = 0 ∧ k = 1) ∨ (m = 2 ∧ n = 1 ∧ k = 0) ∨ (m = 0 ∧ n = 2 ∧ k = 1) := by
  intro m n k h1 h2 h3 h4 h5 h6
  omega

private theorem at_perm {y : Config 4} {q : P} {m n k : Fin 4} (h1 : m ≠ n) (h2 : k ≠ m)
    (h3 : k ≠ n) (h4 : m ≠ 3) (h5 : n ≠ 3) (h6 : k ≠ 3) :
    ThreeAt y q ↔ orient (y m) (y n) (y k) ≠ 0 ∧ ThreeIn (y m) (y n) (y k) q := by
  unfold ThreeAt
  rcases three_cases m n k h1 h2 h3 h4 h5 h6 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  refine and_congr (not_congr ?_) ?_
  · exact Iff.rfl
  · exact Iff.rfl
  · rw [orient_swap, neg_eq_zero]
  · exact ⟨in_swap, in_swap⟩
  · rw [orient_cyc]
  · exact ⟨in_rot, fun h => in_rot (in_rot h)⟩
  · rw [← orient_cyc]
  · exact ⟨fun h => in_rot (in_rot h), in_rot⟩
  · rw [orient_rev, neg_eq_zero]
  · exact ⟨fun h => in_swap (in_rot h), fun h => in_rot (in_rot (in_swap h))⟩
  · rw [orient_swap23, neg_eq_zero]
  · exact ⟨fun h => in_swap (in_rot (in_rot h)), fun h => in_rot (in_swap h)⟩

private theorem two_others : ∀ m : Fin 4, m ≠ 3 → ∃ n k : Fin 4,
    n ≠ k ∧ m ≠ n ∧ m ≠ k ∧ n ≠ 3 ∧ k ≠ 3 := by decide

private theorem at_ne {y : Config 4} {q : P} (h : ThreeAt y q) {m : Fin 4} (hm : m ≠ 3) :
    q ≠ y m := by
  obtain ⟨n, k, h1, h2, h3, h4, h5⟩ := two_others m hm
  obtain ⟨ho, hi⟩ := (at_perm h1 h2 h3 h4 h5 hm).1 h
  obtain ⟨c, -, hc, he⟩ := in_orient hi
  rintro rfl
  exact ho (by
    have : (1 - c) * orient (y n) (y k) (y m) = 0 := by linear_combination he
    exact (mul_eq_zero.1 this).resolve_left (by linarith))

private theorem at_congr {y y' : Config 4} (h : ∀ m : Fin 4, m ≠ 3 → y' m = y m) (q : P) :
    ThreeAt y' q ↔ ThreeAt y q := by
  unfold ThreeAt
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]

theorem at_of {y : Config 4} (hy : Function.Injective y) (h : NonConvex y) :
    ThreeAt y (y 3) := by
  obtain ⟨ho, p, ⟨s, t, hs, ht, hst, rfl⟩, ⟨u, v, hu, hv, huv, he⟩⟩ := h
  have e : y 3 = u • y 0 + (v * s) • y 1 + (v * t) • y 2 := by rw [← he]; module
  have hb : 0 ≤ v * s := mul_nonneg hv hs
  have hc : 0 ≤ v * t := mul_nonneg hv ht
  have hsum : u + v * s + v * t = 1 := by linear_combination huv + v * hst
  refine ⟨ho, u, v * s, v * t, hu, hb, hc, hsum, ?_, ?_, ?_, e⟩
  · by_contra hh
    have h1 : v * s = 0 := by linarith
    have h2 : v * t = 0 := by linarith
    have h3 : u = 1 := by linarith
    rw [h1, h2, h3] at e
    exact absurd (hy (show y 3 = y 0 by rw [e]; module)) (by decide)
  · by_contra hh
    have h1 : v * s = 1 := by linarith
    have h2 : v * t = 0 := by linarith
    have h3 : u = 0 := by linarith
    rw [h1, h2, h3] at e
    exact absurd (hy (show y 3 = y 1 by rw [e]; module)) (by decide)
  · by_contra hh
    have h1 : v * s = 0 := by linarith
    have h2 : v * t = 1 := by linarith
    have h3 : u = 0 := by linarith
    rw [h1, h2, h3] at e
    exact absurd (hy (show y 3 = y 2 by rw [e]; module)) (by decide)

theorem nonConvex_of {y : Config 4} (h : ThreeAt y (y 3)) : NonConvex y := by
  obtain ⟨ho, a, b, c, ha, hb, hc, hs, -, -, -, e⟩ := h
  refine ⟨ho, ?_⟩
  rw [e]
  exact cv_seg3 _ _ _ a b c ha hb hc hs

private theorem inner_unique {y : Config 4} (hy : Function.Injective y) (h : NonConvex y)
    (σ : Fin 4 ≃ Fin 4) (h' : NonConvex (y ∘ σ)) : σ 3 = 3 := by
  by_contra hm
  have h1 := at_of hy h
  have h2 := at_of (hy.comp σ.injective) h'
  have hj : σ (σ.symm 3) = 3 := σ.apply_symm_apply 3
  have hj3 : σ.symm 3 ≠ 3 := fun hh => hm (by rw [hh] at hj; exact hj)
  obtain ⟨a, b, hab, h3, h4, h5, h6⟩ := two_others _ hj3
  have ha3 : σ a ≠ 3 := fun hh => h3 (by rw [← hh, σ.symm_apply_apply])
  have hb3 : σ b ≠ 3 := fun hh => h4 (by rw [← hh, σ.symm_apply_apply])
  obtain ⟨-, h2⟩ := (at_perm hab h3 h4 h5 h6 hj3).1 h2
  obtain ⟨ho, h1⟩ := (at_perm (σ.injective.ne hab) (σ.injective.ne h5.symm)
    (σ.injective.ne h6.symm) ha3 hb3 hm).1 h1
  simp only [Function.comp_apply, hj] at h2
  obtain ⟨c, c0, c1, e1⟩ := in_orient h1
  obtain ⟨c', c0', c1', e2⟩ := in_orient h2
  refine ho ((mul_eq_zero.1 (show (1 - c' * c) * orient (y (σ a)) (y (σ b)) (y (σ 3)) = 0 by
    linear_combination e2 + c' * e1)).resolve_left ?_)
  nlinarith

private theorem perm_of {m n k : Fin 4} (h1 : m ≠ n) (h2 : k ≠ m) (h3 : k ≠ n) (h4 : m ≠ 3)
    (h5 : n ≠ 3) (h6 : k ≠ 3) : ∃ e : Fin 4 ≃ Fin 4, e 0 = m ∧ e 1 = n ∧ e 2 = k ∧ e 3 = 3 := by
  have hi : Function.Injective ![m, n, k, 3] := by
    revert m n k
    decide
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi), rfl, rfl, rfl, rfl⟩

private theorem perm_ne {e : Fin 4 ≃ Fin 4} {i : Fin 4} (h3 : e 3 = 3) (hi : i ≠ 3) :
    e i ≠ 3 := fun h => hi (e.injective (h.trans h3.symm))

private theorem at_comp {y : Config 4} {e : Fin 4 ≃ Fin 4} (h3 : e 3 = 3) (q : P) :
    ThreeAt (y ∘ e) q ↔ ThreeAt y q :=
  (at_perm (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (perm_ne h3 (by decide)) (perm_ne h3 (by decide))
    (perm_ne h3 (by decide))).symm

/-! ## Altitude feet -/

private theorem oseg_param {a b p : P} (h : p ∈ openSegment ℝ a b) :
    ∃ s : ℝ, p = a + s • (b - a) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨s, -, rfl⟩ := h
  exact ⟨s, rfl⟩

private theorem foot_unique {a b c p p' : P} (hp : p ∈ openSegment ℝ a b)
    (hp' : p' ∈ openSegment ℝ a b) (h : sqDot (c - p) (b - a) = 0)
    (h' : sqDot (c - p') (b - a) = 0) : p = p' := by
  obtain ⟨s, rfl⟩ := oseg_param hp
  obtain ⟨t, rfl⟩ := oseg_param hp'
  by_cases hd : b - a = 0
  · rw [hd, smul_zero, smul_zero]
  · have e : (s - t) * sqDot (b - a) (b - a) = 0 := by
      simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h h' ⊢
      linear_combination h' - h
    have : s = t := by
      have := (mul_eq_zero.1 e).resolve_right (dot_self_pos hd).ne'
      linarith
    rw [this]

private theorem feet_finite (y : Config 4) : {p | AltitudeFoot y p}.Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun m : Fin 4 => Set.finite_iUnion fun n : Fin 4 =>
    Set.finite_iUnion fun k : Fin 4 => (Set.Subsingleton.finite (s := {p | p ∈
      openSegment ℝ (y m) (y n) ∧ sqDot (y k - p) (y n - y m) = 0})
      fun p hp p' hp' => foot_unique hp.1 hp'.1 hp.2 hp'.2)) ?_
  rintro p ⟨m, n, k, -, -, -, -, -, -, h⟩
  simp only [Set.mem_iUnion]
  exact ⟨m, n, k, h⟩

private theorem exists_nearest {y : Config 4} (hy : Function.Injective y) (h : NonConvex y) :
    ∃ f, AltitudeFoot y f ∧ ∀ f', AltitudeFoot y f' → dist (y 3) f ≤ dist (y 3) f' := by
  obtain ⟨e, d, he, p, hp, ho, -⟩ := nonConvex_plan_exists hy h
  have h3 := inner_unique hy h e he
  exact Set.exists_min_image _ (fun f => dist (y 3) f) (feet_finite y)
    ⟨p, e 0, e 1, e 2, e.injective.ne (by decide), e.injective.ne (by decide),
      e.injective.ne (by decide), perm_ne h3 (by decide),
      perm_ne h3 (by decide), perm_ne h3 (by decide), hp, ho⟩

theorem foot_congr {y y' : Config 4} (h : ∀ m : Fin 4, m ≠ 3 → y' m = y m) {p : P}
    (hp : AltitudeFoot y p) : AltitudeFoot y' p := by
  obtain ⟨m, n, k, h1, h2, h3, h4, h5, h6, hp⟩ := hp
  refine ⟨m, n, k, h1, h2, h3, h4, h5, h6, ?_⟩
  rwa [h m h4, h n h5, h k h6]

theorem foot_at {y : Config 4} {q f : P} (h : ThreeAt y q) (hf : AltitudeFoot y f) :
    ThreeAt y f := by
  obtain ⟨m, n, k, h1, h2, h3, h4, h5, h6, ⟨u, v, hu, hv, huv, rfl⟩, -⟩ := hf
  rw [at_perm h1 h2 h3 h4 h5 h6] at h ⊢
  exact ⟨h.1, u, v, 0, hu.le, hv.le, le_rfl, by linarith, by linarith, by linarith, one_pos,
    by module⟩

/-! ## The class while the inner robot moves -/

private theorem up_ne (y : Config 4) (q : P) {m : Fin 4} (hm : m ≠ 3) :
    Function.update y 3 q m = y m := Function.update_of_ne hm _ _

theorem at_up {y : Config 4} {q : P} (h : ThreeAt y q) :
    ThreeAt (Function.update y 3 q) (Function.update y 3 q 3) := by
  rw [Function.update_self]
  exact (at_congr (fun m hm => up_ne y q hm) q).2 h

private theorem up_inj {y : Config 4} (hy : Function.Injective y) {q : P} (h : ThreeAt y q) :
    Function.Injective (Function.update y 3 q) := by
  intro i j hij
  by_cases hi : i = 3 <;> by_cases hj : j = 3
  · rw [hi, hj]
  · rw [hi, Function.update_self, up_ne y q hj] at hij
    exact absurd hij (at_ne h hj)
  · rw [hj, Function.update_self, up_ne y q hi] at hij
    exact absurd hij.symm (at_ne h hi)
  · rw [up_ne y q hi, up_ne y q hj] at hij
    exact hy hij

private theorem fits_three {y : Config 4} (h : ThreeAt y (y 3)) :
    FitsClass 3 y ∧ classOf y ≤ 3 := by
  have h3 : FitsClass 3 y := ⟨Equiv.refl _, nonConvex_of h⟩
  refine ⟨h3, ?_⟩
  by_contra hh
  exact not_fits_below y (not_le.1 hh) h3

private theorem class_three_iff {y : Config 4} (h : ThreeAt y (y 3)) :
    classOf y = 3 ↔ ¬ (FitsClass 1 y ∨ FitsClass 2 y) := by
  constructor
  · rintro hc (h1 | h2)
    · exact not_fits_below y (by rw [hc]; norm_num) h1
    · exact not_fits_below y (by rw [hc]; norm_num) h2
  · intro hn
    push Not at hn
    unfold classOf
    simp [hn.1, hn.2, (fits_three h).1]

private theorem thinCos_pos : 0 < thinCos := by
  unfold thinCos
  have := Real.pi_pos
  have : 0 < Real.cos (5 * Real.pi / 36) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

private theorem thin_pos {a b z : P} (hab : a ≠ b) (h : InThin a b z) :
    (z ≠ a → 0 < sqDot (b - a) (z - a)) ∧
      (z ≠ b → sqDot (b - a) (z - a) < sqDot (b - a) (b - a)) := by
  obtain ⟨h0, h1, -, h3, h4⟩ := h
  have hc : 0 < thinCos := thinCos_pos
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  constructor
  · intro hz
    refine lt_of_le_of_ne h0 fun hs => hz ?_
    rw [← hs, mul_zero] at h3
    have : sqCross (b - a) (z - a) = 0 :=
      abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h3 hc) (abs_nonneg _))
    exact sub_eq_zero.1 (thin_zero hd hs.symm this)
  · intro hz
    refine lt_of_le_of_ne h1 fun hs => hz ?_
    rw [hs, sub_self, mul_zero] at h4
    have h5 : sqCross (b - a) (z - a) = 0 :=
      abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hc) (abs_nonneg _))
    refine sub_eq_zero.1 (thin_zero hd (u := z - b) ?_ ?_)
    · simp only [dot_eq, PiLp.sub_apply] at hs ⊢
      linear_combination hs
    · simp only [cv_cross_eq, PiLp.sub_apply] at h5 ⊢
      linear_combination h5

/-- In a thin hexagon the inner robot is not an extreme of the main diagonal. -/
private theorem thin_inner {y : Config 4} (hy : Function.Injective y) (h : ThreeAt y (y 3))
    {e : Fin 4 ≃ Fin 4} (h2 : InThin (y (e 0)) (y (e 1)) (y (e 2)))
    (h3 : InThin (y (e 0)) (y (e 1)) (y (e 3))) : e 0 ≠ 3 ∧ e 1 ≠ 3 := by
  have ne : ∀ {i j : Fin 4}, i ≠ j → y (e i) ≠ y (e j) := fun hij => (hy.comp e.injective).ne hij
  have hw : 0 < sqDot (y (e 1) - y (e 0)) (y (e 1) - y (e 0)) :=
    dot_self_pos (sub_ne_zero.2 (ne (by decide)))
  have p2 := thin_pos (ne (by decide)) h2
  have p3 := thin_pos (ne (by decide)) h3
  have a2 := p2.1 (ne (by decide))
  have a3 := p3.1 (ne (by decide))
  have b2 := p2.2 (ne (by decide))
  have b3 := p3.2 (ne (by decide))
  have nn : ∀ {i j : Fin 4}, i ≠ j → e j = 3 → e i ≠ 3 := fun hij hj hi =>
    hij (e.injective (hi.trans hj.symm))
  constructor
  · intro h0
    obtain ⟨-, hi⟩ := (at_perm (m := e 1) (n := e 2) (k := e 3) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (nn (by decide) h0)
      (nn (by decide) h0) (nn (by decide) h0)).1 h
    rw [show y 3 = y (e 0) by rw [h0]] at hi
    obtain ⟨a, b, c, ha, hb, hc, hs, hd⟩ := in_dot (y (e 1) - y (e 0)) (y (e 0)) hi
    rw [sub_self, show sqDot (y (e 1) - y (e 0)) 0 = 0 from inner_zero_right _] at hd
    have t1 := mul_nonneg ha hw.le
    have t2 := mul_nonneg hb a2.le
    have t3 := mul_nonneg hc a3.le
    have r1 := (mul_eq_zero.1 (by linarith : a * _ = 0)).resolve_right hw.ne'
    have r2 := (mul_eq_zero.1 (by linarith : b * _ = 0)).resolve_right a2.ne'
    have r3 := (mul_eq_zero.1 (by linarith : c * _ = 0)).resolve_right a3.ne'
    linarith
  · intro h1
    obtain ⟨-, hi⟩ := (at_perm (m := e 0) (n := e 2) (k := e 3) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (nn (by decide) h1)
      (nn (by decide) h1) (nn (by decide) h1)).1 h
    rw [show y 3 = y (e 1) by rw [h1]] at hi
    obtain ⟨a, b, c, ha, hb, hc, hs, hd⟩ := in_dot (y (e 1) - y (e 0)) (y (e 0)) hi
    rw [sub_self, show sqDot (y (e 1) - y (e 0)) 0 = 0 from inner_zero_right _] at hd
    have t1 := mul_nonneg ha hw.le
    have t2 := mul_nonneg hb (sub_nonneg.2 b2.le)
    have t3 := mul_nonneg hc (sub_nonneg.2 b3.le)
    have hsum : a * sqDot (y (e 1) - y (e 0)) (y (e 1) - y (e 0)) +
        b * (sqDot (y (e 1) - y (e 0)) (y (e 1) - y (e 0)) -
          sqDot (y (e 1) - y (e 0)) (y (e 2) - y (e 0))) +
        c * (sqDot (y (e 1) - y (e 0)) (y (e 1) - y (e 0)) -
          sqDot (y (e 1) - y (e 0)) (y (e 3) - y (e 0))) = 0 := by
      linear_combination sqDot (y (e 1) - y (e 0)) (y (e 1) - y (e 0)) * hs + hd
    have r1 := (mul_eq_zero.1 (by linarith : a * _ = 0)).resolve_right hw.ne'
    have r2 := (mul_eq_zero.1 (by linarith : b * _ = 0)).resolve_right (sub_pos.2 b2).ne'
    have r3 := (mul_eq_zero.1 (by linarith : c * _ = 0)).resolve_right (sub_pos.2 b3).ne'
    linarith

/-- The two inner robots of a thin hexagon, one of which is robot `3`: the height of `3` above the
main diagonal is a proper part of the height of the other one. -/
private theorem thin_side {y : Config 4} {q : P} (h : ThreeAt y q) {m n k : Fin 4} (h1 : m ≠ n)
    (h2 : k ≠ m) (h3 : k ≠ n) (h4 : m ≠ 3) (h5 : n ≠ 3) (h6 : k ≠ 3) :
    orient (y m) (y n) (y k) ≠ 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      orient (y m) (y n) q = c * orient (y m) (y n) (y k) := by
  obtain ⟨ho, hi⟩ := (at_perm h1 h2 h3 h4 h5 h6).1 h
  exact ⟨ho, in_orient hi⟩

private theorem orient_beacon (a b : P) (n s : Bool) : orient a b (SquareClasses.beacon a b n s) =
    (if s then thinSin else -thinSin) * sqDot (b - a) (b - a) := by
  cases n <;> cases s <;>
  simp only [cv_orient_eq, dot_eq, SquareClasses.beacon, Bool.false_eq_true, ↓reduceIte,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring

/-- With an inner robot, the exception of the Thin Hexagon class does not occur. -/
private theorem fits_two {y : Config 4} (hy : Function.Injective y) (h : ThreeAt y (y 3)) :
    FitsClass 2 y ↔ ∃ e : Fin 4 ≃ Fin 4, InThin (y (e 0)) (y (e 1)) (y (e 2)) ∧
      InThin (y (e 0)) (y (e 1)) (y (e 3)) := by
  refine exists_congr fun e => ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun ⟨h2, h3⟩ => ⟨h2, h3, ?_⟩⟩
  rintro ⟨n, s, b2, b3⟩
  simp only [Function.comp_apply] at b2 b3
  obtain ⟨n0, n1⟩ := thin_inner hy h h2 h3
  have heq : orient (y (e 0)) (y (e 1)) (y (e 2)) = orient (y (e 0)) (y (e 1)) (y (e 3)) := by
    rw [b2, b3, orient_beacon, orient_beacon]
  have hin : ∀ {i j : Fin 4}, i ≠ j → e i ≠ e j := fun hij => e.injective.ne hij
  have fin : ∀ {o c : ℝ}, o ≠ 0 → c < 1 → o = c * o → False := fun {o c} ho hc he =>
    ho ((mul_eq_zero.1 (show (1 - c) * o = 0 by linear_combination he)).resolve_left
      (by linarith))
  by_cases e2 : e 2 = 3
  · have e3 : e 3 ≠ 3 := fun hh => hin (by decide : (2 : Fin 4) ≠ 3) (e2.trans hh.symm)
    obtain ⟨ho, c, -, hc, he⟩ := thin_side h (hin (by decide)) (hin (by decide))
      (hin (by decide)) n0 n1 e3
    rw [show y 3 = y (e 2) by rw [e2], heq] at he
    exact fin ho hc he
  · have e3 : e 3 = 3 := by
      obtain ⟨j, hj⟩ := e.surjective 3
      fin_cases j
      exacts [absurd hj n0, absurd hj n1, absurd hj e2, hj]
    obtain ⟨ho, c, -, hc, he⟩ := thin_side h (hin (by decide)) (hin (by decide))
      (hin (by decide)) n0 n1 e2
    rw [show y 3 = y (e 3) by rw [e3], ← heq] at he
    exact fin ho hc he

/-! ## The first class change -/

private theorem closed_thin : IsClosed {z : Config 4 | InThin (z 0) (z 1) (z 2)} := by
  have cs : Continuous fun z : Config 4 => sqDot (z 1 - z 0) (z 2 - z 0) := by fun_prop
  have cw : Continuous fun z : Config 4 => sqDot (z 1 - z 0) (z 1 - z 0) := by fun_prop
  have cc : Continuous fun z : Config 4 => |sqCross (z 1 - z 0) (z 2 - z 0)| := by
    simp only [cv_cross_eq, PiLp.sub_apply]
    fun_prop
  exact (isClosed_le continuous_const cs).inter ((isClosed_le cs cw).inter
    ((isClosed_le cc (cw.const_mul thinSin)).inter
      ((isClosed_le (cc.const_mul thinCos) (cs.const_mul thinSin)).inter
        (isClosed_le (cc.const_mul thinCos) ((cw.sub cs).const_mul thinSin)))))

private theorem closed_orth : IsClosed {z : Config 4 | Orthogonal z} := by
  have h1 : IsClosed {z : Config 4 | DiagPerp z} := by
    simp only [DiagPerp, dot_eq, PiLp.sub_apply]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let S : Set ((unitInterval × unitInterval) × Config 4) := {u |
    u.2 0 + (u.1.1 : ℝ) • (u.2 2 - u.2 0) = u.2 1 + (u.1.2 : ℝ) • (u.2 3 - u.2 1)}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have h2 := isClosedMap_snd_of_compactSpace S hS
  convert h1.inter h2 using 1
  ext z
  refine and_congr Iff.rfl ?_
  simp only [segment_eq_image', Set.mem_image]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, ⟨t, ht, hc'⟩⟩
    exact ⟨((⟨s, hs⟩, ⟨t, ht⟩), z), hc.trans hc'.symm, rfl⟩
  · rintro ⟨⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, z'⟩, hu, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, hu.symm⟩⟩

/-- The places of robot `3` where the class is `1` or `2`, without the exception of class 2. -/
def ThreeStop (y : Config 4) (q : P) : Prop :=
  (∃ e : Fin 4 ≃ Fin 4, Orthogonal (Function.update y 3 q ∘ e)) ∨
    ∃ e : Fin 4 ≃ Fin 4, InThin (Function.update y 3 q (e 0)) (Function.update y 3 q (e 1))
        (Function.update y 3 q (e 2)) ∧
      InThin (Function.update y 3 q (e 0)) (Function.update y 3 q (e 1))
        (Function.update y 3 q (e 3))

private theorem closed_stop (y : Config 4) : IsClosed {q | ThreeStop y q} := by
  have hc : ∀ f : Fin 4 → Fin 4, Continuous fun q : P => Function.update y 3 q ∘ f := fun f =>
    continuous_pi fun i => (continuous_apply (f i)).comp
      (continuous_const.update 3 continuous_id)
  have c1 : IsClosed {q | ∃ e : Fin 4 ≃ Fin 4, Orthogonal (Function.update y 3 q ∘ e)} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun e => closed_orth.preimage (hc e)
  suffices c2 : IsClosed {q | ∃ e : Fin 4 ≃ Fin 4, InThin (Function.update y 3 q (e 0))
      (Function.update y 3 q (e 1)) (Function.update y 3 q (e 2)) ∧
        InThin (Function.update y 3 q (e 0)) (Function.update y 3 q (e 1))
          (Function.update y 3 q (e 3))} from c1.union c2
  simp only [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun e => ?_
  exact (closed_thin.preimage (hc e)).inter
    (closed_thin.preimage (hc fun i => e (![0, 1, 3, 2] i)))

theorem stop_iff {y : Config 4} (hy : Function.Injective y) {q : P} (h : ThreeAt y q) :
    ThreeStop y q ↔ classOf (Function.update y 3 q) ≠ 3 := by
  have h' := at_up h
  rw [Ne, class_three_iff h', not_not, fits_two (up_inj hy h) h']
  exact Iff.rfl

theorem stop_foot {y : Config 4} {f : P} (hf : AltitudeFoot y f) : ThreeStop y f := by
  obtain ⟨m, n, k, h1, h2, h3, h4, h5, h6, hp, ho⟩ := hf
  obtain ⟨e, e0, e1, e2, e3⟩ := perm_of (m := m) (n := k) (k := n) h2.symm h1.symm h3.symm h4 h6 h5
  refine Or.inl ⟨e, ?_, f, ?_, ?_⟩
  · simp only [DiagPerp, Function.comp_apply, e0, e1, e2, e3, Function.update_self, up_ne y f h4,
      up_ne y f h5, up_ne y f h6]
    simp only [dot_eq, PiLp.sub_apply] at ho ⊢
    linear_combination -ho
  · simp only [Function.comp_apply, e0, e2, up_ne y f h4, up_ne y f h5]
    exact openSegment_subset_segment ℝ _ _ hp
  · simp only [Function.comp_apply, e3, Function.update_self]
    exact right_mem_segment ℝ _ _

/-- On the way to an altitude foot there is a first class change. -/
private theorem exists_change {y : Config 4} (hy : Function.Injective y) (h : ThreeAt y (y 3))
    (h3 : classOf y = 3) {f : P} (hf : AltitudeFoot y f) :
    ∃ w, FirstChange squareVocab y 3 f w := by
  have hin : ∀ q ∈ segment ℝ (y 3) f, ThreeAt y q := fun q hq =>
    ⟨h.1, in_convex h.2 (foot_at h hf).2 hq⟩
  let L : ℝ → P := fun t => y 3 + t • (f - y 3)
  have hL : Continuous L := by fun_prop
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, L t ∈ segment ℝ (y 3) f := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ L ⁻¹' {q | ThreeStop y q}) :=
    isCompact_Icc.inter_right ((closed_stop y).preimage hL)
  have h1 : L 1 = f := by simp [L]
  obtain ⟨t, ⟨ht, hs⟩, hmin⟩ := hK.exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [Set.mem_preimage, h1]; exact stop_foot hf⟩
  refine ⟨L t, hmem t ht, fun q hq hne => ?_, Or.inr ?_⟩
  · rw [segment_eq_image'] at hq
    obtain ⟨s, hs', hqs⟩ := hq
    have e : q = L (s * t) := by rw [← hqs]; simp only [L]; module
    rw [e] at hne ⊢
    have hst : s * t < t := by
      refine lt_of_le_of_ne (mul_le_of_le_one_left ht.1 hs'.2) fun hh => hne (by rw [hh])
    have hI : s * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hs'.1 ht.1, hst.le.trans ht.2⟩
    have hn : ¬ ThreeStop y (L (s * t)) := fun hh => absurd (hmin ⟨hI, hh⟩) (not_le.2 hst)
    rw [stop_iff hy (hin _ (hmem _ hI)), not_not] at hn
    exact hn.trans h3.symm
  · change classOf _ ≠ classOf y
    rw [h3]
    exact (stop_iff hy (hin _ (hmem t ht))).1 hs

/-! ## Waypoints in class 3 -/

theorem way_rule {y : Config 4} (hy : Function.Injective y) (hn : NonConvex y)
    (h3 : classOf y = 3) {i : Fin 4} {w : P} :
    Way squareVocab y i w ↔ NonConvexRule squareVocab y i w := by
  have hv : squareVocab.cls y = 3 := h3
  constructor
  · rintro (⟨h, -⟩ | ⟨-, e, hl, hr⟩)
    · rw [hv] at h
      exact absurd h (by decide)
    rw [hv] at hl hr
    have e3 := inner_unique hy hn e hl
    have e3' : e.symm 3 = 3 := by rw [Equiv.symm_apply_eq]; exact e3.symm
    rcases hr with ⟨hi, hw⟩ | ⟨hi, f, hf, hmin, h1, h2, h4⟩
    · refine Or.inl ⟨fun h => hi (by rw [h, e3']), ?_⟩
      rwa [Function.comp_apply, e.apply_symm_apply] at hw
    · have hi' : i = 3 := by rw [Equiv.symm_apply_eq, e3] at hi; exact hi
      have back : ∀ {p}, AltitudeFoot (y ∘ e) p ↔ AltitudeFoot y p := by
        intro p
        constructor
        · rintro ⟨m, n, k, a1, a2, a3, a4, a5, a6, hp⟩
          exact ⟨e m, e n, e k, e.injective.ne a1, e.injective.ne a2, e.injective.ne a3,
            perm_ne e3 a4, perm_ne e3 a5, perm_ne e3 a6, hp⟩
        · rintro ⟨m, n, k, a1, a2, a3, a4, a5, a6, hp⟩
          refine ⟨e.symm m, e.symm n, e.symm k, e.symm.injective.ne a1, e.symm.injective.ne a2,
            e.symm.injective.ne a3, perm_ne e3' a4, perm_ne e3' a5,
            perm_ne e3' a6, ?_⟩
          simpa only [Function.comp_apply, e.apply_symm_apply] using hp
      have cl : ∀ q, squareVocab.cls (Function.update (y ∘ e) 3 q) =
          squareVocab.cls (Function.update y 3 q) := by
        intro q
        rw [← squareVocab_ok.cls_perm (Function.update y 3 q) e, Function.update_comp_equiv, e3']
      have c3 : (y ∘ e) 3 = y 3 := by rw [Function.comp_apply, e3]
      rw [c3] at h1 h2
      simp only [cl, squareVocab_ok.cls_perm y e] at h2 h4
      refine Or.inr ⟨hi', f, back.1 hf, fun p' hp' => ?_, h1, h2, h4⟩
      have := hmin p' (back.2 hp')
      rwa [c3] at this
  · intro h
    refine Or.inr ⟨by rw [hv]; decide, Equiv.refl _, ?_⟩
    rw [hv]
    exact ⟨hn, h⟩

private theorem exists_rule {y : Config 4} (hy : Function.Injective y) (hn : NonConvex y)
    (h3 : classOf y = 3) (i : Fin 4) : ∃ w, NonConvexRule squareVocab y i w := by
  by_cases hi : i = 3
  · obtain ⟨f, hf, hmin⟩ := exists_nearest hy hn
    obtain ⟨w, hw⟩ := exists_change hy (at_of hy hn) h3 hf
    exact ⟨w, Or.inr ⟨hi, f, hf, hmin, hw⟩⟩
  · exact ⟨_, Or.inl ⟨hi, rfl⟩⟩

private theorem rule_nominal {y : Config 4} (hy : Function.Injective y) (hn : NonConvex y)
    (h3 : classOf y = 3) {i : Fin 4} {w : P} (h : NonConvexRule squareVocab y i w) :
    squareVocab.nominal y i w := by
  change PaperWaypoint y i w
  unfold PaperWaypoint
  rcases h with ⟨-, rfl⟩ | ⟨rfl, f, ⟨m, n, k, h1, h2, h4, h5, h6, h7, hp, ho⟩, -, hw, -⟩
  · obtain ⟨e, d, a, b⟩ := paper_plan_exists hy
    refine ⟨e, d, a, b, ?_⟩
    rw [h3]
    exact left_mem_segment ℝ _ _
  · obtain ⟨e, e0, e1, e2, e3⟩ := perm_of h1 h2 h4 h5 h6 h7
    have e3' : e.symm 3 = 3 := by rw [Equiv.symm_apply_eq]; exact e3.symm
    rw [h3]
    refine ⟨e, fun j => if j = 3 then f else (y ∘ e) j, ?_, ⟨f, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine nonConvex_of ((at_comp e3 _).2 ?_)
      rw [Function.comp_apply, e3]
      exact at_of hy hn
    · simpa only [Function.comp_apply, e0, e1] using hp
    · simpa only [Function.comp_apply, e0, e1, e2] using ho
    · simp
    · exact fun j hj => ite_eq_right hj
    · rw [e3']
      simpa using hw

/-! ## One move of the inner robot -/

private theorem mem_rest {a p q w : P} (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) :
    p ∈ segment ℝ q w :=
  ucf_segment_rest hp hq

private theorem seg_trans {a p q w : P} (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) :
    q ∈ segment ℝ a w :=
  (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp hq

/-- While the class is 3, the inner robot keeps its waypoint. -/
private theorem move_rule {y : Config 4} {f w q : P}
    (hf : AltitudeFoot y f) (hmin : ∀ f', AltitudeFoot y f' → dist (y 3) f ≤ dist (y 3) f')
    (hw : FirstChange squareVocab y 3 f w) (hq : q ∈ segment ℝ (y 3) w)
    (hc : classOf y = 3) (hc' : classOf (Function.update y 3 q) = 3) :
    NonConvexRule squareVocab (Function.update y 3 q) 3 w := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hv : squareVocab.cls (Function.update y 3 q) = squareVocab.cls y := hc'.trans hc.symm
  refine Or.inr ⟨rfl, f, foot_congr (fun m hm => up_ne y q hm) hf, fun f' hf' => ?_, ?_, ?_, ?_⟩
  · rw [Function.update_self]
    have hf'' := hmin f' (foot_congr (fun m hm => (up_ne y q hm).symm) hf')
    have e := dist_add_dist_of_mem_segment (seg_trans h1 hq)
    have := dist_triangle (y 3) q f'
    linarith
  · rw [Function.update_self]
    exact mem_rest h1 hq
  · intro r hr hne
    rw [Function.update_self] at hr
    rw [Function.update_idem, hv]
    refine h2 r ?_ hne
    exact (convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _) hr
  · rw [Function.update_idem, hv]
    exact h3

/-- If the class is 3 up to the point `q` of the triangle, then `q` is not on the main diagonal
of a thin hexagon of the other three robots. -/
private theorem off_diagonal {y : Config 4} (hy : Function.Injective y) (h : ThreeAt y (y 3))
    {q : P} (hq : ThreeAt y q) (hne : y 3 ≠ q)
    (hb : ∀ r ∈ segment ℝ (y 3) q, r ≠ q → classOf (Function.update y 3 r) = 3)
    {m n k : Fin 4} (h1 : m ≠ n) (h2 : k ≠ m) (h3 : k ≠ n) (h4 : m ≠ 3) (h5 : n ≠ 3) (h6 : k ≠ 3)
    (hk : InThin (y m) (y n) (y k)) : orient (y m) (y n) q ≠ 0 := by
  intro ho
  obtain ⟨hoo, a, b, c, ha, hb', hc, hs, a1, b1, c1, hqe⟩ := (at_perm h1 h2 h3 h4 h5 h6).1 hq
  have hd : y n - y m ≠ 0 := sub_ne_zero.2 (hy.ne h1.symm)
  have hw := dot_self_pos hd
  have hc0 : c = 0 := by
    have : c * orient (y m) (y n) (y k) = 0 := by
      rw [← ho, hqe]
      obtain rfl : a = 1 - b - c := by linarith
      simp only [cv_orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact (mul_eq_zero.1 this).resolve_right hoo
  subst hc0
  have b0 : 0 < b := by linarith
  have hsq : sqDot (y n - y m) (q - y m) = b * sqDot (y n - y m) (y n - y m) := by
    rw [hqe]
    obtain rfl : a = 1 - b := by linarith
    simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcq : sqCross (y n - y m) (q - y m) = 0 := ho
  have hts : 0 < thinSin := thin_consts.1
  let L : ℝ → P := fun t => q + t • (y 3 - q)
  have hL0 : L 0 = q := by simp [L]
  have cs : Continuous fun t => sqDot (y n - y m) (L t - y m) := by
    simp only [L]; fun_prop
  have cc : Continuous fun t => |sqCross (y n - y m) (L t - y m)| := by
    simp only [L, sqCross]; fun_prop
  have hs0 : sqDot (y n - y m) (L 0 - y m) = b * sqDot (y n - y m) (y n - y m) := by
    rw [hL0, hsq]
  have hh0 : |sqCross (y n - y m) (L 0 - y m)| = 0 := by rw [hL0, hcq, abs_zero]
  have p1 : 0 < b * sqDot (y n - y m) (y n - y m) := mul_pos b0 hw
  have p2 : b * sqDot (y n - y m) (y n - y m) < sqDot (y n - y m) (y n - y m) := by
    nlinarith
  have ev : ∀ᶠ t in nhds (0 : ℝ), InThin (y m) (y n) (L t) := by
    have v1 := (isOpen_lt continuous_const cs).mem_nhds
      (show (0 : ℝ) ∈ {t | 0 < sqDot (y n - y m) (L t - y m)} by
        rw [Set.mem_ofPred_eq, hs0]; exact p1)
    have v2 := (isOpen_lt cs continuous_const).mem_nhds
      (show (0 : ℝ) ∈ {t | sqDot (y n - y m) (L t - y m) < sqDot (y n - y m) (y n - y m)} by
        rw [Set.mem_ofPred_eq, hs0]; exact p2)
    have v3 := (isOpen_lt cc continuous_const).mem_nhds
      (show (0 : ℝ) ∈ {t | |sqCross (y n - y m) (L t - y m)| <
          thinSin * sqDot (y n - y m) (y n - y m)} by
        rw [Set.mem_ofPred_eq, hh0]; exact mul_pos hts hw)
    have v4 := (isOpen_lt (cc.const_mul thinCos) (cs.const_mul thinSin)).mem_nhds
      (show (0 : ℝ) ∈ {t | thinCos * |sqCross (y n - y m) (L t - y m)| <
          thinSin * sqDot (y n - y m) (L t - y m)} by
        rw [Set.mem_ofPred_eq, hh0, hs0, mul_zero]; exact mul_pos hts p1)
    have v5 := (isOpen_lt (cc.const_mul thinCos)
      ((continuous_const.sub cs).const_mul thinSin)).mem_nhds
      (show (0 : ℝ) ∈ {t | thinCos * |sqCross (y n - y m) (L t - y m)| <
          thinSin * (sqDot (y n - y m) (y n - y m) - sqDot (y n - y m) (L t - y m))} by
        rw [Set.mem_ofPred_eq, hh0, hs0, mul_zero]; exact mul_pos hts (by linarith))
    filter_upwards [v1, v2, v3, v4, v5] with t t1 t2 t3 t4 t5
    exact ⟨le_of_lt t1, le_of_lt t2, le_of_lt t3, le_of_lt t4, le_of_lt t5⟩
  obtain ⟨t, ht, ⟨t0, t1⟩⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hr : L t ∈ segment ℝ (y 3) q := by
    rw [segment_symm, segment_eq_image']
    exact ⟨t, ⟨t0.le, t1.le⟩, rfl⟩
  have hrq : L t ≠ q := by
    intro hh
    have : t • (y 3 - q) = 0 := by simpa [L] using hh
    exact (smul_ne_zero t0.ne' (sub_ne_zero.2 hne)) this
  have hat : ThreeAt y (L t) := ⟨h.1, in_convex h.2 hq.2 hr⟩
  refine (stop_iff hy hat).1 (Or.inr ?_) (hb _ hr hrq)
  obtain ⟨e, e0, e1, e2, e3⟩ := perm_of h1 h2 h3 h4 h5 h6
  refine ⟨e, ?_⟩
  rw [e0, e1, e2, e3, Function.update_self, up_ne y _ h4, up_ne y _ h5, up_ne y _ h6]
  exact ⟨hk, ht⟩

private theorem inner_way {a b z u : P} (h : 0 < orient a b z * orient a b u) :
    ∃ w, InnerWay squareVocab a b z u w := by
  have hs : decide (0 < orient a b z) = true ↔ 0 < orient a b z := decide_eq_true_iff
  rcases lt_trichotomy (beaconGap squareVocab a b (decide (0 < orient a b z)) z)
    (beaconGap squareVocab a b (decide (0 < orient a b z)) u) with hg | hg | hg
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, _, hs, Or.inl ⟨hg, rfl⟩⟩)))⟩
  · by_cases hl : |orient a b z| < |orient a b u|
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, _, hs,
        Or.inr (Or.inr ⟨hg, Or.inl ⟨hl, true, rfl⟩⟩)⟩)))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, _, hs,
        Or.inr (Or.inr ⟨hg, Or.inr ⟨hl, rfl⟩⟩)⟩)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, _, hs, Or.inr (Or.inl ⟨hg, rfl⟩)⟩)))⟩

/-- After the class change every robot has a waypoint. -/
private theorem way_after {y : Config 4} (hy : Function.Injective y) (h : ThreeAt y (y 3))
    (h3 : classOf y = 3) {q : P} (hq : ThreeAt y q)
    (hb : ∀ r ∈ segment ℝ (y 3) q, r ≠ q → classOf (Function.update y 3 r) = 3)
    (hc : classOf (Function.update y 3 q) ≠ 3) (i : Fin 4) :
    ∃ w, Way squareVocab (Function.update y 3 q) i w := by
  have hyi := up_inj hy hq
  have hat := at_up hq
  have hne : y 3 ≠ q := by
    rintro rfl
    rw [Function.update_eq_self] at hc
    exact hc h3
  have hle := (fits_three hat).2
  obtain ⟨h1, -, hf⟩ := classOf_valid hyi
  have hcase : classOf (Function.update y 3 q) = 1 ∨ classOf (Function.update y 3 q) = 2 := by
    omega
  rcases hcase with hk | hk
  · obtain ⟨e, d, a, b⟩ := paper_plan_exists hyi
    refine ⟨d (e.symm i), Or.inl ⟨hk, ?_⟩⟩
    change PaperWaypoint _ i _
    unfold PaperWaypoint
    refine ⟨e, d, a, b, ?_⟩
    simp [hk]
  · rw [hk] at hf
    obtain ⟨e, he⟩ := hf
    have hv : squareVocab.cls (Function.update y 3 q) = 2 := hk
    suffices hr : ∃ w, ThinRule squareVocab (Function.update y 3 q ∘ e) (e.symm i) w by
      obtain ⟨w, hw⟩ := hr
      refine ⟨w, Or.inr ⟨by rw [hv]; decide, e, ?_⟩⟩
      rw [hv]
      exact ⟨he, hw⟩
    obtain ⟨t2, t3, -⟩ := he
    obtain ⟨n0, n1⟩ := thin_inner hyi hat t2 t3
    have hin : ∀ {i j : Fin 4}, i ≠ j → e i ≠ e j := fun hij => e.injective.ne hij
    have side : ∀ {k : Fin 4}, k ≠ 3 → k ≠ e 0 → k ≠ e 1 →
        InThin (y (e 0)) (y (e 1)) (y k) →
        0 < orient (y (e 0)) (y (e 1)) q * orient (y (e 0)) (y (e 1)) (y k) := by
      intro k k3 k0 k1 hk'
      obtain ⟨ho, c, c0, -, he⟩ := thin_side hq (hin (by decide)) k0 k1 n0 n1 k3
      have hz := off_diagonal hy h hq hne hb (hin (by decide)) k0 k1 n0 n1 k3 hk'
      have hcp : 0 < c := lt_of_le_of_ne c0 fun hh => hz (by rw [he, ← hh, zero_mul])
      rw [he, mul_assoc]
      exact mul_pos hcp (mul_self_pos.2 ho)
    have pos : 0 < orient ((Function.update y 3 q ∘ e) 0) ((Function.update y 3 q ∘ e) 1)
          ((Function.update y 3 q ∘ e) 2) *
        orient ((Function.update y 3 q ∘ e) 0) ((Function.update y 3 q ∘ e) 1)
          ((Function.update y 3 q ∘ e) 3) := by
      simp only [Function.comp_apply] at t2 t3 ⊢
      rw [up_ne y q n0, up_ne y q n1] at t2 t3 ⊢
      by_cases e2 : e 2 = 3
      · have e3 : e 3 ≠ 3 := fun hh => hin (by decide : (2 : Fin 4) ≠ 3) (e2.trans hh.symm)
        rw [up_ne y q e3] at t3 ⊢
        rw [e2, Function.update_self]
        exact side e3 (hin (by decide)) (hin (by decide)) t3
      · have e3 : e 3 = 3 := by
          obtain ⟨j, hj⟩ := e.surjective 3
          fin_cases j
          exacts [absurd hj n0, absurd hj n1, absurd hj e2, hj]
        rw [up_ne y q e2] at t2 ⊢
        rw [e3, Function.update_self, mul_comm]
        exact side e2 (hin (by decide)) (hin (by decide)) t2
    generalize e.symm i = j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases hj with hj | hj | hj | hj
    · exact ⟨_, Or.inl ⟨Or.inl hj, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨Or.inr hj, rfl⟩⟩
    · obtain ⟨w, hw⟩ := inner_way pos
      exact ⟨w, Or.inr (Or.inl ⟨hj, hw⟩)⟩
    · rw [mul_comm] at pos
      obtain ⟨w, hw⟩ := inner_way pos
      exact ⟨w, Or.inr (Or.inr ⟨hj, hw⟩)⟩

/-! ## Reservations -/

/-- `p` is on the way of robot `i` to a current waypoint, the first case of `Held`. -/
def ThreeWay (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  ∃ w, Way squareVocab x i w ∧ p ∈ segment ℝ (x i) w

/-- In class 3 nothing is carried. -/
theorem held_three {x : Config 4} {i : Fin 4} {p : P} (h3 : classOf x = 3) :
    Held squareVocab x i p ↔ ThreeWay x i p := by
  have hv : squareVocab.cls x = 3 := h3
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h | h, -⟩)
    · exact h
    all_goals
      rw [hv] at h
      exact absurd h (by decide)
  · exact Or.inl

private theorem threeWay_perm {x : Config 4} (σ : Fin 4 ≃ Fin 4) {i : Fin 4} {p : P}
    (h : ThreeWay (x ∘ σ) i p) : ThreeWay x (σ i) p := by
  obtain ⟨w, hw, hp⟩ := h
  exact ⟨w, way_perm squareVocab_ok x σ i w hw, hp⟩

/-- One held move, in a labelled configuration. -/
private theorem move_three {y : Config 4} (hy : Function.Injective y) (hn : NonConvex y)
    (h3 : classOf y = 3) {j : Fin 4} {p q : P} (hp : ThreeWay y j p)
    (hq : q ∈ segment ℝ (y j) p) :
    Function.Injective (Function.update y j q) ∧ classOf (Function.update y j q) ≤ 3 ∧
      ThreeWay (Function.update y j q) j p ∧ ∀ (i : Fin 4) (p' : P), i ≠ j →
        ThreeWay y i p' → ThreeWay (Function.update y j q) i p' := by
  have still : ∀ {i : Fin 4} {p' : P}, i ≠ 3 → ThreeWay y i p' → p' = y i := by
    rintro i p' hi ⟨w, hw, hp'⟩
    rcases (way_rule hy hn h3).1 hw with ⟨-, rfl⟩ | ⟨h, -⟩
    · simpa using hp'
    · exact absurd h hi
  by_cases hj : j = 3
  swap
  · obtain rfl := still hj hp
    obtain rfl : q = y j := by simpa using hq
    rw [Function.update_eq_self]
    exact ⟨hy, h3.le, hp, fun _ _ _ h => h⟩
  subst hj
  obtain ⟨w, hw, hpw⟩ := hp
  rcases (way_rule hy hn h3).1 hw with ⟨h, -⟩ | ⟨-, f, hf, hmin, hch⟩
  · exact absurd rfl h
  have hqw := seg_trans hpw hq
  have h := at_of hy hn
  have hat : ThreeAt y q := ⟨h.1, in_convex h.2 (foot_at h hf).2 (seg_trans hch.1 hqw)⟩
  have hinj := up_inj hy hat
  have hat' := at_up hat
  refine ⟨hinj, (fits_three hat').2, ?_⟩
  by_cases hc : classOf (Function.update y 3 q) = 3
  · have hn' := nonConvex_of hat'
    refine ⟨⟨w, (way_rule hinj hn' hc).2 (move_rule hf hmin hch hqw h3 hc), ?_⟩, ?_⟩
    · rw [Function.update_self]
      exact mem_rest hpw hq
    · intro i p' hi hp'
      refine ⟨_, (way_rule hinj hn' hc).2 (Or.inl ⟨hi, rfl⟩), ?_⟩
      rw [still hi hp', up_ne y q hi]
      exact left_mem_segment ℝ _ _
  · have hqe : q = w := by
      by_contra hh
      exact hc ((hch.2.1 q hqw hh).trans h3)
    have hpe : p = q := by
      have := mem_rest hpw hq
      rw [← hqe] at this
      simpa using this
    have hway := way_after hy h h3 hat (fun r hr hrq => by
      rw [hqe] at hr hrq
      exact (hch.2.1 r hr hrq).trans h3) hc
    refine ⟨?_, fun i p' hi hp' => ?_⟩
    · obtain ⟨v, hv⟩ := hway 3
      refine ⟨v, hv, ?_⟩
      rw [Function.update_self, hpe]
      exact left_mem_segment ℝ _ _
    · obtain ⟨v, hv⟩ := hway i
      refine ⟨v, hv, ?_⟩
      rw [still hi hp', up_ne y q hi]
      exact left_mem_segment ℝ _ _

/-! ## The three proof tasks of class 3 -/

private theorem comp_symm (x : Config 4) (e : Fin 4 ≃ Fin 4) : (x ∘ e) ∘ e.symm = x := by
  funext k; simp

theorem label_three {x : Config 4} (hx : Function.Injective x) (h3 : classOf x = 3) :
    ∃ e : Fin 4 ≃ Fin 4, NonConvex (x ∘ e) ∧ classOf (x ∘ e) = 3 := by
  obtain ⟨-, -, hf⟩ := classOf_valid hx
  rw [h3] at hf
  obtain ⟨e, he⟩ := hf
  exact ⟨e, he, (squareVocab_ok.cls_perm x e).trans h3⟩

/-- In the Non-Convex class every robot has a waypoint, and every waypoint is nominal. -/
theorem squareVocab_way_three : WayAt squareVocab 3 := by
  intro x i hx h3
  obtain ⟨e, he, hc⟩ := label_three hx h3
  have hy := hx.comp e.injective
  constructor
  · obtain ⟨w, hw⟩ := exists_rule hy he hc (e.symm i)
    have := way_perm squareVocab_ok x e _ w ((way_rule hy he hc).2 hw)
    rw [e.apply_symm_apply] at this
    exact ⟨w, this⟩
  · intro w hw
    have h1 : Way squareVocab (x ∘ e) (e.symm i) w :=
      way_perm squareVocab_ok (x ∘ e) e.symm i w (by rw [comp_symm]; exact hw)
    have := squareVocab_ok.nominal_perm x e _ w (rule_nominal hy he hc ((way_rule hy he hc).1 h1))
    rwa [e.apply_symm_apply] at this

private theorem move_all {x : Config 4} {j : Fin 4} {p q : P} (hx : Function.Injective x)
    (h3 : classOf x = 3) (hp : Held squareVocab x j p) (hq : q ∈ segment ℝ (x j) p) :
    Function.Injective (Function.update x j q) ∧ classOf (Function.update x j q) ≤ 3 ∧
      ThreeWay (Function.update x j q) j p ∧ ∀ (i : Fin 4) (p' : P), i ≠ j →
        Held squareVocab x i p' → ThreeWay (Function.update x j q) i p' := by
  obtain ⟨e, he, hc⟩ := label_three hx h3
  have down : ∀ {i : Fin 4} {p' : P}, Held squareVocab x i p' →
      ThreeWay (x ∘ e) (e.symm i) p' := fun h =>
    threeWay_perm e.symm (by rw [comp_symm]; exact (held_three h3).1 h)
  have hu : Function.update (x ∘ e) (e.symm j) q = Function.update x j q ∘ e :=
    (Function.update_comp_equiv x e j q).symm
  obtain ⟨h1, h2, h4, h5⟩ := move_three (hx.comp e.injective) he hc (down hp)
    (by rw [Function.comp_apply, e.apply_symm_apply]; exact hq)
  rw [hu] at h1 h2 h4 h5
  have up : ∀ {i : Fin 4} {p' : P}, ThreeWay (Function.update x j q ∘ e) (e.symm i) p' →
      ThreeWay (Function.update x j q) i p' := fun {i p'} h => by
    have := threeWay_perm e h
    rwa [e.apply_symm_apply] at this
  refine ⟨?_, ?_, up h4, fun i p' hij hi => up (h5 _ p' (e.symm.injective.ne hij) (down hi))⟩
  · have := h1.comp e.symm.injective
    rwa [comp_symm] at this
  · exact (squareVocab_ok.cls_perm (Function.update x j q) e).symm.le.trans h2

/-- In the Non-Convex class a held move causes no collision, and the class does not rise. -/
theorem squareVocab_step_three : StepAt squareVocab 3 := by
  intro x j p q hx h3 hp hq
  obtain ⟨h1, h2, -⟩ := move_all hx h3 hp hq
  exact ⟨h1, Or.inl h2⟩

/-- In the Non-Convex class a held move keeps the reservations of all robots held. -/
theorem squareVocab_keep_three : KeepAt squareVocab 3 := by
  intro x j p q hx h3 hp hq
  obtain ⟨-, -, h1, h2⟩ := move_all hx h3 hp hq
  exact ⟨Or.inl h1, fun i p' hij hi => Or.inl (h2 i p' hij hi)⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
