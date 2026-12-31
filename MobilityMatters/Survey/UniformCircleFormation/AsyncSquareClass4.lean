module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareVocab
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareThinExit
public import MobilityMatters.Survey.UniformCircleFormation.Shared.UpdComp
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Square formation, repaired program: class 4 (Pinwheel) for `squareVocab`

The class 4 cases of three proof tasks of `AsyncSquarePolicyTwo.lean`, for the vocabulary
`squareVocab` of `AsyncSquareVocab.lean`. The rule `PinwheelRule` and the invariant `Held` are
our own (repaired) program and invariant. They are not the printed ones: the paper has neither
stops at class changes nor carried reservations.

## Sources

[Mamino2016Square] §4 p. 4 (the Pinwheel class and its moves), Lemmas 4-7 pp. 5-6 (blocked and
hindered robots, and the classes that a Pinwheel can turn into).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| every robot has a waypoint, every waypoint is nominal | `squareVocab_way_four` | PROVED | those in `WayAt`: distinct positions, class `4` |
| a held move causes no collision, the class does not go up | `squareVocab_step_four` | PROVED | those in `StepAt`: distinct positions, class `4`, `Held` move, stop on its segment |
| a held move keeps the reservations of all robots | `squareVocab_keep_four` | PROVED | those in `KeepAt`: distinct positions, class `4`, `Held` moves, stop on its segment |

No other hypothesis is used. This file does not show that a run leaves class `4` (`NoStallAt`), and
it books no survey row.

## Route

1. Normal coordinates (`pinNf`). Up to a frame and a relabelling a Pinwheel is
   `(a, -1), (1, b), (-c, 1), (-1, -e)` with `a, b, c, e ≥ 0` and `a + c < b + e`; the targets are
   the points with `a = b = c = e = 0`. Such a configuration is in class `4` unless the robots `0`
   and `2` are both in the thin hexagon of `1` and `3` (`PinBoth`); then it is in class `2`.
2. In class `4` only two kinds of `Held` remain, a move of the current itinerary and a
   `SweepCarry`: the `ThinCarry` case of `Carried` needs class `2`, and `Carried` in class `5` needs
   class `5` (`Held.pin`). The reservations of robots `0` and `3` are given by inequalities
   (`PinMoveA`, `PinMoveB`). The half turn gives robots `2` and `1`.
3. While `0` or `2` is on its way, `1` and `3` stay. A stop of robot `0` before its booked end
   keeps class `4` and all inequalities. At its booked end the class may be lower. Then all other
   reservations are empty, and an empty move is held in the classes `1` to `4` that occur.
4. When `0` and `2` are at their targets, `1` and `3` may both have moves booked. If neither target
   `0`, `2` is in the hexagon, no position that the two can reach has both of them in it
   (`clear_of_neither`). So when a move puts a target into the hexagon and the itinerary changes, the
   moves already booked stay held as `SweepCarry`.
5. Every waypoint is nominal: `PinwheelPlan` for one of four relabellings (`rule_nominal`).
-/

@[expose] public section

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit

/-! ## Normal coordinates -/

/-- The Pinwheel configuration with signed distances `a`, `b`, `c`, `e`, in the frame whose
origin is the centre of the target square and in which the targets are at distance `1`. -/
noncomputable def pinNf (a b c e : ℝ) : Config 4 :=
  ![pt a (-1), pt 1 b, pt (-c) 1, pt (-1) (-e)]

/-- The numbers `a`, `b`, `c`, `e` describe a strictly convex Pinwheel configuration whose shorter
diagonal is `0 2`. -/
structure PinNorm (a b c e : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  e0 : 0 ≤ e
  k0 : 0 < 2 - e + b + a * (b + e)
  k1 : 0 < 2 - a + c + b * (a + c)
  k2 : 0 < 2 - b + e + c * (b + e)
  k3 : 0 < 2 - c + a + e * (a + c)
  lt : a + c < b + e

/-- The point of the guideline of robot `0` with signed distance `t` is in the thin hexagon of the
robots `1` and `3`, whose signed distances are `b` and `e`. -/
def PinHex (t b e : ℝ) : Prop :=
  |2 - e + b + t * (b + e)| ≤ thinSin * (4 + (b + e) ^ 2) ∧
    thinCos * |2 - e + b + t * (b + e)| ≤ thinSin * (2 - 2 * t + (b + e) * (1 + b)) ∧
    thinCos * |2 - e + b + t * (b + e)| ≤ thinSin * (2 + 2 * t + (b + e) * (e - 1))

theorem nf0 (a b c e : ℝ) : pinNf a b c e 0 = pt a (-1) := rfl
theorem nf1 (a b c e : ℝ) : pinNf a b c e 1 = pt 1 b := rfl
theorem nf2 (a b c e : ℝ) : pinNf a b c e 2 = pt (-c) 1 := rfl
theorem nf3 (a b c e : ℝ) : pinNf a b c e 3 = pt (-1) (-e) := rfl

theorem PinNorm.symm {a b c e : ℝ} (h : PinNorm a b c e) : PinNorm c e a b :=
  ⟨h.c0, h.e0, h.a0, h.b0, by linarith [h.k2], by linarith [h.k3], by linarith [h.k0],
    by linarith [h.k1], by linarith [h.lt]⟩

private theorem pt_ext {p : P} {u v : ℝ} (h0 : p 0 = u) (h1 : p 1 = v) : p = pt u v :=
  P_ext (by rw [h0, pt0]) (by rw [h1, pt1])

private theorem pt_inj {u v u' v' : ℝ} : pt u v = pt u' v' ↔ u = u' ∧ v = v' :=
  ⟨fun h => ⟨by simpa [pt0] using congrArg (fun p : P => p 0) h,
    by simpa [pt1] using congrArg (fun p : P => p 1) h⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩

theorem nf_upd0 (a b c e t : ℝ) :
    Function.update (pinNf a b c e) 0 (pt t (-1)) = pinNf t b c e := by
  funext j; fin_cases j <;> simp [pinNf]

theorem nf_upd3 (a b c e t : ℝ) :
    Function.update (pinNf a b c e) 3 (pt (-1) (-t)) = pinNf a b c t := by
  funext j; fin_cases j <;> simp [pinNf]

theorem nf_upd1 (a b c e t : ℝ) :
    Function.update (pinNf a b c e) 1 (pt 1 t) = pinNf a t c e := by
  funext j; fin_cases j <;> simp [pinNf]

private theorem dotp (u v u' v' x y x' y' : ℝ) :
    sqDot (pt u v - pt u' v') (pt x y - pt x' y') = (u - u') * (x - x') + (v - v') * (y - y') := by
  simp only [dot_eq, PiLp.sub_apply, pt0, pt1]

private theorem orp (u v u' v' x y : ℝ) :
    orient (pt u v) (pt u' v') (pt x y) = (u' - u) * (y - v) - (v' - v) * (x - u) := by
  simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, pt0, pt1]; ring

private theorem crp (u v u' v' x y x' y' : ℝ) :
    sqCross (pt u v - pt u' v') (pt x y - pt x' y') =
      (u - u') * (y - y') - (v - v') * (x - x') := by
  simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, pt0, pt1]; ring

private theorem nf_inj {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    Function.Injective (pinNf a b c e) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nf0, nf1, nf2, nf3, pt_inj] at h
       obtain ⟨h1, h2⟩ := h
       linarith)

/-! ## Numeric facts about the thin hexagon -/

private theorem ts_lower : 0.1038 < thinSin := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h := Real.sin_gt_sub_cube (x := 5 * Real.pi / 36) (by linarith)
  have h3 : (5 * Real.pi / 36) ^ 3 ≤ 0.4364 ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  unfold thinSin
  norm_num at h1 h2 h3 ⊢
  linarith

private theorem hex0 (t b e : ℝ) :
    InThin (pt 1 b) (pt (-1) (-e)) (pt t (-1)) ↔ PinHex t b e := by
  obtain ⟨c1, -, s1, -⟩ := cs_bounds
  have s0 : 0 < thinSin := by linarith
  have c0 : 0 < thinCos := by linarith
  unfold InThin PinHex
  simp only [dotp, crp]
  rw [show (-1 - 1) * (-1 - b) - (-e - b) * (t - 1) = 2 - e + b + t * (b + e) by ring,
    show (-1 - 1) * (t - 1) + (-e - b) * (-1 - b) = 2 - 2 * t + (b + e) * (1 + b) by ring,
    show ((-1 : ℝ) - 1) * (-1 - 1) + (-e - b) * (-e - b) = 4 + (b + e) ^ 2 by ring,
    show 4 + (b + e) ^ 2 - (2 - 2 * t + (b + e) * (1 + b)) =
      2 + 2 * t + (b + e) * (e - 1) by ring]
  have hn := mul_nonneg c0.le (abs_nonneg (2 - e + b + t * (b + e)))
  refine ⟨fun h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨?_, ?_, h.1, h.2.1, h.2.2⟩⟩
  · exact nonneg_of_mul_nonneg_right (hn.trans h.2.1) s0
  · have := nonneg_of_mul_nonneg_right (hn.trans h.2.2) s0
    nlinarith

private theorem hex2 (t b e : ℝ) :
    InThin (pt 1 b) (pt (-1) (-e)) (pt (-t) 1) ↔ PinHex t e b := by
  obtain ⟨c1, -, s1, -⟩ := cs_bounds
  have s0 : 0 < thinSin := by linarith
  have c0 : 0 < thinCos := by linarith
  unfold InThin PinHex
  simp only [dotp, crp]
  rw [show (-1 - 1) * (1 - b) - (-e - b) * (-t - 1) = -(2 - b + e + t * (e + b)) by ring,
    abs_neg,
    show (-1 - 1) * (-t - 1) + (-e - b) * (1 - b) = 2 + 2 * t + (e + b) * (b - 1) by ring,
    show ((-1 : ℝ) - 1) * (-1 - 1) + (-e - b) * (-e - b) = 4 + (e + b) ^ 2 by ring,
    show 4 + (e + b) ^ 2 - (2 + 2 * t + (e + b) * (b - 1)) =
      2 - 2 * t + (e + b) * (1 + e) by ring]
  have hn := mul_nonneg c0.le (abs_nonneg (2 - b + e + t * (e + b)))
  refine ⟨fun h => ⟨h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩, fun h => ⟨?_, ?_, h.1, h.2.2, h.2.1⟩⟩
  · exact nonneg_of_mul_nonneg_right (hn.trans h.2.2) s0
  · have := nonneg_of_mul_nonneg_right (hn.trans h.2.1) s0
    nlinarith

/-- The angle at an end of the shorter diagonal is never as small as in a thin hexagon. -/
private theorem wide {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 0 ≤ 2 - e + b + a * (b + e)) (hlt : a + c < b + e)
    (h : thinCos * |2 - e + b + a * (b + e)| ≤
      thinSin * (a ^ 2 - 1 + (1 + b) * (1 - e))) : False := by
  obtain ⟨c1, -, s1, s2⟩ := cs_bounds
  rw [abs_of_nonneg hk] at h
  set k := 2 - e + b + a * (b + e) with hkd
  set D := a ^ 2 - 1 + (1 + b) * (1 - e) with hD
  have h1 : 0.225 * k ≤ thinCos * k := mul_le_mul_of_nonneg_right c1.le hk
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by linarith) hk).trans h) (by linarith : (0 : ℝ) < thinSin)
  have h2 : thinSin * D ≤ 0.11 * D := mul_le_mul_of_nonneg_right s2.le hD0
  have h3 : 0.225 * k ≤ 0.11 * D := h1.trans (h.trans h2)
  have h4 : a ^ 2 ≤ a * (b + e) := by nlinarith
  have h5 := mul_nonneg hb he
  rw [hkd, hD] at h3
  rw [hkd] at hk
  nlinarith

private theorem thin_diam {a b u v : P} (hw : 0 < sqDot (b - a) (b - a)) (hu : InThin a b u)
    (hv : InThin a b v) : sqDot (v - u) (v - u) ≤ sqDot (b - a) (b - a) := by
  obtain ⟨c1, -, s1, s2⟩ := cs_bounds
  obtain ⟨u1, u2, -, u4, u5⟩ := hu
  obtain ⟨v1, v2, -, v4, v5⟩ := hv
  have hid : sqDot (b - a) (b - a) * sqDot (v - u) (v - u) =
      (sqDot (b - a) (v - a) - sqDot (b - a) (u - a)) ^ 2 +
        (sqCross (b - a) (v - a) - sqCross (b - a) (u - a)) ^ 2 := by
    simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply]; ring
  set w := sqDot (b - a) (b - a)
  set U := sqDot (b - a) (u - a)
  set V := sqDot (b - a) (v - a)
  set hU := sqCross (b - a) (u - a)
  set hV := sqCross (b - a) (v - a)
  have conv : ∀ h r : ℝ, 0 ≤ r → thinCos * |h| ≤ thinSin * r → |h| ≤ r := by
    intro h r hr hh
    have h1 : thinCos * |h| ≤ thinCos * r :=
      hh.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
    exact le_of_mul_le_mul_left h1 (by linarith)
  have a1 := conv _ _ u1 u4
  have a2 := conv _ _ (sub_nonneg.2 u2) u5
  have a3 := conv _ _ v1 v4
  have a4 := conv _ _ (sub_nonneg.2 v2) v5
  have key : (V - U) ^ 2 + (hV - hU) ^ 2 ≤ w * w := by
    obtain ⟨l1, r1⟩ := abs_le.1 a1
    obtain ⟨l2, r2⟩ := abs_le.1 a2
    obtain ⟨l3, r3⟩ := abs_le.1 a3
    obtain ⟨l4, r4⟩ := abs_le.1 a4
    rcases le_total U V with h | h
    · have h2 : (hV - hU) ^ 2 ≤ (w - (V - U)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ w - (V - U))]
    · have h2 : (hV - hU) ^ 2 ≤ (w - (U - V)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ w - (U - V))]
  exact le_of_mul_le_mul_left (hid.trans_le key) hw

private theorem thin_ang {a b z : P} (h : InThin a b z) :
    thinCos * |orient a b z| ≤ thinSin * sqDot (b - a) (z - a) := h.2.2.2.1

/-! ## Numeric facts about the longer diagonal moves (`a = c = 0`) -/

/-- Both ends of the shorter diagonal are in the thin hexagon of the other two robots. -/
def PinBoth (a b c e : ℝ) : Prop := PinHex a b e ∧ PinHex c e b

/-- The hexagon contains the nearer end of the shorter diagonal if it contains the other one. -/
private theorem hex_near {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hd : b - e ≤ 2) (hle : e ≤ b)
    (h : PinHex 0 b e) : PinHex 0 e b := by
  obtain ⟨c1, -, s1, -⟩ := cs_bounds
  obtain ⟨h1, h2, h3⟩ := h
  unfold PinHex
  rw [abs_of_nonneg (by linarith)] at h1 h2 h3 ⊢
  have k : thinCos * (2 - b + e + 0 * (e + b)) ≤ thinCos * (2 - e + b + 0 * (b + e)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m : ∀ x y : ℝ, x ≤ y → thinSin * x ≤ thinSin * y :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm e b]; linarith
  · exact k.trans (h3.trans (m _ _ (by nlinarith)))
  · exact k.trans (h3.trans (m _ _ (by nlinarith)))

/-- If the hexagon contains no end of the shorter diagonal, both distances are below `2`. -/
private theorem hex_far {b e : ℝ} (hb : 0 ≤ b) (he : 2 ≤ e) (hd : e - b < 2) (hle : b ≤ e) :
    PinHex 0 b e := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  have s3 := ts_lower
  unfold PinHex
  rw [abs_of_nonneg (by linarith)]
  have hk : 0 ≤ 2 - e + b + 0 * (b + e) := by linarith
  have k : thinCos * (2 - e + b + 0 * (b + e)) ≤ 0.25 * (2 - e + b + 0 * (b + e)) :=
    mul_le_mul_of_nonneg_right c2 hk
  have m : ∀ x : ℝ, 0 ≤ x → 0.1038 * x ≤ thinSin * x :=
    fun x hx => mul_le_mul_of_nonneg_right s3.le hx
  have hS : 0 ≤ b + e := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (m _ (by positivity))
    nlinarith [sq_nonneg (b - 2.817), mul_nonneg hb (sub_nonneg.2 he), sq_nonneg (e - 2)]
  · refine k.trans (le_trans ?_ (m _ (by nlinarith)))
    nlinarith [mul_nonneg hb hS]
  · refine k.trans (le_trans ?_ (m _ (by nlinarith)))
    nlinarith [mul_nonneg hS (sub_nonneg.2 he)]

/-- The configuration with distances `0`, `r`, `0`, `t` has class at least `4` or is the square. -/
def PinClear (r t : ℝ) : Prop := |r - t| < 2 ∧ ¬ PinBoth 0 r 0 t

theorem both_swap {b e : ℝ} : PinBoth 0 b 0 e ↔ PinBoth 0 e 0 b := And.comm

private theorem clear_swap {b e : ℝ} : PinClear b e ↔ PinClear e b := by
  unfold PinClear; rw [abs_sub_comm, both_swap]

private theorem small_of_neither {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hd : |b - e| < 2)
    (h1 : ¬ PinHex 0 b e) (h2 : ¬ PinHex 0 e b) : b < 2 ∧ e < 2 := by
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  rcases le_total b e with h | h
  · have : e < 2 := by
      by_contra h'
      exact h1 (hex_far hb (not_lt.1 h') (by linarith) h)
    exact ⟨by linarith, this⟩
  · have : b < 2 := by
      by_contra h'
      exact h2 (hex_far he (not_lt.1 h') (by linarith) h)
    exact ⟨this, by linarith⟩

/-- If the hexagon contains no end of the shorter diagonal, it never contains both ends later. -/
private theorem clear_of_neither {b e r t : ℝ} (hd : |b - e| < 2)
    (h1 : ¬ PinHex 0 b e) (h2 : ¬ PinHex 0 e b) (hr : 0 ≤ r) (hrb : r ≤ b) (ht : 0 ≤ t)
    (hte : t ≤ e) : PinClear r t := by
  obtain ⟨hb2, he2⟩ := small_of_neither (hr.trans hrb) (ht.trans hte) hd h1 h2
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun ⟨g1, g2⟩ => ?_⟩
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  -- the common consequence for `m = min r t`
  have hS : 0 ≤ r + t := by linarith
  have hSS : r + t ≤ b + e := by linarith
  have key : ∃ m, 1 < m ∧ m ≤ r ∧ m ≤ t ∧ thinCos * 2 ≤ thinSin * (2 + (r + t) * (m - 1)) ∧
      2 ≤ thinSin * (4 + (r + t) ^ 2) := by
    obtain ⟨p1, -, p3⟩ := g1
    obtain ⟨q1, -, q3⟩ := g2
    rw [abs_of_nonneg (by linarith)] at p1 p3 q1 q3
    have aux : ∀ m, thinCos * 2 ≤ thinSin * (2 + (r + t) * (m - 1)) → 1 < m := by
      intro m hm
      by_contra hm1
      have : (r + t) * (m - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS (by linarith)
      nlinarith
    rcases le_total r t with h | h
    · have e1 : thinCos * 2 ≤ thinSin * (2 + (r + t) * (r - 1)) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ thinCos) (sub_nonneg.2 h)]
      exact ⟨r, aux _ e1, le_rfl, h, e1, by rw [add_comm r t]; linarith⟩
    · have e1 : thinCos * 2 ≤ thinSin * (2 + (r + t) * (t - 1)) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ thinCos) (sub_nonneg.2 h)]
      exact ⟨t, aux _ e1, h, le_rfl, e1, by linarith⟩
  obtain ⟨m, m1, mr, mt, k1, k2⟩ := key
  have mono : ∀ x y : ℝ, x ≤ y → thinSin * x ≤ thinSin * y :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (by linarith)
  have hsq : (r + t) ^ 2 ≤ (b + e) ^ 2 := pow_le_pow_left₀ hS hSS 2
  have gen : ∀ u v : ℝ, 0 ≤ u → m ≤ v → u ≤ v → |u - v| < 2 → r + t ≤ u + v →
      (r + t) ^ 2 ≤ (u + v) ^ 2 → PinHex 0 u v := by
    intro u v hu hmv huv hd' hs hs2
    obtain ⟨d1, d2⟩ := abs_lt.1 hd'
    unfold PinHex
    rw [abs_of_nonneg (by linarith)]
    have hk : thinCos * (2 - v + u + 0 * (u + v)) ≤ thinCos * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hp : (r + t) * (m - 1) ≤ (u + v) * (v - 1) :=
      mul_le_mul hs (by linarith) (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have := mono _ _ (add_le_add_right hs2 4)
      linarith
    · refine hk.trans (k1.trans (mono _ _ ?_))
      have : (r + t) * (m - 1) ≤ (u + v) * (1 + u) := by
        have h1 : m - 1 ≤ 1 := by linarith
        have := mul_le_mul hs h1 (by linarith) (by linarith : 0 ≤ u + v)
        nlinarith [mul_nonneg (by linarith : 0 ≤ u + v) hu]
      linarith
    · exact hk.trans (k1.trans (mono _ _ (by linarith)))
  rcases le_total b e with h | h
  · exact h1 (gen b e (by linarith) (by linarith) h hd hSS hsq)
  · exact h2 (gen e b (by linarith) (by linarith) h (by rwa [abs_sub_comm]) (by linarith)
      (by rwa [add_comm e b]))

/-! ## The class of a configuration in normal coordinates -/

private theorem cls_le {k : ℕ} {x : Config 4} (h : FitsClass k x) :
    squareVocab.cls x ≤ k := by
  by_contra hlt
  exact not_fits_below x (not_le.1 hlt) h

private theorem fits_cls {x : Config 4} (hx : Function.Injective x) :
    FitsClass (squareVocab.cls x) x := (classOf_valid hx).2.2

/-- In a possibly degenerate normal configuration the thin hexagon has main diagonal `1 3`. -/
private theorem thin_only {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (k0 : 0 ≤ 2 - e + b + a * (b + e)) (k2 : 0 ≤ 2 - b + e + c * (b + e))
    (hlt : a + c < b + e) (σ : Fin 4 ≃ Fin 4)
    (h2 : InThin (pinNf a b c e (σ 0)) (pinNf a b c e (σ 1)) (pinNf a b c e (σ 2)))
    (h3 : InThin (pinNf a b c e (σ 0)) (pinNf a b c e (σ 1)) (pinNf a b c e (σ 3))) :
    PinBoth a b c e := by
  have w0 : ∀ {u v : P}, u = pinNf a b c e 1 → v = pinNf a b c e 3 →
      InThin (pinNf a b c e 0) u v → False := by
    rintro u v rfl rfl h
    refine wide ha hb hc he k0 hlt ?_
    have h' := thin_ang h
    rw [nf0, nf1, nf3, orp, dotp] at h'
    convert h' using 3 <;> ring
  have w0' : InThin (pinNf a b c e 0) (pinNf a b c e 3) (pinNf a b c e 1) → False := by
    intro h
    refine wide ha hb hc he k0 hlt ?_
    have h' := thin_ang h
    rw [nf0, nf1, nf3, orp, dotp, ← abs_neg] at h'
    convert h' using 3 <;> ring
  have w2 : InThin (pinNf a b c e 2) (pinNf a b c e 3) (pinNf a b c e 1) → False := by
    intro h
    refine wide hc he ha hb (by linarith) (by linarith : c + a < e + b) ?_
    have h' := thin_ang h
    rw [nf2, nf1, nf3, orp, dotp] at h'
    convert h' using 3 <;> ring
  have w2' : InThin (pinNf a b c e 2) (pinNf a b c e 1) (pinNf a b c e 3) → False := by
    intro h
    refine wide hc he ha hb (by linarith) (by linarith : c + a < e + b) ?_
    have h' := thin_ang h
    rw [nf2, nf1, nf3, orp, dotp, ← abs_neg] at h'
    convert h' using 3 <;> ring
  have w02 : InThin (pinNf a b c e 0) (pinNf a b c e 2) (pinNf a b c e 1) →
      InThin (pinNf a b c e 0) (pinNf a b c e 2) (pinNf a b c e 3) → False := by
    intro h h'
    have hd := thin_diam (by rw [nf0, nf2, dotp]; nlinarith) h h'
    rw [nf0, nf1, nf2, nf3, dotp, dotp] at hd
    nlinarith
  have g : InThin (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 0) →
      InThin (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 2) → PinBoth a b c e :=
    fun h h' => ⟨(hex0 a b e).1 h, (hex2 c b e).1 h'⟩
  have sy := @pin_inThin_symm
  rcases perm24 σ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2] at h2 <;>
    rw [e0, e1, e3] at h3 <;> first
    | exact g h2 h3
    | exact g h3 h2
    | exact g (sy h2) (sy h3)
    | exact g (sy h3) (sy h2)
    | exact (w0 rfl rfl h2).elim
    | exact (w0 rfl rfl h3).elim
    | exact (w0 rfl rfl (sy h2)).elim
    | exact (w0 rfl rfl (sy h3)).elim
    | exact (w0' h2).elim
    | exact (w0' h3).elim
    | exact (w0' (sy h2)).elim
    | exact (w0' (sy h3)).elim
    | exact (w2 h2).elim
    | exact (w2 h3).elim
    | exact (w2 (sy h2)).elim
    | exact (w2 (sy h3)).elim
    | exact (w2' h2).elim
    | exact (w2' h3).elim
    | exact (w2' (sy h2)).elim
    | exact (w2' (sy h3)).elim
    | exact (w02 h2 h3).elim
    | exact (w02 h3 h2).elim
    | exact (w02 (sy h2) (sy h3)).elim
    | exact (w02 (sy h3) (sy h2)).elim

private theorem no_meet {p q r s z : P} (h1 : 0 < orient p q r) (h2 : 0 < orient p q s)
    (hz : z ∈ segment ℝ p q) (hz' : z ∈ segment ℝ r s) : False := by
  obtain ⟨u, v, -, -, huv, rfl⟩ := hz
  obtain ⟨u', v', hu', hv', huv', h⟩ := hz'
  have e0 := congrArg (fun p : P => p 0) h
  have e1 := congrArg (fun p : P => p 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply] at h1 h2
  have k : u' * (-(q 1 - p 1) * (r 0 - p 0) + (q 0 - p 0) * (r 1 - p 1)) +
      v' * (-(q 1 - p 1) * (s 0 - p 0) + (q 0 - p 0) * (s 1 - p 1)) = 0 := by
    obtain rfl : u = 1 - v := by linarith
    obtain rfl : u' = 1 - v' := by linarith
    linear_combination (q 0 - p 0) * e1 - (q 1 - p 1) * e0
  rcases hu'.eq_or_lt with h0 | h0
  · rw [← h0] at k huv'
    have : v' = 1 := by linarith
    rw [this] at k
    linarith
  · nlinarith [mul_pos h0 h1, mul_nonneg hv' h2.le]

theorem nf_dist {a b c e : ℝ} (h : PinNorm a b c e) :
    dist (pinNf a b c e 0) (pinNf a b c e 2) < dist (pinNf a b c e 1) (pinNf a b c e 3) := by
  rw [nf0, nf1, nf2, nf3, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, pt0, pt1]
  have h1 := h.lt
  have h2 := add_nonneg h.a0 h.c0
  nlinarith

theorem nf_strict {a b c e : ℝ} (h : PinNorm a b c e) :
    SquareLabelling (pinNf a b c e) := by
  refine ⟨Or.inl fun i => ?_, ?_⟩
  · have h0 := h.k0
    have h1 := h.k1
    have h2 := h.k2
    have h3 := h.k3
    fin_cases i
    · change 0 < orient (pinNf a b c e 0) (pinNf a b c e 1) (pinNf a b c e 2)
      rw [nf0, nf1, nf2, orp]; linarith
    · change 0 < orient (pinNf a b c e 1) (pinNf a b c e 2) (pinNf a b c e 3)
      rw [nf1, nf2, nf3, orp]; linarith
    · change 0 < orient (pinNf a b c e 2) (pinNf a b c e 3) (pinNf a b c e 0)
      rw [nf0, nf2, nf3, orp]; linarith
    · change 0 < orient (pinNf a b c e 3) (pinNf a b c e 0) (pinNf a b c e 1)
      rw [nf0, nf1, nf3, orp]; linarith
  · unfold DiagPerp
    rw [nf0, nf1, nf2, nf3, dotp]
    have := h.lt
    intro h'
    linarith

private theorem not_one {a b c e : ℝ} (h : PinNorm a b c e) : ¬ FitsClass 1 (pinNf a b c e) := by
  rintro ⟨σ, hp, z, hz1, hz2⟩
  change sqDot (pinNf a b c e (σ 2) - pinNf a b c e (σ 0))
    (pinNf a b c e (σ 3) - pinNf a b c e (σ 1)) = 0 at hp
  change z ∈ segment ℝ (pinNf a b c e (σ 0)) (pinNf a b c e (σ 2)) at hz1
  change z ∈ segment ℝ (pinNf a b c e (σ 1)) (pinNf a b c e (σ 3)) at hz2
  have h0 := h.k0
  have h1 := h.k1
  have h2 := h.k2
  have h3 := h.k3
  have hl := h.lt
  have m1 : ∀ z, z ∈ segment ℝ (pinNf a b c e 0) (pinNf a b c e 1) →
      z ∈ segment ℝ (pinNf a b c e 2) (pinNf a b c e 3) → False := by
    intro z g g'
    refine no_meet ?_ ?_ g g' <;> simp only [nf0, nf1, nf2, nf3, orp] <;> linarith
  have m2 : ∀ z, z ∈ segment ℝ (pinNf a b c e 1) (pinNf a b c e 2) →
      z ∈ segment ℝ (pinNf a b c e 0) (pinNf a b c e 3) → False := by
    intro z g g'
    refine no_meet ?_ ?_ g g' <;> simp only [nf0, nf1, nf2, nf3, orp] <;> linarith
  have sy : ∀ {p q : P}, z ∈ segment ℝ p q → z ∈ segment ℝ q p :=
    fun {p q} h => segment_symm ℝ p q ▸ h
  rcases perm24 σ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2, e3] at hp <;>
    rw [e0, e2] at hz1 <;> rw [e1, e3] at hz2 <;> first
    | (simp only [nf0, nf1, nf2, nf3, dotp] at hp; linarith)
    | exact m1 z hz1 hz2
    | exact m1 z hz1 (sy hz2)
    | exact m1 z (sy hz1) hz2
    | exact m1 z (sy hz1) (sy hz2)
    | exact m1 z hz2 hz1
    | exact m1 z hz2 (sy hz1)
    | exact m1 z (sy hz2) hz1
    | exact m1 z (sy hz2) (sy hz1)
    | exact m2 z hz1 hz2
    | exact m2 z hz1 (sy hz2)
    | exact m2 z (sy hz1) hz2
    | exact m2 z (sy hz1) (sy hz2)
    | exact m2 z hz2 hz1
    | exact m2 z hz2 (sy hz1)
    | exact m2 z (sy hz2) hz1
    | exact m2 z (sy hz2) (sy hz1)

private theorem not_three {a b c e : ℝ} (h : PinNorm a b c e) :
    ¬ FitsClass 3 (pinNf a b c e) := by
  rintro ⟨σ, -, p, hp, hx⟩
  change p ∈ segment ℝ (pinNf a b c e (σ 1)) (pinNf a b c e (σ 2)) at hp
  change pinNf a b c e (σ 3) ∈ segment ℝ (pinNf a b c e (σ 0)) p at hx
  have h0 := h.k0
  have h1 := h.k1
  have h2 := h.k2
  have h3 := h.k3
  have key : ∀ k : Fin 4, ∃ k0 k1 : ℝ, ∀ m, m ≠ k →
      k0 * pinNf a b c e k 0 + k1 * pinNf a b c e k 1 <
        k0 * pinNf a b c e m 0 + k1 * pinNf a b c e m 1 := by
    intro k
    fin_cases k
    · refine ⟨-(b + 1) - (-1 + e), (1 - a) + (a + 1), fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nf0, nf1, nf2, nf3, pt0, pt1]
           linarith)
    · refine ⟨-(1 - b) - (b + 1), (-c - 1) + (1 - a), fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nf0, nf1, nf2, nf3, pt0, pt1]
           linarith)
    · refine ⟨-(-e - 1) - (1 - b), (-1 + c) + (-c - 1), fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nf0, nf1, nf2, nf3, pt0, pt1]
           linarith)
    · refine ⟨-(-1 + e) - (-e - 1), (a + 1) + (-1 + c), fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nf0, nf1, nf2, nf3, pt0, pt1]
           linarith)
  obtain ⟨k0, k1, hk⟩ := key (σ 3)
  exact not_tri k0 k1 hp hx (hk _ (σ.injective.ne (by decide)))
    (hk _ (σ.injective.ne (by decide))) (hk _ (σ.injective.ne (by decide)))

private theorem fits_two {a b c e : ℝ} (h : PinBoth a b c e)
    (ho : orient (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 0) *
      orient (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 2) < 0) :
    ∃ τ : Fin 4 ≃ Fin 4, τ 0 = 1 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 2 ∧
      ThinHexagon (pinNf a b c e ∘ τ) := by
  refine ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, rfl, rfl, rfl, rfl,
    (hex0 a b e).2 h.1, (hex2 c b e).2 h.2, ?_⟩
  rintro ⟨n, s, h0, h2⟩
  change pinNf a b c e 0 = beacon (pinNf a b c e 1) (pinNf a b c e 3) n s at h0
  change pinNf a b c e 2 = beacon (pinNf a b c e 1) (pinNf a b c e 3) (!n) s at h2
  rw [h0, h2, pin_orient_beacon, pin_orient_beacon] at ho
  nlinarith [mul_self_nonneg ((if s then thinSin else -thinSin) *
    sqDot (pinNf a b c e 3 - pinNf a b c e 1) (pinNf a b c e 3 - pinNf a b c e 1))]

private theorem nf_opp {a b c e : ℝ} (h : PinNorm a b c e) :
    orient (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 0) *
      orient (pinNf a b c e 1) (pinNf a b c e 3) (pinNf a b c e 2) < 0 := by
  rw [nf0, nf1, nf2, nf3, orp, orp]
  have h0 := h.k0
  have h2 := h.k2
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

theorem pinNf_corners {a b c e : ℝ} (hk : 0 < 2 - e + b + a * (b + e)) (hl : a + c ≠ b + e) :
    targetCentre (pinNf a b c e) = pt 0 0 ∧
      ∀ i, vertexTarget (pinNf a b c e) i = pinNf 0 0 0 0 i := by
  have hv : a + c - (b + e) ≠ 0 := sub_ne_zero.2 hl
  have hW : W (pinNf a b c e) = pt (a + c - (b + e)) 0 := by
    have hp : Pos (pinNf a b c e) := by
      unfold Pos
      rw [nf0, nf1, nf3, crp]; linarith
    rw [W_pos hp, nf0, nf1, nf2, nf3]
    apply pt_ext <;> simp only [PiLp.sub_apply, qt0, qt1, pt0, pt1] <;> ring
  have on0 : ∀ u : P, onto u (pt (a + c - (b + e)) 0) = pt (u 0) 0 := by
    intro u
    apply pt_ext <;> simp only [onto, PiLp.smul_apply, smul_eq_mul, dot_eq, pt0, pt1]
    · field_simp; ring
    · ring
  have on1 : ∀ u : P, onto u (quarterTurn (pt (a + c - (b + e)) 0)) = pt 0 (u 1) := by
    intro u
    apply pt_ext <;> simp only [onto, PiLp.smul_apply, smul_eq_mul, dot_eq, qt0, qt1, pt0, pt1]
    · ring
    · field_simp; ring
  have hc : targetCentre (pinNf a b c e) = pt 0 0 := by
    unfold targetCentre
    rw [guideDir_0, guideDir_1, hW, on0, on1]
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, mid0, mid1, nf0, nf1, nf2, nf3,
      pt0, pt1] <;> ring
  refine ⟨hc, fun i => ?_⟩
  unfold vertexTarget
  rw [hc]
  fin_cases i
  · change pinNf a b c e 0 + onto (pt 0 0 - pinNf a b c e 0) (guideDir (pinNf a b c e) 0) =
      pt 0 (-1)
    rw [guideDir_0, hW, on0, nf0]
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1] <;> ring
  · change pinNf a b c e 1 + onto (pt 0 0 - pinNf a b c e 1) (guideDir (pinNf a b c e) 1) = pt 1 0
    rw [guideDir_1, hW, on1, nf1]
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1] <;> ring
  · change pinNf a b c e 2 + onto (pt 0 0 - pinNf a b c e 2) (guideDir (pinNf a b c e) 2) =
      pt (-0) 1
    rw [guideDir_2, hW, on0, nf2]
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1] <;> ring
  · change pinNf a b c e 3 + onto (pt 0 0 - pinNf a b c e 3) (guideDir (pinNf a b c e) 3) =
      pt (-1) (-0)
    rw [guideDir_3, hW, on1, nf3]
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1] <;> ring

private theorem nf_sd {a b c e : ℝ} (hk : 0 < 2 - e + b + a * (b + e)) (hl : a + c ≠ b + e) :
    signedDistance (pinNf a b c e) 0 = -a ∧ signedDistance (pinNf a b c e) 1 = -b ∧
      signedDistance (pinNf a b c e) 2 = -c ∧ signedDistance (pinNf a b c e) 3 = -e := by
  obtain ⟨hc, hv⟩ := pinNf_corners hk hl
  unfold signedDistance
  rw [hc, hv, hv, hv, hv]
  simp only [nf0, nf1, nf2, nf3, crp]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem nf_four {a b c e : ℝ} (h : PinNorm a b c e) :
    LabelledClass 4 (pinNf a b c e) := by
  refine ⟨nf_strict h, fun i j => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := nf_sd h.k0 h.lt.ne
  have : ∀ i, signedDistance (pinNf a b c e) i ≤ 0 := by
    intro i
    match i with
    | 0 => rw [h0]; exact neg_nonpos.2 h.a0
    | 1 => rw [h1]; exact neg_nonpos.2 h.b0
    | 2 => rw [h2]; exact neg_nonpos.2 h.c0
    | 3 => rw [h3]; exact neg_nonpos.2 h.e0
  exact mul_nonneg_of_nonpos_of_nonpos (this i) (this j)

private theorem cls_two {a b c e : ℝ} (h : PinNorm a b c e) (hb : PinBoth a b c e) :
    squareVocab.cls (pinNf a b c e) = 2 := by
  obtain ⟨τ, -, -, -, -, ht⟩ := fits_two hb (nf_opp h)
  have h2 : squareVocab.cls (pinNf a b c e) ≤ 2 := cls_le ⟨τ, ht⟩
  have hf := fits_cls (nf_inj h.a0 h.b0 h.c0 h.e0)
  have h1 := (classOf_valid (nf_inj h.a0 h.b0 h.c0 h.e0)).1
  change 1 ≤ squareVocab.cls (pinNf a b c e) at h1
  have : squareVocab.cls (pinNf a b c e) ≠ 1 := fun h' => not_one h (h' ▸ hf)
  omega

theorem cls_four {a b c e : ℝ} (h : PinNorm a b c e) (hb : ¬ PinBoth a b c e) :
    squareVocab.cls (pinNf a b c e) = 4 := by
  have h2 : squareVocab.cls (pinNf a b c e) ≤ 4 :=
    cls_le ⟨Equiv.refl _, nf_four h⟩
  have hf := fits_cls (nf_inj h.a0 h.b0 h.c0 h.e0)
  have h1 := (classOf_valid (nf_inj h.a0 h.b0 h.c0 h.e0)).1
  change 1 ≤ squareVocab.cls (pinNf a b c e) at h1
  have n1 : squareVocab.cls (pinNf a b c e) ≠ 1 := fun h' => not_one h (h' ▸ hf)
  have n3 : squareVocab.cls (pinNf a b c e) ≠ 3 := fun h' => not_three h (h' ▸ hf)
  have n2 : squareVocab.cls (pinNf a b c e) ≠ 2 := by
    intro h'
    rw [h'] at hf
    obtain ⟨σ, g1, g2, -⟩ := hf
    exact hb (thin_only h.a0 h.b0 h.c0 h.e0 h.k0.le h.k2.le h.lt σ g1 g2)
  omega

theorem cls_iff {a b c e : ℝ} (h : PinNorm a b c e) :
    squareVocab.cls (pinNf a b c e) = 4 ↔ ¬ PinBoth a b c e :=
  ⟨fun h4 hb => by rw [cls_two h hb] at h4; omega, cls_four h⟩

/-- A robot between two others gives class at most `3`. -/
private theorem cls_between {x : Config 4} {l m r k : Fin 4} (hlr : l ≠ r) (hlk : l ≠ k)
    (hrk : r ≠ k) (hml : m ≠ l) (hmr : m ≠ r) (hmk : m ≠ k)
    (hs : x m ∈ segment ℝ (x l) (x r)) (ho : orient (x l) (x r) (x k) ≠ 0) :
    squareVocab.cls x ≤ 3 := by
  have hi : Function.Injective ![l, r, k, m] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first
      | exact hlr h | exact hlr h.symm | exact hlk h | exact hlk h.symm | exact hrk h
      | exact hrk h.symm | exact hml h | exact hml h.symm | exact hmr h | exact hmr h.symm
      | exact hmk h | exact hmk h.symm
  refine cls_le
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi), ho, x r, left_mem_segment ℝ _ _, hs⟩

/-! ## Relabelling -/

private theorem upd_comp (x : Config 4) (σ : Fin 4 ≃ Fin 4) (j : Fin 4) (q : P) :
    Function.update (x ∘ σ) j q = Function.update x (σ j) q ∘ σ :=
  ucf_update_relabel x σ.injective j q

theorem cls_comp (x : Config 4) (σ : Fin 4 ≃ Fin 4) :
    squareVocab.cls (x ∘ σ) = squareVocab.cls x := squareVocab_ok.cls_perm x σ

private theorem change_comp {y : Config 4} (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (d w : P) :
    FirstChange squareVocab (y ∘ σ) i d w ↔ FirstChange squareVocab y (σ i) d w := by
  unfold FirstChange
  simp only [upd_comp, cls_comp, Function.comp_apply]

private theorem pair_comp {y : Config 4} (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (Q : P → P → Prop) :
    (∃ j k : Fin 4, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Q ((y ∘ σ) j) ((y ∘ σ) k)) ↔
      ∃ j k : Fin 4, j ≠ k ∧ j ≠ σ i ∧ k ≠ σ i ∧ Q (y j) (y k) := by
  symm
  refine σ.surjective.exists.trans (exists_congr fun j =>
    σ.surjective.exists.trans (exists_congr fun k => ?_))
  simp only [ne_eq, σ.injective.eq_iff, Function.comp_apply]

section Relabel

variable {y : Config 4} {σ : Fin 4 ≃ Fin 4} (hs : SquareLabelling y)
  (hs' : SquareLabelling (y ∘ σ)) (ho : ∀ i, σ (i + 2) = σ i + 2)
include hs hs'

private theorem target_comp (i : Fin 4) : vertexTarget (y ∘ σ) i = vertexTarget y (σ i) :=
  ((guideline_geometry hs).2 σ hs').1 i

private theorem path_comp (i : Fin 4) : pathway (y ∘ σ) i = pathway y (σ i) :=
  pathway_compat ((guideline_geometry hs).2 σ hs') i

private theorem at_comp (i : Fin 4) : AtTarget (y ∘ σ) i ↔ AtTarget y (σ i) := by
  unfold AtTarget
  rw [target_comp hs hs']; rfl

private theorem blocked_comp (i : Fin 4) (p : P) :
    squareVocab.blocked (y ∘ σ) i p ↔ squareVocab.blocked y (σ i) p := by
  change BlockedAt (y ∘ σ) i p ↔ BlockedAt y (σ i) p
  unfold BlockedAt
  rw [path_comp hs hs']
  exact and_congr Iff.rfl (pair_comp σ i fun u v => p ∈ segment ℝ u v)

private theorem hindered_comp (i : Fin 4) (p : P) :
    squareVocab.hindered (y ∘ σ) i p ↔ squareVocab.hindered y (σ i) p := by
  change HinderedAt (y ∘ σ) i p ↔ HinderedAt y (σ i) p
  unfold HinderedAt
  rw [path_comp hs hs']
  exact and_congr Iff.rfl
    (pair_comp σ i fun u v => Parallel (p - u) (v - u) ∧ p ∉ segment ℝ u v)

include ho

private theorem centre_comp : targetCentre (y ∘ σ) = targetCentre y :=
  pin_tc_comp hs σ hs' (by simpa using ho 0)

private theorem halfway_comp (i j : Fin 4) :
    halfwayStop (y ∘ σ) i j = halfwayStop y (σ i) (σ j) := by
  unfold halfwayStop slide excess
  rw [centre_comp hs hs' ho, target_comp hs hs', target_comp hs hs']
  rfl

private theorem sweep_comp {i : Fin 4} {p : P} (h : SweepCarry squareVocab (y ∘ σ) i p) :
    SweepCarry squareVocab y (σ i) p := by
  obtain ⟨hp, j, hj, hk, h4, hq⟩ := h
  refine ⟨path_comp hs hs' i ▸ hp, σ j, σ.injective.ne hj, fun k h1 h2 => ?_, fun h => ?_,
    fun q hq1 r hr => ?_⟩
  · have := (at_comp hs hs' (σ.symm k)).1 (hk (σ.symm k)
      (fun h => h1 (by rw [← h]; simp)) (fun h => h2 (by rw [← h]; simp)))
    simpa using this
  · rw [h4 (by rw [cls_comp]; exact h), ho]
  · have := hq q hq1 r (by rw [path_comp hs hs']; exact hr)
    rwa [upd_comp, upd_comp, cls_comp, target_comp hs hs', target_comp hs hs'] at this

theorem rule_comp (h0 : σ 0 = 0 ∨ σ 0 = 2) {i : Fin 4} {w : P}
    (h : PinwheelRule squareVocab (y ∘ σ) i w) : PinwheelRule squareVocab y (σ i) w := by
  have h2 : σ 2 = σ 0 + 2 := by simpa using ho 0
  have h3 : σ 3 = σ 1 + 2 := by simpa using ho 1
  have h1 : σ 1 = 1 ∨ σ 1 = 3 := by
    have n1 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    have n2 := σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    rw [h2] at n2
    revert n1 n2
    generalize σ 1 = u
    rcases h0 with h | h <;> rw [h] <;> revert u <;> decide
  have hi : (i = 0 ∨ i = 2) ↔ (σ i = 0 ∨ σ i = 2) := by
    have e0 : i = 0 ↔ σ i = σ 0 := σ.injective.eq_iff.symm
    have e2 : i = 2 ↔ σ i = σ 2 := σ.injective.eq_iff.symm
    rw [e0, e2, h2]
    rcases h0 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact or_comm
  have hi' : (i = 1 ∨ i = 3) ↔ (σ i = 1 ∨ σ i = 3) := by
    have e0 : i = 1 ↔ σ i = σ 1 := σ.injective.eq_iff.symm
    have e2 : i = 3 ↔ σ i = σ 3 := σ.injective.eq_iff.symm
    rw [e0, e2, h3]
    rcases h1 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact or_comm
  have hm : ∀ m, (m = 0 ∨ m = 2) ↔ (σ m = 0 ∨ σ m = 2) := by
    intro m
    have e0 : m = 0 ↔ σ m = σ 0 := σ.injective.eq_iff.symm
    have e2 : m = 2 ↔ σ m = σ 2 := σ.injective.eq_iff.symm
    rw [e0, e2, h2]
    rcases h0 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact or_comm
  have hhex : ∀ z, squareVocab.hex ((y ∘ σ) 1) ((y ∘ σ) 3) z ↔ squareVocab.hex (y 1) (y 3) z := by
    intro z
    simp only [Function.comp_apply, h3]
    rcases h1 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact ⟨pin_inThin_symm, pin_inThin_symm⟩
  have hd1 : dist ((y ∘ σ) 0) ((y ∘ σ) 2) = dist (y 0) (y 2) := by
    simp only [Function.comp_apply, h2]
    rcases h0 with h | h <;> rw [h]
    · rfl
    · exact dist_comm _ _
  have hd2 : dist ((y ∘ σ) 1) ((y ∘ σ) 3) = dist (y 1) (y 3) := by
    simp only [Function.comp_apply, h3]
    rcases h1 with h | h <;> rw [h]
    · rfl
    · exact dist_comm _ _
  have hfin : (AtTarget (y ∘ σ) 0 ∧ AtTarget (y ∘ σ) 2) ↔ (AtTarget y 0 ∧ AtTarget y 2) := by
    rw [at_comp hs hs', at_comp hs hs', h2]
    rcases h0 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact and_comm
  have hcond : (i = 0 ∨ i = 2 ∨ AtTarget (y ∘ σ) i ∨ ∃ m : Fin 4, (m = 0 ∨ m = 2) ∧
        squareVocab.hex ((y ∘ σ) 1) ((y ∘ σ) 3) ((y ∘ σ) m) ∧
          dist ((y ∘ σ) i) ((y ∘ σ) (m + 2)) ≤ dist ((y ∘ σ) i) ((y ∘ σ) m)) ↔
      (σ i = 0 ∨ σ i = 2 ∨ AtTarget y (σ i) ∨ ∃ m : Fin 4, (m = 0 ∨ m = 2) ∧
        squareVocab.hex (y 1) (y 3) (y m) ∧ dist (y (σ i)) (y (m + 2)) ≤ dist (y (σ i)) (y m)) := by
    rw [← or_assoc, hi, or_assoc, at_comp hs hs']
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
    refine Iff.trans (exists_congr fun m => ?_) σ.surjective.exists.symm
    rw [hm, hhex]
    simp only [Function.comp_apply, ho]
  have hpair : HexPair squareVocab (y ∘ σ) i (i + 2) 1 3 w ↔
      HexPair squareVocab y (σ i) (σ i + 2) 1 3 w := by
    have hS : squareVocab.hex ((y ∘ σ) 1) ((y ∘ σ) 3) = squareVocab.hex (y 1) (y 3) :=
      funext fun z => propext (hhex z)
    unfold HexPair
    rw [hS, target_comp hs hs', at_comp hs hs', change_comp, ho]
    rfl
  obtain ⟨hd, h⟩ := h
  refine ⟨by rw [← hd1, ← hd2]; exact hd, ?_⟩
  rcases h with ⟨f0, f2, h⟩ | ⟨hn, h⟩
  · rw [hcond, change_comp, halfway_comp hs hs' ho, ho] at h
    exact Or.inl ⟨(hfin.1 ⟨f0, f2⟩).1, (hfin.1 ⟨f0, f2⟩).2, h⟩
  · rw [hfin] at hn
    rw [hi, hi', hpair] at h
    simp only [change_comp, blocked_comp hs hs', hindered_comp hs hs', ho] at h
    exact Or.inr ⟨hn, h⟩

end Relabel

/-! ## The invariant of class 4 -/

/-- A carried reservation of class 4. -/
def PinCarry (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  squareVocab.cls x = 4 ∧ ∃ e : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ e) ∧
    SweepCarry squareVocab (x ∘ e) (e.symm i) p

/-- `Held` without the carried reservations of the classes 2 and 5. In class 4 the two agree. -/
def PinHeld (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  (∃ w, Way squareVocab x i w ∧ p ∈ segment ℝ (x i) w) ∨ PinCarry x i p

/-- The step and the keep statement for the moves of robot `j`. -/
def PinSafe (x : Config 4) (j : Fin 4) : Prop :=
  ∀ p q : P, PinHeld x j p → q ∈ segment ℝ (x j) p →
    Function.Injective (Function.update x j q) ∧ squareVocab.cls (Function.update x j q) ≤ 4 ∧
      PinHeld (Function.update x j q) j p ∧
        ∀ (i : Fin 4) (p' : P), i ≠ j → PinHeld x i p' → PinHeld (Function.update x j q) i p'

private theorem PinHeld.held {x : Config 4} {i : Fin 4} {p : P} (h : PinHeld x i p) :
    Held squareVocab x i p :=
  h.imp id fun ⟨h4, h⟩ => Or.inr ⟨Or.inl h4, h⟩

theorem Held.pin {x : Config 4} {i : Fin 4} {p : P} (h4 : squareVocab.cls x = 4)
    (h : Held squareVocab x i p) : PinHeld x i p := by
  rcases h with h | ⟨h2, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · omega
  · exact Or.inr ⟨h4, h⟩

private theorem held_perm {x : Config 4} {σ : Fin 4 ≃ Fin 4} {i : Fin 4} {p : P}
    (h : PinHeld (x ∘ σ) i p) : PinHeld x (σ i) p := by
  rcases h with ⟨w, hw, hp⟩ | ⟨h4, e, he, h⟩
  · exact Or.inl ⟨w, way_perm squareVocab_ok x σ i w hw, hp⟩
  · refine Or.inr ⟨by rwa [cls_comp] at h4, e.trans σ, he, ?_⟩
    have : (e.trans σ).symm (σ i) = e.symm i := by simp
    rw [this]
    exact h

theorem held_perm_iff {x : Config 4} (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (p : P) :
    PinHeld (x ∘ σ) i p ↔ PinHeld x (σ i) p := by
  refine ⟨held_perm, fun h => ?_⟩
  have hx : (x ∘ σ) ∘ σ.symm = x := by funext k; simp
  rw [← hx] at h
  simpa using held_perm h

private theorem safe_perm {x : Config 4} {σ : Fin 4 ≃ Fin 4} {j : Fin 4}
    (h : PinSafe (x ∘ σ) j) : PinSafe x (σ j) := by
  intro p q hp hq
  obtain ⟨h1, h2, h3, h4⟩ := h p q ((held_perm_iff σ j p).2 hp) hq
  rw [upd_comp] at h1 h2 h3 h4
  refine ⟨fun a b hab => ?_, by rwa [cls_comp] at h2, held_perm h3, fun i p' hi hp' => ?_⟩
  · have := @h1 (σ.symm a) (σ.symm b) (by simpa using hab)
    exact σ.symm.injective this
  · have := held_perm (h4 (σ.symm i) p' (fun h => hi (by rw [← h]; simp))
      ((held_perm_iff σ _ p').2 (by simpa using hp')))
    simpa using this

section FrameMap

variable {F : Frame} {o : P} {T : P → P} (hT : ∀ p, T p = F.toLocal p - o)
include hT

theorem Tm_eq {p q : P} : T p = T q ↔ p = q :=
  ⟨fun h => cf_inj F o (by rw [← hT, ← hT, h]), fun h => by rw [h]⟩

theorem Tm_surj : Function.Surjective T := fun q => by
  obtain ⟨p, hp⟩ := cf_surj F o q
  exact ⟨p, by rw [hT, hp]⟩

theorem Tm_seg {a b p : P} : T p ∈ segment ℝ (T a) (T b) ↔ p ∈ segment ℝ a b := by
  simp only [hT]
  exact cf_seg F o a b p

private theorem Tm_fun (x : Config 4) : (fun j => T (x j)) = fun j => F.toLocal (x j) - o :=
  funext fun _ => hT _

theorem Tm_cls (x : Config 4) :
    squareVocab.cls (fun j => T (x j)) = squareVocab.cls x := by
  rw [Tm_fun hT]
  exact classOf_frame F x o

omit hT in
theorem Tm_upd (T : P → P) (x : Config 4) (j : Fin 4) (q : P) :
    Function.update (fun j => T (x j)) j (T q) = fun k => T (Function.update x j q k) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem Tm_lab (x : Config 4) :
    SquareLabelling (fun j => T (x j)) ↔ SquareLabelling x :=
  frame_squareLabelling F o fun _ => hT _

private theorem Tm_target {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) :
    vertexTarget (fun j => T (x j)) i = T (vertexTarget x i) := by
  rw [hT]
  exact cf_vt F o (fun _ => hT _) (cf_hX hx) i

theorem Tm_way {x : Config 4} (hx : Function.Injective x) (i : Fin 4) (w : P) :
    Way squareVocab (fun j => T (x j)) i (T w) ↔ Way squareVocab x i w := by
  rw [Tm_fun hT, hT]
  exact squareVocab_wayFrame F o x i w hx

private theorem Tm_sweep {x : Config 4} (hx : SquareLabelling x) (i : Fin 4) (p : P) :
    SweepCarry squareVocab (fun j => T (x j)) i (T p) ↔ SweepCarry squareVocab x i p := by
  unfold SweepCarry pathway AtTarget
  simp only [Tm_target hT hx, Tm_seg hT, Tm_eq hT, Tm_cls hT]
  refine and_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ((Tm_surj hT).forall.trans (forall_congr' fun q =>
      imp_congr (Tm_seg hT) ((Tm_surj hT).forall.trans (forall_congr' fun r =>
        imp_congr (Tm_seg hT) ?_)))))))
  rw [Tm_upd, Tm_upd, Tm_cls hT, Tm_eq hT, Tm_eq hT]

theorem Tm_held {x : Config 4} (hx : Function.Injective x) (i : Fin 4) (p : P) :
    PinHeld (fun j => T (x j)) i (T p) ↔ PinHeld x i p := by
  unfold PinHeld PinCarry
  refine or_congr ?_ (and_congr (by rw [Tm_cls hT]) (exists_congr fun e => ?_))
  · rw [(Tm_surj hT).exists]
    exact exists_congr fun w => and_congr (Tm_way hT hx i w) (Tm_seg hT)
  · have he : (fun j => T (x j)) ∘ e = fun j => T ((x ∘ e) j) := rfl
    rw [he, Tm_lab hT]
    exact and_congr_right fun h => Tm_sweep hT h _ p

private theorem Tm_safe {x : Config 4} (hx : Function.Injective x) {j : Fin 4}
    (h : PinSafe (fun j => T (x j)) j) : PinSafe x j := by
  intro p q hp hq
  obtain ⟨h1, h2, h3, h4⟩ := h (T p) (T q) ((Tm_held hT hx j p).2 hp) ((Tm_seg hT).2 hq)
  rw [Tm_upd] at h1 h2 h3 h4
  have hi : Function.Injective (Function.update x j q) := fun a b hab => h1 (by simp [hab])
  refine ⟨hi, by rwa [Tm_cls hT] at h2, (Tm_held hT hi j p).1 h3, fun i p' hij hp' => ?_⟩
  exact (Tm_held hT hi i p').1 (h4 i (T p') hij ((Tm_held hT hx i p').2 hp'))

end FrameMap

/-! ## The invariant in normal coordinates -/

theorem nf_perm {a b c e : ℝ} (h : PinNorm a b c e) {σ : Fin 4 ≃ Fin 4}
    (hs : SquareLabelling (pinNf a b c e ∘ σ)) : ∀ i, σ (i + 2) = σ i + 2 := by
  obtain ⟨m1, m2⟩ := cyc_centre_mid hs
  have hm := m1.symm.trans m2
  rw [target_comp (nf_strict h) hs, target_comp (nf_strict h) hs, target_comp (nf_strict h) hs,
    target_comp (nf_strict h) hs] at hm
  simp only [(pinNf_corners h.k0 h.lt.ne).2] at hm
  have h0 := congrArg (fun p : P => p 0) hm
  have h1 := congrArg (fun p : P => p 1) hm
  simp only [mid0, mid1] at h0 h1
  rcases perm24 σ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2, e3] at h0 h1 <;>
    simp only [nf0, nf1, nf2, nf3, pt0, pt1] at h0 h1 <;> first
    | (exfalso; revert h0; norm_num; done)
    | (exfalso; revert h1; norm_num; done)
    | (intro i; fin_cases i <;> simp [e0, e1, e2, e3])

private theorem held_nf {a b c e : ℝ} (h : PinNorm a b c e)
    (h4 : squareVocab.cls (pinNf a b c e) = 4) (i : Fin 4) (p : P) :
    PinHeld (pinNf a b c e) i p ↔
      (∃ w, PinwheelRule squareVocab (pinNf a b c e) i w ∧ p ∈ segment ℝ (pinNf a b c e i) w) ∨
        SweepCarry squareVocab (pinNf a b c e) i p := by
  unfold PinHeld PinCarry
  refine or_congr (exists_congr fun w => and_congr ⟨fun hw => ?_, fun hw => ?_⟩ Iff.rfl)
    ⟨fun ⟨_, σ, hs, hc⟩ => ?_, fun hc => ⟨h4, Equiv.refl _, nf_strict h, hc⟩⟩
  · rcases hw with ⟨h1, -⟩ | ⟨-, σ, hl, hr⟩
    · omega
    · rw [h4] at hl hr
      have ho := nf_perm h hl.1
      have h0 : σ 0 = 0 ∨ σ 0 = 2 := by
        have hd := hr.1
        simp only [Function.comp_apply] at hd
        have h2 : σ 2 = σ 0 + 2 := by simpa using ho 0
        have h3 : σ 3 = σ 1 + 2 := by simpa using ho 1
        have n1 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
        have n2 := σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
        rw [h2] at n2 hd
        rw [h3] at hd
        by_contra hcon
        have hc1 : (σ 0 = 1 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 2) := by
          revert n1 n2 hcon
          generalize σ 0 = u
          generalize σ 1 = v
          revert u v
          decide
        have d13 : dist (pinNf a b c e 0) (pinNf a b c e 2) < dist (pinNf a b c e 1)
            (pinNf a b c e 3) := nf_dist h
        obtain ⟨q1, q2⟩ := hc1
        rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rw [q1, q2] at hd
        · exact lt_asymm hd d13
        · rw [show (2 : Fin 4) + 2 = 0 by decide, dist_comm (pinNf a b c e 2)] at hd
          exact lt_asymm hd d13
        · rw [show (3 : Fin 4) + 2 = 1 by decide, dist_comm (pinNf a b c e 3)] at hd
          exact lt_asymm hd d13
        · rw [show (3 : Fin 4) + 2 = 1 by decide, show (2 : Fin 4) + 2 = 0 by decide,
            dist_comm (pinNf a b c e 3), dist_comm (pinNf a b c e 2)] at hd
          exact lt_asymm hd d13
      have := rule_comp (nf_strict h) hl.1 ho h0 hr
      simpa using this
  · refine Or.inr ⟨by omega, Equiv.refl _, ?_, ?_⟩
    · rw [h4]; exact nf_four h
    · rw [h4]; exact hw
  · have := sweep_comp (nf_strict h) hs (nf_perm h hs) hc
    simpa using this

/-! ## Reduction to normal coordinates -/

theorem frame_id (p q : ℝ) (h : 1 ^ 2 = p ^ 2 + q ^ 2) (s : Bool) (u v : ℝ) :
    (tFrame (pt 0 0) p q 1 one_pos h s).toLocal (pt u v) - pt 0 0 =
      pt (p * u + q * v) (sgn s * (-q * u + p * v)) := by
  obtain ⟨h0, h1⟩ := tf_coord (pt 0 0) p q 1 one_pos h s (pt u v)
  rw [← h] at h0 h1
  simp only [pt0, pt1] at h0 h1
  apply pt_ext
  · rw [PiLp.sub_apply, h0, pt0]; ring
  · rw [PiLp.sub_apply, h1, pt1]; ring

private theorem coords_exist {y : Config 4} (hy : SquareLabelling y) :
    ∃ (F : Frame) (o : P) (a b c e : ℝ), (fun j => F.toLocal (y j) - o) = pinNf a b c e ∧
      0 < 2 - e + b + a * (b + e) := by
  have hW := W_ne hy
  have hn := dot_self_pos hW
  obtain ⟨c1, c2, -⟩ := vt_dots hW
  have hA := a13_eq y
  have hA0 : sqDot (y 1) (W y) - sqDot (y 3) (W y) ≠ 0 := by rw [hA]; exact hy.2
  have hO := orient_frame (y 3) (y 0) (y 1) (W y)
  have hP : Pos y ↔ 0 < orient (y 3) (y 0) (y 1) := by unfold Pos; rw [cross_pos_eq]
  have hO0 : orient (y 3) (y 0) (y 1) ≠ 0 := by rw [← cross_pos_eq]; exact cf_hX hy
  obtain ⟨h, hh⟩ : ∃ h, h = (sqDot (y 1) (W y) - sqDot (y 3) (W y)) / 2 := ⟨_, rfl⟩
  have h0 : h ≠ 0 := by rw [hh]; exact div_ne_zero hA0 two_ne_zero
  obtain ⟨n, hnn⟩ : ∃ n, n = sqDot (W y) (W y) := ⟨_, rfl⟩
  rw [← hnn] at hn hO
  have hn0 := hn.ne'
  have hW2 : n = W y 0 * W y 0 + W y 1 * W y 1 := by rw [hnn, dot_eq]
  have hpq : (h * W y 0 / n) ^ 2 + (h * W y 1 / n) ^ 2 = h ^ 2 / n := by
    field_simp; rw [hW2]; ring
  have hr : 0 < h ^ 2 / n := by positivity
  -- coordinates in the frame
  have co : ∀ (s : Bool) (z : P), (tFrame (targetCentre y) (h * W y 0 / n) (h * W y 1 / n)
      (Real.sqrt (h ^ 2 / n)) (Real.sqrt_pos.2 hr)
        (by rw [Real.sq_sqrt hr.le, hpq]) s).toLocal z - pt 0 0 =
      pt ((sqDot z (W y) - sqDot (targetCentre y) (W y)) / h)
        (sgn s * (sqDot z (quarterTurn (W y)) -
          sqDot (targetCentre y) (quarterTurn (W y))) / h) := by
    intro s z
    obtain ⟨g0, g1⟩ := tf_coord (targetCentre y) (h * W y 0 / n) (h * W y 1 / n)
      (Real.sqrt (h ^ 2 / n)) (Real.sqrt_pos.2 hr) (by rw [Real.sq_sqrt hr.le, hpq]) s z
    apply pt_ext
    · rw [PiLp.sub_apply, g0, pt0, dot_eq, dot_eq, hpq]
      field_simp; ring
    · rw [PiLp.sub_apply, g1, pt1, dot_eq, dot_eq, qt0, qt1, hpq]
      field_simp; ring
  rw [c1, c2] at co
  have fin : ∀ s : Bool, sqDot (y 0) (quarterTurn (W y)) - sqDot (y 2) (quarterTurn (W y)) =
      -(sgn s) * (sqDot (y 1) (W y) - sqDot (y 3) (W y)) → sgn s * sgn s = 1 →
      0 < sgn s * (n * orient (y 3) (y 0) (y 1)) →
      ∃ (F : Frame) (o : P) (a b c e : ℝ), (fun j => F.toLocal (y j) - o) = pinNf a b c e ∧
        0 < 2 - e + b + a * (b + e) := by
    intro s r1 hss hpos
    rw [← hO] at hpos
    refine ⟨_, _, (sqDot (y 0) (W y) - (sqDot (y 1) (W y) + sqDot (y 3) (W y)) / 2) / h,
      sgn s * (sqDot (y 1) (quarterTurn (W y)) -
        (sqDot (y 0) (quarterTurn (W y)) + sqDot (y 2) (quarterTurn (W y))) / 2) / h,
      -((sqDot (y 2) (W y) - (sqDot (y 1) (W y) + sqDot (y 3) (W y)) / 2) / h),
      -(sgn s * (sqDot (y 3) (quarterTurn (W y)) -
        (sqDot (y 0) (quarterTurn (W y)) + sqDot (y 2) (quarterTurn (W y))) / 2) / h),
      funext fun j => (co s (y j)).trans ?_, ?_⟩
    · match j with
      | 0 =>
        refine (pt_inj.2 ⟨rfl, ?_⟩ : _ = pt _ (-1))
        rw [div_eq_iff h0, hh]
        linear_combination (sgn s / 2) * r1 - (sqDot (y 1) (W y) - sqDot (y 3) (W y)) / 2 * hss
      | 1 =>
        refine (pt_inj.2 ⟨?_, rfl⟩ : _ = pt 1 _)
        rw [div_eq_iff h0, hh]; ring
      | 2 =>
        refine (pt_inj.2 ⟨(neg_neg _).symm, ?_⟩ : _ = pt (- -_) 1)
        rw [div_eq_iff h0, hh]
        linear_combination (-sgn s / 2) * r1 + (sqDot (y 1) (W y) - sqDot (y 3) (W y)) / 2 * hss
      | 3 =>
        refine (pt_inj.2 ⟨?_, (neg_neg _).symm⟩ : _ = pt (-1) (- -_))
        rw [div_eq_iff h0, hh]; ring
    · have h2 : 0 < h ^ 2 := by positivity
      refine pos_of_mul_pos_left (lt_of_lt_of_eq hpos ?_) h2.le
      have e1 : sqDot (y 1) (W y) = 2 * h + sqDot (y 3) (W y) := by rw [hh]; ring
      have e2 : sqDot (y 0) (quarterTurn (W y)) =
          sqDot (y 2) (quarterTurn (W y)) - sgn s * (2 * h) := by
        rw [e1] at r1; linear_combination r1
      rw [e2, e1]
      field_simp
      linear_combination (8 * h ^ 2) * hss
  by_cases hp : Pos y
  · refine fin true ((rel_pos hp).1.trans (by simp [sgn])) (by simp [sgn]) ?_
    simpa [sgn] using mul_pos hn (hP.1 hp)
  · refine fin false ((rel_npos hp).1.trans (by simp [sgn])) (by simp [sgn]) ?_
    have : orient (y 3) (y 0) (y 1) < 0 := lt_of_le_of_ne (not_lt.1 (fun h => hp (hP.2 h))) hO0
    have := mul_neg_of_pos_of_neg hn this
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    linarith

theorem pin_reduce {Φ : Config 4 → Prop}
    (hp : ∀ (x : Config 4) (σ : Fin 4 ≃ Fin 4), Φ (x ∘ σ) → Φ x)
    (hf : ∀ (F : Frame) (o : P) (x : Config 4), Function.Injective x →
      Φ (fun j => F.toLocal (x j) - o) → Φ x)
    (hn : ∀ a b c e, PinNorm a b c e → ¬ PinBoth a b c e → Φ (pinNf a b c e))
    {x : Config 4} (hx : Function.Injective x) (h4 : squareVocab.cls x = 4) : Φ x := by
  have base : ∀ a b c e, PinNorm a b c e → squareVocab.cls (pinNf a b c e) = 4 →
      Φ (pinNf a b c e) := fun a b c e h h' => hn a b c e h ((cls_iff h).1 h')
  have pos : ∀ a b c e, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → 0 < 2 - e + b + a * (b + e) →
      0 < 2 - a + c + b * (a + c) → 0 < 2 - b + e + c * (b + e) →
      0 < 2 - c + a + e * (a + c) → a + c ≠ b + e → squareVocab.cls (pinNf a b c e) = 4 →
      Φ (pinNf a b c e) := by
    intro a b c e ha hb hc he k0 k1 k2 k3 hne h
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact base a b c e ⟨ha, hb, hc, he, k0, k1, k2, k3, hl⟩ h
    · have hN : PinNorm b c e a := ⟨hb, hc, he, ha, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
      have hq : (fun j => (tFrame (pt 0 0) 0 1 1 one_pos (by norm_num) true).toLocal
          ((pinNf a b c e ∘ pinRot) j) - pt 0 0) = pinNf b c e a := by
        funext j
        fin_cases j <;> refine (frame_id 0 1 (by norm_num) true _ _).trans ?_ <;>
          rw [pt_inj.2 ⟨?_, ?_⟩] <;> first | rfl | (simp [sgn])
      refine hp _ pinRot (hf (tFrame (pt 0 0) 0 1 1 one_pos (by norm_num) true) (pt 0 0) _
        ((nf_inj ha hb hc he).comp pinRot.injective) ?_)
      rw [hq]
      refine base b c e a hN ?_
      rw [← hq]
      exact (classOf_frame _ _ _).trans ((squareVocab_ok.cls_perm _ _).trans h)
  obtain ⟨σ, hσ⟩ : FitsClass 4 x := h4 ▸ fits_cls hx
  obtain ⟨F, o, a, b, c, e, hy, k0⟩ := coords_exist hσ.1
  have hσi := hx.comp σ.injective
  refine hp x σ (hf F o _ hσi ?_)
  have h4' : squareVocab.cls (pinNf a b c e) = 4 := by
    rw [← hy]; exact (classOf_frame _ _ _).trans ((squareVocab_ok.cls_perm _ _).trans h4)
  have hl : LabelledClass 4 (pinNf a b c e) := by rw [← hy]; exact (labelled_frame_4 F o _).2 hσ
  have hne : a + c ≠ b + e := by
    have := hl.1.2
    unfold DiagPerp at this
    rw [nf0, nf1, nf2, nf3, dotp] at this
    intro h
    exact this (by linarith)
  have hcyc : PosCyc (pinNf a b c e) := by
    rcases strictCycle_iff.1 hl.1.1 with h | h
    · exact h
    · have := h.2.2.2
      rw [nf0, nf1, nf3, orp] at this
      linarith
  obtain ⟨o1, o2, o3, -⟩ := hcyc
  rw [nf0, nf1, nf2, orp] at o1
  rw [nf1, nf2, nf3, orp] at o2
  rw [nf0, nf2, nf3, orp] at o3
  obtain ⟨s0, s1, s2, s3⟩ := nf_sd k0 hne
  have hs := hl.2
  unfold Concordant at hs
  have p01 := hs 0 1
  have p02 := hs 0 2
  have p03 := hs 0 3
  have p12 := hs 1 2
  have p13 := hs 1 3
  have p23 := hs 2 3
  rw [s0, s1, neg_mul_neg] at p01
  rw [s0, s2, neg_mul_neg] at p02
  rw [s0, s3, neg_mul_neg] at p03
  rw [s1, s2, neg_mul_neg] at p12
  rw [s1, s3, neg_mul_neg] at p13
  rw [s2, s3, neg_mul_neg] at p23
  rw [hy]
  have hsign : (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ e ≤ 0) := by
    have neg : ∀ u v : ℝ, u < 0 → 0 ≤ u * v → v ≤ 0 := fun u v hu h => by
      by_contra h'
      exact absurd h (not_le.2 (mul_neg_of_neg_of_pos hu (not_le.1 h')))
    rcases lt_or_ge a 0 with h | h
    · exact Or.inr ⟨h.le, neg a b h p01, neg a c h p02, neg a e h p03⟩
    rcases lt_or_ge b 0 with h' | h'
    · exact Or.inr ⟨neg b a h' (by linarith), h'.le, neg b c h' p12, neg b e h' p13⟩
    rcases lt_or_ge c 0 with h'' | h''
    · exact Or.inr ⟨neg c a h'' (by linarith), neg c b h'' (by linarith), h''.le, neg c e h'' p23⟩
    rcases lt_or_ge e 0 with h3 | h3
    · exact Or.inr ⟨neg e a h3 (by linarith), neg e b h3 (by linarith), neg e c h3 (by linarith),
        h3.le⟩
    · exact Or.inl ⟨h, h', h'', h3⟩
  rcases hsign with ⟨ha, hb, hc, he⟩ | ⟨ha, hb, hc, he⟩
  · exact pos a b c e ha hb hc he k0 (by linarith) (by linarith) (by linarith) hne h4'
  · have hq : (fun j => (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) false).toLocal
        ((pinNf a b c e ∘ pinR13) j) - pt 0 0) = pinNf (-a) (-e) (-c) (-b) := by
      funext j
      fin_cases j <;> refine (frame_id (-1) 0 (by norm_num) false _ _).trans ?_ <;>
        rw [pt_inj.2 ⟨?_, ?_⟩] <;> first | rfl | (simp [sgn])
    have hi : Function.Injective (pinNf a b c e) := by
      rw [← hy]; intro u v h
      exact hσi (cf_inj F o h)
    refine hp _ pinR13 (hf (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) false)
      (pt 0 0) _ (hi.comp pinR13.injective) ?_)
    rw [hq]
    refine pos _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (fun h => hne (by linarith)) ?_
    rw [← hq]
    exact (classOf_frame _ _ _).trans ((squareVocab_ok.cls_perm _ _).trans h4')

/-- The half turn that exchanges the two robots of each diagonal. -/
private theorem held_sym {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (i : Fin 4) (u v : ℝ) :
    PinHeld (pinNf a b c e) i (pt u v) ↔ PinHeld (pinNf c e a b) (i + 2) (pt (-u) (-v)) := by
  have hq : (fun j => (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal
      (pinNf a b c e j) - pt 0 0) = pinNf c e a b ∘ Equiv.addRight (2 : Fin 4) := by
    funext j
    fin_cases j <;> refine (frame_id (-1) 0 (by norm_num) true _ _).trans ?_ <;>
      refine (pt_inj.2 ⟨?_, ?_⟩ : _ = pt _ _) <;> simp [sgn]
  rw [← Tm_held (fun _ => rfl) (nf_inj ha hb hc he) i (pt u v)
    (F := tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true) (o := pt 0 0), hq,
    held_perm_iff, frame_id]
  have : pt (-1 * u + 0 * v) (sgn true * (-0 * u + -1 * v)) = pt (-u) (-v) :=
    pt_inj.2 ⟨by ring, by simp [sgn]⟩
  rw [this]
  rfl

/-! ## First points and existence of waypoints -/

theorem first_in {S : Set P} (hS : IsClosed S) (z d : P) :
    ∃ w, FirstIn (fun q => q ∈ S) z d w := by
  have hc : Continuous (AffineMap.lineMap z d : ℝ → P) := AffineMap.lineMap_continuous
  have hseg : ∀ q, q ∈ segment ℝ z d ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap z d t = q := by
    intro q
    rw [segment_eq_image_lineMap]; rfl
  rcases (Set.Icc (0 : ℝ) 1 ∩ AffineMap.lineMap z d ⁻¹' S).eq_empty_or_nonempty with h0 | h0
  · refine ⟨d, right_mem_segment ℝ _ _, fun q hq _ hqS => ?_, Or.inl rfl⟩
    obtain ⟨t, ht, rfl⟩ := (hseg q).1 hq
    exact (h0 ▸ (⟨ht, hqS⟩ : t ∈ Set.Icc (0 : ℝ) 1 ∩ AffineMap.lineMap z d ⁻¹' S) : t ∈ (∅ : Set ℝ))
  · obtain ⟨t, ⟨ht, htS⟩, hmin⟩ :=
      (isCompact_Icc.inter_right (hS.preimage hc)).exists_isLeast h0
    refine ⟨AffineMap.lineMap z d t, (hseg _).2 ⟨t, ht, rfl⟩, fun q hq hne hqS => hne ?_,
      Or.inr htS⟩
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    have he : AffineMap.lineMap z (AffineMap.lineMap z d t : P) u =
        (AffineMap.lineMap z d (u * t) : P) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, smul_smul]
    rw [he] at hqS ⊢
    have h1 := hmin ⟨⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩, hqS⟩
    rw [le_antisymm (mul_le_of_le_one_left ht.1 hu.2) h1]

theorem seg_antisymm {z p w : P} (h : p ∈ segment ℝ z w) (h' : w ∈ segment ℝ z p) :
    p = w := by
  have h1 := dist_add_dist_of_mem_segment h
  have h2 := dist_add_dist_of_mem_segment h'
  rw [dist_comm w p] at h2
  exact dist_eq_zero.1 (by linarith [dist_nonneg (x := p) (y := w)])

private theorem seg_sub {z w d q : P} (hw : w ∈ segment ℝ z d) (hq : q ∈ segment ℝ z w) :
    q ∈ segment ℝ z d :=
  (convex_segment z d).segment_subset (left_mem_segment ℝ _ _) hw hq

private theorem first_change {S : Set P} (hS : IsClosed S) {y : Config 4} {i : Fin 4} {d : P}
    (h : ∀ q ∈ segment ℝ (y i) d, q ≠ d →
      (q ∈ S ↔ squareVocab.cls (Function.update y i q) ≠ squareVocab.cls y)) :
    ∃ w, FirstChange squareVocab y i d w ∧ (w = d ∨ w ∈ S) ∧
      ∀ q ∈ segment ℝ (y i) w, q ≠ w → q ∉ S := by
  obtain ⟨w, hw, h1, h2⟩ := first_in hS (y i) d
  refine ⟨w, ⟨hw, fun q hq hne => ?_, ?_⟩, h2, h1⟩
  · by_contra hc
    refine h1 q hq hne ((h q (seg_sub hw hq) ?_).2 hc)
    rintro rfl
    exact hne (seg_antisymm hq hw)
  · by_cases hd : w = d
    · exact Or.inl hd
    · exact Or.inr ((h w hw hd).1 (h2.resolve_left hd))

private theorem way_of_one {x : Config 4} (hx : Function.Injective x)
    (h1 : squareVocab.cls x = 1) (i : Fin 4) : ∃ w, Way squareVocab x i w := by
  obtain ⟨e, d, he, hd⟩ := paper_plan_exists hx
  have h1' : classOf x = 1 := h1
  refine ⟨d (e.symm i), Or.inl ⟨h1, e, d, he, hd, ?_⟩⟩
  rw [h1']; simp

private theorem way_of_rule {x : Config 4} {k : ℕ} (hk : squareVocab.cls x = k) (h1 : k ≠ 1)
    (e : Fin 4 ≃ Fin 4) (hl : LabelledClass k (x ∘ e)) {i : Fin 4} {w : P}
    (hr : LabelledRule squareVocab k (x ∘ e) (e.symm i) w) : Way squareVocab x i w := by
  subst hk
  exact Or.inr ⟨h1, e, hl, hr⟩

/-- A Thin Hexagon formed by a Pinwheel has a waypoint for every robot. -/
private theorem way_of_two {a b c e : ℝ} (h : PinNorm a b c e) (hb : PinBoth a b c e)
    (i : Fin 4) : ∃ w, Way squareVocab (pinNf a b c e) i w := by
  have ho := nf_opp h
  obtain ⟨τ, t0, t1, t2, t3, ht⟩ := fits_two hb ho
  have inner : ∀ l r z u : P, orient l r z * orient l r u < 0 →
      ∃ w, InnerWay squareVocab l r z u w := by
    intro l r z u hzu
    by_cases hc : u = havenOf squareVocab l r u ∨ HavenFirst squareVocab l r z u
    · have hS : IsClosed {q : P | foot l r q = foot l r u} := by
        refine isClosed_eq ?_ continuous_const
        unfold foot
        exact (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
      obtain ⟨w, hw⟩ := first_in hS z (havenOf squareVocab l r z)
      exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inl ⟨hzu, Or.inl ⟨hc, hw⟩⟩)))⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inr (Or.inl ⟨hzu, Or.inr ⟨hc, rfl⟩⟩)))⟩
  have key : ∃ w, ThinRule squareVocab (pinNf a b c e ∘ τ) (τ.symm i) w := by
    obtain ⟨k, rfl⟩ := τ.surjective i
    rw [Equiv.symm_apply_apply]
    unfold ThinRule
    simp only [Function.comp_apply, t0, t1, t2, t3]
    match k with
    | 0 => exact ⟨_, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    | 1 => exact ⟨_, Or.inl ⟨Or.inr rfl, rfl⟩⟩
    | 2 =>
      obtain ⟨w, hw⟩ := inner _ _ _ _ ho
      exact ⟨w, Or.inr (Or.inl ⟨rfl, hw⟩)⟩
    | 3 =>
      obtain ⟨w, hw⟩ := inner _ _ _ _ (by rw [mul_comm]; exact ho)
      exact ⟨w, Or.inr (Or.inr ⟨rfl, hw⟩)⟩
  obtain ⟨w, hw⟩ := key
  exact ⟨w, way_of_rule (cls_two h hb) (by norm_num) τ ht hw⟩

/-! ### Non-Convex configurations -/

private theorem tri_iff {a b c q : P} :
    (∃ p ∈ segment ℝ b c, q ∈ segment ℝ a p) ↔ q ∈ convexHull ℝ {a, b, c} := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  simp

private theorem meet_closed {f g u v : P → P} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {q : P | ∃ c ∈ segment ℝ (f q) (g q), c ∈ segment ℝ (u q) (v q)} := by
  have hK : IsClosed {z : (unitInterval × unitInterval) × P |
      f z.2 + (z.1.1 : ℝ) • (g z.2 - f z.2) = u z.2 + (z.1.2 : ℝ) • (v z.2 - u z.2)} := by
    refine isClosed_eq ?_ ?_ <;> fun_prop
  have := isClosedMap_snd_of_compactSpace _ hK
  convert this using 1
  ext q
  simp only [Set.mem_ofPred_eq, segment_eq_image', Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨c, ⟨s, hs, rfl⟩, t, ht, h⟩
    exact ⟨⟨s, hs⟩, ⟨t, ht⟩, q, h.symm, rfl⟩
  · rintro ⟨s, t, q', h, rfl⟩
    exact ⟨_, ⟨s, s.2, rfl⟩, t, t.2, h.symm⟩

theorem thin_closed {f g u : P → P} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) : IsClosed {q : P | InThin (f q) (g q) (u q)} := by
  have c0 : ∀ j : Fin 2, Continuous fun q => f q j := fun j => by fun_prop
  have c1 : ∀ j : Fin 2, Continuous fun q => g q j := fun j => by fun_prop
  have c2 : ∀ j : Fin 2, Continuous fun q => u q j := fun j => by fun_prop
  unfold InThin
  simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, Set.ofPred_and]
  refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
    ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)))) <;> fun_prop

/-- The altitude from the largest angle of a triangle has its foot inside the opposite edge. -/
private theorem altitude_exists {y : Config 4} (h : orient (y 0) (y 1) (y 2) ≠ 0) :
    ∃ p, AltitudeFoot y p := by
  have key : ∀ m n k : Fin 4, m ≠ n → k ≠ m → k ≠ n → m ≠ 3 → n ≠ 3 → k ≠ 3 → y m ≠ y n →
      y k ≠ y m → y k ≠ y n → sqDot (y k - y m) (y k - y m) ≤ sqDot (y n - y m) (y n - y m) →
      sqDot (y k - y n) (y k - y n) ≤ sqDot (y n - y m) (y n - y m) → ∃ p, AltitudeFoot y p := by
    intro m n k h1 h2 h3 h4 h5 h6 d1 d2 d3 l1 l2
    have p1 := dot_self_pos (sub_ne_zero.2 d1.symm)
    have p2 := dot_self_pos (sub_ne_zero.2 d2)
    have p3 := dot_self_pos (sub_ne_zero.2 d3)
    simp only [dot_eq, PiLp.sub_apply] at l1 l2 p1 p2 p3
    set D := (y n 0 - y m 0) * (y n 0 - y m 0) + (y n 1 - y m 1) * (y n 1 - y m 1) with hD
    set N := (y k 0 - y m 0) * (y n 0 - y m 0) + (y k 1 - y m 1) * (y n 1 - y m 1) with hN
    refine ⟨y m + (N / D) • (y n - y m), m, n, k, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · rw [openSegment_eq_image']
      refine ⟨N / D, ⟨div_pos (by nlinarith) p1, (div_lt_one p1).2 (by nlinarith)⟩, rfl⟩
    · simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : N / D * D = N := div_mul_cancel₀ _ p1.ne'
      linear_combination -this
  have n01 : y 0 ≠ y 1 := fun h' => h (by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, h']; ring)
  have n02 : y 0 ≠ y 2 := fun h' => h (by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, h']; ring)
  have n12 : y 1 ≠ y 2 := fun h' => h (by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, h']; ring)
  have sy : ∀ i j : Fin 4, sqDot (y i - y j) (y i - y j) = sqDot (y j - y i) (y j - y i) := by
    intro i j; simp only [dot_eq, PiLp.sub_apply]; ring
  rcases le_total (sqDot (y 1 - y 0) (y 1 - y 0)) (sqDot (y 2 - y 0) (y 2 - y 0)) with a1 | a1
  · rcases le_total (sqDot (y 2 - y 1) (y 2 - y 1)) (sqDot (y 2 - y 0) (y 2 - y 0)) with a2 | a2
    · exact key 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n02 n01.symm n12 a1 (by rw [sy 1 2]; exact a2)
    · exact key 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n12 n01 n02 (by rw [sy 0 1]; exact a1.trans a2) (by rw [sy 0 2]; exact a2)
  · rcases le_total (sqDot (y 2 - y 1) (y 2 - y 1)) (sqDot (y 1 - y 0) (y 1 - y 0)) with a2 | a2
    · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n01 n02.symm n12.symm a1 a2
    · exact key 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        n12 n01 n02 (by rw [sy 0 1]; exact a2) (by rw [sy 0 2]; exact a1.trans a2)

private theorem altitude_nearest {y : Config 4} (h : orient (y 0) (y 1) (y 2) ≠ 0) :
    ∃ p, AltitudeFoot y p ∧ ∀ p', AltitudeFoot y p' → dist (y 3) p ≤ dist (y 3) p' := by
  have hf : {p | AltitudeFoot y p}.Finite := by
    refine (Set.finite_range fun t : Fin 4 × Fin 4 × Fin 4 => y t.1 +
      (sqDot (y t.2.2 - y t.1) (y t.2.1 - y t.1) / sqDot (y t.2.1 - y t.1) (y t.2.1 - y t.1)) •
        (y t.2.1 - y t.1)).subset ?_
    rintro p ⟨m, n, k, -, -, -, -, -, -, hp, hd⟩
    refine ⟨(m, n, k), ?_⟩
    rw [openSegment_eq_image'] at hp
    obtain ⟨t, -, rfl⟩ := hp
    dsimp only at hd ⊢
    by_cases h0 : y n - y m = 0
    · rw [h0]; simp
    · have hD := (dot_self_pos h0).ne'
      congr 2
      rw [div_eq_iff hD]
      simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hd ⊢
      linear_combination hd
  obtain ⟨p, hp, hm⟩ := Set.exists_min_image _ (fun p => dist (y 3) p) hf (altitude_exists h)
  exact ⟨p, hp, hm⟩

/-- Inside its triangle a robot changes the class only on a closed set. -/
private theorem way_of_three {x : Config 4} (h3 : squareVocab.cls x = 3) (hx : FitsClass 3 x)
    (i : Fin 4) : ∃ w, Way squareVocab x i w := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨k, rfl⟩ := e.surjective i
  suffices h : ∃ w, NonConvexRule squareVocab (x ∘ e) k w by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, way_of_rule h3 (by norm_num) e he (by rw [Equiv.symm_apply_apply]; exact hw)⟩
  by_cases hk : k = 3
  swap
  · exact ⟨_, Or.inl ⟨hk, rfl⟩⟩
  subst hk
  have hy3 : squareVocab.cls (x ∘ e) = 3 := (squareVocab_ok.cls_perm x e).trans h3
  generalize x ∘ e = y at he hy3
  obtain ⟨ho, hin⟩ := he
  obtain ⟨p, hp, hmin⟩ := altitude_nearest ho
  have hup : Continuous fun q : P => Function.update y 3 q :=
    continuous_const.update 3 continuous_id
  have hc : ∀ j, Continuous fun q : P => Function.update y 3 q j := fun j =>
    (continuous_apply j).comp hup
  let S : Set P := (⋃ σ : Fin 4 ≃ Fin 4, {q | LabelledClass 1 (Function.update y 3 q ∘ σ)}) ∪
    ⋃ σ : Fin 4 ≃ Fin 4, {q | InThin (Function.update y 3 q (σ 0)) (Function.update y 3 q (σ 1))
      (Function.update y 3 q (σ 2)) ∧ InThin (Function.update y 3 q (σ 0))
        (Function.update y 3 q (σ 1)) (Function.update y 3 q (σ 3))}
  have hS : IsClosed S := by
    refine (isClosed_iUnion_of_finite fun σ => ?_).union (isClosed_iUnion_of_finite fun σ => ?_)
    · refine IsClosed.inter (s₁ := {q | DiagPerp (Function.update y 3 q ∘ σ)}) ?_
        (meet_closed (hc _) (hc _) (hc _) (hc _))
      exact isClosed_eq (((hc _).sub (hc _)).inner ((hc _).sub (hc _))) continuous_const
    · exact (thin_closed (hc _) (hc _) (hc _)).inter (thin_closed (hc _) (hc _) (hc _))
  have htri : ∀ q ∈ segment ℝ (y 3) p, q ∈ convexHull ℝ {y 0, y 1, y 2} := by
    have hy : y 3 ∈ convexHull ℝ {y 0, y 1, y 2} := tri_iff.1 hin
    have hpm : p ∈ convexHull ℝ {y 0, y 1, y 2} := by
      obtain ⟨m, n, k, -, -, -, hm, hn, -, hs, -⟩ := hp
      have mem : ∀ j : Fin 4, j ≠ 3 → y j ∈ convexHull ℝ {y 0, y 1, y 2} := by
        intro j hj
        refine subset_convexHull ℝ _ ?_
        match j, hj with
        | 0, _ => simp
        | 1, _ => simp
        | 2, _ => simp
        | 3, h => exact absurd rfl h
      exact (convex_convexHull ℝ _).segment_subset (mem m hm) (mem n hn)
        (openSegment_subset_segment ℝ _ _ hs)
    exact fun q hq => (convex_convexHull ℝ _).segment_subset hy hpm hq
  have hcls : ∀ q ∈ segment ℝ (y 3) p, (q ∈ S ↔
      squareVocab.cls (Function.update y 3 q) ≠ squareVocab.cls y) := by
    intro q hq
    rw [hy3]
    have f3 : FitsClass 3 (Function.update y 3 q) := by
      refine ⟨Equiv.refl _, ?_, ?_⟩
      · simpa using ho
      · simpa using tri_iff.2 (htri q hq)
    have l3 := cls_le f3
    obtain ⟨g1, -, gf⟩ := classOf_spec (Or.inr (Or.inr (Or.inl f3)))
    change 1 ≤ squareVocab.cls (Function.update y 3 q) at g1
    change FitsClass (squareVocab.cls (Function.update y 3 q)) _ at gf
    constructor
    · rintro (h | h)
      · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h
        have : squareVocab.cls (Function.update y 3 q) ≤ 1 := cls_le ⟨σ, hσ⟩
        omega
      · obtain ⟨σ, hσ, hσ'⟩ := Set.mem_iUnion.1 h
        set u := Function.update y 3 q with hu
        have hu0 : orient (u 0) (u 1) (u 2) ≠ 0 := by simpa [hu] using ho
        by_cases hb : ∃ nearA side : Bool, u (σ 2) = beacon (u (σ 0)) (u (σ 1)) nearA side ∧
            u (σ 3) = beacon (u (σ 0)) (u (σ 1)) (!nearA) side
        · exfalso
          obtain ⟨n, s, b2, b3⟩ := hb
          by_cases hab : u (σ 0) = u (σ 1)
          · have hz : ∀ n s, beacon (u (σ 0)) (u (σ 1)) n s = u (σ 0) := by
              intro n s
              unfold beacon
              rw [← hab, sub_self]
              have : quarterTurn (0 : P) = 0 := by
                apply P_ext <;> simp [qt0, qt1]
              cases n <;> simp [this]
            rw [hz] at b2 b3
            have hall : ∀ j, u j = u (σ 0) := by
              intro j
              obtain ⟨m, rfl⟩ := σ.surjective j
              match m with
              | 0 => rfl
              | 1 => exact hab.symm
              | 2 => exact b2
              | 3 => exact b3
            apply hu0
            rw [hall 0, hall 1, hall 2]
            simp [orient, sqCross]
          · have h5 := thin_exit_class (u (σ 0)) (u (σ 1)) hab s
            have hc5 : squareVocab.cls u = 5 := by
              cases n
              · rw [← squareVocab_ok.cls_perm u ((Equiv.swap 2 3).trans σ), ← h5]
                refine congrArg classOf (funext fun j => ?_)
                match j with
                | 0 => rfl
                | 1 => rfl
                | 2 => exact b3
                | 3 => exact b2
              · rw [← squareVocab_ok.cls_perm u σ, ← h5]
                refine congrArg classOf (funext fun j => ?_)
                match j with
                | 0 => rfl
                | 1 => rfl
                | 2 => exact b2
                | 3 => exact b3
            omega
        · have : squareVocab.cls u ≤ 2 := cls_le ⟨σ, hσ, hσ', hb⟩
          omega
    · intro hne
      have h12 : squareVocab.cls (Function.update y 3 q) = 1 ∨
          squareVocab.cls (Function.update y 3 q) = 2 := by omega
      rcases h12 with h | h <;> rw [h] at gf <;> obtain ⟨σ, hσ⟩ := gf
      · exact Or.inl (Set.mem_iUnion.2 ⟨σ, hσ⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨σ, hσ.1, hσ.2.1⟩)
  obtain ⟨w, hw, -⟩ := first_change hS fun q hq _ => hcls q hq
  exact ⟨w, Or.inr ⟨rfl, p, hp, hmin, hw⟩⟩

/-- Below class `4` every robot has a waypoint if a Thin Hexagon only arises from a Pinwheel. -/
private theorem way_of_low {x : Config 4} (hx : Function.Injective x)
    (hl : squareVocab.cls x ≤ 3) (h2 : squareVocab.cls x ≠ 2) (i : Fin 4) :
    ∃ w, Way squareVocab x i w := by
  have h1 : 1 ≤ squareVocab.cls x := (classOf_valid hx).1
  have hf := fits_cls hx
  have : squareVocab.cls x = 1 ∨ squareVocab.cls x = 3 := by omega
  rcases this with h | h
  · exact way_of_one hx h i
  · exact way_of_three h (h ▸ hf) i

/-! ## The reservations of class 4 as inequalities -/

/-- Robot `0` at signed distance `a` may have the signed distance `t` booked. The cases: no move,
robot `0` blocked, robot `0` hindered, and the common move of the robots `0` and `2`. -/
def PinMoveA (a b c e t : ℝ) : Prop :=
  t = a ∨
  (2 ≤ e - b ∧ e - b - 2 ≤ t * (b + e) ∧ ∀ τ, t < τ → τ ≤ a → ¬ PinBoth τ b c e) ∨
  (|b - e| < 2 ∧ 2 ≤ c * (1 - e) ∧ c * (1 - e) - 2 ≤ t * (1 + e) ∧
    ∀ τ, t < τ → τ ≤ a → ¬ PinBoth τ b c e) ∨
  (|b - e| < 2 ∧ c * (1 - e) < 2 ∧ a * (1 - b) < 2 ∧
    ((∀ τ, t < τ → τ ≤ a → ¬ PinHex τ b e) ∨ PinHex a b e ∧ c = 0))

/-- The signed distance at which robot `3` stops halfway when robot `1` is at distance `b`. -/
noncomputable def pinStop (b e : ℝ) : ℝ := by
  classical
  exact if 2 < b then (e + b - 2) / 2 else 0

/-- Robot `3` at signed distance `e` may have the signed distance `t` booked. The cases: no move,
a move of the current itinerary, and a carried move. -/
def PinMoveB (a b c e t : ℝ) : Prop :=
  t = e ∨ (a = 0 ∧ c = 0) ∧
    ((¬ PinHex 0 e b ∧ pinStop b e ≤ t ∧ ∀ τ, t < τ → τ ≤ e → ¬ PinBoth 0 b 0 τ) ∨
      ∀ r τ, 0 ≤ r → r ≤ b → t ≤ τ → τ ≤ e → PinClear r τ)

/-- A configuration of a class below `4` in which every robot has a waypoint. -/
def PinLow (x : Config 4) : Prop := squareVocab.cls x ≤ 3 ∧ squareVocab.cls x ≠ 2

theorem hex_convex {s t u b e : ℝ} (h1 : PinHex s b e) (h2 : PinHex u b e) (hs : s ≤ t)
    (hu : t ≤ u) : PinHex t b e := by
  rcases eq_or_lt_of_le (hs.trans hu) with h | h
  · obtain rfl : t = s := le_antisymm (h ▸ hu) hs
    exact h1
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  have hc : 0 < thinCos := lt_trans (by norm_num) cs_bounds.1
  obtain ⟨k, hk0, hk1, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ 0 ≤ 1 - k ∧ t = (1 - k) * s + k * u := by
    refine ⟨(t - s) / (u - s), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · field_simp [(sub_pos.2 h).ne']; ring
  have habs : |2 - e + b + ((1 - k) * s + k * u) * (b + e)| ≤
      (1 - k) * |2 - e + b + s * (b + e)| + k * |2 - e + b + u * (b + e)| := by
    have : 2 - e + b + ((1 - k) * s + k * u) * (b + e) =
        (1 - k) * (2 - e + b + s * (b + e)) + k * (2 - e + b + u * (b + e)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg hk1]
  have m1 := mul_le_mul_of_nonneg_left habs hc.le
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left a1 hk1, mul_le_mul_of_nonneg_left b1 hk0]
  · linarith [mul_le_mul_of_nonneg_left a2 hk1, mul_le_mul_of_nonneg_left b2 hk0]
  · linarith [mul_le_mul_of_nonneg_left a3 hk1, mul_le_mul_of_nonneg_left b3 hk0]

/-- Near an interior point of the main diagonal the guideline is in the hexagon. -/
private theorem hex_open {s b e : ℝ} (h0 : 2 - e + b + s * (b + e) = 0)
    (h1 : 0 < 2 - 2 * s + (b + e) * (1 + b)) (h2 : 0 < 2 + 2 * s + (b + e) * (e - 1))
    {u : ℝ} (hu : s < u) : ∃ t, s < t ∧ t ≤ u ∧ PinHex t b e := by
  have hs : 0 < thinSin := lt_trans (by norm_num) ts_lower
  have ev : ∀ᶠ t in nhdsWithin s (Set.Ioi s), PinHex t b e := by
    have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f s < g s →
        ∀ᶠ t in nhdsWithin s (Set.Ioi s), f t ≤ g t := fun f g hf hg h =>
      ((hf.continuousAt.eventually_lt hg.continuousAt h).mono fun _ h => h.le).filter_mono
        nhdsWithin_le_nhds
    refine (key _ _ ?_ ?_ ?_).and ((key _ _ ?_ ?_ ?_).and (key _ _ ?_ ?_ ?_))
    all_goals first | fun_prop | skip
    · rw [h0, abs_zero]; positivity
    · rw [h0, abs_zero, mul_zero]; positivity
    · rw [h0, abs_zero, mul_zero]; positivity
  obtain ⟨t, ht, h1, h2⟩ := (ev.and (Ioc_mem_nhdsGT hu)).exists
  exact ⟨t, h1, h2, ht⟩

private theorem not_two {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (k0 : 0 ≤ 2 - e + b + a * (b + e)) (k2 : 0 ≤ 2 - b + e + c * (b + e))
    (hlt : a + c < b + e) (hn : ¬ PinBoth a b c e) : squareVocab.cls (pinNf a b c e) ≠ 2 := by
  intro h
  obtain ⟨σ, h2, h3, -⟩ : FitsClass 2 (pinNf a b c e) := h ▸ fits_cls (nf_inj ha hb hc he)
  exact hn (thin_only ha hb hc he k0 k2 hlt σ h2 h3)

/-- Robot `0` reaches the diagonal of `1` and `3`. -/
private theorem low_blocked {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (k0 : 2 - e + b + a * (b + e) = 0) (k2 : 0 < 2 - b + e + c * (b + e))
    (hlt : a + c < b + e) (hn : ¬ PinBoth a b c e) : PinLow (pinNf a b c e) := by
  refine ⟨cls_between (l := 1) (m := 0) (r := 3) (k := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_, not_two ha hb hc he k0.ge k2.le hlt hn⟩
  · have hp : 0 < b + e := by linarith
    have h1 : a < 1 := by nlinarith
    rw [segment_eq_image']
    refine ⟨(1 - a) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [nf0, nf1, nf3]
    refine pt_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
      linarith
  · rw [nf1, nf2, nf3, orp]
    intro h
    linarith

/-- Robot `3` lies between the robots `0` and `2`. -/
private theorem low_hindered {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (k0 : 0 < 2 - e + b + a * (b + e)) (k2 : 0 < 2 - b + e + c * (b + e))
    (k3 : 2 - c + a + e * (a + c) = 0)
    (hlt : a + c < b + e) (hn : ¬ PinBoth a b c e) : PinLow (pinNf a b c e) := by
  refine ⟨cls_between (l := 0) (m := 3) (r := 2) (k := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_, not_two ha hb hc he k0.le k2.le hlt hn⟩
  · have hp : 0 < a + c := by nlinarith
    have h1 : e < 1 := by nlinarith
    rw [segment_eq_image']
    refine ⟨(1 - e) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [nf0, nf2, nf3]
    refine pt_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
      linarith
  · rw [nf0, nf1, nf2, orp]
    intro h
    linarith

private theorem abs_two {b e : ℝ} : |b - e| < 2 ↔ e - b < 2 ∧ b - e < 2 := by
  rw [abs_lt]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The moves of robot `0` keep all reservations. -/
theorem keepA {a b c e t s : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (hm : PinMoveA a b c e t) (ht : 0 ≤ t) (hts : t ≤ s) (hsa : s < a) :
    (PinNorm s b c e ∧ ¬ PinBoth s b c e ∧ PinMoveA s b c e t ∧
      ∀ u ≤ c, PinMoveA c e a b u → PinMoveA c e s b u) ∨
    (t = s ∧ (∀ u ≤ c, PinMoveA c e a b u → u = c) ∧
      (PinNorm s b c e ∨ PinLow (pinNf s b c e))) := by
  obtain ⟨a0, b0, c0, e0, k0, k1, k2, k3, lt⟩ := h
  have s0 : 0 ≤ s := ht.trans hts
  have bc : 0 ≤ b * c := mul_nonneg b0 c0
  have k1' : 0 < 2 - s + c + b * (s + c) := by
    rcases le_total b 1 with hb | hb
    · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hsa.le)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hb) s0]
  have be : 0 < b + e := by linarith
  have restr : ∀ {Q : ℝ → Prop}, (∀ τ, t < τ → τ ≤ a → Q τ) → ∀ τ, t < τ → τ ≤ s → Q τ :=
    fun h τ h1 h2 => h τ h1 (h2.trans hsa.le)
  rcases hm with rfl | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3, m4⟩
  · linarith
  · have hts' : t * (b + e) ≤ s * (b + e) := mul_le_mul_of_nonneg_right hts be.le
    have he1 : 0 ≤ (e - 1) * (s + c) := mul_nonneg (by linarith) (by linarith)
    have hu : ∀ u ≤ c, PinMoveA c e a b u → u = c := by
      rintro u - (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · linarith
      · linarith [(abs_two.1 h).2]
      · linarith [(abs_two.1 h).2]
    have k3' : 0 < 2 - c + s + e * (s + c) := by nlinarith
    rcases eq_or_lt_of_le (m2.trans hts') with hk | hk
    · have hts2 : t = s := by
        have : t * (b + e) = s * (b + e) := by linarith
        exact mul_right_cancel₀ be.ne' this
      refine Or.inr ⟨hts2, hu, Or.inr (low_blocked s0 b0 c0 e0 (by linarith) k2 (by linarith) ?_)⟩
      rintro ⟨-, hB⟩
      have s1 : s < 1 := by nlinarith
      obtain ⟨τ, t1, t2, t3⟩ := hex_open (s := s) (b := b) (e := e) (by linarith)
        (by nlinarith [mul_nonneg be.le b0]) (by
          have := mul_nonneg be.le (show 0 ≤ e - 1 by linarith)
          linarith) hsa
      exact m3 τ (hts2 ▸ t1) t2 ⟨t3, hB⟩
    · have hN : PinNorm s b c e := ⟨s0, b0, c0, e0, by linarith, k1', k2, k3', by linarith⟩
      by_cases hB : PinBoth s b c e
      · refine Or.inr ⟨?_, hu, Or.inl hN⟩
        by_contra hne
        exact m3 s (lt_of_le_of_ne hts hne) hsa.le hB
      · exact Or.inl ⟨hN, hB, Or.inr (Or.inl ⟨m1, m2, restr m3⟩),
          fun u h1 h2 => Or.inl (hu u h1 h2)⟩
  · obtain ⟨d1, d2⟩ := abs_two.1 m1
    have hts' : t * (1 + e) ≤ s * (1 + e) := mul_le_mul_of_nonneg_right hts (by linarith)
    have e1 : e < 1 := by
      by_contra h
      nlinarith [mul_nonneg c0 (sub_nonneg.2 (not_lt.1 h))]
    have c2 : 2 ≤ c := by nlinarith [mul_nonneg c0 e0]
    have k0' : 0 < 2 - e + b + s * (b + e) := by nlinarith [mul_nonneg s0 be.le]
    have hu : ∀ u ≤ c, PinMoveA c e a b u → u = c := by
      rintro u - (h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩)
      · exact h
      · linarith
      · exfalso
        have b1 : b < 1 := by
          by_contra h'
          nlinarith [mul_nonneg a0 (sub_nonneg.2 (not_lt.1 h'))]
        nlinarith [mul_nonneg a0 b0]
      · linarith
    rcases eq_or_lt_of_le (m3.trans hts') with hk | hk
    · have hts2 : t = s := by
        have : t * (1 + e) = s * (1 + e) := by linarith
        exact mul_right_cancel₀ (show (1 + e) ≠ 0 by linarith) this
      refine Or.inr ⟨hts2, hu, Or.inr (low_hindered s0 b0 c0 e0 k0' k2 (by linarith)
        (by linarith) ?_)⟩
      rintro ⟨⟨-, -, h3⟩, -, h2, -⟩
      have hs : 0 < thinSin := lt_trans (by norm_num) ts_lower
      have hc : 0 < thinCos := lt_trans (by norm_num) cs_bounds.1
      rw [abs_of_pos k0'] at h3
      have p1 := mul_pos hc k0'
      have q1 : 0 < 2 + 2 * s + (b + e) * (e - 1) :=
        pos_of_mul_pos_right (lt_of_lt_of_le p1 h3) hs.le
      have q2 : 0 ≤ 2 - 2 * c + (e + b) * (1 + e) := by
        have := (mul_nonneg hc.le (abs_nonneg _)).trans h2
        exact nonneg_of_mul_nonneg_right this hs
      have id : (2 + 2 * s + (b + e) * (e - 1)) * (1 + e) =
          -((1 - e) * (2 - 2 * c + (e + b) * (1 + e))) := by linear_combination (-2) * hk
      nlinarith [mul_pos q1 (show 0 < 1 + e by linarith), mul_nonneg (sub_nonneg.2 e1.le) q2]
    · have hN : PinNorm s b c e :=
        ⟨s0, b0, c0, e0, k0', k1', k2, by linarith, by linarith⟩
      by_cases hB : PinBoth s b c e
      · refine Or.inr ⟨?_, hu, Or.inl hN⟩
        by_contra hne
        exact m4 s (lt_of_le_of_ne hts hne) hsa.le hB
      · exact Or.inl ⟨hN, hB, Or.inr (Or.inr (Or.inl ⟨m1, m2, m3, restr m4⟩)),
          fun u h1 h2 => Or.inl (hu u h1 h2)⟩
  · obtain ⟨d1, d2⟩ := abs_two.1 m1
    have hN : PinNorm s b c e := ⟨s0, b0, c0, e0, by nlinarith [mul_nonneg s0 be.le], k1', k2,
      by nlinarith [mul_nonneg s0 e0], by linarith⟩
    have m3' : s * (1 - b) < 2 := by
      rcases le_total b 1 with hb | hb
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsa.le (sub_nonneg.2 hb)) m3
      · linarith [mul_nonneg s0 (sub_nonneg.2 hb)]
    by_cases hB : PinBoth s b c e
    · rcases m4 with m4 | ⟨m4, rfl⟩
      · refine Or.inr ⟨?_, ?_, Or.inl hN⟩
        · by_contra hne
          exact m4 s (lt_of_le_of_ne hts hne) hsa.le hB.1
        · rintro u hu (h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, h | ⟨-, h⟩⟩)
          · exact h
          · linarith
          · linarith
          · by_contra hne
            exact h c (lt_of_le_of_ne hu hne) le_rfl hB.2
          · linarith
      · exact absurd ⟨m4, hB.2⟩ hn
    · refine Or.inl ⟨hN, hB, Or.inr (Or.inr (Or.inr ⟨m1, m2, m3', ?_⟩)), ?_⟩
      · rcases m4 with m4 | ⟨m4, rfl⟩
        · exact Or.inl (restr m4)
        · by_cases hx : PinHex s b e
          · exact Or.inr ⟨hx, rfl⟩
          · exact Or.inl fun τ _ h2 h3 => hx (hex_convex h3 m4 h2 hsa.le)
      · rintro u hu (h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h1, h2, h3, h | ⟨-, h⟩⟩)
        · exact Or.inl h
        · linarith
        · linarith
        · exact Or.inr (Or.inr (Or.inr ⟨h1, m3', h3, Or.inl h⟩))
        · linarith

private theorem stop_mono {b e s : ℝ} (h : s ≤ e) : pinStop b s ≤ pinStop b e := by
  unfold pinStop
  split_ifs <;> linarith

private theorem stop_mono' {b e s : ℝ} (h : s ≤ e) (hb : 0 ≤ b) : pinStop s b ≤ pinStop e b := by
  unfold pinStop
  split_ifs <;> linarith

private theorem ts_upper : thinSin < 1 / 8 := by
  obtain ⟨-, -, -, h⟩ := cs_bounds
  linarith

private theorem hex_far0 : ¬ PinHex 0 2 0 := by
  rintro ⟨h, -⟩
  norm_num at h
  linarith [ts_upper]

private theorem hex_zero : ¬ PinHex 0 0 0 := by
  rintro ⟨h, -⟩
  norm_num at h
  linarith [ts_upper]

private theorem norm_zero {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hd : |b - e| < 2)
    (hp : 0 < b + e) : PinNorm 0 b 0 e := by
  obtain ⟨d1, d2⟩ := abs_two.1 hd
  exact ⟨le_rfl, hb, le_rfl, he, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The moves of robot `3` keep all reservations. -/
theorem keepB {b e t s : ℝ} (h : PinNorm 0 b 0 e)
    (hm : PinMoveB 0 b 0 e t) (ht : 0 ≤ t) (hts : t ≤ s) (hse : s < e) :
    (PinNorm 0 b 0 s ∧ ¬ PinBoth 0 b 0 s ∧ PinMoveB 0 b 0 s t ∧
      ∀ u, 0 ≤ u → u ≤ b → PinMoveB 0 e 0 b u → PinMoveB 0 s 0 b u) ∨
    (t = s ∧ (∀ u, 0 ≤ u → u ≤ b → PinMoveB 0 e 0 b u → u = b) ∧
      (PinNorm 0 b 0 s ∨ PinLow (pinNf 0 b 0 s) ∨ b = 0 ∧ s = 0)) := by
  obtain ⟨-, b0, -, e0, k0, -, k2, -, lt⟩ := h
  have s0 : 0 ≤ s := ht.trans hts
  have hd : |b - e| < 2 := abs_two.2 ⟨by linarith, by linarith⟩
  -- a move of robot `1` that is still booked means that all positions on the way are clear
  have clear : ∀ u, 0 ≤ u → u ≤ b → PinMoveB 0 e 0 b u → u ≠ b → PinClear b s := by
    rintro u u0 ub (h | ⟨-, ⟨h, -, -⟩ | h⟩) hne
    · exact absurd h hne
    · rcases hm with rfl | ⟨-, ⟨h', -, -⟩ | h'⟩
      · linarith
      · exact clear_of_neither hd h h' b0 le_rfl s0 hse.le
      · exact h' b s b0 le_rfl hts hse.le
    · exact clear_swap.1 (h s b s0 hse.le ub le_rfl)
  rcases hm with rfl | ⟨-, hm⟩
  · linarith
  by_cases hz : b = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := hz
    exact Or.inr ⟨le_antisymm hts ht, fun u h1 h2 _ => le_antisymm h2 h1,
      Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hp : 0 < b + s := lt_of_le_of_ne (by linarith) fun h => hz ⟨by linarith, by linarith⟩
  by_cases hd' : |b - s| < 2
  swap
  · have hstop : ¬ PinHex 0 e b ∧ pinStop b e ≤ t := by
      rcases hm with ⟨h1, h2, -⟩ | hm
      · exact ⟨h1, h2⟩
      · exact absurd (hm b s b0 le_rfl hts hse.le).1 hd'
    obtain ⟨-, h2⟩ := hstop
    have hbs : 2 ≤ b - s := by
      by_contra h
      exact hd' (abs_two.2 ⟨by linarith, not_le.1 h⟩)
    have hb2 : b = 2 ∧ s = 0 := by
      unfold pinStop at h2
      split_ifs at h2 with hb
      · linarith
      · exact ⟨by linarith, by linarith⟩
    obtain ⟨rfl, rfl⟩ := hb2
    refine Or.inr ⟨le_antisymm hts ht, fun u h1 h2 h3 => ?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · by_contra hne
      exact hd' (clear u h1 h2 h3 hne).1
    · refine cls_between (l := 1) (m := 2) (r := 3) (k := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ?_ ?_
      · rw [segment_eq_image']
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [nf1, nf2, nf3]
        refine pt_ext ?_ ?_ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
          norm_num
      · rw [nf0, nf1, nf3, orp]; norm_num
    · exact not_two le_rfl b0 le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
        fun h => hex_far0 h.1
  have hN := norm_zero b0 s0 hd' hp
  by_cases hB : PinBoth 0 b 0 s
  · refine Or.inr ⟨?_, fun u h1 h2 h3 => ?_, Or.inl hN⟩
    · by_contra hne
      rcases hm with ⟨-, -, h⟩ | h
      · exact h s (lt_of_le_of_ne hts hne) hse.le hB
      · exact (h b s b0 le_rfl hts hse.le).2 hB
    · by_contra hne
      exact (clear u h1 h2 h3 hne).2 hB
  refine Or.inl ⟨hN, hB, Or.inr ⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rcases hm with ⟨h1, h2, h3⟩ | h
    · by_cases hx : PinHex 0 s b
      · right
        intro r τ r0 rb tτ τs
        by_cases hy : PinHex 0 b e
        · have hbe : b < e := by
            by_contra h
            exact h1 (hex_near b0 e0 (by linarith) (not_lt.1 h) hy)
          have hsb : s < b := by
            by_contra h
            exact hB ⟨hex_near s0 b0 (by linarith [(abs_two.1 hd').1]) (not_lt.1 h) hx, hx⟩
          have hbb : ¬ PinHex 0 b b := fun h => h3 b (by linarith) hbe.le ⟨h, h⟩
          exact clear_of_neither (by simp) hbb hbb r0 rb (ht.trans tτ) (τs.trans hsb.le)
        · exact clear_of_neither hd hy h1 r0 rb (ht.trans tτ) (τs.trans hse.le)
      · exact Or.inl ⟨hx, (stop_mono hse.le).trans h2, fun τ h h' => h3 τ h (h'.trans hse.le)⟩
    · exact Or.inr fun r τ h1 h2 h3 h4 => h r τ h1 h2 h3 (h4.trans hse.le)
  · rintro u u0 ub (h | ⟨-, ⟨h1, h2, h3⟩ | h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨rfl, rfl⟩, ?_⟩
      by_cases hy : PinHex 0 e b
      swap
      · exact Or.inr fun r τ r0 rs uτ τb => clear_swap.1
          (clear_of_neither hd h1 hy (u0.trans uτ) τb r0 (rs.trans hse.le))
      have hbe : e < b := by
        by_contra h
        exact h1 (hex_near e0 b0 (by linarith) (not_lt.1 h) hy)
      have hm' : ∀ r τ, 0 ≤ r → r ≤ b → t ≤ τ → τ ≤ e → PinClear r τ := by
        rcases hm with ⟨h, -, -⟩ | h
        · exact absurd hy h
        · exact h
      refine Or.inl ⟨fun hx => hB ⟨hx, hex_near b0 s0 (by linarith [(abs_two.1 hd').2])
        (by linarith) hx⟩, (stop_mono' hse.le b0).trans h2, fun τ h h' hb => ?_⟩
      exact (hm' τ s (by linarith) h' hts hse.le).2 (both_swap.1 hb)
    · exact Or.inr ⟨⟨rfl, rfl⟩, Or.inr fun r τ h1 h2 h3 h4 => h r τ h1 (h2.trans hse.le) h3 h4⟩

/-! ## The reservations of robots `0` and `3` in normal coordinates -/

theorem seg_h {a s : ℝ} (hs : s ≤ a) {q : P} :
    q ∈ segment ℝ (pt a (-1)) (pt s (-1)) ↔ ∃ t, s ≤ t ∧ t ≤ a ∧ q = pt t (-1) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨a + θ * (s - a), by nlinarith, by nlinarith, pt_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, smul_eq_mul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt1, smul_eq_mul, sub_self,
        mul_zero, add_zero]
  · rintro ⟨t, h0, h1, rfl⟩
    rcases eq_or_lt_of_le hs with rfl | h
    · obtain rfl := le_antisymm h1 h0
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hp : 0 < a - s := by linarith
      refine ⟨(a - t) / (a - s), ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩,
        pt_ext ?_ ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul]
      · field_simp; ring
      · ring

theorem seg_v {u a s : ℝ} (hs : s ≤ a) {q : P} :
    q ∈ segment ℝ (pt u (-a)) (pt u (-s)) ↔ ∃ t, s ≤ t ∧ t ≤ a ∧ q = pt u (-t) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨a + θ * (s - a), by nlinarith, by nlinarith, pt_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;> ring
  · rintro ⟨t, h0, h1, rfl⟩
    rcases eq_or_lt_of_le hs with rfl | h
    · obtain rfl := le_antisymm h1 h0
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hp : 0 < a - s := by linarith
      refine ⟨(a - t) / (a - s), ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩,
        pt_ext ?_ ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul]
      · ring
      · field_simp; ring

private theorem dist_pt (u v u' v' : ℝ) :
    dist (pt u v) (pt u' v') = Real.sqrt ((u - u') ^ 2 + (v - v') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, pt0, pt1, Real.dist_eq, sq_abs]

section Norm

variable {a b c e : ℝ} (h : PinNorm a b c e)
include h

theorem nf_target (i : Fin 4) : vertexTarget (pinNf a b c e) i = pinNf 0 0 0 0 i :=
  (pinNf_corners h.k0 h.lt.ne).2 i

private theorem nf_centre : targetCentre (pinNf a b c e) = pt 0 0 :=
  (pinNf_corners h.k0 h.lt.ne).1

theorem at0 : AtTarget (pinNf a b c e) 0 ↔ a = 0 := by
  unfold AtTarget
  rw [nf_target h, nf0, nf0, pt_inj]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩

private theorem at1 : AtTarget (pinNf a b c e) 1 ↔ b = 0 := by
  unfold AtTarget
  rw [nf_target h, nf1, nf1, pt_inj]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

theorem at2 : AtTarget (pinNf a b c e) 2 ↔ c = 0 := by
  unfold AtTarget
  rw [nf_target h, nf2, nf2, pt_inj]
  exact ⟨fun h => by linarith [h.1], fun h => ⟨by rw [h], rfl⟩⟩

theorem at3 : AtTarget (pinNf a b c e) 3 ↔ e = 0 := by
  unfold AtTarget
  rw [nf_target h, nf3, nf3, pt_inj]
  exact ⟨fun h => by linarith [h.2], fun h => ⟨rfl, by rw [h]⟩⟩

private theorem path0 {p : P} :
    p ∈ pathway (pinNf a b c e) 0 ↔ ∃ t, 0 ≤ t ∧ t ≤ a ∧ p = pt t (-1) := by
  unfold pathway
  rw [nf_target h, nf0, nf0, seg_h h.a0]

private theorem path1 {p : P} :
    p ∈ pathway (pinNf a b c e) 1 ↔ ∃ t, 0 ≤ t ∧ t ≤ b ∧ p = pt 1 t := by
  unfold pathway
  rw [nf_target h, nf1, nf1]
  have := seg_v (u := 1) (a := -0) (s := -b) (by linarith [h.b0]) (q := p)
  rw [neg_neg, neg_neg, segment_symm] at this
  rw [this]
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨-t, by linarith, by linarith, rfl⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨-t, by linarith, by linarith, by rw [neg_neg]⟩

private theorem path2 {p : P} :
    p ∈ pathway (pinNf a b c e) 2 ↔ ∃ t, 0 ≤ t ∧ t ≤ c ∧ p = pt (-t) 1 := by
  unfold pathway
  rw [nf_target h, nf2, nf2, segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨c - θ * c, by nlinarith [h.c0], by nlinarith [h.c0], pt_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;> ring
  · rintro ⟨t, h0, h1, rfl⟩
    rcases eq_or_lt_of_le h.c0 with hc | hc
    · obtain rfl : t = 0 := by linarith
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← hc]; simp⟩
    · refine ⟨(c - t) / c, ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by linarith)⟩,
        pt_ext ?_ ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul]
      · field_simp; ring
      · ring

private theorem path3 {p : P} :
    p ∈ pathway (pinNf a b c e) 3 ↔ ∃ t, 0 ≤ t ∧ t ≤ e ∧ p = pt (-1) (-t) := by
  unfold pathway
  rw [nf_target h, nf3, nf3, seg_v h.e0]

private theorem num12 {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    (t - 1) * (1 - b) ≠ (1 + b) * (1 + c) := by
  intro h'
  rcases le_total b 1 with hb | hb
  · nlinarith [h.k1, mul_nonneg (sub_nonneg.2 hta) (sub_nonneg.2 hb)]
  · nlinarith [mul_nonneg ht (sub_nonneg.2 hb), mul_nonneg h.b0 h.c0, h.c0, h.b0]

end Norm

private theorem par_symm {p u v : P} : Parallel (p - u) (v - u) ↔ Parallel (p - v) (u - v) := by
  unfold Parallel
  simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply]
  constructor <;> intro h <;> linarith

private theorem par_of_seg {p u v : P} (h : p ∈ segment ℝ u v) : Parallel (p - u) (v - u) := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, -, rfl⟩ := h
  unfold Parallel
  simp only [sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem pairs0 {Q : Fin 4 → Fin 4 → Prop} (hQ : ∀ j k, Q j k → Q k j) :
    (∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧ Q j k) ↔ Q 1 2 ∨ Q 2 3 ∨ Q 1 3 := by
  constructor
  · rintro ⟨j, k, h1, h2, h3, h⟩
    have := hQ _ _ h
    fin_cases j <;> fin_cases k <;> simp_all
  · rintro (h | h | h)
    · exact ⟨1, 2, by decide, by decide, by decide, h⟩
    · exact ⟨2, 3, by decide, by decide, by decide, h⟩
    · exact ⟨1, 3, by decide, by decide, by decide, h⟩

private theorem pairs2 {Q : Fin 4 → Fin 4 → Prop} (hQ : ∀ j k, Q j k → Q k j) :
    (∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧ Q j k) ↔ Q 3 0 ∨ Q 0 1 ∨ Q 3 1 := by
  constructor
  · rintro ⟨j, k, h1, h2, h3, h⟩
    have := hQ _ _ h
    fin_cases j <;> fin_cases k <;> simp_all
  · rintro (h | h | h)
    · exact ⟨3, 0, by decide, by decide, by decide, h⟩
    · exact ⟨0, 1, by decide, by decide, by decide, h⟩
    · exact ⟨3, 1, by decide, by decide, by decide, h⟩

section Obstacles

variable {a b c e : ℝ} (h : PinNorm a b c e)
include h

private theorem mem13 {t : ℝ} (ht : 0 ≤ t) (heq : t * (b + e) = e - b - 2) :
    pt t (-1) ∈ segment ℝ (pt 1 b) (pt (-1) (-e)) := by
  have h1 : t < 1 := by nlinarith [h.a0, h.b0, h.c0, h.e0, h.lt]
  rw [segment_eq_image']
  refine ⟨(1 - t) / 2, ⟨by linarith, by linarith⟩, (pt_ext ?_ ?_)⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
    linarith

private theorem mem31 {t : ℝ} (ht : 0 ≤ t) (heq : t * (b + e) = b - e - 2) :
    pt (-t) 1 ∈ segment ℝ (pt (-1) (-e)) (pt 1 b) := by
  have h1 : t < 1 := by nlinarith [h.a0, h.b0, h.c0, h.e0, h.lt]
  rw [segment_eq_image']
  refine ⟨(1 - t) / 2, ⟨by linarith, by linarith⟩, (pt_ext ?_ ?_)⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
    linarith

private theorem not23 {t : ℝ} (ht : 0 ≤ t) (heq : t * (1 + e) = c * (1 - e) - 2) :
    pt t (-1) ∉ segment ℝ (pt (-c) 1) (pt (-1) (-e)) := by
  rw [segment_eq_image']
  rintro ⟨θ, ⟨h0, h1⟩, hp⟩
  have := congrArg (fun p : P => p 1) hp
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt1, smul_eq_mul] at this
  have he : 1 ≤ e := by nlinarith [h.e0]
  nlinarith [mul_nonneg ht (show 0 ≤ 1 + e by linarith), mul_nonneg h.c0 (sub_nonneg.2 he)]

private theorem not01 {t : ℝ} (ht : 0 ≤ t) (heq : t * (1 + b) = a * (1 - b) - 2) :
    pt (-t) 1 ∉ segment ℝ (pt a (-1)) (pt 1 b) := by
  rw [segment_eq_image']
  rintro ⟨θ, ⟨h0, h1⟩, hp⟩
  have := congrArg (fun p : P => p 1) hp
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt1, smul_eq_mul] at this
  have he : 1 ≤ b := by nlinarith [h.b0]
  nlinarith [mul_nonneg ht (show 0 ≤ 1 + b by linarith), mul_nonneg h.a0 (sub_nonneg.2 he)]

theorem blocked0 {p : P} : squareVocab.blocked (pinNf a b c e) 0 p ↔
    ∃ t, 0 ≤ t ∧ t ≤ a ∧ p = pt t (-1) ∧ t * (b + e) = e - b - 2 := by
  change BlockedAt (pinNf a b c e) 0 p ↔ _
  unfold BlockedAt
  rw [path0 h, pairs0 (Q := fun j k => p ∈ segment ℝ (pinNf a b c e j) (pinNf a b c e k))
    fun j k h => by rwa [segment_symm]]
  rw [nf1, nf2, nf3]
  constructor
  · rintro ⟨⟨t, t0, ta, rfl⟩, hs⟩
    refine ⟨t, t0, ta, rfl, ?_⟩
    rcases hs with hs | hs | hs
    · have := par_of_seg hs
      unfold Parallel at this
      rw [crp] at this
      exact absurd (by linarith) (num12 h t0 ta)
    · have h1 := par_of_seg hs
      unfold Parallel at h1
      rw [crp] at h1
      exact absurd hs (not23 h t0 (by linarith))
    · have := par_of_seg hs
      unfold Parallel at this
      rw [crp] at this
      linarith
  · rintro ⟨t, t0, ta, rfl, ht⟩
    exact ⟨⟨t, t0, ta, rfl⟩, Or.inr (Or.inr (mem13 h t0 ht))⟩

theorem hindered0 {p : P} : squareVocab.hindered (pinNf a b c e) 0 p ↔
    ∃ t, 0 ≤ t ∧ t ≤ a ∧ p = pt t (-1) ∧ t * (1 + e) = c * (1 - e) - 2 := by
  change HinderedAt (pinNf a b c e) 0 p ↔ _
  unfold HinderedAt
  rw [path0 h, pairs0 (Q := fun j k => Parallel (p - pinNf a b c e j)
    (pinNf a b c e k - pinNf a b c e j) ∧ p ∉ segment ℝ (pinNf a b c e j) (pinNf a b c e k))
    fun j k h => by rw [segment_symm]; exact ⟨par_symm.1 h.1, h.2⟩]
  rw [nf1, nf2, nf3]
  constructor
  · rintro ⟨⟨t, t0, ta, rfl⟩, hs⟩
    refine ⟨t, t0, ta, rfl, ?_⟩
    rcases hs with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ <;> unfold Parallel at hs <;> rw [crp] at hs
    · exact absurd (by linarith) (num12 h t0 ta)
    · linarith
    · exact absurd (mem13 h t0 (by linarith)) hn
  · rintro ⟨t, t0, ta, rfl, ht⟩
    refine ⟨⟨t, t0, ta, rfl⟩, Or.inr (Or.inl ⟨?_, not23 h t0 ht⟩)⟩
    unfold Parallel
    rw [crp]
    linarith

private theorem blocked2 {p : P} : squareVocab.blocked (pinNf a b c e) 2 p ↔
    ∃ t, 0 ≤ t ∧ t ≤ c ∧ p = pt (-t) 1 ∧ t * (b + e) = b - e - 2 := by
  change BlockedAt (pinNf a b c e) 2 p ↔ _
  unfold BlockedAt
  rw [path2 h, pairs2 (Q := fun j k => p ∈ segment ℝ (pinNf a b c e j) (pinNf a b c e k))
    fun j k h => by rwa [segment_symm]]
  rw [nf0, nf1, nf3]
  constructor
  · rintro ⟨⟨t, t0, ta, rfl⟩, hs⟩
    refine ⟨t, t0, ta, rfl, ?_⟩
    rcases hs with hs | hs | hs
    · have := par_of_seg hs
      unfold Parallel at this
      rw [crp] at this
      exact absurd (by linarith) (num12 h.symm t0 ta)
    · have h1 := par_of_seg hs
      unfold Parallel at h1
      rw [crp] at h1
      exact absurd hs (not01 h t0 (by linarith))
    · have := par_of_seg hs
      unfold Parallel at this
      rw [crp] at this
      linarith
  · rintro ⟨t, t0, ta, rfl, ht⟩
    exact ⟨⟨t, t0, ta, rfl⟩, Or.inr (Or.inr (mem31 h t0 ht))⟩

private theorem hindered2 {p : P} : squareVocab.hindered (pinNf a b c e) 2 p ↔
    ∃ t, 0 ≤ t ∧ t ≤ c ∧ p = pt (-t) 1 ∧ t * (1 + b) = a * (1 - b) - 2 := by
  change HinderedAt (pinNf a b c e) 2 p ↔ _
  unfold HinderedAt
  rw [path2 h, pairs2 (Q := fun j k => Parallel (p - pinNf a b c e j)
    (pinNf a b c e k - pinNf a b c e j) ∧ p ∉ segment ℝ (pinNf a b c e j) (pinNf a b c e k))
    fun j k h => by rw [segment_symm]; exact ⟨par_symm.1 h.1, h.2⟩]
  rw [nf0, nf1, nf3]
  constructor
  · rintro ⟨⟨t, t0, ta, rfl⟩, hs⟩
    refine ⟨t, t0, ta, rfl, ?_⟩
    rcases hs with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hn⟩ <;> unfold Parallel at hs <;> rw [crp] at hs
    · exact absurd (by linarith) (num12 h.symm t0 ta)
    · linarith
    · exact absurd (mem31 h t0 (by linarith)) hn
  · rintro ⟨t, t0, ta, rfl, ht⟩
    refine ⟨⟨t, t0, ta, rfl⟩, Or.inr (Or.inl ⟨?_, not01 h t0 ht⟩)⟩
    unfold Parallel
    rw [crp]
    linarith

theorem ex_blocked0 : (∃ p, squareVocab.blocked (pinNf a b c e) 0 p) ↔ 2 ≤ e - b := by
  have be : 0 < b + e := by linarith [h.a0, h.c0, h.lt]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨t, t0, -, -, ht⟩ := (blocked0 h).1 hp
    nlinarith [mul_nonneg t0 be.le]
  · intro h2
    refine ⟨_, (blocked0 h).2 ⟨(e - b - 2) / (b + e), div_nonneg (by linarith) be.le, ?_, rfl,
      div_mul_cancel₀ _ be.ne'⟩⟩
    rw [div_le_iff₀ be]; linarith [h.k0]

theorem ex_blocked2 : (∃ p, squareVocab.blocked (pinNf a b c e) 2 p) ↔ 2 ≤ b - e := by
  have be : 0 < b + e := by linarith [h.a0, h.c0, h.lt]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨t, t0, -, -, ht⟩ := (blocked2 h).1 hp
    nlinarith [mul_nonneg t0 be.le]
  · intro h2
    refine ⟨_, (blocked2 h).2 ⟨(b - e - 2) / (b + e), div_nonneg (by linarith) be.le, ?_, rfl,
      div_mul_cancel₀ _ be.ne'⟩⟩
    rw [div_le_iff₀ be]; linarith [h.k2]

theorem ex_hindered0 :
    (∃ p, squareVocab.hindered (pinNf a b c e) 0 p) ↔ 2 ≤ c * (1 - e) := by
  have be : 0 < 1 + e := by linarith [h.e0]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨t, t0, -, -, ht⟩ := (hindered0 h).1 hp
    nlinarith [mul_nonneg t0 be.le]
  · intro h2
    refine ⟨_, (hindered0 h).2 ⟨(c * (1 - e) - 2) / (1 + e), div_nonneg (by linarith) be.le,
      ?_, rfl,
      div_mul_cancel₀ _ be.ne'⟩⟩
    rw [div_le_iff₀ be]; linarith [h.k3]

theorem ex_hindered2 :
    (∃ p, squareVocab.hindered (pinNf a b c e) 2 p) ↔ 2 ≤ a * (1 - b) := by
  have be : 0 < 1 + b := by linarith [h.b0]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨t, t0, -, -, ht⟩ := (hindered2 h).1 hp
    nlinarith [mul_nonneg t0 be.le]
  · intro h2
    refine ⟨_, (hindered2 h).2 ⟨(a * (1 - b) - 2) / (1 + b), div_nonneg (by linarith) be.le,
      ?_, rfl,
      div_mul_cancel₀ _ be.ne'⟩⟩
    rw [div_le_iff₀ be]; linarith [h.k1]

end Obstacles

private theorem both_closed {f g u v : P → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {q : P | PinBoth (f q) (g q) (u q) (v q)} := by
  have hx : ∀ {f g v : P → ℝ}, Continuous f → Continuous g → Continuous v →
      IsClosed {q : P | PinHex (f q) (g q) (v q)} := by
    intro f g v hf hg hv
    simp only [PinHex, Set.ofPred_and]
    refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;> fun_prop
  exact (hx hf hg hv).inter (hx hu hv hg)

/-! ### Robot `0` -/

private theorem norm_between {a b c e s τ : ℝ} (h : PinNorm a b c e) (hs : 0 ≤ s)
    (h0 : 0 ≤ 2 - e + b + s * (b + e)) (h3 : 0 ≤ 2 - c + s + e * (s + c)) (hsτ : s < τ)
    (hτa : τ ≤ a) : PinNorm τ b c e := by
  obtain ⟨a0, b0, c0, e0, k0, k1, k2, k3, lt⟩ := h
  have be : 0 < b + e := by linarith
  have m1 := mul_pos (sub_pos.2 hsτ) be
  have m2 := mul_nonneg e0 (sub_pos.2 hsτ).le
  refine ⟨by linarith, b0, c0, e0, by linarith, ?_, k2, by linarith, by linarith⟩
  rcases le_total b 1 with hb | hb
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hτa), mul_nonneg b0 c0]
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (hs.trans hsτ.le), mul_nonneg b0 c0]

/-- What a class change stop of robot `0` means. -/
private theorem change0 {a b c e s : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (hs : 0 ≤ s) (hsa : s ≤ a) (h0 : 0 ≤ 2 - e + b + s * (b + e))
    (h3 : 0 ≤ 2 - c + s + e * (s + c)) {w : P}
    (hw : FirstChange squareVocab (pinNf a b c e) 0 (pt s (-1)) w) {p : P}
    (hp : p ∈ segment ℝ (pinNf a b c e 0) w) :
    ∃ t, p = pt t (-1) ∧ s ≤ t ∧ t ≤ a ∧ ∀ τ, t < τ → τ ≤ a → ¬ PinBoth τ b c e := by
  obtain ⟨hw1, hw2, -⟩ := hw
  rw [nf0, seg_h hsa] at hw1
  obtain ⟨v, v1, v2, rfl⟩ := hw1
  rw [nf0, seg_h v2] at hp
  obtain ⟨t, t1, t2, rfl⟩ := hp
  refine ⟨t, rfl, v1.trans t1, t2, fun τ h1 h2 hB => ?_⟩
  have := hw2 (pt τ (-1)) (by rw [nf0, seg_h v2]; exact ⟨τ, by linarith, h2, rfl⟩)
    (fun h => by have := (pt_inj.1 h).1; linarith)
  rw [nf_upd0, cls_four h hn, cls_iff (norm_between h hs h0 h3 (by linarith) h2)] at this
  exact this hB

private theorem ex_change0 {a b c e s : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (hs : 0 ≤ s) (hsa : s ≤ a) (h0 : 0 ≤ 2 - e + b + s * (b + e))
    (h3 : 0 ≤ 2 - c + s + e * (s + c)) :
    ∃ w, FirstChange squareVocab (pinNf a b c e) 0 (pt s (-1)) w ∧
      ∀ t, s ≤ t → t ≤ a → (∀ τ, t < τ → τ ≤ a → ¬ PinBoth τ b c e) →
        pt t (-1) ∈ segment ℝ (pinNf a b c e 0) w := by
  have hS : IsClosed {q : P | PinBoth (q 0) b c e} := both_closed (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  obtain ⟨w, hw, h1, -⟩ := first_change hS (y := pinNf a b c e) (i := 0) (d := pt s (-1)) (by
    intro q hq hne
    rw [nf0, seg_h hsa] at hq
    obtain ⟨t, t1, t2, rfl⟩ := hq
    have hst : s < t := lt_of_le_of_ne t1 fun h => hne (by rw [h])
    rw [nf_upd0, cls_four h hn, ne_eq, cls_iff (norm_between h hs h0 h3 hst t2), not_not]
    simp only [Set.mem_ofPred_eq, pt0])
  refine ⟨w, hw, fun t t1 t2 ht => ?_⟩
  have hw1 := hw.1
  rw [nf0, seg_h hsa] at hw1
  obtain ⟨v, v1, v2, rfl⟩ := hw1
  rw [nf0, seg_h v2]
  refine ⟨t, ?_, t2, rfl⟩
  by_contra hv
  rcases h1 with h1 | h1
  · have := (pt_inj.1 h1).1
    linarith
  · simp only [Set.mem_ofPred_eq, pt0] at h1
    exact ht v (not_le.1 hv) v2 h1

theorem hexp0 (a b c e t : ℝ) :
    squareVocab.hex (pinNf a b c e 1) (pinNf a b c e 3) (pt t (-1)) ↔ PinHex t b e := hex0 t b e

private theorem hexp2 (a b c e t : ℝ) :
    squareVocab.hex (pinNf a b c e 1) (pinNf a b c e 3) (pt (-t) 1) ↔ PinHex t e b := hex2 t b e

theorem rule0 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) {w p : P}
    (hw : PinwheelRule squareVocab (pinNf a b c e) 0 w)
    (hp : p ∈ segment ℝ (pinNf a b c e 0) w) :
    ∃ t, p = pt t (-1) ∧ 0 ≤ t ∧ t ≤ a ∧ PinMoveA a b c e t := by
  have stay : w = pinNf a b c e 0 →
      ∃ t, p = pt t (-1) ∧ 0 ≤ t ∧ t ≤ a ∧ PinMoveA a b c e t := by
    rintro rfl
    rw [segment_same] at hp
    exact ⟨a, hp, h.a0, le_rfl, Or.inl rfl⟩
  obtain ⟨-, ⟨-, -, ⟨-, hw⟩ | ⟨hc, -⟩⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, hr⟩⟩⟩ := hw
  · exact stay hw
  · exact absurd (Or.inl rfl) hc
  · exact absurd hi (by decide)
  have e02 : (0 : Fin 4) + 2 = 2 := rfl
  rw [e02] at hr
  have b0 := h.b0
  have e0 := h.e0
  have c0 := h.c0
  rcases hr with ⟨d, hd, hw⟩ | ⟨-, -, hw⟩ | ⟨hb, hr⟩
  · have h2 := (ex_blocked0 h).1 ⟨d, hd⟩
    obtain ⟨s, s0, sa, rfl, hs⟩ := (blocked0 h).1 hd
    obtain ⟨t, rfl, t1, t2, ht⟩ := change0 h hn s0 sa (by linarith)
      (by nlinarith [mul_nonneg c0 (show 0 ≤ e - 1 by linarith), mul_nonneg s0 e0]) hw hp
    refine ⟨t, rfl, s0.trans t1, t2, Or.inr (Or.inl ⟨h2, ?_, ht⟩)⟩
    rw [← hs]
    exact mul_le_mul_of_nonneg_right t1 (by linarith)
  · exact stay hw
  have n0 : e - b < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_blocked0 h).2 (not_lt.1 h')
    exact (hb p).1 hp
  have n2 : b - e < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_blocked2 h).2 (not_lt.1 h')
    exact (hb p).2 hp
  have hd := abs_two.2 ⟨n0, n2⟩
  rcases hr with ⟨d, hd', hw⟩ | ⟨-, -, hw⟩ | ⟨hh, hr⟩
  · have h2 := (ex_hindered0 h).1 ⟨d, hd'⟩
    obtain ⟨s, s0, sa, rfl, hs⟩ := (hindered0 h).1 hd'
    obtain ⟨t, rfl, t1, t2, ht⟩ := change0 h hn s0 sa
      (by nlinarith [mul_nonneg s0 (add_nonneg b0 e0)]) (by linarith) hw hp
    refine ⟨t, rfl, s0.trans t1, t2, Or.inr (Or.inr (Or.inl ⟨hd, h2, ?_, ht⟩))⟩
    rw [← hs]
    exact mul_le_mul_of_nonneg_right t1 (by linarith)
  · exact stay hw
  have m0 : c * (1 - e) < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_hindered0 h).2 (not_lt.1 h')
    exact (hh p).1 hp
  have m2 : a * (1 - b) < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_hindered2 h).2 (not_lt.1 h')
    exact (hh p).2 hp
  rcases hr with ⟨-, hw1, hw2, -⟩ | ⟨hx, hc, hw⟩ | ⟨-, -, hw⟩
  · rw [nf_target h, nf0, nf0, seg_h h.a0] at hw1
    obtain ⟨v, v1, v2, rfl⟩ := hw1
    rw [nf0, seg_h v2] at hp
    obtain ⟨t, t1, t2, rfl⟩ := hp
    refine ⟨t, rfl, v1.trans t1, t2, Or.inr (Or.inr (Or.inr ⟨hd, m0, m2, Or.inl ?_⟩))⟩
    intro τ h1 h2 hx
    refine hw2 (pt τ (-1)) (by rw [nf0, seg_h v2]; exact ⟨τ, by linarith, h2, rfl⟩)
      (fun h => ?_) ((hexp0 a b c e τ).2 hx)
    have := (pt_inj.1 h).1
    linarith
  · have hx' : PinHex a b e := (hexp0 a b c e a).1 hx
    have hw1 := hw.1
    rw [nf_target h, nf0, nf0, seg_h h.a0] at hw1
    obtain ⟨v, v1, v2, rfl⟩ := hw1
    rw [nf0, seg_h v2] at hp
    obtain ⟨t, t1, t2, rfl⟩ := hp
    exact ⟨t, rfl, v1.trans t1, t2,
      Or.inr (Or.inr (Or.inr ⟨hd, m0, m2, Or.inr ⟨hx', (at2 h).1 hc⟩⟩))⟩
  · exact stay hw

private theorem ex_rule0 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) :
    ∃ w, PinwheelRule squareVocab (pinNf a b c e) 0 w ∧
      ∀ t, 0 ≤ t → t ≤ a → PinMoveA a b c e t → pt t (-1) ∈ segment ℝ (pinNf a b c e 0) w := by
  have b0 := h.b0
  have e0 := h.e0
  have c0 := h.c0
  have e02 : (0 : Fin 4) + 2 = 2 := rfl
  by_cases hf : a = 0 ∧ c = 0
  · refine ⟨pinNf a b c e 0, ⟨nf_dist h, Or.inl ⟨(at0 h).2 hf.1, (at2 h).2 hf.2,
      Or.inl ⟨Or.inl rfl, rfl⟩⟩⟩, fun t t0 ta _ => ?_⟩
    rw [segment_same, show t = a by linarith [hf.1]]
    rfl
  have go : ∀ w, ((∃ p, squareVocab.blocked (pinNf a b c e) 0 p ∧
        FirstChange squareVocab (pinNf a b c e) 0 p w) ∨
      (∀ p, ¬ squareVocab.blocked (pinNf a b c e) 0 p) ∧
        (∃ p, squareVocab.blocked (pinNf a b c e) 2 p) ∧ w = pinNf a b c e 0 ∨
      (∀ p, ¬ squareVocab.blocked (pinNf a b c e) 0 p ∧ ¬ squareVocab.blocked (pinNf a b c e) 2 p) ∧
        ((∃ p, squareVocab.hindered (pinNf a b c e) 0 p ∧
            FirstChange squareVocab (pinNf a b c e) 0 p w) ∨
          (∀ p, ¬ squareVocab.hindered (pinNf a b c e) 0 p) ∧
            (∃ p, squareVocab.hindered (pinNf a b c e) 2 p) ∧ w = pinNf a b c e 0 ∨
          (∀ p, ¬ squareVocab.hindered (pinNf a b c e) 0 p ∧
              ¬ squareVocab.hindered (pinNf a b c e) 2 p) ∧
            HexPair squareVocab (pinNf a b c e) 0 2 1 3 w)) →
      PinwheelRule squareVocab (pinNf a b c e) 0 w := fun w hw =>
    ⟨nf_dist h, Or.inr ⟨fun hh => hf ⟨(at0 h).1 hh.1, (at2 h).1 hh.2⟩, Or.inr ⟨Or.inl rfl, hw⟩⟩⟩
  have own : pt a (-1) ∈ segment ℝ (pinNf a b c e 0) (pinNf a b c e 0) := left_mem_segment ℝ _ _
  by_cases h1 : 2 ≤ e - b
  · obtain ⟨d, hd⟩ := (ex_blocked0 h).2 h1
    obtain ⟨s, s0, sa, rfl, hs⟩ := (blocked0 h).1 hd
    obtain ⟨w, hw, hw'⟩ := ex_change0 h hn s0 sa (by linarith)
      (by nlinarith [mul_nonneg c0 (show 0 ≤ e - 1 by linarith), mul_nonneg s0 e0])
    refine ⟨w, go w (Or.inl ⟨_, hd, hw⟩), fun t t0 ta ht => ?_⟩
    rcases ht with rfl | ⟨-, m2, m3⟩ | ⟨m, -⟩ | ⟨m, -⟩
    · exact left_mem_segment ℝ _ _
    · refine hw' t ?_ ta m3
      rw [← hs] at m2
      exact le_of_mul_le_mul_right m2 (by linarith)
    · linarith [(abs_two.1 m).1]
    · linarith [(abs_two.1 m).1]
  have nb0 : ∀ p, ¬ squareVocab.blocked (pinNf a b c e) 0 p := fun p hp =>
    h1 ((ex_blocked0 h).1 ⟨p, hp⟩)
  by_cases h2 : 2 ≤ b - e
  · refine ⟨_, go _ (Or.inr (Or.inl ⟨nb0, (ex_blocked2 h).2 h2, rfl⟩)), fun t t0 ta ht => ?_⟩
    rcases ht with rfl | ⟨m, -⟩ | ⟨m, -⟩ | ⟨m, -⟩
    · exact own
    · exact absurd m h1
    · linarith [(abs_two.1 m).2]
    · linarith [(abs_two.1 m).2]
  have nb2 : ∀ p, ¬ squareVocab.blocked (pinNf a b c e) 2 p := fun p hp =>
    h2 ((ex_blocked2 h).1 ⟨p, hp⟩)
  by_cases h3 : 2 ≤ c * (1 - e)
  · obtain ⟨d, hd⟩ := (ex_hindered0 h).2 h3
    obtain ⟨s, s0, sa, rfl, hs⟩ := (hindered0 h).1 hd
    obtain ⟨w, hw, hw'⟩ := ex_change0 h hn s0 sa
      (by nlinarith [mul_nonneg s0 (add_nonneg b0 e0), not_le.1 h1]) (by linarith)
    refine ⟨w, go w (Or.inr (Or.inr ⟨fun p => ⟨nb0 p, nb2 p⟩, Or.inl ⟨_, hd, hw⟩⟩)),
      fun t t0 ta ht => ?_⟩
    rcases ht with rfl | ⟨m, -⟩ | ⟨-, -, m2, m3⟩ | ⟨-, m, -⟩
    · exact left_mem_segment ℝ _ _
    · exact absurd m h1
    · refine hw' t ?_ ta m3
      rw [← hs] at m2
      exact le_of_mul_le_mul_right m2 (by linarith)
    · linarith
  have nh0 : ∀ p, ¬ squareVocab.hindered (pinNf a b c e) 0 p := fun p hp =>
    h3 ((ex_hindered0 h).1 ⟨p, hp⟩)
  by_cases h4 : 2 ≤ a * (1 - b)
  · refine ⟨_, go _ (Or.inr (Or.inr ⟨fun p => ⟨nb0 p, nb2 p⟩,
      Or.inr (Or.inl ⟨nh0, (ex_hindered2 h).2 h4, rfl⟩)⟩)), fun t t0 ta ht => ?_⟩
    rcases ht with rfl | ⟨m, -⟩ | ⟨-, m, -⟩ | ⟨-, -, m, -⟩
    · exact own
    · exact absurd m h1
    · exact absurd m h3
    · linarith
  have nh2 : ∀ p, ¬ squareVocab.hindered (pinNf a b c e) 2 p := fun p hp =>
    h4 ((ex_hindered2 h).1 ⟨p, hp⟩)
  have go' : ∀ w, HexPair squareVocab (pinNf a b c e) 0 2 1 3 w →
      PinwheelRule squareVocab (pinNf a b c e) 0 w := fun w hw =>
    go w (Or.inr (Or.inr ⟨fun p => ⟨nb0 p, nb2 p⟩, Or.inr (Or.inr ⟨fun p => ⟨nh0 p, nh2 p⟩, hw⟩)⟩))
  have tgt : vertexTarget (pinNf a b c e) 0 = pt 0 (-1) := nf_target h 0
  by_cases hx : PinHex a b e
  · by_cases hc : c = 0
    · subst hc
      have hb2 : ¬ PinHex 0 e b := fun h' => hn ⟨hx, h'⟩
      obtain ⟨w, hw, hw'⟩ := ex_change0 h hn le_rfl h.a0 (by linarith [not_le.1 h1]) (by linarith)
      refine ⟨w, go' w (Or.inr (Or.inl ⟨(hexp0 a b 0 e a).2 hx, (at2 h).2 rfl, ?_⟩)),
        fun t t0 ta _ => hw' t t0 ta fun τ _ _ h' => hb2 h'.2⟩
      rw [tgt]; exact hw
    · refine ⟨_, go' _ (Or.inr (Or.inr ⟨(hexp0 a b c e a).2 hx, fun h' => hc ((at2 h).1 h'), rfl⟩)),
        fun t t0 ta ht => ?_⟩
      rcases ht with rfl | ⟨m, -⟩ | ⟨-, m, -⟩ | ⟨-, -, -, m | ⟨-, m⟩⟩
      · exact own
      · exact absurd m h1
      · exact absurd m h3
      · by_contra hne
        have : t ≠ a := by rintro rfl; exact hne own
        exact m a (lt_of_le_of_ne ta this) le_rfl hx
      · exact absurd m hc
  · have hS : IsClosed {q : P | squareVocab.hex (pinNf a b c e 1) (pinNf a b c e 3) q} :=
      thin_closed (f := fun _ => pinNf a b c e 1) (g := fun _ => pinNf a b c e 3) (u := id)
        continuous_const continuous_const continuous_id
    obtain ⟨w, hw⟩ := first_in hS (pinNf a b c e 0) (vertexTarget (pinNf a b c e) 0)
    refine ⟨w, go' w (Or.inl ⟨fun h' => hx ((hexp0 a b c e a).1 h'), hw⟩), fun t t0 ta ht => ?_⟩
    obtain ⟨hw1, -, hw2⟩ := hw
    rw [tgt, nf0, seg_h h.a0] at hw1
    obtain ⟨v, v1, v2, rfl⟩ := hw1
    rw [nf0, seg_h v2]
    refine ⟨t, ?_, ta, rfl⟩
    rcases ht with rfl | ⟨m, -⟩ | ⟨-, m, -⟩ | ⟨-, -, -, m | ⟨m, -⟩⟩
    · exact v2
    · exact absurd m h1
    · exact absurd m h3
    · by_contra hv
      rcases hw2 with hw2 | hw2
      · rw [tgt] at hw2
        have := (pt_inj.1 hw2).1
        linarith
      · exact m v (not_le.1 hv) v2 ((hexp0 a b c e v).1 hw2)
    · exact absurd m hx

/-- The reservations of robot `0`. -/
theorem held0 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) (p : P) :
    PinHeld (pinNf a b c e) 0 p ↔ ∃ t, p = pt t (-1) ∧ 0 ≤ t ∧ t ≤ a ∧ PinMoveA a b c e t := by
  have h4 := cls_four h hn
  rw [held_nf h h4]
  constructor
  · rintro (⟨w, hw, hp⟩ | ⟨-, j, -, hk, hj, -⟩)
    · exact rule0 h hn hw hp
    · exfalso
      obtain rfl : j = 2 := hj h4
      have h1 := (at1 h).1 (hk 1 (by decide) (by decide))
      have h3 := (at3 h).1 (hk 3 (by decide) (by decide))
      linarith [h.a0, h.c0, h.lt]
  · rintro ⟨t, rfl, t0, ta, ht⟩
    obtain ⟨w, hw, hw'⟩ := ex_rule0 h hn
    exact Or.inl ⟨w, hw, hw' t t0 ta ht⟩

/-! ### Robot `3` -/

theorem halfway3 {a b c e : ℝ} (h : PinNorm a b c e) (he : e ≠ 0) :
    halfwayStop (pinNf a b c e) 3 1 = pt (-1) (-(pinStop b e)) := by
  have ex1 : excess (pinNf a b c e) 1 = b := by
    unfold excess
    rw [nf_target h, nf_centre h, nf1, nf1, dist_pt, dist_pt]
    simp [Real.sqrt_sq h.b0]
  have ex3 : excess (pinNf a b c e) 3 = e := by
    unfold excess
    rw [nf_target h, nf_centre h, nf3, nf3, dist_pt, dist_pt]
    simp [Real.sqrt_sq h.e0]
  unfold halfwayStop pinStop slide
  rw [ex1, ex3, nf_target h, nf3, nf3]
  split_ifs
  · refine pt_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul]
    · ring
    · field_simp; ring
  · rfl

theorem wait3 {b e : ℝ} (he : 0 < e) : (∃ m : Fin 4, (m = 0 ∨ m = 2) ∧
      squareVocab.hex (pinNf 0 b 0 e 1) (pinNf 0 b 0 e 3) (pinNf 0 b 0 e m) ∧
        dist (pinNf 0 b 0 e 3) (pinNf 0 b 0 e (m + 2)) ≤
          dist (pinNf 0 b 0 e 3) (pinNf 0 b 0 e m)) ↔ PinHex 0 e b := by
  constructor
  · rintro ⟨m, rfl | rfl, hx, hd⟩
    · exfalso
      rw [show (0 : Fin 4) + 2 = 2 from rfl, nf0, nf2, nf3, dist_pt, dist_pt,
        Real.sqrt_le_sqrt_iff (by positivity)] at hd
      nlinarith
    · exact (hexp2 0 b 0 e 0).1 hx
  · intro hx
    refine ⟨2, Or.inr rfl, (hexp2 0 b 0 e 0).2 hx, ?_⟩
    rw [show (2 : Fin 4) + 2 = 0 from rfl, nf0, nf2, nf3, dist_pt, dist_pt]
    exact Real.sqrt_le_sqrt (by nlinarith)

theorem stop_facts {b e τ : ℝ} (h : PinNorm 0 b 0 e) (h1 : pinStop b e < τ)
    (h2 : τ ≤ e) : PinNorm 0 b 0 τ := by
  have k2 := h.k2
  have k0 := h.k0
  unfold pinStop at h1
  split_ifs at h1 with hb
  · exact norm_zero h.b0 (by linarith) (abs_two.2 ⟨by linarith, by linarith⟩) (by linarith)
  · exact norm_zero h.b0 h1.le (abs_two.2 ⟨by linarith, by linarith⟩) (by linarith [h.b0])

theorem stop_range {b e : ℝ} (h : PinNorm 0 b 0 e) : 0 ≤ pinStop b e ∧ pinStop b e ≤ e := by
  have k2 := h.k2
  have e0 := h.e0
  unfold pinStop
  split_ifs with hb
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, e0⟩

theorem rule3 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) {w p : P}
    (hw : PinwheelRule squareVocab (pinNf a b c e) 3 w)
    (hp : p ∈ segment ℝ (pinNf a b c e 3) w) :
    ∃ t, p = pt (-1) (-t) ∧ 0 ≤ t ∧ t ≤ e ∧ PinMoveB a b c e t := by
  have stay : w = pinNf a b c e 3 →
      ∃ t, p = pt (-1) (-t) ∧ 0 ≤ t ∧ t ≤ e ∧ PinMoveB a b c e t := by
    rintro rfl
    rw [segment_same] at hp
    exact ⟨e, hp, h.e0, le_rfl, Or.inl rfl⟩
  obtain ⟨-, ⟨f0, f2, ⟨-, hw⟩ | ⟨hc, hw⟩⟩ | ⟨-, ⟨-, hw⟩ | ⟨hi, -⟩⟩⟩ := hw
  · exact stay hw
  · obtain rfl := (at0 h).1 f0
    obtain rfl := (at2 h).1 f2
    simp only [not_or] at hc
    obtain ⟨-, -, c3, cx⟩ := hc
    rw [at3 h] at c3
    rw [wait3 (lt_of_le_of_ne h.e0 (Ne.symm c3))] at cx
    rw [show (3 : Fin 4) + 2 = 1 from rfl, halfway3 h c3] at hw
    obtain ⟨r0, r1⟩ := stop_range h
    obtain ⟨hw1, hw2, -⟩ := hw
    rw [nf3, seg_v r1] at hw1
    obtain ⟨v, v1, v2, rfl⟩ := hw1
    rw [nf3, seg_v v2] at hp
    obtain ⟨t, t1, t2, rfl⟩ := hp
    refine ⟨t, rfl, by linarith, t2, Or.inr ⟨⟨rfl, rfl⟩, Or.inl ⟨cx, by linarith, ?_⟩⟩⟩
    intro τ h1 h2 hB
    have := hw2 (pt (-1) (-τ)) (by rw [nf3, seg_v v2]; exact ⟨τ, by linarith, h2, rfl⟩)
      (fun h => by have := (pt_inj.1 h).2; linarith)
    rw [nf_upd3, cls_four h hn, cls_iff (stop_facts h (by linarith) h2)] at this
    exact this hB
  · exact stay hw
  · exact absurd hi (by decide)

private theorem ex_rule3 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) :
    ∃ w, PinwheelRule squareVocab (pinNf a b c e) 3 w ∧
      ((a = 0 ∧ c = 0) → ¬ PinHex 0 e b → ∀ t, pinStop b e ≤ t → t ≤ e →
        (∀ τ, t < τ → τ ≤ e → ¬ PinBoth 0 b 0 τ) →
          pt (-1) (-t) ∈ segment ℝ (pinNf a b c e 3) w) := by
  by_cases hf : a = 0 ∧ c = 0
  swap
  · exact ⟨_, ⟨nf_dist h, Or.inr ⟨fun hh => hf ⟨(at0 h).1 hh.1, (at2 h).1 hh.2⟩,
      Or.inl ⟨Or.inr rfl, rfl⟩⟩⟩, fun h' => absurd h' hf⟩
  obtain ⟨rfl, rfl⟩ := hf
  by_cases he : e = 0
  · refine ⟨_, ⟨nf_dist h, Or.inl ⟨(at0 h).2 rfl, (at2 h).2 rfl,
      Or.inl ⟨Or.inr (Or.inr (Or.inl ((at3 h).2 he))), rfl⟩⟩⟩, fun _ _ t t1 t2 _ => ?_⟩
    have := (stop_range h).1
    rw [segment_same, show t = e by linarith]
    rfl
  have he' : 0 < e := lt_of_le_of_ne h.e0 (Ne.symm he)
  by_cases hx : PinHex 0 e b
  · exact ⟨_, ⟨nf_dist h, Or.inl ⟨(at0 h).2 rfl, (at2 h).2 rfl,
      Or.inl ⟨Or.inr (Or.inr (Or.inr ((wait3 he').2 hx))), rfl⟩⟩⟩, fun _ h' => absurd hx h'⟩
  obtain ⟨r0, r1⟩ := stop_range h
  have hS : IsClosed {q : P | PinBoth 0 b 0 (-(q 1))} := both_closed (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  obtain ⟨w, hw, h1, -⟩ := first_change hS (y := pinNf 0 b 0 e) (i := 3)
    (d := pt (-1) (-(pinStop b e))) (by
      intro q hq hne
      rw [nf3, seg_v r1] at hq
      obtain ⟨t, t1, t2, rfl⟩ := hq
      have hst : pinStop b e < t := lt_of_le_of_ne t1 fun h => hne (by rw [h])
      rw [nf_upd3, cls_four h hn, ne_eq, cls_iff (stop_facts h hst t2), not_not]
      simp only [Set.mem_ofPred_eq, pt1, neg_neg])
  refine ⟨w, ⟨nf_dist h, Or.inl ⟨(at0 h).2 rfl, (at2 h).2 rfl, Or.inr ⟨?_, ?_⟩⟩⟩,
    fun _ _ t t1 t2 ht => ?_⟩
  · rw [wait3 he', at3 h]
    simp only [not_or]
    exact ⟨by decide, by decide, he, hx⟩
  · rw [show (3 : Fin 4) + 2 = 1 from rfl, halfway3 h he]
    exact hw
  · have hw1 := hw.1
    rw [nf3, seg_v r1] at hw1
    obtain ⟨v, v1, v2, rfl⟩ := hw1
    rw [nf3, seg_v v2]
    refine ⟨t, ?_, t2, rfl⟩
    by_contra hv
    rcases h1 with h1 | h1
    · have := (pt_inj.1 h1).2
      linarith
    · simp only [Set.mem_ofPred_eq, pt1, neg_neg] at h1
      exact ht v (not_le.1 hv) v2 h1

/-- Where the robots `1` and `3` are at distance `2` or more, the class is below `4`. -/
private theorem low_far {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hd : r = τ + 2 ∨ τ = r + 2) :
    squareVocab.cls (pinNf 0 r 0 τ) ≤ 3 := by
  rcases hd with rfl | rfl
  · refine cls_between (l := 1) (m := 2) (r := 3) (k := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_
    · rw [segment_eq_image']
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [nf1, nf2, nf3]
      refine pt_ext ?_ ?_ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
        ring
    · rw [nf0, nf1, nf3, orp]; ring_nf; norm_num
  · refine cls_between (l := 1) (m := 0) (r := 3) (k := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ?_ ?_
    · rw [segment_eq_image']
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [nf0, nf1, nf3]
      refine pt_ext ?_ ?_ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
        ring
    · rw [nf1, nf2, nf3, orp]; ring_nf; norm_num

private theorem sweep3 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) {t : ℝ}
    (t0 : 0 ≤ t) (te : t ≤ e) :
    SweepCarry squareVocab (pinNf a b c e) 3 (pt (-1) (-t)) ↔ (a = 0 ∧ c = 0) ∧
      ∀ r τ, 0 ≤ r → r ≤ b → t ≤ τ → τ ≤ e → PinClear r τ := by
  have h4 := cls_four h hn
  have upd : ∀ r τ, Function.update (Function.update (pinNf a b c e) 3 (pt (-1) (-τ))) 1 (pt 1 r) =
      pinNf a r c τ := fun r τ => by rw [nf_upd3, nf_upd1]
  constructor
  · rintro ⟨-, j, -, hk, hj, hq⟩
    obtain rfl : j = 1 := hj h4
    obtain rfl := (at0 h).1 (hk 0 (by decide) (by decide))
    obtain rfl := (at2 h).1 (hk 2 (by decide) (by decide))
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    have key : ∀ r τ, 0 ≤ r → r ≤ b → t ≤ τ → τ ≤ e →
        4 ≤ squareVocab.cls (pinNf 0 r 0 τ) ∨ τ = 0 ∧ r = 0 := by
      intro r τ r0 rb h1 h2
      have := hq (pt (-1) (-τ)) (by rw [nf3, seg_v te]; exact ⟨τ, h1, h2, rfl⟩) (pt 1 r)
        ((path1 h).2 ⟨r, r0, rb, rfl⟩)
      rw [upd, nf_target h, nf_target h, nf3, nf1, pt_inj, pt_inj] at this
      exact this.imp id fun ⟨h, h'⟩ => ⟨by linarith [h.2], h'.2⟩
    have k0 := h.k0
    have k2 := h.k2
    intro r τ r0 rb h1 h2
    have hd : |r - τ| < 2 := by
      by_contra hd
      rcases le_abs'.1 (not_lt.1 hd) with hd | hd
      · have hl := low_far (r := τ - 2) (τ := τ) (by linarith) (by linarith) (Or.inr (by ring))
        rcases key (τ - 2) τ (by linarith) (by linarith) h1 h2 with h' | h'
        · omega
        · linarith [h'.1, h'.2]
      · have hl := low_far (r := τ + 2) (τ := τ) (by linarith) (by linarith) (Or.inl rfl)
        rcases key (τ + 2) τ (by linarith) (by linarith) h1 h2 with h' | h'
        · omega
        · linarith [h'.1, h'.2]
    refine ⟨hd, fun hB => ?_⟩
    rcases key r τ r0 rb h1 h2 with h' | ⟨rfl, rfl⟩
    · have hp : 0 < r + τ := by
        refine lt_of_le_of_ne (by linarith) fun h0 => ?_
        obtain rfl : r = 0 := by linarith
        obtain rfl : τ = 0 := by linarith
        exact hex_zero hB.1
      have := cls_two (norm_zero r0 (by linarith) hd hp) hB
      omega
    · exact hex_zero hB.1
  · rintro ⟨⟨rfl, rfl⟩, hc⟩
    refine ⟨(path3 h).2 ⟨t, t0, te, rfl⟩, 1, by decide, fun k h1 h2 => ?_, fun _ => rfl, ?_⟩
    · match k, h1, h2 with
      | 0, _, _ => exact (at0 h).2 rfl
      | 1, _, h2 => exact absurd rfl h2
      | 2, _, _ => exact (at2 h).2 rfl
      | 3, h1, _ => exact absurd rfl h1
    · intro q hq r hr
      rw [nf3, seg_v te] at hq
      obtain ⟨τ, h1, h2, rfl⟩ := hq
      obtain ⟨r, r0, rb, rfl⟩ := (path1 h).1 hr
      rw [upd, nf_target h, nf_target h]
      obtain ⟨hd, hB⟩ := hc r τ r0 rb h1 h2
      by_cases hz : r = 0 ∧ τ = 0
      · obtain ⟨rfl, rfl⟩ := hz
        exact Or.inr ⟨rfl, rfl⟩
      · refine Or.inl (cls_four (norm_zero r0 (by linarith) hd ?_) hB).ge
        exact lt_of_le_of_ne (by linarith) fun h => hz ⟨by linarith, by linarith⟩

/-- The reservations of robot `3`. -/
theorem held3 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) (p : P) :
    PinHeld (pinNf a b c e) 3 p ↔
      ∃ t, p = pt (-1) (-t) ∧ 0 ≤ t ∧ t ≤ e ∧ PinMoveB a b c e t := by
  rw [held_nf h (cls_four h hn)]
  constructor
  · rintro (⟨w, hw, hp⟩ | hs)
    · exact rule3 h hn hw hp
    · obtain ⟨t, t0, te, rfl⟩ := (path3 h).1 hs.1
      obtain ⟨hf, hc⟩ := (sweep3 h hn t0 te).1 hs
      exact ⟨t, rfl, t0, te, Or.inr ⟨hf, Or.inr hc⟩⟩
  · rintro ⟨t, rfl, t0, te, rfl | ⟨hf, ⟨h1, h2, h3⟩ | hc⟩⟩
    · obtain ⟨w, hw, -⟩ := ex_rule3 h hn
      exact Or.inl ⟨w, hw, left_mem_segment ℝ _ _⟩
    · obtain ⟨w, hw, hw'⟩ := ex_rule3 h hn
      exact Or.inl ⟨w, hw, hw' hf h1 t h2 te h3⟩
    · exact Or.inr ((sweep3 h hn t0 te).2 ⟨hf, hc⟩)

/-- The reservations of robot `2`. -/
theorem held2 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) (p : P) :
    PinHeld (pinNf a b c e) 2 p ↔ ∃ t, p = pt (-t) 1 ∧ 0 ≤ t ∧ t ≤ c ∧ PinMoveA c e a b t := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, p = pt u v := ⟨p 0, p 1, pt_ext rfl rfl⟩
  rw [held_sym h.a0 h.b0 h.c0 h.e0, show (2 : Fin 4) + 2 = 0 from rfl,
    held0 h.symm fun h' => hn ⟨h'.2, h'.1⟩]
  refine exists_congr fun t => and_congr ?_ Iff.rfl
  rw [pt_inj, pt_inj]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The reservations of robot `1`. -/
theorem held1 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) (p : P) :
    PinHeld (pinNf a b c e) 1 p ↔ ∃ t, p = pt 1 t ∧ 0 ≤ t ∧ t ≤ b ∧ PinMoveB c e a b t := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, p = pt u v := ⟨p 0, p 1, pt_ext rfl rfl⟩
  rw [held_sym h.a0 h.b0 h.c0 h.e0, show (1 : Fin 4) + 2 = 3 from rfl,
    held3 h.symm fun h' => hn ⟨h'.2, h'.1⟩]
  refine exists_congr fun t => and_congr ?_ Iff.rfl
  rw [pt_inj, pt_inj]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Safety of the moves in normal coordinates -/

theorem low_square : PinLow (pinNf 0 0 0 0) := by
  have h : squareVocab.cls (pinNf 0 0 0 0) ≤ 1 := by
    refine cls_le ⟨Equiv.refl _, ?_, pt 0 0, ?_, ?_⟩
    · change sqDot (pinNf 0 0 0 0 2 - pinNf 0 0 0 0 0) (pinNf 0 0 0 0 3 - pinNf 0 0 0 0 1) = 0
      rw [nf0, nf1, nf2, nf3, dotp]; norm_num
    · change pt 0 0 ∈ segment ℝ (pinNf 0 0 0 0 0) (pinNf 0 0 0 0 2)
      rw [segment_eq_image', nf0, nf2]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, pt_ext ?_ ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
        norm_num
    · change pt 0 0 ∈ segment ℝ (pinNf 0 0 0 0 1) (pinNf 0 0 0 0 3)
      rw [segment_eq_image', nf1, nf3]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, pt_ext ?_ ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, pt1, smul_eq_mul] <;>
        norm_num
  exact ⟨by omega, by omega⟩

/-- The empty move is always held. -/
private theorem own {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : PinNorm a b c e ∨ PinLow (pinNf a b c e)) (i : Fin 4) :
    PinHeld (pinNf a b c e) i (pinNf a b c e i) := by
  have go : (∃ w, Way squareVocab (pinNf a b c e) i w) →
      PinHeld (pinNf a b c e) i (pinNf a b c e i) := fun ⟨w, hw⟩ =>
    Or.inl ⟨w, hw, left_mem_segment ℝ _ _⟩
  rcases h with h | ⟨h1, h2⟩
  · by_cases hB : PinBoth a b c e
    · exact go (way_of_two h hB i)
    · match i with
      | 0 => exact (held0 h hB _).2 ⟨a, rfl, ha, le_rfl, Or.inl rfl⟩
      | 1 => exact (held1 h hB _).2 ⟨b, rfl, hb, le_rfl, Or.inl rfl⟩
      | 2 => exact (held2 h hB _).2 ⟨c, rfl, hc, le_rfl, Or.inl rfl⟩
      | 3 => exact (held3 h hB _).2 ⟨e, rfl, he, le_rfl, Or.inl rfl⟩
  · exact go (way_of_low (nf_inj ha hb hc he) h1 h2 i)

private theorem cls_end {a b c e : ℝ} (h : PinNorm a b c e ∨ PinLow (pinNf a b c e)) :
    squareVocab.cls (pinNf a b c e) ≤ 4 := by
  rcases h with h | h
  · by_cases hB : PinBoth a b c e
    · rw [cls_two h hB]; norm_num
    · exact (cls_four h hB).le
  · exact h.1.trans (by norm_num)

private theorem safe0 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) :
    PinSafe (pinNf a b c e) 0 := by
  intro p q hp hq
  obtain ⟨t, rfl, t0, ta, ht⟩ := (held0 h hn p).1 hp
  rw [nf0, seg_h ta] at hq
  obtain ⟨s, ts, sa, rfl⟩ := hq
  rw [nf_upd0]
  have s0 := t0.trans ts
  refine ⟨nf_inj s0 h.b0 h.c0 h.e0, ?_⟩
  rcases eq_or_lt_of_le sa with rfl | sa
  · exact ⟨(cls_four h hn).le, hp, fun _ _ _ hi => hi⟩
  have hB : ∀ u v x y, PinMoveB x u a v y → y = v := by
    rintro u v x y (h' | ⟨⟨-, h'⟩, -⟩)
    · exact h'
    · linarith
  have hB' : ∀ u v x y, PinMoveB a u x v y → y = v := by
    rintro u v x y (h' | ⟨⟨h', -⟩, -⟩)
    · exact h'
    · linarith
  rcases keepA h hn ht t0 ts sa with ⟨hN, hn', h1, h2⟩ | ⟨rfl, h2, hN⟩
  · refine ⟨(cls_four hN hn').le, (held0 hN hn' _).2 ⟨t, rfl, t0, ts, h1⟩, fun i p' hi hp' => ?_⟩
    match i, hi with
    | 0, hi => exact absurd rfl hi
    | 1, _ =>
      obtain ⟨u, rfl, u0, ub, hu⟩ := (held1 h hn p').1 hp'
      exact (held1 hN hn' _).2 ⟨u, rfl, u0, ub, Or.inl (hB _ _ _ _ hu)⟩
    | 2, _ =>
      obtain ⟨u, rfl, u0, uc, hu⟩ := (held2 h hn p').1 hp'
      exact (held2 hN hn' _).2 ⟨u, rfl, u0, uc, h2 u uc hu⟩
    | 3, _ =>
      obtain ⟨u, rfl, u0, ue, hu⟩ := (held3 h hn p').1 hp'
      exact (held3 hN hn' _).2 ⟨u, rfl, u0, ue, Or.inl (hB' _ _ _ _ hu)⟩
  · have hown := own t0 h.b0 h.c0 h.e0 hN
    refine ⟨cls_end hN, hown 0, fun i p' hi hp' => ?_⟩
    match i, hi with
    | 0, hi => exact absurd rfl hi
    | 1, _ =>
      obtain ⟨u, rfl, u0, ub, hu⟩ := (held1 h hn p').1 hp'
      rw [hB _ _ _ _ hu]; exact hown 1
    | 2, _ =>
      obtain ⟨u, rfl, u0, uc, hu⟩ := (held2 h hn p').1 hp'
      rw [h2 u uc hu]; exact hown 2
    | 3, _ =>
      obtain ⟨u, rfl, u0, ue, hu⟩ := (held3 h hn p').1 hp'
      rw [hB' _ _ _ _ hu]; exact hown 3

private theorem safe3 {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) :
    PinSafe (pinNf a b c e) 3 := by
  intro p q hp hq
  obtain ⟨t, rfl, t0, te, ht⟩ := (held3 h hn p).1 hp
  rw [nf3, seg_v te] at hq
  obtain ⟨s, ts, se, rfl⟩ := hq
  rw [nf_upd3]
  have s0 := t0.trans ts
  refine ⟨nf_inj h.a0 h.b0 h.c0 s0, ?_⟩
  rcases eq_or_lt_of_le se with rfl | se
  · exact ⟨(cls_four h hn).le, hp, fun _ _ _ hi => hi⟩
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by
    rcases ht with rfl | ⟨hf, -⟩
    · linarith
    · exact hf
  rcases keepB h ht t0 ts se with ⟨hN, hn', h1, h2⟩ | ⟨rfl, h2, hN⟩
  · refine ⟨(cls_four hN hn').le, (held3 hN hn' _).2 ⟨t, rfl, t0, ts, h1⟩, fun i p' hi hp' => ?_⟩
    match i, hi with
    | 3, hi => exact absurd rfl hi
    | 0, _ =>
      obtain ⟨u, rfl, u0, ua, -⟩ := (held0 h hn p').1 hp'
      exact (held0 hN hn' _).2 ⟨u, rfl, u0, ua, Or.inl (le_antisymm ua u0)⟩
    | 1, _ =>
      obtain ⟨u, rfl, u0, ub, hu⟩ := (held1 h hn p').1 hp'
      exact (held1 hN hn' _).2 ⟨u, rfl, u0, ub, h2 u u0 ub hu⟩
    | 2, _ =>
      obtain ⟨u, rfl, u0, uc, -⟩ := (held2 h hn p').1 hp'
      exact (held2 hN hn' _).2 ⟨u, rfl, u0, uc, Or.inl (le_antisymm uc u0)⟩
  · have hN' : PinNorm 0 b 0 t ∨ PinLow (pinNf 0 b 0 t) := by
      rcases hN with hN | hN | ⟨rfl, rfl⟩
      · exact Or.inl hN
      · exact Or.inr hN
      · exact Or.inr low_square
    have hown := own le_rfl h.b0 le_rfl t0 hN'
    refine ⟨cls_end hN', hown 3, fun i p' hi hp' => ?_⟩
    match i, hi with
    | 3, hi => exact absurd rfl hi
    | 0, _ =>
      obtain ⟨u, rfl, u0, ua, -⟩ := (held0 h hn p').1 hp'
      rw [le_antisymm ua u0]; exact hown 0
    | 1, _ =>
      obtain ⟨u, rfl, u0, ub, hu⟩ := (held1 h hn p').1 hp'
      rw [h2 u u0 ub hu]; exact hown 1
    | 2, _ =>
      obtain ⟨u, rfl, u0, uc, -⟩ := (held2 h hn p').1 hp'
      rw [le_antisymm uc u0]; exact hown 2

/-- The half turn as a frame map. -/
theorem half_turn (a b c e : ℝ) :
    (fun j => (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal
      (pinNf a b c e j) - pt 0 0) = pinNf c e a b ∘ Equiv.addRight (2 : Fin 4) := by
  funext j
  fin_cases j <;> refine (frame_id (-1) 0 (by norm_num) true _ _).trans ?_ <;>
    refine (pt_inj.2 ⟨?_, ?_⟩ : _ = pt _ _) <;> simp [sgn]

private theorem safe_all {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (j : Fin 4) : PinSafe (pinNf a b c e) j := by
  have turn : ∀ i : Fin 4, PinSafe (pinNf c e a b) (i + 2) → PinSafe (pinNf a b c e) i := by
    intro i hi
    refine Tm_safe (T := fun p => (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal p
      - pt 0 0) (fun _ => rfl) (nf_inj h.a0 h.b0 h.c0 h.e0) ?_
    rw [half_turn a b c e]
    have he : (pinNf c e a b ∘ Equiv.addRight (2 : Fin 4)) ∘ (Equiv.addRight (2 : Fin 4)).symm =
        pinNf c e a b := by funext k; simp
    have := safe_perm (x := pinNf c e a b ∘ Equiv.addRight (2 : Fin 4))
      (σ := (Equiv.addRight (2 : Fin 4)).symm) (j := i + 2) (by rw [he]; exact hi)
    simpa using this
  have hs := h.symm
  have hns : ¬ PinBoth c e a b := fun h' => hn ⟨h'.2, h'.1⟩
  match j with
  | 0 => exact safe0 h hn
  | 1 => exact turn 1 (safe3 hs hns)
  | 2 => exact turn 2 (safe0 hs hns)
  | 3 => exact safe3 h hn

private theorem way_all {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (j : Fin 4) : ∃ w, Way squareVocab (pinNf a b c e) j w := by
  have mk : ∀ {a b c e : ℝ}, PinNorm a b c e → ¬ PinBoth a b c e → ∀ {i w},
      PinwheelRule squareVocab (pinNf a b c e) i w → Way squareVocab (pinNf a b c e) i w := by
    intro a b c e h hn i w hw
    exact way_of_rule (cls_four h hn) (by norm_num) (Equiv.refl _) (nf_four h) hw
  have turn : ∀ i : Fin 4, (∃ w, Way squareVocab (pinNf c e a b) (i + 2) w) →
      ∃ w, Way squareVocab (pinNf a b c e) i w := by
    rintro i ⟨w, hw⟩
    have he : (pinNf c e a b ∘ Equiv.addRight (2 : Fin 4)) ∘ (Equiv.addRight (2 : Fin 4)).symm =
        pinNf c e a b := by funext k; simp
    have h1 := way_perm squareVocab_ok (pinNf c e a b ∘ Equiv.addRight (2 : Fin 4))
      (Equiv.addRight (2 : Fin 4)).symm (i + 2) w (by rw [he]; exact hw)
    rw [← half_turn a b c e] at h1
    have hT : ∀ p, (fun p => (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal p
      - pt 0 0) p = (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal p - pt 0 0 :=
      fun _ => rfl
    obtain ⟨w', rfl⟩ := Tm_surj hT w
    refine ⟨w', (Tm_way hT (nf_inj h.a0 h.b0 h.c0 h.e0) i w').1 ?_⟩
    simpa using h1
  have hs := h.symm
  have hns : ¬ PinBoth c e a b := fun h' => hn ⟨h'.2, h'.1⟩
  match j with
  | 0 => obtain ⟨w, hw, -⟩ := ex_rule0 h hn; exact ⟨w, mk h hn hw⟩
  | 1 => obtain ⟨w, hw, -⟩ := ex_rule3 hs hns; exact turn 1 ⟨w, mk hs hns hw⟩
  | 2 => obtain ⟨w, hw, -⟩ := ex_rule0 hs hns; exact turn 2 ⟨w, mk hs hns hw⟩
  | 3 => obtain ⟨w, hw, -⟩ := ex_rule3 h hn; exact ⟨w, mk h hn hw⟩

private theorem safe_four {x : Config 4} (hx : Function.Injective x)
    (h4 : squareVocab.cls x = 4) (j : Fin 4) : PinSafe x j := by
  refine pin_reduce (Φ := fun x => ∀ j, PinSafe x j) ?_ ?_ (fun a b c e h hn => safe_all h hn)
    hx h4 j
  · intro x σ h j
    have := safe_perm (h (σ.symm j))
    rwa [Equiv.apply_symm_apply] at this
  · intro F o x hx h j
    exact Tm_safe (T := fun p => F.toLocal p - o) (fun _ => rfl) hx (h j)

private theorem ex_four {x : Config 4} (hx : Function.Injective x)
    (h4 : squareVocab.cls x = 4) (i : Fin 4) : ∃ w, Way squareVocab x i w := by
  refine pin_reduce (Φ := fun x => ∀ j, ∃ w, Way squareVocab x j w) ?_ ?_
    (fun a b c e h hn => way_all h hn) hx h4 i
  · intro x σ h j
    obtain ⟨w, hw⟩ := h (σ.symm j)
    have := way_perm squareVocab_ok x σ _ w hw
    rw [Equiv.apply_symm_apply] at this
    exact ⟨w, this⟩
  · intro F o x hx h j
    have hT : ∀ p, (fun p => F.toLocal p - o) p = F.toLocal p - o := fun _ => rfl
    obtain ⟨w, hw⟩ := h j
    obtain ⟨w', rfl⟩ := Tm_surj hT w
    exact ⟨w', (Tm_way hT hx j w').1 hw⟩

/-- In the Pinwheel class a held move causes no collision, and the class does not go up. -/
theorem squareVocab_step_four : StepAt squareVocab 4 := by
  intro x j p q hx h4 hp hq
  obtain ⟨h1, h2, -, -⟩ := safe_four hx h4 j p q (hp.pin h4) hq
  exact ⟨h1, Or.inl h2⟩

/-- In the Pinwheel class a held move keeps the reservations of all robots held, the carried ones
included. -/
theorem squareVocab_keep_four : KeepAt squareVocab 4 := by
  intro x j p q hx h4 hp hq
  obtain ⟨-, -, h3, h5⟩ := safe_four hx h4 j p q (hp.pin h4) hq
  exact ⟨h3.held, fun i p' hij hi => (h5 i p' hij (hi.pin h4)).held⟩

/-! ## Waypoints are nominal -/

private theorem fin_nf {a b c e : ℝ} (h : PinNorm a b c e) (i : Fin 4) :
    AtTarget (pinNf a b c e) i ↔ Finished (pinNf a b c e) i := by
  obtain ⟨s0, s1, s2, s3⟩ := nf_sd h.k0 h.lt.ne
  unfold Finished
  match i with
  | 0 => rw [at0 h, s0, neg_eq_zero]
  | 1 => rw [at1 h, s1, neg_eq_zero]
  | 2 => rw [at2 h, s2, neg_eq_zero]
  | 3 => rw [at3 h, s3, neg_eq_zero]

private theorem fin_iff {y : Config 4} (hy : Function.Injective y) (h4 : squareVocab.cls y = 4)
    (hs : SquareLabelling y) (i : Fin 4) : AtTarget y i ↔ Finished y i := by
  refine pin_reduce (Φ := fun x => ∀ σ : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ σ) →
    ∀ i, AtTarget (x ∘ σ) i ↔ Finished (x ∘ σ) i) ?_ ?_ ?_ hy h4 (Equiv.refl _) hs i
  · intro x σ h τ hτ j
    have he : (x ∘ σ) ∘ (τ.trans σ.symm) = x ∘ τ := by funext k; simp
    have := h (τ.trans σ.symm) (by rw [he]; exact hτ) j
    rwa [he] at this
  · intro F o x _ h σ hσ j
    have hT : ∀ p, (fun p => F.toLocal p - o) p = F.toLocal p - o := fun _ => rfl
    have h1 := h σ ((Tm_lab hT (x ∘ σ)).2 hσ) j
    have h2 := (frame_rel F o (x := x ∘ σ) (y := fun j => F.toLocal ((x ∘ σ) j) - o)
      (fun _ => rfl) hσ).2.2.1 j
    refine Iff.trans ?_ (h1.trans h2)
    have h3 := Tm_target hT hσ j
    change vertexTarget (x ∘ σ) j = (x ∘ σ) j ↔
      vertexTarget (fun j => F.toLocal ((x ∘ σ) j) - o) j = F.toLocal ((x ∘ σ) j) - o
    exact ((Tm_eq hT).symm.trans (by rw [← h3]))
  · intro a b c e h hn σ hσ j
    have h2 : σ 2 = σ 0 + 2 := by simpa using nf_perm h hσ 0
    rw [at_comp (nf_strict h) hσ, fin_nf h]
    unfold Finished
    rw [(pin_lc4_comp (nf_four h) σ hσ h2).2.1 j]

section Nominal

variable {y : Config 4} (hy : LabelledClass 4 y) (h4 : squareVocab.cls y = 4)
  (hi : Function.Injective y) (hd : dist (y 0) (y 2) < dist (y 1) (y 3)) {σ : Fin 4 ≃ Fin 4}
  (hs : SquareLabelling (y ∘ σ)) (ho : ∀ i, σ (i + 2) = σ i + 2) (h0 : σ 0 = 0 ∨ σ 0 = 2)
include ho h0

private theorem hex_comp (z : P) :
    InThin ((y ∘ σ) 1) ((y ∘ σ) 3) z ↔ InThin (y 1) (y 3) z := by
  have h2 : σ 2 = σ 0 + 2 := by simpa using ho 0
  have h3 : σ 3 = σ 1 + 2 := by simpa using ho 1
  have h1 : σ 1 = 1 ∨ σ 1 = 3 := by
    have n1 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    have n2 := σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    rw [h2] at n2
    revert n1 n2
    generalize σ 1 = u
    rcases h0 with h | h <;> rw [h] <;> revert u <;> decide
  simp only [Function.comp_apply, h3]
  rcases h1 with h | h <;> rw [h]
  · exact Iff.rfl
  · exact ⟨pin_inThin_symm, pin_inThin_symm⟩

include hy h4 hi hd hs

/-- A plan for the relabelled configuration is a nominal waypoint. -/
private theorem nom_plan {k : Fin 4} {w : P} {d : Config 4}
    (hp : dist ((y ∘ σ) 0) ((y ∘ σ) 2) < dist ((y ∘ σ) 1) ((y ∘ σ) 3) →
      ((Finished (y ∘ σ) 0 ∧ Finished (y ∘ σ) 2) ↔ (AtTarget y 0 ∧ AtTarget y 2)) →
      PinwheelPlan (y ∘ σ) d)
    (hw : w ∈ segment ℝ (y (σ k)) (d k)) : squareVocab.nominal y (σ k) w := by
  have h2 : σ 2 = σ 0 + 2 := by simpa using ho 0
  have h3 : σ 3 = σ 1 + 2 := by simpa using ho 1
  have h1 : σ 1 = 1 ∨ σ 1 = 3 := by
    have n1 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    have n2 := σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    rw [h2] at n2
    revert n1 n2
    generalize σ 1 = u
    rcases h0 with h | h <;> rw [h] <;> revert u <;> decide
  have hd1 : dist ((y ∘ σ) 0) ((y ∘ σ) 2) = dist (y 0) (y 2) := by
    simp only [Function.comp_apply, h2]
    rcases h0 with h | h <;> rw [h]
    · rfl
    · exact dist_comm _ _
  have hd2 : dist ((y ∘ σ) 1) ((y ∘ σ) 3) = dist (y 1) (y 3) := by
    simp only [Function.comp_apply, h3]
    rcases h1 with h | h <;> rw [h]
    · rfl
    · exact dist_comm _ _
  have hfin : (AtTarget (y ∘ σ) 0 ∧ AtTarget (y ∘ σ) 2) ↔ (AtTarget y 0 ∧ AtTarget y 2) := by
    rw [at_comp hy.1 hs, at_comp hy.1 hs, h2]
    rcases h0 with h | h <;> rw [h]
    · exact Iff.rfl
    · exact and_comm
  have h4' : squareVocab.cls (y ∘ σ) = 4 := (cls_comp y σ).trans h4
  have hc : classOf y = 4 := h4
  have hP := hp (by rw [hd1, hd2]; exact hd) (by
    rw [← fin_iff (hi.comp σ.injective) h4' hs, ← fin_iff (hi.comp σ.injective) h4' hs]
    exact hfin)
  refine ⟨σ, d, ?_, ?_, ?_⟩
  · rw [hc]; exact (pin_lc4_comp hy σ hs h2).1
  · rw [hc]; exact hP
  · rw [hc, ite_eq_right (by norm_num), Equiv.symm_apply_apply]; exact hw

/-- The moves of the robots `1` and `3`. -/
private theorem nom_fin (f0 : AtTarget y 0) (f2 : AtTarget y 2)
    (x2 : ¬ InThin (y 1) (y 3) (y (σ 2)))
    (x0 : InThin (y 1) (y 3) (y (σ 0)) → dist (y (σ 1)) (y (σ 0)) < dist (y (σ 1)) (y (σ 2)))
    {w : P} (hw : w ∈ segment ℝ (y (σ 1)) (vertexTarget y (σ 1))) :
    squareVocab.nominal y (σ 1) w := by
  have hx := hex_comp ho h0 (y := y)
  rw [← target_comp hy.1 hs] at hw
  by_cases hx0 : InThin (y 1) (y 3) (y (σ 0))
  · refine nom_plan hy h4 hi hd hs ho h0
      (d := fun j => if j = 1 then vertexTarget (y ∘ σ) 1 else (y ∘ σ) j)
      (fun hd' hf => ⟨hd', ?_⟩) (by simpa using hw)
    rw [ite_eq_left (hf.2 ⟨f0, f2⟩)]
    exact Or.inl ⟨(hx _).2 hx0, fun h => x2 ((hx _).1 h), x0 hx0, by simp,
      fun j hj => by simp [hj]⟩
  · refine nom_plan hy h4 hi hd hs ho h0
      (d := fun j => if j = 1 then vertexTarget (y ∘ σ) 1 else
        if j = 3 then vertexTarget (y ∘ σ) 3 else (y ∘ σ) j)
      (fun hd' hf => ⟨hd', ?_⟩) (by simpa using hw)
    rw [ite_eq_left (hf.2 ⟨f0, f2⟩)]
    exact Or.inr ⟨fun h => hx0 ((hx _).1 h), fun h => x2 ((hx _).1 h), by simp, by simp,
      fun j h1 h3 => by simp [h1, h3]⟩

/-- The moves of the robots `0` and `2`. -/
private theorem nom_go (hf : ¬ (AtTarget y 0 ∧ AtTarget y 2)) {w p : P}
    (hw : w ∈ segment ℝ (y (σ 0)) p)
    (hp : squareVocab.blocked y (σ 0) p ∨
      (∀ p, ¬ squareVocab.blocked y (σ 0) p ∧ ¬ squareVocab.blocked y (σ 2) p) ∧
        (squareVocab.hindered y (σ 0) p ∨
          (∀ p, ¬ squareVocab.hindered y (σ 0) p ∧ ¬ squareVocab.hindered y (σ 2) p) ∧
            p = vertexTarget y (σ 0))) :
    squareVocab.nominal y (σ 0) w := by
  have hb : ∀ i p, BlockedAt (y ∘ σ) i p ↔ squareVocab.blocked y (σ i) p :=
    blocked_comp hy.1 hs
  have hh : ∀ i p, HinderedAt (y ∘ σ) i p ↔ squareVocab.hindered y (σ i) p :=
    hindered_comp hy.1 hs
  rcases hp with hp | ⟨hb', hp | ⟨hh', rfl⟩⟩
  · refine nom_plan hy h4 hi hd hs ho h0 (d := fun j => if j = 0 then p else (y ∘ σ) j)
      (fun hd' hf' => ⟨hd', ?_⟩) (by simpa using hw)
    rw [ite_eq_right fun h => hf (hf'.1 h)]
    exact Or.inl ⟨p, (hb 0 p).2 hp, by simp, fun j hj => by simp [hj]⟩
  · refine nom_plan hy h4 hi hd hs ho h0 (d := fun j => if j = 0 then p else (y ∘ σ) j)
      (fun hd' hf' => ⟨hd', ?_⟩) (by simpa using hw)
    rw [ite_eq_right fun h => hf (hf'.1 h)]
    exact Or.inr ⟨fun q => ⟨fun h => (hb' q).1 ((hb 0 q).1 h), fun h => (hb' q).2 ((hb 2 q).1 h)⟩,
      Or.inl ⟨p, (hh 0 p).2 hp, by simp, fun j hj => by simp [hj]⟩⟩
  · rw [← target_comp hy.1 hs] at hw
    refine nom_plan hy h4 hi hd hs ho h0
      (d := fun j => if j = 0 then vertexTarget (y ∘ σ) 0 else
        if j = 2 then vertexTarget (y ∘ σ) 2 else (y ∘ σ) j)
      (fun hd' hf' => ⟨hd', ?_⟩) (by simpa using hw)
    rw [ite_eq_right fun h => hf (hf'.1 h)]
    exact Or.inr ⟨fun q => ⟨fun h => (hb' q).1 ((hb 0 q).1 h), fun h => (hb' q).2 ((hb 2 q).1 h)⟩,
      Or.inr ⟨fun q => ⟨fun h => (hh' q).1 ((hh 0 q).1 h), fun h => (hh' q).2 ((hh 2 q).1 h)⟩,
        by simp, by simp, fun j h1 h3 => by simp [h1, h3]⟩⟩

end Nominal

private theorem halfway_mem (y : Config 4) (i j : Fin 4) (hle : excess y j ≤ excess y i + 2) :
    halfwayStop y i j ∈ segment ℝ (y i) (vertexTarget y i) := by
  unfold halfwayStop
  split_ifs with h
  · unfold slide
    rw [segment_symm, segment_eq_image']
    have h0 : 0 < excess y i + excess y j - 2 ∨ excess y i + excess y j - 2 ≤ 0 := lt_or_ge _ _
    have hi : 0 ≤ excess y i := by unfold excess; positivity
    refine ⟨_, ⟨div_nonneg (by linarith) hi, div_le_one_of_le₀ (by linarith) hi⟩, rfl⟩
  · exact right_mem_segment ℝ _ _

private theorem excess_nf {a b c e : ℝ} (h : PinNorm a b c e) :
    excess (pinNf a b c e) 0 = a ∧ excess (pinNf a b c e) 1 = b ∧ excess (pinNf a b c e) 2 = c ∧
      excess (pinNf a b c e) 3 = e := by
  unfold excess
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [nf_target h, nf_centre h] <;>
    simp only [nf0, nf1, nf2, nf3, dist_pt]
  · simp [Real.sqrt_sq h.a0]
  · simp [Real.sqrt_sq h.b0]
  · simp [Real.sqrt_sq h.c0]
  · simp [Real.sqrt_sq h.e0]

private theorem excess_le {y : Config 4} (hy : Function.Injective y) (h4 : squareVocab.cls y = 4)
    (hs : SquareLabelling y) (f0 : AtTarget y 0) (f2 : AtTarget y 2) (i : Fin 4) :
    excess y (i + 2) ≤ excess y i + 2 := by
  refine pin_reduce (Φ := fun x => ∀ σ : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ σ) →
    AtTarget (x ∘ σ) 0 → AtTarget (x ∘ σ) 2 → ∀ i, excess (x ∘ σ) (i + 2) ≤ excess (x ∘ σ) i + 2)
    ?_ ?_ ?_ hy h4 (Equiv.refl _) hs f0 f2 i
  · intro x σ h τ hτ g0 g2 j
    have he : (x ∘ σ) ∘ (τ.trans σ.symm) = x ∘ τ := by funext k; simp
    have := h (τ.trans σ.symm)
    rw [he] at this
    exact this hτ g0 g2 j
  · intro F o x _ h σ hσ g0 g2 j
    have hT : ∀ p, (fun p => F.toLocal p - o) p = F.toLocal p - o := fun _ => rfl
    have at' : ∀ j, AtTarget (x ∘ σ) j → AtTarget (fun j => F.toLocal ((x ∘ σ) j) - o) j :=
      fun j hj => (Tm_target hT hσ j).trans ((Tm_eq hT).2 hj)
    have h1 := h σ ((Tm_lab hT (x ∘ σ)).2 hσ) (at' 0 g0) (at' 2 g2) j
    have ex : ∀ j, excess (fun j => F.toLocal ((x ∘ σ) j) - o) j = excess (x ∘ σ) j := by
      intro j
      have hc : targetCentre (fun j => F.toLocal ((x ∘ σ) j) - o) =
          F.toLocal (targetCentre (x ∘ σ)) - o := cf_tc F o (fun _ => rfl) (cf_hX hσ)
      unfold excess
      rw [hc, show vertexTarget (fun j => F.toLocal ((x ∘ σ) j) - o) j = _ from
        Tm_target hT hσ j]
      simp only [dist_sub_right, PatternFormation.Shared.frame_dist_toLocal]
      exact mul_div_mul_left _ _ F.scale_pos.ne'
    have h2 : excess (fun j => F.toLocal ((x ∘ σ) j) - o) (j + 2) ≤
      excess (fun j => F.toLocal ((x ∘ σ) j) - o) j + 2 := h1
    rwa [ex, ex] at h2
  · intro a b c e h hn σ hσ g0 g2 j
    have ho := nf_perm h hσ
    have ex : ∀ j, excess (pinNf a b c e ∘ σ) j = excess (pinNf a b c e) (σ j) := by
      intro j
      unfold excess
      rw [centre_comp (nf_strict h) hσ ho, target_comp (nf_strict h) hσ]
      rfl
    rw [at_comp (nf_strict h) hσ] at g0 g2
    rw [show σ 2 = σ 0 + 2 by simpa using ho 0] at g2
    have hac : a = 0 ∧ c = 0 := by
      have hbe : ¬ (b = 0 ∧ e = 0) := fun h' => by linarith [h.a0, h.c0, h.lt, h'.1, h'.2]
      revert g0 g2
      generalize σ 0 = u
      intro g0 g2
      match u, g0, g2 with
      | 0, g0, g2 => exact ⟨(at0 h).1 g0, (at2 h).1 g2⟩
      | 1, g0, g2 => exact absurd ⟨(at1 h).1 g0, (at3 h).1 g2⟩ hbe
      | 2, g0, g2 => exact ⟨(at0 h).1 g2, (at2 h).1 g0⟩
      | 3, g0, g2 => exact absurd ⟨(at1 h).1 g2, (at3 h).1 g0⟩ hbe
    obtain ⟨rfl, rfl⟩ := hac
    obtain ⟨e0, e1, e2, e3⟩ := excess_nf h
    have k0 := h.k0
    have k2 := h.k2
    rw [ex, ex, ho]
    generalize σ j = u
    match u with
    | 0 => rw [show (0 : Fin 4) + 2 = 2 from rfl, e0, e2]; norm_num
    | 1 => rw [show (1 : Fin 4) + 2 = 3 from rfl, e1, e3]; linarith
    | 2 => rw [show (2 : Fin 4) + 2 = 0 from rfl, e0, e2]; norm_num
    | 3 => rw [show (3 : Fin 4) + 2 = 1 from rfl, e1, e3]; linarith

private theorem rule_nominal {y : Config 4} (hy : LabelledClass 4 y)
    (h4 : squareVocab.cls y = 4) (hi : Function.Injective y) {i : Fin 4} {w : P}
    (hr : PinwheelRule squareVocab y i w) : squareVocab.nominal y i w := by
  have stay : w = y i → squareVocab.nominal y i w := by
    rintro rfl
    obtain ⟨e, d, he, hp⟩ := paper_plan_exists hi
    have hc : classOf y = 4 := h4
    exact ⟨e, d, he, hp, by rw [ite_eq_right (by rw [hc]; norm_num)]; exact left_mem_segment ℝ _ _⟩
  obtain ⟨hd, hr⟩ := hr
  have s2 := (pin_s02_data hy).1
  have s3 := (pin_r13_data hy).1
  have s4 := (pin_r13_data s2).1
  have o0 : ∀ i : Fin 4, Equiv.refl (Fin 4) (i + 2) = Equiv.refl (Fin 4) i + 2 := by decide
  have o2 : ∀ i : Fin 4, pinS02 (i + 2) = pinS02 i + 2 := by decide
  have o3 : ∀ i : Fin 4, pinR13 (i + 2) = pinR13 i + 2 := by decide
  have o4 : ∀ i : Fin 4, (pinR13.trans pinS02) (i + 2) = (pinR13.trans pinS02) i + 2 := by decide
  rcases hr with ⟨f0, f2, ⟨-, hw⟩ | ⟨hc, hw⟩⟩ | ⟨hf, ⟨-, hw⟩ | ⟨h02, hr⟩⟩
  · exact stay hw
  · simp only [not_or, not_exists, not_and, not_le] at hc
    obtain ⟨n0, n2, -, hm⟩ := hc
    have h13 : i = 1 ∨ i = 3 := by
      clear hm hw stay
      revert n0 n2
      revert i
      decide
    have hw' : w ∈ segment ℝ (y i) (vertexTarget y i) :=
      seg_sub (halfway_mem y i (i + 2) (excess_le hi h4 hy.1 f0 f2 i)) hw.1
    have m0 := hm 0 (Or.inl rfl)
    have m2 := hm 2 (Or.inr rfl)
    change InThin (y 1) (y 3) (y 0) → dist (y i) (y 0) < dist (y i) (y 2) at m0
    change InThin (y 1) (y 3) (y 2) → dist (y i) (y 2) < dist (y i) (y 0) at m2
    by_cases x2 : InThin (y 1) (y 3) (y 2)
    · have x0 : ¬ InThin (y 1) (y 3) (y 0) := fun h => lt_asymm (m0 h) (m2 x2)
      rcases h13 with rfl | rfl
      · exact nom_fin hy h4 hi hd (σ := pinS02) s2.1 o2 (Or.inr rfl) f0 f2 x0 m2 hw'
      · exact nom_fin hy h4 hi hd (σ := pinR13.trans pinS02) s4.1 o4 (Or.inr rfl) f0 f2 x0 m2 hw'
    · rcases h13 with rfl | rfl
      · exact nom_fin hy h4 hi hd (σ := Equiv.refl _) hy.1 o0 (Or.inl rfl) f0 f2 x2 m0 hw'
      · exact nom_fin hy h4 hi hd (σ := pinR13) s3.1 o3 (Or.inl rfl) f0 f2 x2 m0 hw'
  · exact stay hw
  · have key : ∀ p, w ∈ segment ℝ (y i) p → (squareVocab.blocked y i p ∨
        (∀ p, ¬ squareVocab.blocked y i p ∧ ¬ squareVocab.blocked y (i + 2) p) ∧
          (squareVocab.hindered y i p ∨
            (∀ p, ¬ squareVocab.hindered y i p ∧ ¬ squareVocab.hindered y (i + 2) p) ∧
              p = vertexTarget y i)) → squareVocab.nominal y i w := by
      intro p hw hp
      rcases h02 with rfl | rfl
      · exact nom_go hy h4 hi hd (σ := Equiv.refl _) hy.1 o0 (Or.inl rfl) hf hw hp
      · exact nom_go hy h4 hi hd (σ := pinS02) s2.1 o2 (Or.inr rfl) hf hw hp
    rcases hr with ⟨p, hp, hw⟩ | ⟨-, -, hw⟩ | ⟨hb, ⟨p, hp, hw⟩ | ⟨-, -, hw⟩ | ⟨hh, hw⟩⟩
    · exact key p hw.1 (Or.inl hp)
    · exact stay hw
    · exact key p hw.1 (Or.inr ⟨hb, Or.inl hp⟩)
    · exact stay hw
    · rcases hw with ⟨-, hw⟩ | ⟨-, -, hw⟩ | ⟨-, -, hw⟩
      · exact key _ hw.1 (Or.inr ⟨hb, Or.inr ⟨hh, rfl⟩⟩)
      · exact key _ hw.1 (Or.inr ⟨hb, Or.inr ⟨hh, rfl⟩⟩)
      · exact stay hw

/-- In the Pinwheel class every robot has a waypoint, and every waypoint is nominal. -/
theorem squareVocab_way_four : WayAt squareVocab 4 := by
  intro x i hx h4
  refine ⟨ex_four hx h4 i, ?_⟩
  rintro w (⟨h1, -⟩ | ⟨-, e, hl, hr⟩)
  · omega
  · rw [h4] at hl hr
    have := squareVocab_ok.nominal_perm x e (e.symm i) w
      (rule_nominal hl ((cls_comp x e).trans h4) (hx.comp e.injective) hr)
    rwa [Equiv.apply_symm_apply] at this

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
