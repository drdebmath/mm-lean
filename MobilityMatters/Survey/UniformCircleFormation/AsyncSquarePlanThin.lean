module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses

@[expose] public section

/-!
# Mamino square plans: Thin Hexagon nominal destinations

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Thin Hexagon, pp. 3–4 | `thin_plan_exists` | PROVED |

Its conclusion is the corresponding plan of `AsyncSquarePlans.lean`, unfolded; that file imports this one.

Axis robots `x 0`, `x 1` stay. A robot on the axis lies strictly between them (injectivity and
`InThin`) and escapes perpendicular to the axis by the finite positive amount
`thinSin * α * (1 - α) * |b - a|`, where `α ∈ (0, 1)` is its relative position along the axis;
the escape stays in the closed hexagon `InThin` (`thin_escape`), on the side opposite the other
robot when that one is off the axis. Opposite sides use the explicit haven formula; on the same
side the beacon assignment of smaller total length is chosen (ties allowed).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- The hexagon constants are in range: `thinSin` is positive and `thinCos` lies in `[0, 1]`
(both are the sine and cosine of `5π/36`, divided by 4). Used in `thin_escape`. -/
theorem thin_consts : 0 < thinSin ∧ 0 ≤ thinCos ∧ thinCos ≤ 1 := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold thinSin
    have := Real.sin_pos_of_pos_of_lt_pi (x := 5 * Real.pi / 36) (by positivity) (by linarith)
    linarith
  · unfold thinCos
    have := Real.cos_nonneg_of_mem_Icc (x := 5 * Real.pi / 36) ⟨by linarith, by linarith⟩
    linarith
  · unfold thinCos
    have := Real.cos_le_one (5 * Real.pi / 36)
    linarith

/-- `sqDot` is additive in its second argument. Used in `thin_escape`. -/
theorem thin_dot_add_r (u v w : P) : sqDot u (v + w) = sqDot u v + sqDot u w :=
  inner_add_right u v w

/-- `sqDot` is subtractive in its second argument. Used in `thin_escape`. -/
theorem thin_dot_sub_r (u v w : P) : sqDot u (v - w) = sqDot u v - sqDot u w :=
  inner_sub_right u v w

/-- A vector `u` with `sqDot d u = 0` and `sqCross d u = 0` is zero, for any nonzero `d`
(its components along `d` and along the quarter turn of `d` both vanish). Used in `thin_escape`. -/
theorem thin_zero {d u : P} (hd : d ≠ 0) (h1 : sqDot d u = 0) (h2 : sqCross d u = 0) :
    u = 0 := by
  have hw := dot_self_pos hd
  rw [dot_eq] at hw h1
  unfold sqCross at h2
  rw [dot_eq, qt0, qt1] at h2
  have e0 : (d 0 * d 0 + d 1 * d 1) * u 0 = 0 := by linear_combination d 0 * h1 - d 1 * h2
  have e1 : (d 0 * d 0 + d 1 * d 1) * u 1 = 0 := by linear_combination d 1 * h1 + d 0 * h2
  have u0 : u 0 = 0 := (mul_eq_zero.mp e0).resolve_left hw.ne'
  have u1 : u 1 = 0 := (mul_eq_zero.mp e1).resolve_left hw.ne'
  apply P_ext
  · rw [u0]; simp
  · rw [u1]; simp

/-- A robot on the open axis segment escapes perpendicular to the axis, inside the closed
hexagon, to the side opposite the sign of `σ`. -/
theorem thin_escape {a b z : P} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hin : InThin a b z) (hz : orient a b z = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ y, InThin a b y ∧ y ≠ z ∧ sqDot (y - z) (b - a) = 0 ∧ orient a b y * σ < 0 := by
  obtain ⟨hS, hC0, hC1⟩ := thin_consts
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hw : 0 < sqDot (b - a) (b - a) := dot_self_pos hd
  have hin' := hin
  simp only [InThin] at hin'
  obtain ⟨hs0, hsw, -⟩ := hin'
  have hcz : sqCross (b - a) (z - a) = 0 := hz
  have hcz' : sqDot (quarterTurn (b - a)) (z - a) = 0 := hz
  have hs_pos : 0 < sqDot (b - a) (z - a) := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp (thin_zero hd h.symm hcz)) hza
  have hs_lt : sqDot (b - a) (z - a) < sqDot (b - a) (b - a) := by
    rcases hsw.lt_or_eq with h | h
    · exact h
    · exfalso
      have hzb' : z - b = (z - a) - (b - a) := by abel
      apply hzb
      apply sub_eq_zero.mp
      apply thin_zero hd
      · rw [hzb', thin_dot_sub_r, h, sub_self]
      · unfold sqCross
        rw [hzb', thin_dot_sub_r, hcz', dot_qt_self', sub_self]
  obtain ⟨α, hα, hα0, hα1⟩ : ∃ α : ℝ, α * sqDot (b - a) (b - a) = sqDot (b - a) (z - a) ∧
      0 < α ∧ α < 1 :=
    ⟨sqDot (b - a) (z - a) / sqDot (b - a) (b - a), by field_simp, div_pos hs_pos hw,
      (div_lt_one hw).mpr hs_lt⟩
  have ht0 : 0 < thinSin * α * (1 - α) := by
    have : 0 < 1 - α := by linarith
    positivity
  obtain ⟨t, htabs, htσ⟩ : ∃ t : ℝ, |t| = thinSin * α * (1 - α) ∧ t * σ < 0 := by
    by_cases hpos : 0 < σ
    · refine ⟨-(thinSin * α * (1 - α)), by rw [abs_neg, abs_of_pos ht0], ?_⟩
      nlinarith
    · have hneg : σ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hσ
      exact ⟨thinSin * α * (1 - α), abs_of_pos ht0, mul_neg_of_pos_of_neg ht0 hneg⟩
  have htne : t ≠ 0 := by
    intro e
    rw [e, abs_zero] at htabs
    linarith
  have hya : z + t • quarterTurn (b - a) - a = (z - a) + t • quarterTurn (b - a) := by abel
  have hS' : sqDot (b - a) (z + t • quarterTurn (b - a) - a) = sqDot (b - a) (z - a) := by
    rw [hya, thin_dot_add_r, dot_smul_r, dot_qt_self]
    ring
  have hC' : sqCross (b - a) (z + t • quarterTurn (b - a) - a) =
      t * sqDot (b - a) (b - a) := by
    unfold sqCross
    rw [hya, thin_dot_add_r, dot_smul_r, dot_qt_qt, hcz']
    ring
  refine ⟨z + t • quarterTurn (b - a), ?_, ?_, ?_, ?_⟩
  · simp only [InThin]
    rw [hS', hC', abs_mul, htabs, abs_of_pos hw, ← hα]
    have hw' := hw
    have h1 : α * (1 - α) ≤ 1 := by nlinarith
    have h2 : 0 ≤ 1 - thinCos * (1 - α) := by nlinarith
    have h3 : 0 ≤ 1 - thinCos * α := by nlinarith
    have hp1 := mul_pos hS hw
    have hp2 := mul_pos (mul_pos hS hα0) hw
    have hp3 : 0 < thinSin * (1 - α) * sqDot (b - a) (b - a) :=
      mul_pos (mul_pos hS (by linarith)) hw
    refine ⟨by positivity, by nlinarith, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hp1.le (sub_nonneg.mpr h1)]
    · nlinarith [mul_nonneg hp2.le h2]
    · nlinarith [mul_nonneg hp3.le h3]
  · intro e
    have h0 : z + t • quarterTurn (b - a) - z = 0 := by rw [e, sub_self]
    have h1 : z + t • quarterTurn (b - a) - z = t • quarterTurn (b - a) := by abel
    rw [h1] at h0
    rcases smul_eq_zero.mp h0 with h | h
    · exact htne h
    · exact qt_ne hd h
  · have h1 : z + t • quarterTurn (b - a) - z = t • quarterTurn (b - a) := by abel
    rw [h1, dot_smul, dot_qt_self', mul_zero]
  · show sqCross (b - a) (z + t • quarterTurn (b - a) - a) * σ < 0
    rw [hC']
    nlinarith

open Classical in
/-- Nominal destinations for a Thin Hexagon configuration of four distinct robots: robots 0 and 1
stay; a robot on the axis escapes perpendicular to it inside `InThin` (to the side opposite the
other robot when that one is off the axis); robots on opposite sides go to the haven midpoints
of their side's beacons; robots on the same side take the beacon assignment of smaller total
distance. Used in `AsyncSquarePlans.lean`. -/
theorem thin_plan_exists {x : Config 4} (hx : Function.Injective x)
    (h : LabelledClass 2 x) :
    ∃ d : Config 4,
      let a := x 0
      let b := x 1
      let side := orient a b
      let haven := fun s => midpoint ℝ (beacon a b true s) (beacon a b false s)
      let escape := fun i : Fin 4 =>
        InThin a b (d i) ∧ d i ≠ x i ∧ sqDot (d i - x i) (b - a) = 0
      d 0 = a ∧ d 1 = b ∧
        if side (x 2) = 0 then
          if side (x 3) = 0 then escape 2 ∧ escape 3
          else escape 2 ∧ side (d 2) * side (x 3) < 0 ∧ d 3 = x 3
        else if side (x 3) = 0 then
          escape 3 ∧ side (d 3) * side (x 2) < 0 ∧ d 2 = x 2
        else if side (x 2) * side (x 3) < 0 then
          let h₂ := haven (decide (0 < side (x 2)))
          let h₃ := haven (decide (0 < side (x 3)))
          d 2 = (if x 3 = h₃ ∨ dist (x 2) h₂ ≤ dist (x 3) h₃ then h₂ else x 2) ∧
          d 3 = (if x 2 = h₂ ∨ dist (x 3) h₃ ≤ dist (x 2) h₂ then h₃ else x 3)
        else
          ∃ nearA : Bool,
            let s := decide (0 < side (x 2))
            let p := beacon a b nearA s
            let q := beacon a b (!nearA) s
            d 2 = p ∧ d 3 = q ∧
              dist (x 2) p + dist (x 3) q ≤ dist (x 2) q + dist (x 3) p := by
  have hne : ∀ i j : Fin 4, i ≠ j → x i ≠ x j := fun i j hij e => hij (hx e)
  have h01 := hne 0 1 (by decide)
  have hT : ThinHexagon x := h
  obtain ⟨h2in, h3in, -⟩ := hT
  by_cases c2 : orient (x 0) (x 1) (x 2) = 0
  · by_cases c3 : orient (x 0) (x 1) (x 3) = 0
    · obtain ⟨y2, e2⟩ := thin_escape h01 (hne 2 0 (by decide)) (hne 2 1 (by decide)) h2in c2
        (one_ne_zero (α := ℝ))
      obtain ⟨y3, e3⟩ := thin_escape h01 (hne 3 0 (by decide)) (hne 3 1 (by decide)) h3in c3
        (one_ne_zero (α := ℝ))
      refine ⟨![x 0, x 1, y2, y3], ?_⟩
      dsimp only
      rw [ite_eq_left c2, ite_eq_left c3]
      exact ⟨rfl, rfl, ⟨e2.1, e2.2.1, e2.2.2.1⟩, ⟨e3.1, e3.2.1, e3.2.2.1⟩⟩
    · obtain ⟨y2, e2⟩ := thin_escape h01 (hne 2 0 (by decide)) (hne 2 1 (by decide)) h2in c2 c3
      refine ⟨![x 0, x 1, y2, x 3], ?_⟩
      dsimp only
      rw [ite_eq_left c2, ite_eq_right c3]
      exact ⟨rfl, rfl, ⟨e2.1, e2.2.1, e2.2.2.1⟩, e2.2.2.2, rfl⟩
  · by_cases c3 : orient (x 0) (x 1) (x 3) = 0
    · obtain ⟨y3, e3⟩ := thin_escape h01 (hne 3 0 (by decide)) (hne 3 1 (by decide)) h3in c3 c2
      refine ⟨![x 0, x 1, x 2, y3], ?_⟩
      dsimp only
      rw [ite_eq_right c2, ite_eq_left c3]
      exact ⟨rfl, rfl, ⟨e3.1, e3.2.1, e3.2.2.1⟩, e3.2.2.2, rfl⟩
    · by_cases c23 : orient (x 0) (x 1) (x 2) * orient (x 0) (x 1) (x 3) < 0
      · refine ⟨![x 0, x 1,
          (if x 3 = midpoint ℝ (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 3))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 3)))) ∨
              dist (x 2) (midpoint ℝ
                (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2))))) ≤
              dist (x 3) (midpoint ℝ
                (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 3))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 3)))))
            then midpoint ℝ (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2))))
            else x 2),
          (if x 2 = midpoint ℝ (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2)))) ∨
              dist (x 3) (midpoint ℝ
                (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 3))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 3))))) ≤
              dist (x 2) (midpoint ℝ
                (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2)))))
            then midpoint ℝ (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 3))))
                (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 3))))
            else x 3)], ?_⟩
        dsimp only
        rw [ite_eq_right c2, ite_eq_right c3, ite_eq_left c23]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases hle :
          dist (x 2) (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2)))) +
            dist (x 3) (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2)))) ≤
          dist (x 2) (beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2)))) +
            dist (x 3) (beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))))
        · refine ⟨![x 0, x 1,
            beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2))),
            beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2)))], ?_⟩
          dsimp only
          rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c23]
          exact ⟨rfl, rfl, true, rfl, rfl, hle⟩
        · refine ⟨![x 0, x 1,
            beacon (x 0) (x 1) false (decide (0 < orient (x 0) (x 1) (x 2))),
            beacon (x 0) (x 1) true (decide (0 < orient (x 0) (x 1) (x 2)))], ?_⟩
          dsimp only
          rw [ite_eq_right c2, ite_eq_right c3, ite_eq_right c23]
          exact ⟨rfl, rfl, false, rfl, rfl, le_of_lt (not_le.mp hle)⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
