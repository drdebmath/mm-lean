module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareVocab
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareThinExit
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: the Thin Hexagon class of the cautious policy

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves the three proof tasks of class 2 for the
intended vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule; nominal move of Mamino2016Square §4, Thin Hexagon, pp. 3–4 | `squareVocab_way_two` : `WayAt squareVocab 2` | PROVED | none beyond those in `WayAt` (distinct positions, class 2) |
| own invariant #6923; the exit to Scissors is the one in the proof of Mamino2016Square Theorem 8, p. 6 | `squareVocab_step_two` : `StepAt squareVocab 2` | PROVED | none beyond those in `StepAt` (distinct positions, class 2, `Held`, a point of the booked segment) |
| own invariant #6923 | `squareVocab_keep_two` : `KeepAt squareVocab 2` | PROVED | none beyond those in `KeepAt` (as `StepAt`, and `Held` for the other robot) |

## Proof

Let `a`, `b` be the ends of the main diagonal. Every point is `twPt a b s h`: abscissa `s` along the
diagonal and height `h` over it, in units of the diagonal (`TwCfg` for a whole configuration). The
ends stay, so only the two inner robots move.

* `twHold` lists the nontrivial held moves of an inner robot in coordinates: an escape, a move
  towards the haven, a move towards a beacon. It covers the waypoints (`inner_hold`) and the first
  two cases of `Carried`, which are those of `ThinCarry` (`held_split`). The third case of
  `Carried`, a `SweepCarry`, needs class 4 or 5, so it does not occur at the start of a step.
* `hold_self`, `hold_other`, `hold_safe`, `hold_hex`: after a part of a held move, the rest of the
  move and the held move of the partner are still in `twHold`, the robots are at distinct positions,
  and the mover is in the thin hexagon.
* `cfg_cls`: the configuration is then Orthogonal (same foot, not strictly on one side), or Thin
  Hexagon, or the inner robots stand on adjacent beacons and the class is 5 (Scissors).
* `hold_held`: in each of these three classes a move in `twHold` is `Held`. In the Orthogonal class
  it lies on the way to the nominal destination (`ortho_held`), in class 5 it is trivial.
* `ends_eq`, `hold_transfer`: the main diagonal is the only pair of robots at the largest distance.
  So two reservations made with different labellings agree up to a half turn and the exchange of the
  inner robots.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans

/-! ## Lengths, beacon gaps and haven distances in the frame of the main diagonal -/

/-- The length of the vector `(x, y)`. -/
noncomputable def twLen (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

/-- `beaconGap` of the point with abscissa `s` and height `y`, on the side of `y > 0`, in units of
the main diagonal. -/
noncomputable def twGap (s y : ℝ) : ℝ :=
  twLen (s - thinCos) (thinSin - y) - twLen (s - (1 - thinCos)) (thinSin - y)

/-- The distance of the point `(s, y)` to the haven of its side, in units of the main diagonal. -/
noncomputable def twHav (s y : ℝ) : ℝ := twLen (s - 1 / 2) (thinSin - y)

theorem cb : 0.225 < thinCos ∧ thinCos ≤ 0.25 ∧ 0.1035 < thinSin ∧ thinSin < 0.11 :=
  SquareThinExit.cs_bounds

private theorem len_sq (x y : ℝ) : twLen x y ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)

theorem len_nn (x y : ℝ) : 0 ≤ twLen x y := Real.sqrt_nonneg _

private theorem len_le {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 ≤ x' ^ 2 + y' ^ 2) :
    twLen x y ≤ twLen x' y' := Real.sqrt_le_sqrt h

private theorem len_lt {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 < x' ^ 2 + y' ^ 2) :
    twLen x y < twLen x' y' := Real.sqrt_lt_sqrt (by positivity) h

private theorem len_congr {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2) :
    twLen x y = twLen x' y' := by unfold twLen; rw [h]

theorem len_smul {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    twLen (r * x) (r * y) = r * twLen x y := by
  unfold twLen
  rw [show (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

theorem len_tri {a b c d : ℝ} (h : a * c + b * d < twLen a b * twLen c d) :
    twLen (a + c) (b + d) < twLen a b + twLen c d := by
  have h1 := len_sq a b
  have h2 := len_sq c d
  have h3 := len_sq (a + c) (b + d)
  have n1 := len_nn a b
  have n2 := len_nn c d
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  nlinarith

theorem len_cross {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    a * c + b * d < twLen a b * twLen c d := by
  have h2 : 0 < (a * d - b * c) ^ 2 := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (len_nn _ _) (len_nn _ _)) ?_
  rw [mul_pow, len_sq, len_sq]
  nlinarith

private theorem gap_step_near {s y l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (hy : y ≤ thinSin)
    (hS : y = thinSin → thinCos < s ∧ s ≤ 1 - thinCos) :
    twGap (s + l * (thinCos - s)) (y + l * (thinSin - y)) < twGap s y := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  have e1 : twLen (s + l * (thinCos - s) - thinCos) (thinSin - (y + l * (thinSin - y))) =
      (1 - l) * twLen (s - thinCos) (thinSin - y) := by
    rw [← len_smul (by linarith)]
    exact len_congr (by ring)
  have e2 : twLen (s - (1 - thinCos)) (thinSin - y) <
      twLen (l * (s - thinCos)) (l * (thinSin - y)) +
        twLen (s + l * (thinCos - s) - (1 - thinCos)) (thinSin - (y + l * (thinSin - y))) := by
    have := len_tri (a := l * (s - thinCos)) (b := l * (thinSin - y))
      (c := s + l * (thinCos - s) - (1 - thinCos)) (d := thinSin - (y + l * (thinSin - y))) ?_
    · refine lt_of_eq_of_lt (len_congr ?_) this
      ring
    · rcases hy.lt_or_eq with hy | hy
      · apply len_cross
        have : l * (s - thinCos) * (thinSin - (y + l * (thinSin - y))) -
            l * (thinSin - y) * (s + l * (thinCos - s) - (1 - thinCos)) =
            l * (thinSin - y) * (1 - 2 * thinCos) := by ring
        rw [this]
        have a1 : 0 < thinSin - y := by linarith
        have a2 : 0 < 1 - 2 * thinCos := by linarith
        positivity
      · obtain ⟨q1, q2⟩ := hS hy
        have a1 : 0 < l * (s - thinCos) := mul_pos h0 (by linarith)
        have a2 : s + l * (thinCos - s) - (1 - thinCos) < 0 := by nlinarith
        have a3 : thinSin - y = 0 := by linarith
        refine lt_of_lt_of_le ?_ (mul_nonneg (len_nn _ _) (len_nn _ _))
        rw [a3]
        nlinarith [mul_neg_of_pos_of_neg a1 a2]
  rw [len_smul h0.le] at e2
  unfold twGap
  rw [e1]
  linarith

theorem gap_refl (s y : ℝ) : twGap (1 - s) y = -twGap s y := by
  unfold twGap
  rw [len_congr (x := 1 - s - thinCos) (x' := s - (1 - thinCos)) (y := thinSin - y)
      (y' := thinSin - y) (by ring),
    len_congr (x := 1 - s - (1 - thinCos)) (x' := s - thinCos) (y := thinSin - y)
      (y' := thinSin - y) (by ring)]
  ring

theorem hav_refl (s y : ℝ) : twHav (1 - s) y = twHav s y :=
  len_congr (by ring)

private theorem gap_step_far {s y l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (hy : y ≤ thinSin)
    (hS : y = thinSin → thinCos ≤ s ∧ s < 1 - thinCos) :
    twGap s y < twGap (s + l * (1 - thinCos - s)) (y + l * (thinSin - y)) := by
  have := gap_step_near (s := 1 - s) h0 h1 hy
    (fun h => ⟨by linarith [(hS h).2], by linarith [(hS h).1]⟩)
  rw [show 1 - s + l * (thinCos - (1 - s)) = 1 - (s + l * (1 - thinCos - s)) by ring, gap_refl,
    gap_refl] at this
  linarith

private theorem gap_vert {s y y' : ℝ} (hs : s ≤ 1 / 2) (h : y ≤ y') (h' : y' ≤ thinSin) :
    twGap s y' ≤ twGap s y := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  unfold twGap
  have a1 := len_sq (s - thinCos) (thinSin - y)
  have a2 := len_sq (s - thinCos) (thinSin - y')
  have b1 := len_sq (s - (1 - thinCos)) (thinSin - y)
  have b2 := len_sq (s - (1 - thinCos)) (thinSin - y')
  have n1 := len_nn (s - thinCos) (thinSin - y)
  have n2 := len_nn (s - thinCos) (thinSin - y')
  have n3 := len_nn (s - (1 - thinCos)) (thinSin - y)
  have n4 := len_nn (s - (1 - thinCos)) (thinSin - y')
  generalize twLen (s - thinCos) (thinSin - y) = A1 at *
  generalize twLen (s - thinCos) (thinSin - y') = A2 at *
  generalize twLen (s - (1 - thinCos)) (thinSin - y) = B1 at *
  generalize twLen (s - (1 - thinCos)) (thinSin - y') = B2 at *
  have k1 : A2 * B1 ≤ A1 * B2 := by
    refine le_of_sq_le_sq ?_ (mul_nonneg n1 n4)
    rw [mul_pow, mul_pow, a1, a2, b1, b2]
    have p1 : 0 ≤ (1 - 2 * thinCos) * (1 - 2 * s) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (thinSin - y) ^ 2 - (thinSin - y') ^ 2 := by nlinarith
    nlinarith [mul_nonneg p1 p2]
  have k2 : A2 + B1 ≤ A1 + B2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  linarith

private theorem gap_vert' {s y y' : ℝ} (hs : 1 / 2 ≤ s) (h : y ≤ y') (h' : y' ≤ thinSin) :
    twGap s y ≤ twGap s y' := by
  have := gap_vert (s := 1 - s) (by linarith) h h'
  rw [gap_refl, gap_refl] at this
  linarith

private theorem gap_np {s y : ℝ} (hs : s ≤ 1 / 2) : twGap s y ≤ 0 := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  exact sub_nonpos.2 (len_le (by nlinarith))

private theorem gap_nn {s y : ℝ} (hs : 1 / 2 ≤ s) : 0 ≤ twGap s y := by
  have := gap_np (s := 1 - s) (y := y) (by linarith)
  rw [gap_refl] at this
  linarith

private theorem gap_diag {s t : ℝ} (h : s < t) : twGap s 0 < twGap t 0 := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  have hd : 0 < 1 - 2 * thinCos + (t - s) := by linarith
  have h0 : 0 < (t - s) / (1 - 2 * thinCos + (t - s)) := div_pos (by linarith) hd
  have h1 : (t - s) / (1 - 2 * thinCos + (t - s)) ≤ 1 := (div_le_one hd).2 (by linarith)
  have a := gap_step_far (s := s) h0 h1 (by linarith : (0 : ℝ) ≤ thinSin)
    (fun h => by linarith)
  have b := gap_step_near (s := t) h0 h1 (by linarith : (0 : ℝ) ≤ thinSin)
    (fun h => by linarith)
  have e : s + (t - s) / (1 - 2 * thinCos + (t - s)) * (1 - thinCos - s) =
      t + (t - s) / (1 - 2 * thinCos + (t - s)) * (thinCos - t) := by
    field_simp
    ring
  rw [e] at a
  exact a.trans b

theorem hav_vert {s y y' : ℝ} (h : y ≤ y') (h' : y' ≤ thinSin) :
    twHav s y' ≤ twHav s y := len_le (by nlinarith)

theorem hav_step {s y l : ℝ} (h1 : l ≤ 1) :
    twHav (s + l * (1 / 2 - s)) (y + l * (thinSin - y)) = (1 - l) * twHav s y := by
  unfold twHav
  rw [← len_smul (by linarith)]
  exact len_congr (by ring)

/-! ## The held moves in coordinates -/

/-- The closed thin hexagon in coordinates. -/
def twHex (s h : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ |h| ≤ thinSin ∧ thinCos * |h| ≤ thinSin * s ∧
    thinCos * |h| ≤ thinSin * (1 - s)

/-- `HavenFirst` in coordinates, with heights counted from the diagonal. -/
def twFirst (s y t v : ℝ) : Prop :=
  twHav s y < twHav t v ∨ twHav s y = twHav t v ∧ |s - 1 / 2| ≤ |t - 1 / 2|

/-- `EscapeOK` in coordinates: from `(s, h)` to `(s, h')`, with the partner at `(t, k)`. -/
def twEsc (s h t k h' : ℝ) : Prop :=
  h' ≠ 0 ∧ 0 ≤ h * h' ∧ |h| ≤ |h'| ∧ twHex s (2 * h') ∧
    (0 ≤ k * h' → twGap s |h| < twGap t |k| ∧ twGap s |h'| < twGap t |k| ∨
      twGap t |k| < twGap s |h| ∧ twGap t |k| < twGap s |h'|) ∧
    (k * h' ≤ 0 → (s - 1 / 2) * (t - 1 / 2) ≤ 0 ∨ twFirst s |h| t |k| ∨
      twHav t |k| < twHav s |h'|)

/-- The height of the haven and of the beacons on the side of `h`. -/
noncomputable def twTop (h : ℝ) : ℝ := if 0 < h then thinSin else -thinSin

/-- The abscissa of a beacon. -/
noncomputable def twCol (n : Bool) : ℝ := if n then thinCos else 1 - thinCos

/-- The robot at `(s, h)` may take the beacon `n`, its partner on the same side being at
`(t, k)`. -/
def twPick (n : Bool) (s h t k : ℝ) : Prop :=
  (if n then twGap s |h| < twGap t |k| else twGap t |k| < twGap s |h|) ∨
    twGap s |h| = twGap t |k| ∧ |h| < |k|

/-- The nontrivial held endpoints `(s', h')` of an inner robot at `(s, h)` with inner partner at
`(t, k)`: an escape, a move towards the haven, or a move towards a beacon. -/
def twHold (s h t k s' h' : ℝ) : Prop :=
  (s' = s ∧ twEsc s h t k h') ∨
  (h * k < 0 ∧ ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s' = s + l * (1 / 2 - s) ∧ h' = h + l * (twTop h - h) ∧
    ((s - 1 / 2) * (t - 1 / 2) ≤ 0 ∨
      (t = 1 / 2 ∧ |k| = thinSin ∨ twFirst s |h| t |k|) ∧
        ∀ m, 0 ≤ m → m < l → s + m * (1 / 2 - s) ≠ t)) ∨
  (0 < h * k ∧ ∃ n : Bool, ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s' = s + l * (twCol n - s) ∧
    h' = h + l * (twTop h - h) ∧ twPick n s h t k)

theorem first_mono {s y s' y' t v : ℝ} (h : twFirst s y t v)
    (h1 : twHav s' y' ≤ twHav s y) (h2 : |s' - 1 / 2| ≤ |s - 1 / 2|) : twFirst s' y' t v := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (lt_of_le_of_lt h1 h)
  · rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (h ▸ h1)
    · exact Or.inr ⟨h1.trans h, h2.trans h'⟩

/-- If each of two robots is first, their feet coincide or lie on different halves. -/
theorem first_both {s y t v : ℝ} (h : twFirst s y t v) (h' : twFirst t v s y) :
    s = t ∨ (s - 1 / 2) * (t - 1 / 2) ≤ 0 := by
  have : |s - 1 / 2| = |t - 1 / 2| := by
    rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩ <;> linarith
  rcases abs_eq_abs.1 this with h | h
  · exact Or.inl (by linarith)
  · right; rw [h]; nlinarith [sq_nonneg (t - 1 / 2)]

theorem abs_vert {h h' m : ℝ} (h0 : h' ≠ 0) (h1 : 0 ≤ h * h') (h2 : |h| ≤ |h'|)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) : |h| ≤ |h + m * (h' - h)| ∧ |h + m * (h' - h)| ≤ |h'| ∧
      0 ≤ (h + m * (h' - h)) * h' ∧
      (h + m * (h' - h) = h ∨ 0 < (h + m * (h' - h)) * h') := by
  have key : ∀ h h' : ℝ, 0 < h' → 0 ≤ h * h' → |h| ≤ |h'| → |h| ≤ |h + m * (h' - h)| ∧
      |h + m * (h' - h)| ≤ |h'| ∧ 0 ≤ (h + m * (h' - h)) * h' ∧
      (h + m * (h' - h) = h ∨ 0 < (h + m * (h' - h)) * h') := by
    intro h h' h0 h1 h2
    have hh : 0 ≤ h := nonneg_of_mul_nonneg_left h1 h0
    rw [abs_of_nonneg hh, abs_of_pos h0] at h2
    have a1 : 0 ≤ m * (h' - h) := mul_nonneg m0 (by linarith)
    have a2 : 0 ≤ (1 - m) * (h' - h) := mul_nonneg (by linarith) (by linarith)
    have a3 : 0 ≤ h + m * (h' - h) := by linarith
    rw [abs_of_nonneg hh, abs_of_pos h0, abs_of_nonneg a3]
    refine ⟨by linarith, by linarith, mul_nonneg a3 h0.le, ?_⟩
    rcases a3.lt_or_eq with a | a
    · exact Or.inr (mul_pos a h0)
    · left; linarith
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · have := key (-h) (-h') (by linarith) (by nlinarith) (by simpa using h2)
    rw [show -h + m * (-h' - -h) = -(h + m * (h' - h)) by ring, abs_neg, abs_neg, abs_neg,
      neg_mul_neg, neg_inj] at this
    exact this
  · exact key h h' h0 h1 h2

theorem abs_top {h l : ℝ} (h0 : h ≠ 0) (h1 : |h| ≤ thinSin) (l0 : 0 ≤ l) :
    |h + l * (twTop h - h)| = |h| + l * (thinSin - |h|) ∧ 0 < h * (h + l * (twTop h - h)) ∧
      twTop (h + l * (twTop h - h)) = twTop h := by
  obtain ⟨-, -, s1, -⟩ := cb
  have a0 := abs_pos.2 h0
  have a1 : 0 ≤ l * (thinSin - |h|) := mul_nonneg l0 (by linarith)
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · have e : twTop h = -thinSin := by simp [twTop, not_lt.2 h0.le]
    rw [abs_of_neg h0] at *
    have b : h + l * (twTop h - h) < 0 := by rw [e]; linarith
    refine ⟨by rw [abs_of_neg b, e]; ring, mul_pos_of_neg_of_neg h0 b, ?_⟩
    rw [e]; rw [e] at b
    simp [twTop, not_lt.2 b.le]
  · have e : twTop h = thinSin := by simp [twTop, h0]
    rw [abs_of_pos h0] at *
    have b : 0 < h + l * (twTop h - h) := by rw [e]; linarith
    refine ⟨by rw [abs_of_pos b, e], mul_pos h0 b, ?_⟩
    rw [e]; rw [e] at b
    simp [twTop, b]

theorem sgn_neg {a b c : ℝ} (h : 0 < a * b) (h' : a * c < 0) : b * c < 0 := by
  by_contra hh
  have := mul_nonneg h.le (not_lt.1 hh)
  have h2 := mul_neg_of_pos_of_neg (pow_pos (abs_pos.2 (left_ne_zero_of_mul h.ne')) 2) h'
  have h3 : 0 < b ^ 2 := by have := right_ne_zero_of_mul h.ne'; positivity
  nlinarith [mul_neg_of_pos_of_neg h h']

theorem sgn_pos {a b c : ℝ} (h : 0 < a * b) (h' : 0 < a * c) : 0 < b * c := by
  have := sgn_neg (c := -c) h (by linarith)
  linarith

private theorem sgn_nn {a b c : ℝ} (h : 0 < a * b) (h' : 0 ≤ a * c) : 0 ≤ b * c := by
  rcases h'.lt_or_eq with h' | h'
  · exact (sgn_pos h h').le
  · rcases mul_eq_zero.1 h'.symm with h' | h'
    · rw [h', zero_mul] at h; exact absurd h (lt_irrefl _)
    · rw [h', mul_zero]

private theorem sgn_np {a b c : ℝ} (h : 0 < a * b) (h' : a * c ≤ 0) : b * c ≤ 0 := by
  have := sgn_nn (c := -c) h (by linarith)
  linarith

/-- The rest of a move, as a fraction of the way that is left. -/
private theorem resid {l m : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (m1 : m ≤ 1) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ 1 - l = (1 - m * l) * (1 - r) ∧ (r = 0 ∨ 0 < 1 - m * l) := by
  have h : m * l ≤ l := by nlinarith
  by_cases h1 : m * l = 1
  · exact ⟨0, le_rfl, zero_le_one, by rw [h1]; linarith, Or.inl rfl⟩
  · have h2 : 0 < 1 - m * l := by
      rcases (h.trans l1).lt_or_eq with h | h
      · linarith
      · exact absurd h h1
    refine ⟨(l - m * l) / (1 - m * l), div_nonneg (by linarith) h2.le,
      (div_le_one h2).2 (by linarith), ?_, Or.inr h2⟩
    have := div_mul_cancel₀ (l - m * l) h2.ne'
    linear_combination this

theorem hex_top {s h : ℝ} (hx : twHex s h) (h' : |h| = thinSin) :
    thinCos ≤ s ∧ s ≤ 1 - thinCos := by
  obtain ⟨-, -, s1, -⟩ := cb
  obtain ⟨-, -, -, a, b⟩ := hx
  rw [h'] at a b
  constructor
  · by_contra hh; nlinarith
  · by_contra hh; nlinarith

private theorem hex_ne {s h : ℝ} (hx : twHex s h) (h0 : h ≠ 0) : 0 < s ∧ s < 1 := by
  obtain ⟨c1, -, s1, -⟩ := cb
  obtain ⟨a0, a1, -, a, b⟩ := hx
  have : 0 < thinCos * |h| := mul_pos (by linarith) (abs_pos.2 h0)
  constructor
  · by_contra hh; nlinarith
  · by_contra hh; nlinarith

/-- A move towards a beacon changes the gap strictly in favour of this beacon. -/
theorem gap_move {s h l : ℝ} (hx : twHex s h) (h0 : h ≠ 0) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (n : Bool) : (s + l * (twCol n - s) = s ∧ h + l * (twTop h - h) = h) ∨
      if n then twGap (s + l * (twCol n - s)) |h + l * (twTop h - h)| < twGap s |h|
      else twGap s |h| < twGap (s + l * (twCol n - s)) |h + l * (twTop h - h)| := by
  rw [(abs_top h0 hx.2.2.1 l0).1]
  rcases l0.lt_or_eq with l0' | l0'
  · by_cases ht : |h| = thinSin
    · obtain ⟨b1, b2⟩ := hex_top hx ht
      have e : twTop h = h := by
        unfold twTop
        rcases lt_or_gt_of_ne h0 with h0 | h0
        · rw [ite_eq_right (not_lt.2 h0.le), ← ht, abs_of_neg h0, neg_neg]
        · rw [ite_eq_left h0, ← ht, abs_of_pos h0]
      by_cases hs : twCol n = s
      · left; rw [hs, e]; constructor <;> ring
      · right
        cases n
        · simp only [Bool.false_eq_true, ↓reduceIte, twCol] at hs ⊢
          exact gap_step_far l0' l1 hx.2.2.1
            (fun _ => ⟨b1, lt_of_le_of_ne b2 (Ne.symm hs)⟩)
        · simp only [↓reduceIte, twCol] at hs ⊢
          exact gap_step_near l0' l1 hx.2.2.1 (fun _ => ⟨lt_of_le_of_ne b1 hs, b2⟩)
    · right
      cases n
      · simp only [Bool.false_eq_true, ↓reduceIte, twCol]
        exact gap_step_far l0' l1 hx.2.2.1 (fun h => absurd h ht)
      · simp only [↓reduceIte, twCol]
        exact gap_step_near l0' l1 hx.2.2.1 (fun h => absurd h ht)
  · left; rw [← l0']; constructor <;> ring

theorem gap_btw {s y y' y'' : ℝ} (h : y ≤ y') (h' : y' ≤ y'') (h'' : y'' ≤ thinSin) :
    (twGap s y ≤ twGap s y' ∧ twGap s y' ≤ twGap s y'') ∨
      (twGap s y'' ≤ twGap s y' ∧ twGap s y' ≤ twGap s y) := by
  rcases le_total s (1 / 2) with hs | hs
  · exact Or.inr ⟨gap_vert hs h' h'', gap_vert hs h (h'.trans h'')⟩
  · exact Or.inl ⟨gap_vert' hs h (h'.trans h''), gap_vert' hs h' h''⟩

private theorem esc_top {s h t k h' : ℝ} (h1 : twEsc s h t k h') : 2 * |h'| ≤ thinSin := by
  have := h1.2.2.2.1.2.2.1
  rwa [abs_mul, abs_two] at this

theorem esc_top' {s h t k h' : ℝ} (h1 : twEsc s h t k h') : |h'| ≤ thinSin := by
  have := esc_top h1
  linarith [abs_nonneg h']

/-- The start of an escape may be moved along it. -/
private theorem esc_self {s h t k h' m : ℝ} (H : twEsc s h t k h') (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    twEsc s (h + m * (h' - h)) t k h' := by
  obtain ⟨a1, a2, a3, a4⟩ := abs_vert H.1 H.2.1 H.2.2.1 m0 m1
  have ht := esc_top' H
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := H
  refine ⟨h0, a3, a2, h3, fun hk => ?_, fun hk => ?_⟩
  · rcases gap_btw (s := s) a1 a2 ht with b | b <;> rcases h4 hk with c | c
    · exact Or.inl ⟨by linarith, c.2⟩
    · exact Or.inr ⟨by linarith, c.2⟩
    · exact Or.inl ⟨by linarith, c.2⟩
    · exact Or.inr ⟨by linarith, c.2⟩
  · rcases h5 hk with c | c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl (first_mono c (hav_vert a1 (a2.trans ht)) le_rfl))
    · exact Or.inr (Or.inr c)

/-- The end of an escape may be moved back along it. -/
private theorem esc_end {s h t k h' m : ℝ} (H : twEsc s h t k h') (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    h + m * (h' - h) = h ∨ twEsc s h t k (h + m * (h' - h)) := by
  obtain ⟨a1, a2, a3, a4⟩ := abs_vert H.1 H.2.1 H.2.2.1 m0 m1
  have ht := esc_top' H
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := H
  rcases a4 with a4 | a4
  · exact Or.inl a4
  have a4' := a4
  rw [mul_comm] at a4'
  right
  refine ⟨left_ne_zero_of_mul a4.ne', ?_, a1, ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [mul_comm]; exact sgn_nn a4' (by rwa [mul_comm])
  · obtain ⟨c1, c2, c3, c4, c5⟩ := h3
    obtain ⟨k1, -⟩ := cb
    have e : |2 * (h + m * (h' - h))| ≤ |2 * h'| := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
    have e' := mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ thinCos)
    exact ⟨c1, c2, e.trans c3, e'.trans c4, e'.trans c5⟩
  · have hk' : 0 ≤ k * h' := by
      rw [mul_comm]; exact sgn_nn a4 (by rwa [mul_comm])
    rcases gap_btw (s := s) a1 a2 ht with b | b <;> rcases h4 hk' with c | c
    · exact Or.inl ⟨c.1, by linarith⟩
    · exact Or.inr ⟨c.1, by linarith⟩
    · exact Or.inl ⟨c.1, by linarith⟩
    · exact Or.inr ⟨c.1, by linarith⟩
  · have hk' : k * h' ≤ 0 := by
      rw [mul_comm]; exact sgn_np a4 (by rwa [mul_comm])
    rcases h5 hk' with c | c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (lt_of_lt_of_le c (hav_vert a2 ht)))

/-- What a held move becomes when its robot has covered a part of it: it is still held. -/
private theorem hold_self {s h t k s' h' m : ℝ} (hx : twHex s h) (H : twHold s h t k s' h')
    (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    twHold (s + m * (s' - s)) (h + m * (h' - h)) t k s' h' := by
  rcases H with ⟨h1, H⟩ | ⟨hk, l, l0, l1, e1, e2, H⟩ | ⟨hk, n, l, l0, l1, e1, e2, H⟩
  · subst h1
    have := esc_self H m0 m1
    rw [show s' + m * (s' - s') = s' by ring]
    exact Or.inl ⟨rfl, this⟩
  · obtain ⟨r, r0, r1, hr, hr'⟩ := resid l0 l1 m1
    have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    obtain ⟨b1, b2, b3⟩ := abs_top (left_ne_zero_of_mul hk.ne) hx.2.2.1 ml0
    have q1 : s + m * (s' - s) = s + m * l * (1 / 2 - s) := by rw [e1]; ring
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q1, q2]
    refine Or.inr (Or.inl ⟨sgn_neg b2 hk, r, r0, r1, ?_, ?_, ?_⟩)
    · rw [e1]; linear_combination (1 / 2 - s) * -hr
    · rw [b3, e2]; linear_combination (twTop h - h) * -hr
    have e3 : s + m * l * (1 / 2 - s) - 1 / 2 = (1 - m * l) * (s - 1 / 2) := by ring
    rcases H with H | ⟨H, H'⟩
    · left
      rw [e3, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) H
    · right
      refine ⟨H.imp id fun H => first_mono H ?_ ?_, fun u u0 u1 hu => ?_⟩
      · rw [b1, hav_step ml1]
        have := len_nn (s - 1 / 2) (thinSin - |h|)
        change _ ≤ twLen _ _
        unfold twHav
        nlinarith
      · rw [e3, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg (s - 1 / 2)]
      · rcases hr' with hr' | hr'
        · linarith
        · refine H' (m * l + (1 - m * l) * u) (by positivity) ?_ ?_
          · have := mul_lt_mul_of_pos_left u1 hr'
            linarith
          · rw [← hu]; ring
  · obtain ⟨r, r0, r1, hr, hr'⟩ := resid l0 l1 m1
    have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    have h0 := left_ne_zero_of_mul hk.ne'
    obtain ⟨b1, b2, b3⟩ := abs_top h0 hx.2.2.1 ml0
    have q1 : s + m * (s' - s) = s + m * l * (twCol n - s) := by rw [e1]; ring
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q1, q2]
    refine Or.inr (Or.inr ⟨sgn_pos b2 hk, n, r, r0, r1, ?_, ?_, ?_⟩)
    · rw [e1]; linear_combination (twCol n - s) * -hr
    · rw [b3, e2]; linear_combination (twTop h - h) * -hr
    rcases gap_move hx h0 ml0 ml1 n with ⟨g1, g2⟩ | g
    · rw [g1, g2]; exact H
    · left
      cases n
      · simp only [Bool.false_eq_true, ↓reduceIte, twPick] at g H ⊢
        rcases H with H | H <;> linarith
      · simp only [↓reduceIte, twPick] at g H ⊢
        rcases H with H | H <;> linarith

/-- A held move of the partner keeps a held endpoint of a robot held. -/
private theorem hold_other {s h t k s' h' p p' m : ℝ} (hx : twHex s h)
    (hno : ¬ (s = t ∧ h * k ≤ 0)) (H : twHold s h t k s' h') (H' : twHold t k s h p p')
    (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    twHold t k (s + m * (s' - s)) (h + m * (h' - h)) p p' := by
  rcases H with ⟨h1, H⟩ | ⟨hk, l, l0, l1, e1, e2, H⟩ | ⟨hk, n, l, l0, l1, e1, e2, H⟩
  · subst h1
    rw [show s' + m * (s' - s') = s' by ring]
    obtain ⟨a1, a2, a3, a4⟩ := abs_vert H.1 H.2.1 H.2.2.1 m0 m1
    have ht := esc_top' H
    rcases a4 with a4 | a4
    · rw [a4]; exact H'
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := H
    have a4' := a4
    rw [mul_comm] at a4'
    have bt := gap_btw (s := s') a1 a2 ht
    generalize h + m * (h' - h) = q at *
    rcases H' with ⟨g1, G⟩ | ⟨gk, l, l0, l1, e1, e2, G⟩ | ⟨gk, n, l, l0, l1, e1, e2, G⟩
    · refine Or.inl ⟨g1, ?_⟩
      have gt := esc_top' G
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := G
      refine ⟨g0, g1, g2, g3, fun hq => ?_, fun hq => ?_⟩
      · have c1 : 0 ≤ h' * p' := sgn_nn a4 hq
        have c2 : 0 < h' * p' := lt_of_le_of_ne c1 (mul_ne_zero h0 g0).symm
        have c3 : 0 ≤ h * p' := by
          rw [mul_comm]; exact sgn_nn c2 (by rwa [mul_comm])
        have c4 : 0 ≤ k * h' := by
          rw [mul_comm]; exact sgn_nn (by rwa [mul_comm] : 0 < p' * h') (by rwa [mul_comm])
        rcases g4 c3 with d | d <;> rcases h4 c4 with f | f <;> try linarith
        · left
          refine ⟨by rcases bt with b | b <;> linarith, ?_⟩
          rcases le_total s' (1 / 2) with hs | hs
          · have hz := gap_np (y := |h|) hs
            have hT : t ≤ 1 / 2 := by
              by_contra hT
              have := gap_nn (s := t) (y := |k|) (by linarith)
              linarith
            have := gap_vert hT g2 gt
            rcases bt with b | b <;> linarith
          · have := gap_vert' hs a1 (a2.trans ht)
            linarith
        · right
          refine ⟨by rcases bt with b | b <;> linarith, ?_⟩
          rcases le_total s' (1 / 2) with hs | hs
          · have := gap_vert hs a1 (a2.trans ht)
            linarith
          · have hz := gap_nn (y := |h|) hs
            have hT : 1 / 2 ≤ t := by
              by_contra hT
              have := gap_np (s := t) (y := |k|) (by linarith)
              linarith
            have := gap_vert' hT g2 gt
            rcases bt with b | b <;> linarith
      · have c1 : h' * p' ≤ 0 := sgn_np a4 hq
        have c2 : h' * p' < 0 := lt_of_le_of_ne c1 (mul_ne_zero h0 g0)
        have c3 : h * p' ≤ 0 := by
          have : 0 ≤ (-p') * h := sgn_nn (by linarith : 0 < h' * (-p')) (by rwa [mul_comm])
          linarith
        have c4 : k * h' ≤ 0 := by
          have : 0 ≤ (-h') * k := sgn_nn (by linarith : 0 < p' * (-h')) (by rwa [mul_comm])
          linarith
        have hD := hav_vert (s := s') a1 (a2.trans ht)
        have hD' := hav_vert (s := s') a2 ht
        rcases g5 c3 with d | d | d
        · exact Or.inl d
        · rcases h5 c4 with f | f | f
          · left; linarith
          · rcases first_both f d with f | f
            · refine absurd ⟨f, ?_⟩ hno
              by_contra hh
              have hh := not_le.1 hh
              have u1 : 0 ≤ p' * h' := by
                have w1 : 0 < k * p' := lt_of_le_of_ne g1
                  (mul_ne_zero (right_ne_zero_of_mul hh.ne') g0).symm
                have w2 : 0 < h * h' := lt_of_le_of_ne h1
                  (mul_ne_zero (left_ne_zero_of_mul hh.ne') h0).symm
                exact (sgn_pos w1 (sgn_pos hh w2)).le
              linarith
            · left; linarith
          · exact Or.inr (Or.inl (Or.inl (lt_of_lt_of_le f hD')))
        · exact Or.inr (Or.inr (lt_of_le_of_lt hD d))
    · have w0 := right_ne_zero_of_mul gk.ne
      have w2 : 0 < h * h' := lt_of_le_of_ne h1 (mul_ne_zero w0 h0).symm
      have w3 : k * h' < 0 := by
        rw [mul_comm]; exact sgn_neg w2 (by rwa [mul_comm])
      refine Or.inr (Or.inl ⟨?_, l, l0, l1, e1, e2, ?_⟩)
      · rw [mul_comm]; exact sgn_neg a4' (by rwa [mul_comm])
      rcases G with G | ⟨G, G'⟩
      · exact Or.inl G
      rcases G with ⟨G, -⟩ | G
      · left; rw [G]; linarith
      rcases h5 w3.le with f | f | f
      · left; linarith
      · rcases first_both f G with f | f
        · exact absurd ⟨f, by linarith⟩ hno
        · left; linarith
      · exact Or.inr ⟨Or.inr (Or.inl (lt_of_lt_of_le f (hav_vert a2 ht))), G'⟩
    · have w0 := right_ne_zero_of_mul gk.ne'
      have w2 : 0 < h * h' := lt_of_le_of_ne h1 (mul_ne_zero w0 h0).symm
      have w3 : 0 < k * h' := by
        rw [mul_comm]; exact sgn_pos w2 (by rwa [mul_comm])
      refine Or.inr (Or.inr ⟨?_, n, l, l0, l1, e1, e2, Or.inl ?_⟩)
      · rw [mul_comm]; exact sgn_pos a4' (by rwa [mul_comm])
      cases n
      · simp only [Bool.false_eq_true, ↓reduceIte, twPick] at G ⊢
        rcases G with G | G <;> rcases h4 w3.le with f | f <;> rcases bt with b | b <;> linarith
      · simp only [↓reduceIte, twPick] at G ⊢
        rcases G with G | G <;> rcases h4 w3.le with f | f <;> rcases bt with b | b <;> linarith
  · have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    obtain ⟨b1, b2, b3⟩ := abs_top (left_ne_zero_of_mul hk.ne) hx.2.2.1 ml0
    have q1 : s + m * (s' - s) = s + m * l * (1 / 2 - s) := by rw [e1]; ring
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q1, q2]
    have e3 : s + m * l * (1 / 2 - s) - 1 / 2 = (1 - m * l) * (s - 1 / 2) := by ring
    have hst : (s - 1 / 2) * (t - 1 / 2) ≤ 0 →
        (t - 1 / 2) * (s + m * l * (1 / 2 - s) - 1 / 2) ≤ 0 := fun h => by
      rw [e3, mul_left_comm, mul_comm (t - 1 / 2)]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    have hfb : twFirst t |k| s |h| → (s - 1 / 2) * (t - 1 / 2) ≤ 0 := fun hf => by
      rcases H with H | ⟨⟨H, -⟩ | H, -⟩
      · exact H
      · rw [H]; linarith
      · exact (first_both H hf).resolve_left fun h => hno ⟨h, hk.le⟩
    have hD : twHav (s + m * l * (1 / 2 - s)) |h + m * l * (twTop h - h)| ≤ twHav s |h| := by
      rw [b1, hav_step ml1]
      have := len_nn (s - 1 / 2) (thinSin - |h|)
      unfold twHav
      nlinarith
    have hqk := sgn_neg b2 hk
    generalize h + m * l * (twTop h - h) = q at *
    rcases H' with ⟨g1, G⟩ | ⟨gk, l, l0, l1, e1, e2, G⟩ | ⟨gk, -⟩
    · refine Or.inl ⟨g1, ?_⟩
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := G
      have w1 : 0 < k * p' := lt_of_le_of_ne g1 (mul_ne_zero (right_ne_zero_of_mul hk.ne) g0).symm
      refine ⟨g0, g1, g2, g3, fun hq => ?_, fun _ => ?_⟩
      · have := sgn_neg w1 (by rwa [mul_comm] : k * q < 0)
        linarith
      · have c3 := sgn_neg w1 (by rwa [mul_comm] : k * h < 0)
        rcases g5 (by linarith) with d | d | d
        · exact Or.inl (hst (by linarith))
        · exact Or.inl (hst (hfb d))
        · exact Or.inr (Or.inr (lt_of_le_of_lt hD d))
    · refine Or.inr (Or.inl ⟨by rwa [mul_comm], l, l0, l1, e1, e2, Or.inl (hst ?_)⟩)
      rcases G with G | ⟨⟨G, -⟩ | G, -⟩
      · linarith
      · rw [G]; linarith
      · exact hfb G
    · linarith
  · have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    have h0 := left_ne_zero_of_mul hk.ne'
    obtain ⟨b1, b2, b3⟩ := abs_top h0 hx.2.2.1 ml0
    have q1 : s + m * (s' - s) = s + m * l * (twCol n - s) := by rw [e1]; ring
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q1, q2]
    rcases gap_move hx h0 ml0 ml1 n with ⟨g1, g2⟩ | g
    · rw [g1, g2]; exact H'
    have hqk := sgn_pos b2 hk
    generalize h + m * l * (twTop h - h) = q at *
    generalize s + m * l * (twCol n - s) = r at *
    rcases H' with ⟨g1, G⟩ | ⟨gk, -⟩ | ⟨gk, n', l, l0, l1, e1, e2, G⟩
    · refine Or.inl ⟨g1, ?_⟩
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := G
      have w1 : 0 < k * p' := lt_of_le_of_ne g1
        (mul_ne_zero (right_ne_zero_of_mul hk.ne') g0).symm
      refine ⟨g0, g1, g2, g3, fun _ => ?_, fun hq => ?_⟩
      · have c3 := sgn_pos w1 (by rwa [mul_comm] : 0 < k * h)
        cases n
        · simp only [Bool.false_eq_true, ↓reduceIte, twPick] at g H
          rcases g4 (by linarith) with d | d <;> rcases H with H | H <;> try linarith
          exact Or.inl ⟨by linarith, by linarith⟩
        · simp only [↓reduceIte, twPick] at g H
          rcases g4 (by linarith) with d | d <;> rcases H with H | H <;> try linarith
          exact Or.inr ⟨by linarith, by linarith⟩
      · have := sgn_pos w1 (by rwa [mul_comm] : 0 < k * q)
        linarith
    · linarith
    · refine Or.inr (Or.inr ⟨by rwa [mul_comm], n', l, l0, l1, e1, e2, Or.inl ?_⟩)
      cases n <;> cases n' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, twPick] at g H G ⊢ <;>
        rcases H with H | H <;> rcases G with G | G <;> linarith

/-- A held move does not meet the partner, and it leaves the diagonal at once. -/
private theorem hold_safe {s h t k s' h' m : ℝ} (hx : twHex s h)
    (hno : ¬ (s = t ∧ h * k ≤ 0)) (hne : ¬ (s = t ∧ h = k)) (H : twHold s h t k s' h')
    (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    ¬ (s + m * (s' - s) = t ∧ h + m * (h' - h) = k) ∧
      ((s + m * (s' - s) = s ∧ h + m * (h' - h) = h) ∨ h + m * (h' - h) ≠ 0 ∧
        (s + m * (s' - s) = t → k ≠ 0)) := by
  rcases H with ⟨h1, H⟩ | ⟨hk, l, l0, l1, e1, e2, H⟩ | ⟨hk, n, l, l0, l1, e1, e2, H⟩
  · subst h1
    rw [show s' + m * (s' - s') = s' by ring]
    obtain ⟨a1, a2, a3, a4⟩ := abs_vert H.1 H.2.1 H.2.2.1 m0 m1
    have ht := esc_top' H
    have bt := gap_btw (s := s') a1 a2 ht
    constructor
    · rintro ⟨rfl, hq⟩
      rcases a4 with a4 | a4
      · exact hne ⟨rfl, by linarith⟩
      · rw [hq] at a4 bt
        rcases H.2.2.2.2.1 a4.le with f | f <;> rcases bt with b | b <;> linarith
    · rcases a4 with a4 | a4
      · exact Or.inl ⟨rfl, a4⟩
      · refine Or.inr ⟨left_ne_zero_of_mul a4.ne', fun h1 h2 => hno ⟨h1, ?_⟩⟩
        rw [h2, mul_zero]
  · have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    obtain ⟨b1, b2, b3⟩ := abs_top (left_ne_zero_of_mul hk.ne) hx.2.2.1 ml0
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q2]
    refine ⟨fun ⟨_, hq⟩ => ?_, Or.inr ⟨right_ne_zero_of_mul b2.ne',
      fun _ => right_ne_zero_of_mul hk.ne⟩⟩
    rw [hq] at b2
    linarith
  · have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    have h0 := left_ne_zero_of_mul hk.ne'
    obtain ⟨b1, b2, b3⟩ := abs_top h0 hx.2.2.1 ml0
    have q1 : s + m * (s' - s) = s + m * l * (twCol n - s) := by rw [e1]; ring
    have q2 : h + m * (h' - h) = h + m * l * (twTop h - h) := by rw [e2]; ring
    rw [q1, q2]
    refine ⟨fun ⟨hq, hq'⟩ => ?_, Or.inr ⟨right_ne_zero_of_mul b2.ne',
      fun _ => right_ne_zero_of_mul hk.ne'⟩⟩
    rcases gap_move hx h0 ml0 ml1 n with ⟨g1, g2⟩ | g
    · exact hne ⟨by linarith, by linarith⟩
    · rw [hq, hq'] at g
      cases n
      · simp only [Bool.false_eq_true, ↓reduceIte, twPick] at g H
        rcases H with H | H <;> linarith
      · simp only [↓reduceIte, twPick] at g H
        rcases H with H | H <;> linarith

private theorem hex_mix {s h s' h' l : ℝ} (h1 : twHex s h) (h2 : twHex s' h') (l0 : 0 ≤ l)
    (l1 : l ≤ 1) : twHex (s + l * (s' - s)) (h + l * (h' - h)) := by
  obtain ⟨c1, -⟩ := cb
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  have l2 : 0 ≤ 1 - l := by linarith
  have e : |h + l * (h' - h)| ≤ (1 - l) * |h| + l * |h'| := by
    rw [show h + l * (h' - h) = (1 - l) * h + l * h' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg l2, abs_of_nonneg l0]
  have e' := mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ thinCos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg l2 a1, mul_nonneg l0 b1]
  · nlinarith [mul_le_mul_of_nonneg_left a2 l2, mul_le_mul_of_nonneg_left b2 l0]
  · nlinarith [mul_le_mul_of_nonneg_left a3 l2, mul_le_mul_of_nonneg_left b3 l0]
  · nlinarith [mul_le_mul_of_nonneg_left a4 l2, mul_le_mul_of_nonneg_left b4 l0]
  · nlinarith [mul_le_mul_of_nonneg_left a5 l2, mul_le_mul_of_nonneg_left b5 l0]

private theorem hex_half {s h : ℝ} (h1 : twHex s (2 * h)) : twHex s h := by
  obtain ⟨c1, -⟩ := cb
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  rw [abs_mul, abs_two] at a3 a4 a5
  have := abs_nonneg h
  have := mul_nonneg (by linarith : 0 ≤ thinCos) this
  exact ⟨a1, a2, by linarith, by linarith, by linarith⟩

theorem top_abs (h : ℝ) : |twTop h| = thinSin := by
  obtain ⟨-, -, s1, -⟩ := cb
  unfold twTop
  split_ifs
  · exact abs_of_pos (by linarith)
  · rw [abs_neg]; exact abs_of_pos (by linarith)

private theorem hex_haven (h : ℝ) : twHex (1 / 2) (twTop h) := by
  obtain ⟨c1, c2, s1, -⟩ := cb
  unfold twHex
  rw [top_abs]
  refine ⟨by norm_num, by norm_num, le_rfl, ?_, ?_⟩ <;> nlinarith

private theorem hex_beacon (n : Bool) (h : ℝ) : twHex (twCol n) (twTop h) := by
  obtain ⟨c1, c2, s1, -⟩ := cb
  unfold twHex twCol
  rw [top_abs]
  cases n
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by linarith, by linarith, le_rfl, ?_, ?_⟩ <;> nlinarith
  · simp only [↓reduceIte]
    refine ⟨by linarith, by linarith, le_rfl, ?_, ?_⟩ <;> nlinarith

private theorem hold_hex {s h t k s' h' : ℝ} (hx : twHex s h) (H : twHold s h t k s' h') :
    twHex s' h' := by
  rcases H with ⟨rfl, H⟩ | ⟨hk, l, l0, l1, rfl, rfl, H⟩ | ⟨hk, n, l, l0, l1, rfl, rfl, H⟩
  · exact hex_half H.2.2.2.1
  · exact hex_mix hx (hex_haven h) l0 l1
  · exact hex_mix hx (hex_beacon n h) l0 l1

/-- The half turn that exchanges the ends of the main diagonal. -/
private theorem hold_turn {s h t k s' h' : ℝ} (H : twHold s h t k s' h') :
    twHold (1 - s) (-h) (1 - t) (-k) (1 - s') (-h') := by
  have hf : ∀ {s y t v : ℝ}, twFirst s y t v → twFirst (1 - s) y (1 - t) v := by
    intro s y t v h
    unfold twFirst at h ⊢
    rw [hav_refl, hav_refl, show 1 - s - 1 / 2 = -(s - 1 / 2) by ring,
      show 1 - t - 1 / 2 = -(t - 1 / 2) by ring, abs_neg, abs_neg]
    exact h
  have htop : ∀ {h : ℝ}, h ≠ 0 → twTop (-h) = -twTop h := by
    intro h h0
    unfold twTop
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
    · rw [ite_eq_right (by linarith), ite_eq_left h0]
  rcases H with ⟨rfl, H⟩ | ⟨hk, l, l0, l1, rfl, rfl, H⟩ | ⟨hk, n, l, l0, l1, rfl, rfl, H⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := H
    refine Or.inl ⟨rfl, neg_ne_zero.2 h0, by linarith, by simpa using h2, ?_, fun hh => ?_,
      fun hh => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h3
      rw [mul_neg]
      unfold twHex
      rw [abs_neg]
      exact ⟨by linarith, by linarith, a3, a5, by linarith⟩
    · simp only [abs_neg, gap_refl]
      rcases h4 (by linarith) with f | f
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · simp only [abs_neg]
      rcases h5 (by linarith) with f | f | f
      · left; linarith
      · exact Or.inr (Or.inl (hf f))
      · right; right; rwa [hav_refl, hav_refl]
  · refine Or.inr (Or.inl ⟨by linarith, l, l0, l1, by ring, ?_, ?_⟩)
    · rw [htop (left_ne_zero_of_mul hk.ne)]; ring
    · simp only [abs_neg]
      rcases H with H | ⟨H, H'⟩
      · left; linarith
      · refine Or.inr ⟨H.imp (fun H => ⟨by linarith [H.1], H.2⟩) hf, fun m m0 m1 hm => ?_⟩
        exact H' m m0 m1 (by linarith)
  · refine Or.inr (Or.inr ⟨by linarith, !n, l, l0, l1, ?_, ?_, ?_⟩)
    · cases n <;> simp only [twCol, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] <;> ring
    · rw [htop (left_ne_zero_of_mul hk.ne')]; ring
    · unfold twPick at H ⊢
      simp only [abs_neg, gap_refl]
      cases n <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        at H ⊢ <;> rcases H with H | H
      · left; linarith
      · right; exact ⟨by linarith, H.2⟩
      · left; linarith
      · right; exact ⟨by linarith, H.2⟩

/-- An inner robot on the diagonal can escape, to the side away from its partner. -/
private theorem esc_exists {s t k : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hy : twHex t k)
    (hne : k = 0 → s ≠ t) : ∃ h', h' ≠ 0 ∧ twEsc s 0 t k h' ∧ (k ≠ 0 → h' * k < 0) := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  have gc : Continuous fun y => twGap s y := by unfold twGap twLen; fun_prop
  have hc : Continuous fun y => twHav s y := by unfold twHav twLen; fun_prop
  have key : ∃ ε : ℝ, 0 < ε ∧ 2 * ε < thinSin ∧ thinCos * (2 * ε) < thinSin * s ∧
      thinCos * (2 * ε) < thinSin * (1 - s) ∧
      (twGap s 0 < twGap t |k| → twGap s ε < twGap t |k|) ∧
      (twGap t |k| < twGap s 0 → twGap t |k| < twGap s ε) ∧
      (twHav t |k| < twHav s 0 → twHav t |k| < twHav s ε) := by
    have imp : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
        ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f 0 < g 0 → f ε < g ε := by
      intro f g hf hg
      by_cases h : f 0 < g 0
      · filter_upwards [((hf.tendsto 0).eventually_lt (hg.tendsto 0) h).filter_mono
          nhdsWithin_le_nhds] with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
    have e1 := imp (f := fun ε => 2 * ε) (g := fun _ => thinSin) (by fun_prop) (by fun_prop)
    have e2 := imp (f := fun ε => thinCos * (2 * ε)) (g := fun _ => thinSin * s) (by fun_prop)
      (by fun_prop)
    have e3 := imp (f := fun ε => thinCos * (2 * ε)) (g := fun _ => thinSin * (1 - s))
      (by fun_prop) (by fun_prop)
    have e4 := imp (f := fun ε => twGap s ε) (g := fun _ => twGap t |k|) gc (by fun_prop)
    have e5 := imp (f := fun _ => twGap t |k|) (g := fun ε => twGap s ε) (by fun_prop) gc
    have e6 := imp (f := fun _ => twHav t |k|) (g := fun ε => twHav s ε) (by fun_prop) hc
    have p1 : 0 < thinSin * s := mul_pos (by linarith) hs0
    have p2 : 0 < thinSin * (1 - s) := mul_pos (by linarith) (by linarith)
    obtain ⟨ε, h0, h1, h2, h3, h4, h5, h6⟩ :=
      ((show ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε from self_mem_nhdsWithin).and
        (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))).exists
    exact ⟨ε, h0, h1 (by linarith), h2 (by linarith), h3 (by linarith), h4, h5, h6⟩
  obtain ⟨ε, h0, h1, h2, h3, h4, h5, h6⟩ := key
  have main : ∀ h' : ℝ, |h'| = ε → (k ≠ 0 → h' * k < 0) →
      ∃ h', h' ≠ 0 ∧ twEsc s 0 t k h' ∧ (k ≠ 0 → h' * k < 0) := by
    intro h' ha hk
    have hh : h' ≠ 0 := fun h => by rw [h, abs_zero] at ha; linarith
    refine ⟨h', hh, ⟨hh, by rw [zero_mul], by rw [abs_zero]; exact abs_nonneg _, ?_,
      fun hh => ?_, fun _ => ?_⟩, hk⟩
    · unfold twHex
      rw [abs_mul, abs_two, ha]
      exact ⟨hs0.le, hs1.le, h1.le, h2.le, h3.le⟩
    · have k0 : k = 0 := by
        by_contra k0
        have := hk k0
        linarith
      rw [ha, abs_zero]
      rcases lt_or_gt_of_ne (hne k0) with hst | hst
      · have := gap_diag hst
        have e : twGap s 0 < twGap t |k| := by rwa [k0, abs_zero]
        exact Or.inl ⟨e, h4 e⟩
      · have := gap_diag hst
        have e : twGap t |k| < twGap s 0 := by rwa [k0, abs_zero]
        exact Or.inr ⟨e, h5 e⟩
    · rw [ha, abs_zero]
      right
      by_cases hf : twHav t |k| < twHav s 0
      · exact Or.inr (h6 hf)
      left
      rcases (not_lt.1 hf).lt_or_eq with hf | hf
      · exact Or.inl hf
      · refine Or.inr ⟨hf, ?_⟩
        have e := congrArg (· ^ 2) hf
        simp only [twHav, len_sq] at e
        have := hy.2.2.1
        have := abs_nonneg k
        exact sq_le_sq.1 (by nlinarith)
  by_cases hk : 0 < k
  · exact main (-ε) (by rw [abs_neg, abs_of_pos h0]) fun _ => by nlinarith
  · exact main ε (abs_of_pos h0) fun hk' => mul_neg_of_pos_of_neg h0
      (lt_of_le_of_ne (not_lt.1 hk) hk')

/-! ## Points in the frame of the main diagonal -/

/-- The point with abscissa `s` and height `h` over the diagonal from `a` to `b`, in units of the
diagonal. -/
noncomputable def twPt (a b : P) (s h : ℝ) : P := a + s • (b - a) + h • quarterTurn (b - a)

section Points

variable {a b : P}

private theorem dot_pts (s h t k s' h' t' k' : ℝ) :
    sqDot (twPt a b s h - twPt a b t k) (twPt a b s' h' - twPt a b t' k') =
      ((s - t) * (s' - t') + (h - k) * (h' - k')) * sqDot (b - a) (b - a) := by
  simp only [dot_eq, twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem pt_a : twPt a b 0 0 = a := by unfold twPt; module

private theorem pt_b : twPt a b 1 0 = b := by unfold twPt; module

theorem pt_turn (s h : ℝ) : twPt b a s h = twPt a b (1 - s) (-h) := by
  apply P_ext <;> simp only [twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul] <;> ring

private theorem pt_line (s h s' h' l : ℝ) : twPt a b s h + l • (twPt a b s' h' - twPt a b s h) =
    twPt a b (s + l * (s' - s)) (h + l * (h' - h)) := by
  unfold twPt; module

theorem seg_pt {s h s' h' : ℝ} {p : P} : p ∈ segment ℝ (twPt a b s h) (twPt a b s' h') ↔
    ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ p = twPt a b (s + l * (s' - s)) (h + l * (h' - h)) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨l, ⟨l0, l1⟩, rfl⟩
    exact ⟨l, l0, l1, pt_line ..⟩
  · rintro ⟨l, l0, l1, rfl⟩
    exact ⟨l, ⟨l0, l1⟩, pt_line ..⟩

private theorem dot_ax (s h : ℝ) : sqDot (b - a) (twPt a b s h - a) =
    s * sqDot (b - a) (b - a) := by
  simp only [dot_eq, twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem orient_pt (s h : ℝ) : orient a b (twPt a b s h) =
    h * sqDot (b - a) (b - a) := by
  simp only [orient, sqCross, dot_eq, twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem beacon_pt (n σ : Bool) : squareVocab.beacon a b n σ =
    twPt a b (twCol n) (if σ then thinSin else -thinSin) := by
  change SquareClasses.beacon a b n σ = _
  cases n <;> simp only [SquareClasses.beacon, twPt, twCol, Bool.false_eq_true, ↓reduceIte]
  all_goals module

variable (hab : a ≠ b)
include hab

private theorem wpos : 0 < sqDot (b - a) (b - a) := dot_self_pos (sub_ne_zero.2 hab.symm)

theorem foot_pt (s h : ℝ) : foot a b (twPt a b s h) = s := by
  unfold foot
  rw [dot_ax, mul_div_cancel_right₀ _ (wpos hab).ne']

theorem pt_ex (z : P) : ∃ s h, z = twPt a b s h := by
  have hW := (wpos hab).ne'
  refine ⟨sqDot (b - a) (z - a) / sqDot (b - a) (b - a),
    orient a b z / sqDot (b - a) (b - a), ?_⟩
  have h1 := div_mul_cancel₀ (sqDot (b - a) (z - a)) hW
  have h2 := div_mul_cancel₀ (orient a b z) hW
  generalize sqDot (b - a) (z - a) / sqDot (b - a) (b - a) = s at *
  generalize orient a b z / sqDot (b - a) (b - a) = h at *
  refine eq_of_dots (sub_ne_zero.2 hab.symm) ?_ ?_
  · simp only [orient, sqCross, dot_eq, twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination -h1
  · simp only [orient, sqCross, dot_eq, twPt, qt0, qt1, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination -h2

private theorem pt_inj {s h t k : ℝ} : twPt a b s h = twPt a b t k ↔ s = t ∧ h = k := by
  constructor
  · intro e
    have e1 := congrArg (foot a b) e
    have e2 := congrArg (orient a b) e
    rw [foot_pt hab, foot_pt hab] at e1
    rw [orient_pt, orient_pt] at e2
    exact ⟨e1, mul_right_cancel₀ (wpos hab).ne' e2⟩
  · rintro ⟨rfl, rfl⟩; rfl

omit hab in
private theorem dist_pt (s h t k : ℝ) : dist (twPt a b s h) (twPt a b t k) =
    √(sqDot (b - a) (b - a)) * twLen (s - t) (h - k) := by
  rw [dist_eq_norm, norm_eq_sqrt_real_inner]
  change √(sqDot _ _) = _
  rw [dot_pts, mul_comm, Real.sqrt_mul (by exact real_inner_self_nonneg)]
  unfold twLen
  ring_nf

private theorem opos {h : ℝ} : 0 < orient a b (twPt a b s h) ↔ 0 < h := by
  rw [orient_pt]
  exact mul_pos_iff_of_pos_right (wpos hab)

theorem haven_pt (s h : ℝ) : havenOf squareVocab a b (twPt a b s h) =
    twPt a b (1 / 2) (twTop h) := by
  unfold havenOf twTop
  rw [beacon_pt, beacon_pt]
  simp only [decide_eq_true_eq, opos hab, twCol, Bool.false_eq_true, ↓reduceIte]
  apply P_ext <;> simp only [mid0, mid1, twPt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul] <;> ring

private theorem haven_dist (s h : ℝ) :
    dist (twPt a b s h) (havenOf squareVocab a b (twPt a b s h)) =
      √(sqDot (b - a) (b - a)) * twHav s |h| := by
  rw [haven_pt hab, dist_pt]
  congr 1
  apply len_congr
  unfold twTop
  split_ifs with h0
  · rw [abs_of_pos h0]; ring
  · rw [abs_of_nonpos (not_lt.1 h0)]; ring

private theorem rpos : 0 < √(sqDot (b - a) (b - a)) := Real.sqrt_pos.2 (wpos hab)

omit hab in
private theorem gap_pt {s h h' : ℝ} {σ : Bool} (hσ : σ = true ↔ 0 < h') (h0 : h' ≠ 0)
    (h1 : 0 ≤ h * h') : beaconGap squareVocab a b σ (twPt a b s h) =
      √(sqDot (b - a) (b - a)) * twGap s |h| := by
  unfold beaconGap twGap
  rw [beacon_pt, beacon_pt, dist_pt, dist_pt, ← mul_sub]
  have key : ∀ c, twLen (s - c) (h - if σ = true then thinSin else -thinSin) =
      twLen (s - c) (thinSin - |h|) := by
    intro c
    apply len_congr
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · have hh : h ≤ 0 := by by_contra hh; nlinarith
      rw [ite_eq_right (fun h => by linarith [hσ.1 h]), abs_of_nonpos hh]; ring
    · have hh : 0 ≤ h := nonneg_of_mul_nonneg_left h1 h2
      rw [ite_eq_left (hσ.2 h2), abs_of_nonneg hh]; ring
  simp only [twCol, Bool.false_eq_true, ↓reduceIte, key]

private theorem hex_pt {s h : ℝ} : squareVocab.hex a b (twPt a b s h) ↔ twHex s h := by
  have hW := wpos hab
  change InThin a b _ ↔ _
  have e : sqCross (b - a) (twPt a b s h - a) = h * sqDot (b - a) (b - a) := orient_pt s h
  simp only [InThin, twHex]
  rw [dot_ax, e, abs_mul, abs_of_pos hW]
  generalize sqDot (b - a) (b - a) = W at *
  have c : ∀ {p q p' q' : ℝ}, p' = p * W → q' = q * W → (p' ≤ q' ↔ p ≤ q) := fun h1 h2 => by
    rw [h1, h2]; exact mul_le_mul_iff_left₀ hW
  exact and_congr (c (by ring) rfl) (and_congr (c rfl (by ring)) (and_congr (c rfl rfl)
    (and_congr (c (by ring) (by ring)) (c (by ring) (by ring)))))

theorem first_pt {s h t k : ℝ} :
    HavenFirst squareVocab a b (twPt a b s h) (twPt a b t k) ↔ twFirst s |h| t |k| := by
  unfold HavenFirst twFirst
  rw [haven_dist hab, haven_dist hab, foot_pt hab, foot_pt hab,
    mul_lt_mul_iff_right₀ (rpos hab), mul_right_inj' (rpos hab).ne']

omit hab in
private theorem omul (s h t k : ℝ) : orient a b (twPt a b s h) * orient a b (twPt a b t k) =
    h * k * (sqDot (b - a) (b - a) * sqDot (b - a) (b - a)) := by
  rw [orient_pt, orient_pt]; ring

theorem o_lt {s h t k : ℝ} :
    orient a b (twPt a b s h) * orient a b (twPt a b t k) < 0 ↔ h * k < 0 := by
  have := mul_pos (wpos hab) (wpos hab)
  rw [omul]
  refine ⟨fun h => ?_, fun h => mul_neg_of_neg_of_pos h this⟩
  by_contra hh
  linarith [mul_nonneg (not_lt.1 hh) this.le]

theorem o_gt {s h t k : ℝ} :
    0 < orient a b (twPt a b s h) * orient a b (twPt a b t k) ↔ 0 < h * k := by
  have := mul_pos (wpos hab) (wpos hab)
  rw [omul]
  exact mul_pos_iff_of_pos_right this

private theorem o_ge {s h t k : ℝ} :
    0 ≤ orient a b (twPt a b s h) * orient a b (twPt a b t k) ↔ 0 ≤ h * k := by
  simpa only [not_lt] using not_congr (o_lt hab (s := s) (h := h) (t := t) (k := k))

private theorem o_le {s h t k : ℝ} :
    orient a b (twPt a b s h) * orient a b (twPt a b t k) ≤ 0 ↔ h * k ≤ 0 := by
  simpa only [not_lt] using not_congr (o_gt hab (s := s) (h := h) (t := t) (k := k))

theorem o_zero {s h : ℝ} : orient a b (twPt a b s h) = 0 ↔ h = 0 := by
  rw [orient_pt]
  exact ⟨fun e => (mul_eq_zero.1 e).resolve_right (wpos hab).ne', fun e => by rw [e, zero_mul]⟩

private theorem esc_pt {s h t k s' h' : ℝ} :
    EscapeOK squareVocab a b (twPt a b s h) (twPt a b t k) (twPt a b s' h') ↔
      s' = s ∧ twEsc s h t k h' := by
  have hW := wpos hab
  have hR := rpos hab
  have e1 : sqDot (twPt a b s' h' - twPt a b s h) (b - a) =
      (s' - s) * sqDot (b - a) (b - a) := by
    have := dot_pts (a := a) (b := b) s' h' s h 1 0 0 0
    rw [pt_a, pt_b] at this
    rw [this]; ring
  have e2 : twPt a b s' h' + (twPt a b s' h' - (a + s' • (b - a))) = twPt a b s' (2 * h') := by
    unfold twPt; module
  unfold EscapeOK twEsc
  rw [e1, foot_pt hab, e2, hex_pt hab, o_ge hab, o_ge hab, o_le hab, haven_dist hab,
    haven_dist hab, first_pt hab, mul_lt_mul_iff_right₀ hR]
  unfold Straddle
  rw [foot_pt hab, foot_pt hab, ne_eq, o_zero hab]
  have e3 : |orient a b (twPt a b s h)| ≤ |orient a b (twPt a b s' h')| ↔ |h| ≤ |h'| := by
    rw [orient_pt, orient_pt, abs_mul, abs_mul, abs_of_pos hW]
    exact mul_le_mul_iff_left₀ hW
  rw [e3]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    obtain rfl : s' = s := by
      have := (mul_eq_zero.1 h1).resolve_right hW.ne'
      linarith
    refine ⟨rfl, h2, h3, h4, h5, fun hk => ?_, h7⟩
    obtain ⟨σ, hσ, h⟩ := h6 hk
    rw [opos hab] at hσ
    rwa [gap_pt hσ h2 h3, gap_pt hσ h2 hk, gap_pt hσ h2 (mul_self_nonneg _),
      mul_lt_mul_iff_right₀ hR, mul_lt_mul_iff_right₀ hR, mul_lt_mul_iff_right₀ hR,
      mul_lt_mul_iff_right₀ hR] at h
  · rintro ⟨rfl, h2, h3, h4, h5, h6, h7⟩
    refine ⟨by rw [sub_self, zero_mul], h2, h3, h4, h5, fun hk => ?_, h7⟩
    have hσ : decide (0 < h') = true ↔ 0 < h' := decide_eq_true_iff
    refine ⟨decide (0 < h'), by rw [opos hab]; exact hσ, ?_⟩
    rw [gap_pt hσ h2 h3, gap_pt hσ h2 hk, gap_pt hσ h2 (mul_self_nonneg _),
      mul_lt_mul_iff_right₀ hR, mul_lt_mul_iff_right₀ hR, mul_lt_mul_iff_right₀ hR,
      mul_lt_mul_iff_right₀ hR]
    exact h6 hk

/-- The beacon branch of `InnerWay` in coordinates. -/
theorem same_pt {s h t k : ℝ} (hk : 0 < h * k) (w : P) :
    (∃ σ : Bool, (σ = true ↔ 0 < orient a b (twPt a b s h)) ∧
      (beaconGap squareVocab a b σ (twPt a b s h) < beaconGap squareVocab a b σ (twPt a b t k) ∧
          w = squareVocab.beacon a b true σ ∨
        beaconGap squareVocab a b σ (twPt a b t k) < beaconGap squareVocab a b σ (twPt a b s h) ∧
          w = squareVocab.beacon a b false σ ∨
        beaconGap squareVocab a b σ (twPt a b s h) = beaconGap squareVocab a b σ (twPt a b t k) ∧
          (|orient a b (twPt a b s h)| < |orient a b (twPt a b t k)| ∧
              (∃ n : Bool, w = squareVocab.beacon a b n σ) ∨
            ¬ |orient a b (twPt a b s h)| < |orient a b (twPt a b t k)| ∧ w = twPt a b s h))) ↔
    (∃ n, twPick n s h t k ∧ w = twPt a b (twCol n) (twTop h)) ∨
      twGap s |h| = twGap t |k| ∧ ¬ |h| < |k| ∧ w = twPt a b s h := by
  have hW := wpos hab
  have hR := rpos hab
  have h0 := left_ne_zero_of_mul hk.ne'
  have e3 : |orient a b (twPt a b s h)| < |orient a b (twPt a b t k)| ↔ |h| < |k| := by
    rw [orient_pt, orient_pt, abs_mul, abs_mul, abs_of_pos hW]
    exact mul_lt_mul_iff_left₀ hW
  have eb : ∀ n σ, (σ = true ↔ 0 < h) →
      squareVocab.beacon a b n σ = twPt a b (twCol n) (twTop h) := by
    intro n σ hσ
    rw [beacon_pt]
    unfold twTop
    simp only [hσ]
  rw [e3]
  simp only [opos hab]
  constructor
  · rintro ⟨σ, hσ, H⟩
    rw [gap_pt hσ h0 (mul_self_nonneg _), gap_pt hσ h0 (by linarith), mul_lt_mul_iff_right₀ hR,
      mul_lt_mul_iff_right₀ hR, mul_right_inj' hR.ne', eb _ _ hσ, eb _ _ hσ] at H
    rcases H with ⟨H, rfl⟩ | ⟨H, rfl⟩ | ⟨H, ⟨H', n, rfl⟩ | ⟨H', rfl⟩⟩
    · exact Or.inl ⟨true, Or.inl (by simpa using H), rfl⟩
    · exact Or.inl ⟨false, Or.inl (by simpa using H), rfl⟩
    · exact Or.inl ⟨n, Or.inr ⟨H, H'⟩, eb _ _ hσ⟩
    · exact Or.inr ⟨H, H', rfl⟩
  · intro H
    have hσ : decide (0 < h) = true ↔ 0 < h := decide_eq_true_iff
    refine ⟨decide (0 < h), hσ, ?_⟩
    rw [gap_pt hσ h0 (mul_self_nonneg _), gap_pt hσ h0 (by linarith), mul_lt_mul_iff_right₀ hR,
      mul_lt_mul_iff_right₀ hR, mul_right_inj' hR.ne', eb _ _ hσ, eb _ _ hσ]
    rcases H with ⟨n, H | H, rfl⟩ | H
    · cases n
      · exact Or.inr (Or.inl ⟨by simpa using H, rfl⟩)
      · exact Or.inl ⟨by simpa using H, rfl⟩
    · exact Or.inr (Or.inr ⟨H.1, Or.inl ⟨H.2, n, (eb _ _ hσ).symm⟩⟩)
    · exact Or.inr (Or.inr ⟨H.1, Or.inr H.2⟩)

/-- A point booked on the way to a waypoint of an inner robot is the robot's own position or a
held endpoint in coordinates. -/
private theorem inner_hold {s h t k s' h' : ℝ} {w : P} (hno : ¬ (s = t ∧ h * k ≤ 0))
    (H : InnerWay squareVocab a b (twPt a b s h) (twPt a b t k) w)
    (hp : twPt a b s' h' ∈ segment ℝ (twPt a b s h) w) :
    s' = s ∧ h' = h ∨ twHold s h t k s' h' := by
  obtain ⟨σ, η, rfl⟩ := pt_ex hab w
  obtain ⟨l, l0, l1, e⟩ := seg_pt.1 hp
  obtain ⟨e1, e2⟩ := (pt_inj hab).1 e
  have stay : σ = s ∧ η = h → s' = s ∧ h' = h ∨ twHold s h t k s' h' := by
    rintro ⟨rfl, rfl⟩
    left; constructor <;> linarith
  have escape : EscapeOK squareVocab a b (twPt a b s h) (twPt a b t k) (twPt a b σ η) →
      s' = s ∧ h' = h ∨ twHold s h t k s' h' := by
    intro H
    obtain ⟨rfl, H⟩ := (esc_pt hab).1 H
    have e3 : s' = σ := by rw [e1]; ring
    rcases esc_end H l0 l1 with f | f
    · exact Or.inl ⟨e3, e2.trans f⟩
    · exact Or.inr (Or.inl ⟨e3, by rw [e2]; exact f⟩)
  rcases H with ⟨-, -, -, H⟩ | ⟨-, -, -, H, -⟩ | ⟨-, -, H⟩ | ⟨hk, H⟩ | ⟨hk, H⟩
  · exact escape H
  · exact escape H
  · exact stay ((pt_inj hab).1 H)
  · rw [o_lt hab] at hk
    rcases H with ⟨H, H'⟩ | ⟨-, H⟩
    · right; right; left
      rw [haven_pt hab, pt_inj hab, first_pt hab] at H
      rw [haven_pt hab] at H'
      obtain ⟨f1, f2, -⟩ := H'
      obtain ⟨μ, μ0, μ1, f⟩ := seg_pt.1 f1
      obtain ⟨f3, f4⟩ := (pt_inj hab).1 f
      refine ⟨hk, l * μ, mul_nonneg l0 μ0, by nlinarith, by rw [e1, f3]; ring,
        by rw [e2, f4]; ring, Or.inr ⟨?_, fun m m0 m1 hm => ?_⟩⟩
      · refine H.imp (fun H => ⟨H.1, ?_⟩) id
        rw [H.2, top_abs]
      · have hμ : m < μ := lt_of_lt_of_le m1 (by nlinarith)
        have hμ0 : 0 < μ := lt_of_le_of_lt m0 hμ
        have g := div_mul_cancel₀ m hμ0.ne'
        refine f2 (twPt a b (s + m * (1 / 2 - s)) (h + m * (twTop h - h))) (seg_pt.2
          ⟨m / μ, by positivity, (div_le_one hμ0).2 hμ.le, ?_⟩) (fun hh => ?_) ?_
        · rw [pt_inj hab, f3, f4]
          constructor
          · linear_combination (s - 1 / 2) * g
          · linear_combination (h - twTop h) * g
        · obtain ⟨g1, g2⟩ := (pt_inj hab).1 hh
          rw [f3] at g1
          have g3 : (μ - m) * (1 / 2 - s) = 0 := by linear_combination -g1
          have g4 := (mul_eq_zero.1 g3).resolve_left (by linarith)
          rw [g4, mul_zero, add_zero] at hm
          exact hno ⟨hm, hk.le⟩
        · change foot a b _ = foot a b _
          rw [foot_pt hab, foot_pt hab]
          exact hm
    · exact stay ((pt_inj hab).1 H)
  · rw [o_gt hab] at hk
    rcases (same_pt hab hk _).1 H with ⟨n, G, f⟩ | ⟨-, -, f⟩
    · obtain ⟨rfl, rfl⟩ := (pt_inj hab).1 f
      exact Or.inr (Or.inr (Or.inr ⟨hk, n, l, l0, l1, e1, e2, G⟩))
    · exact stay ((pt_inj hab).1 f)

/-- The stop of a haven move at the partner's foot exists beyond every point before it. -/
private theorem first_ex {s h t k l : ℝ} (hst : s ≠ t) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (H : ∀ m, 0 ≤ m → m < l → s + m * (1 / 2 - s) ≠ t) :
    ∃ w, FirstIn (fun q => foot a b q = foot a b (twPt a b t k)) (twPt a b s h)
        (havenOf squareVocab a b (twPt a b s h)) w ∧
      twPt a b (s + l * (1 / 2 - s)) (h + l * (twTop h - h)) ∈ segment ℝ (twPt a b s h) w := by
  rw [haven_pt hab, foot_pt hab]
  have key : ∀ μ, l ≤ μ → μ ≤ 1 → (∀ m, 0 ≤ m → m < μ → s + m * (1 / 2 - s) ≠ t) →
      (μ = 1 ∨ s + μ * (1 / 2 - s) = t) →
      ∃ w, FirstIn (fun q => foot a b q = t) (twPt a b s h) (twPt a b (1 / 2) (twTop h)) w ∧
        twPt a b (s + l * (1 / 2 - s)) (h + l * (twTop h - h)) ∈
          segment ℝ (twPt a b s h) w := by
    intro μ h1 h2 h3 h4
    have μ0 : 0 ≤ μ := l0.trans h1
    refine ⟨twPt a b (s + μ * (1 / 2 - s)) (h + μ * (twTop h - h)),
      ⟨seg_pt.2 ⟨μ, μ0, h2, rfl⟩, fun q hq hne => ?_, ?_⟩, ?_⟩
    · obtain ⟨r, r0, r1, rfl⟩ := seg_pt.1 hq
      change ¬ foot a b _ = t
      rw [foot_pt hab]
      have e : s + r * (s + μ * (1 / 2 - s) - s) = s + r * μ * (1 / 2 - s) := by ring
      rw [e]
      refine h3 _ (mul_nonneg r0 μ0) (lt_of_le_of_ne (by nlinarith) fun hh => hne ?_)
      rw [pt_inj hab, e, hh]
      refine ⟨rfl, ?_⟩
      linear_combination (twTop h - h) * hh
    · rcases h4 with rfl | h4
      · left; rw [pt_inj hab]; constructor <;> ring
      · right; change foot a b _ = t; rw [foot_pt hab]; exact h4
    · rcases μ0.lt_or_eq with μ0 | μ0
      · have g := div_mul_cancel₀ l μ0.ne'
        refine seg_pt.2 ⟨l / μ, by positivity, (div_le_one μ0).2 h1, ?_⟩
        rw [pt_inj hab]
        constructor
        · linear_combination (s - 1 / 2) * g
        · linear_combination (h - twTop h) * g
      · have : l = 0 := by linarith
        refine seg_pt.2 ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [pt_inj hab, this]
        constructor <;> ring
  by_cases hμ : ∃ μ, l ≤ μ ∧ μ ≤ 1 ∧ s + μ * (1 / 2 - s) = t
  · obtain ⟨μ, h1, h2, h3⟩ := hμ
    refine key μ h1 h2 (fun m m0 m1 hm => ?_) (Or.inr h3)
    have g3 : (μ - m) * (1 / 2 - s) = 0 := by linear_combination h3 - hm
    have g4 := (mul_eq_zero.1 g3).resolve_left (by linarith)
    rw [g4, mul_zero, add_zero] at h3
    exact hst h3
  · refine key 1 l1 le_rfl (fun m m0 m1 hm => ?_) (Or.inl rfl)
    by_cases hl : m < l
    · exact H m m0 hl hm
    · exact hμ ⟨m, not_lt.1 hl, m1.le, hm⟩

/-- A held endpoint in coordinates is on the way to a waypoint, or carried. -/
private theorem hold_inner {s h t k s' h' : ℝ} (hno : ¬ (s = t ∧ h * k ≤ 0))
    (H : twHold s h t k s' h') :
    (∃ w, InnerWay squareVocab a b (twPt a b s h) (twPt a b t k) w ∧
      twPt a b s' h' ∈ segment ℝ (twPt a b s h) w) ∨
      ThinCarry squareVocab a b (twPt a b s h) (twPt a b t k) (twPt a b s' h') := by
  rcases H with H | ⟨hk, l, l0, l1, rfl, rfl, H⟩ | ⟨hk, n, l, l0, l1, rfl, rfl, H⟩
  · exact Or.inr (Or.inl ((esc_pt hab).2 H))
  · rcases H with H | ⟨H, H'⟩
    · refine Or.inr (Or.inr ⟨(o_lt hab).2 hk, ?_, ?_⟩)
      · unfold Straddle
        rwa [foot_pt hab, foot_pt hab]
      · rw [haven_pt hab]
        exact seg_pt.2 ⟨l, l0, l1, rfl⟩
    · rcases H with ⟨H, -⟩ | H
      · refine Or.inr (Or.inr ⟨(o_lt hab).2 hk, ?_, ?_⟩)
        · unfold Straddle
          rw [foot_pt hab, foot_pt hab, H]; linarith
        · rw [haven_pt hab]
          exact seg_pt.2 ⟨l, l0, l1, rfl⟩
      · left
        obtain ⟨w, h1, h2⟩ := first_ex hab (h := h) (k := k)
          (fun hh => hno ⟨hh, hk.le⟩) l0 l1 H'
        exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inl ⟨(o_lt hab).2 hk,
          Or.inl ⟨Or.inr ((first_pt hab).2 H), h1⟩⟩))), h2⟩
  · left
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨(o_gt hab).2 hk,
      (same_pt hab hk _).2 (Or.inl ⟨n, H, rfl⟩)⟩))), seg_pt.2 ⟨l, l0, l1, rfl⟩⟩

/-- Every inner robot has a waypoint. -/
private theorem inner_exists {s h t k : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hy : twHex t k)
    (hno : ¬ (s = t ∧ h * k ≤ 0)) :
    ∃ w, InnerWay squareVocab a b (twPt a b s h) (twPt a b t k) w := by
  by_cases h0 : h = 0
  · subst h0
    have hst : s ≠ t := fun hh => hno ⟨hh, by rw [zero_mul]⟩
    obtain ⟨h', h1, h2, h3⟩ := esc_exists hs0 hs1 hy fun _ => hst
    have hw : twPt a b s h' ≠ twPt a b s 0 := fun hh => h1 ((pt_inj hab).1 hh).2
    by_cases k0 : k = 0
    · exact ⟨_, Or.inl ⟨(o_zero hab).2 rfl, (o_zero hab).2 k0, hw, (esc_pt hab).2 ⟨rfl, h2⟩⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨(o_zero hab).2 rfl, fun hh => k0 ((o_zero hab).1 hh), hw,
        (esc_pt hab).2 ⟨rfl, h2⟩, (o_lt hab).2 (h3 k0)⟩)⟩
  by_cases k0 : k = 0
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨fun hh => h0 ((o_zero hab).1 hh), (o_zero hab).2 k0,
      rfl⟩))⟩
  rcases lt_or_gt_of_ne (mul_ne_zero h0 k0) with hk | hk
  · by_cases hf : twPt a b t k = havenOf squareVocab a b (twPt a b t k) ∨
        HavenFirst squareVocab a b (twPt a b s h) (twPt a b t k)
    · obtain ⟨w, h1, -⟩ := first_ex hab (h := h) (k := k) (l := 0)
        (fun hh => hno ⟨hh, hk.le⟩) le_rfl zero_le_one (fun m m0 m1 => by linarith)
      exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inl ⟨(o_lt hab).2 hk, Or.inl ⟨hf, h1⟩⟩)))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨(o_lt hab).2 hk, Or.inr ⟨hf, rfl⟩⟩)))⟩
  · have : ∃ w, (∃ n, twPick n s h t k ∧ w = twPt a b (twCol n) (twTop h)) ∨
        twGap s |h| = twGap t |k| ∧ ¬ |h| < |k| ∧ w = twPt a b s h := by
      rcases lt_trichotomy (twGap s |h|) (twGap t |k|) with g | g | g
      · exact ⟨_, Or.inl ⟨true, Or.inl (by simpa using g), rfl⟩⟩
      · by_cases hh : |h| < |k|
        · exact ⟨_, Or.inl ⟨true, Or.inr ⟨g, hh⟩, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨g, hh, rfl⟩⟩
      · exact ⟨_, Or.inl ⟨false, Or.inl (by simpa using g), rfl⟩⟩
    obtain ⟨w, hw⟩ := this
    exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inr ⟨(o_gt hab).2 hk, (same_pt hab hk w).2 hw⟩)))⟩

end Points

/-! ## The exit configuration: two robots on adjacent beacons -/

section Exit

open SquareThinExit

private theorem trap_lab : LabelledClass 5 (xq ∘ ⇑e5) := by
  obtain ⟨hsl, d0, d1, d2, d3, o1, o3⟩ := yq_data
  have hz : xq ∘ ⇑e5 = yq ∘ fun i => i + 1 := by
    funext i
    show xq (Equiv.swap 2 3 (i + 1)) = yq (i + 1)
    exact hxy _
  show SquareLabelling (xq ∘ ⇑e5) ∧ Divergent (xq ∘ ⇑e5) 0 1 ∧ Divergent (xq ∘ ⇑e5) 2 3
  rw [hz]
  obtain ⟨hsz, hspin, -⟩ := cyc_rot_data hsl 1
  have s0 : signedDistance (yq ∘ fun i => i + 1) 0 = signedDistance yq 1 := hspin 0
  have s1 : signedDistance (yq ∘ fun i => i + 1) 1 = signedDistance yq 2 := hspin 1
  have s2 : signedDistance (yq ∘ fun i => i + 1) 2 = signedDistance yq 3 := hspin 2
  have s3 : signedDistance (yq ∘ fun i => i + 1) 3 = signedDistance yq 0 := hspin 3
  refine ⟨hsz, ⟨?_, Or.inl ?_⟩, ⟨?_, Or.inl ?_⟩⟩
  · show signedDistance _ 0 * signedDistance _ 1 ≤ 0
    rw [s0, s1]
    nlinarith [mul_neg_of_neg_of_pos d1 d2]
  · rintro ⟨-, hc⟩
    have h : 0 ≤ orient (yq 1) (yq 2) (yq 3) * signedDistance yq 1 := by
      have := (cyc_conv_sign hsz hc).1
      rw [hspin 0] at this
      exact this
    nlinarith [mul_neg_of_pos_of_neg o1 d1]
  · show signedDistance _ 2 * signedDistance _ 3 ≤ 0
    rw [s2, s3]
    nlinarith [mul_neg_of_neg_of_pos d3 d0]
  · rintro ⟨-, hc⟩
    have h : 0 ≤ orient (yq 3) (yq 0) (yq 1) * signedDistance yq 3 := by
      have := (cyc_conv_t hsz 2 hc).1
      rw [hspin 2] at this
      exact this
    nlinarith [mul_neg_of_pos_of_neg o3 d3]

private theorem z0 : (xq ∘ ⇑e5) 0 = pt 1 0 := rfl
private theorem z1 : (xq ∘ ⇑e5) 1 = pt (1 - thinCos) thinSin := rfl
private theorem z2 : (xq ∘ ⇑e5) 2 = pt thinCos thinSin := rfl
private theorem z3 : (xq ∘ ⇑e5) 3 = pt 0 0 := rfl

private theorem trap_targets : targetCentre (xq ∘ ⇑e5) = pt (1 / 2) ((thinSin - thinCos) / 2) ∧
    vertexTarget (xq ∘ ⇑e5) 0 =
      pt ((3 - thinCos + thinSin) / 4) (-(1 + thinCos - thinSin) / 4) ∧
    vertexTarget (xq ∘ ⇑e5) 1 =
      pt ((3 + thinSin - thinCos) / 4) ((1 + 3 * thinSin - 3 * thinCos) / 4) ∧
    vertexTarget (xq ∘ ⇑e5) 2 =
      pt ((1 + thinCos - thinSin) / 4) ((1 + 3 * thinSin - 3 * thinCos) / 4) ∧
    vertexTarget (xq ∘ ⇑e5) 3 =
      pt ((1 + thinCos - thinSin) / 4) (-(1 + thinCos - thinSin) / 4) := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  have hpos : Pos (xq ∘ ⇑e5) := by
    simp only [Pos, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, z0, z1, z3, pt0, pt1]
    nlinarith
  have hW : W (xq ∘ ⇑e5) = pt (1 - thinCos - thinSin) (1 - thinCos - thinSin) := by
    rw [W_pos hpos]
    apply P_ext <;>
      simp only [PiLp.sub_apply, qt0, qt1, z0, z1, z2, z3, pt0, pt1] <;> ring
  have hv := W_ne trap_lab.1
  obtain ⟨c0, c1', t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_dots hv (c0.trans ?_) (c1'.trans ?_) <;>
      simp only [hW, dot_eq, qt0, qt1, z0, z1, z2, z3, pt0, pt1] <;> ring
  · refine eq_of_dots hv (t0a.trans ?_) (t0b.trans ?_) <;>
      simp only [hW, dot_eq, qt0, qt1, z0, z1, z3, pt0, pt1] <;> ring
  · refine eq_of_dots hv (t1a.trans ?_) (t1b.trans ?_) <;>
      simp only [hW, dot_eq, qt0, qt1, z0, z1, z2, pt0, pt1] <;> ring
  · refine eq_of_dots hv (t2a.trans ?_) (t2b.trans ?_) <;>
      simp only [hW, dot_eq, qt0, qt1, z1, z2, z3, pt0, pt1] <;> ring
  · refine eq_of_dots hv (t3a.trans ?_) (t3b.trans ?_) <;>
      simp only [hW, dot_eq, qt0, qt1, z0, z2, z3, pt0, pt1] <;> ring

private theorem dist_co (u v u' v' : ℝ) : dist (pt u v) (pt u' v') =
    √((u - u') ^ 2 + (v - v') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, pt0, pt1]

/-- The two ends of the diagonal are external, the robots on the beacons are internal and not at
their targets. -/
private theorem trap_excess : 1 ≤ excess (xq ∘ ⇑e5) 0 ∧ 1 ≤ excess (xq ∘ ⇑e5) 3 ∧
    excess (xq ∘ ⇑e5) 1 < 1 ∧ excess (xq ∘ ⇑e5) 2 < 1 ∧ ¬ AtTarget (xq ∘ ⇑e5) 1 ∧
      ¬ AtTarget (xq ∘ ⇑e5) 2 := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  obtain ⟨hc, v0, v1, v2, v3⟩ := trap_targets
  unfold excess AtTarget
  rw [hc, v0, v1, v2, v3, z0, z1, z2, z3]
  simp only [dist_co]
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [le_div_iff₀ (Real.sqrt_pos.2 (by nlinarith)), one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [le_div_iff₀ (Real.sqrt_pos.2 (by nlinarith)), one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [div_lt_one (Real.sqrt_pos.2 (by nlinarith))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · rw [div_lt_one (Real.sqrt_pos.2 (by nlinarith))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · have := congrArg (fun p : P => p 0) h
    simp only [pt0] at this
    linarith
  · have := congrArg (fun p : P => p 0) h
    simp only [pt0] at this
    linarith

/-- If a pathway has a point collinear with two other robots, it has a nearest one. -/
private theorem obstacle_min (y : Config 4) (i : Fin 4) (h : ∃ p, Obstacle squareVocab y i p) :
    ∃ p, Obstacle squareVocab y i p ∧
      ∀ p', Obstacle squareVocab y i p' → dist (y i) p ≤ dist (y i) p' := by
  have hiff : ∀ p, Obstacle squareVocab y i p ↔ p ∈ pathway y i ∩
      ⋃ j : Fin 4, ⋃ k : Fin 4, {p | (j ≠ k ∧ j ≠ i ∧ k ≠ i) ∧
        Parallel (p - y j) (y k - y j)} := by
    intro p
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h1, j, k, a, b, c, hs⟩ | ⟨h1, j, k, a, b, c, hs, -⟩)
      · refine ⟨h1, j, k, ⟨a, b, c⟩, ?_⟩
        rw [segment_eq_image'] at hs
        obtain ⟨r, -, rfl⟩ := hs
        simp only [Parallel, sqCross, dot_eq, qt0, qt1, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      · exact ⟨h1, j, k, ⟨a, b, c⟩, hs⟩
    · rintro ⟨h1, j, k, ⟨a, b, c⟩, hs⟩
      by_cases hm : p ∈ segment ℝ (y j) (y k)
      · exact Or.inl ⟨h1, j, k, a, b, c, hm⟩
      · exact Or.inr ⟨h1, j, k, a, b, c, hs, hm⟩
  have hcl : IsClosed (⋃ j : Fin 4, ⋃ k : Fin 4, {p : P | (j ≠ k ∧ j ≠ i ∧ k ≠ i) ∧
      Parallel (p - y j) (y k - y j)}) := by
    refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun k => ?_
    by_cases hc : j ≠ k ∧ j ≠ i ∧ k ≠ i
    · have e : {p : P | (j ≠ k ∧ j ≠ i ∧ k ≠ i) ∧ Parallel (p - y j) (y k - y j)} =
          {p | -inner ℝ (p - y j) (quarterTurn (y k - y j)) = (0 : ℝ)} := by
        ext p
        simp only [Set.mem_ofPred_eq, Parallel, sqCross]
        rw [dot_qt_left]
        exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      rw [e]
      exact isClosed_eq (by fun_prop) continuous_const
    · have e : {p : P | (j ≠ k ∧ j ≠ i ∧ k ≠ i) ∧ Parallel (p - y j) (y k - y j)} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, hc, false_and, Set.mem_empty_iff_false]
      rw [e]
      exact isClosed_empty
  have hco : IsCompact (pathway y i) := by
    unfold pathway
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨p, hp, hmin⟩ := (hco.inter_right hcl).exists_isMinOn ⟨p₀, (hiff p₀).1 hp₀⟩
    (f := fun p => dist (y i) p) (by fun_prop)
  exact ⟨p, (hiff p).2 hp, fun p' hp' => hmin ((hiff p').1 hp')⟩

private theorem trap_rule (i : Fin 4) : ∃ w, ScissorsRule squareVocab (xq ∘ ⇑e5) i w := by
  obtain ⟨x0, x3, x1, x2, n1, n2⟩ := trap_excess
  have hu : ¬ ∃! e, 1 ≤ excess (xq ∘ ⇑e5) e := fun ⟨e, _, he⟩ =>
    absurd ((he 0 x0).trans (he 3 x3).symm) (by decide)
  have hn : ¬ ∀ e, excess (xq ∘ ⇑e5) e < 1 → AtTarget (xq ∘ ⇑e5) e := fun h => n1 (h 1 x1)
  have inner : ∀ i j : Fin 4, excess (xq ∘ ⇑e5) i < 1 → excess (xq ∘ ⇑e5) j < 1 → j ≠ i →
      j ≠ i + 2 → ¬ AtTarget (xq ∘ ⇑e5) j →
      (∀ k, k ≠ i → k ≠ j → 1 ≤ excess (xq ∘ ⇑e5) k) →
      ∃ w, ScissorsRule squareVocab (xq ∘ ⇑e5) i w := by
    intro i j hi hj h1 h2 h3 h4
    by_cases ho : ∃ p, Obstacle squareVocab (xq ∘ ⇑e5) i p
    · obtain ⟨p, hp, hmin⟩ := obstacle_min _ i ho
      exact ⟨_, Or.inr (Or.inr ⟨hu, hn, Or.inr (Or.inr ⟨hi, j, h1, hj, h4, Or.inr ⟨h2,
        Or.inr (Or.inr ⟨h3, p, hp, hmin, rfl⟩)⟩⟩)⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨hu, hn, Or.inr (Or.inr ⟨hi, j, h1, hj, h4, Or.inr ⟨h2,
        Or.inr (Or.inl ⟨h3, not_exists.1 ho, rfl⟩)⟩⟩)⟩)⟩
  have outer : ∀ i : Fin 4, 1 ≤ excess (xq ∘ ⇑e5) i →
      ∃ w, ScissorsRule squareVocab (xq ∘ ⇑e5) i w := fun i hi =>
    ⟨_, Or.inr (Or.inr ⟨hu, hn, Or.inr (Or.inl ⟨hi, rfl⟩)⟩)⟩
  have hk : ∀ k : Fin 4, k ≠ 1 → k ≠ 2 → 1 ≤ excess (xq ∘ ⇑e5) k := by
    intro k h1 h2
    fin_cases k
    · exact x0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact x3
  fin_cases i
  · exact outer 0 x0
  · exact inner 1 2 x1 x2 (by decide) (by decide) n2 hk
  · exact inner 2 1 x2 x1 (by decide) (by decide) n1 fun k h1 h2 => hk k h2 h1
  · exact outer 3 x3

private theorem trap_way (i : Fin 4) : ∃ w, Way squareVocab xq i w := by
  obtain ⟨w, hw⟩ := trap_rule (e5.symm i)
  have h5 : squareVocab.cls xq = 5 := xq_class
  refine ⟨w, Or.inr ⟨by rw [h5]; decide, e5, ?_, ?_⟩⟩
  · rw [h5]; exact trap_lab
  · rw [h5]; exact hw

/-- A similarity frame that takes two robots on adjacent beacons to `xq`. -/
private theorem trap_frame (a b : P) (hab : a ≠ b) (side : Bool) : ∃ F : Frame, ∀ i,
    F.toLocal ((![a, b, SquareClasses.beacon a b true side,
      SquareClasses.beacon a b false side] : Config 4) i) - 0 = xq i := by
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have := dot_self_pos (sub_ne_zero.2 hab.symm)
    simp only [dot_eq, PiLp.sub_apply] at this
    nlinarith
  have hN' := hN.ne'
  have hr : 0 < √((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := Real.sqrt_pos.2 hN
  have hr2 : √((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ^ 2 =
      (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := Real.sq_sqrt hN.le
  have hc := tf_coord a (b 0 - a 0) (b 1 - a 1) _ hr hr2 side
  set F := tFrame a (b 0 - a 0) (b 1 - a 1) _ hr hr2 side with hF
  have key : ∀ z t0 t1,
      (b 0 - a 0) * (z 0 - a 0) + (b 1 - a 1) * (z 1 - a 1) =
        t0 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) →
      sgn side * (-(b 1 - a 1) * (z 0 - a 0) + (b 0 - a 0) * (z 1 - a 1)) =
        t1 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) →
      F.toLocal z = pt t0 t1 := by
    intro z t0 t1 h0 h1
    apply P_ext
    · rw [(hc z).1, pt0, div_eq_iff hN', h0]
    · rw [(hc z).2, pt1, div_eq_iff hN', h1]
  refine ⟨F, fun i => ?_⟩
  rw [sub_zero]
  fin_cases i
  · exact key a 0 0 (by ring) (by ring)
  · exact key b 1 0 (by ring) (by ring)
  · refine key (SquareClasses.beacon a b true side) thinCos thinSin ?_ ?_ <;> cases side <;>
      simp only [SquareClasses.beacon, sgn, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring
  · refine key (SquareClasses.beacon a b false side) (1 - thinCos) thinSin ?_ ?_ <;>
      cases side <;>
      simp only [SquareClasses.beacon, sgn, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring

/-- With two robots on adjacent beacons the class is Scissors, and every robot has a waypoint. -/
private theorem exit_way {x : Config 4} (hx : Function.Injective x) (e : Fin 4 ≃ Fin 4)
    {a b : P} {side : Bool} (hab : a ≠ b) (hX : x ∘ e = ![a, b, SquareClasses.beacon a b true side,
      SquareClasses.beacon a b false side]) :
    squareVocab.cls x = 5 ∧ ∀ i, ∃ w, Way squareVocab x i w := by
  constructor
  · rw [← squareVocab_ok.cls_perm x e, hX]
    exact thin_exit_class a b hab side
  · intro i
    obtain ⟨F, hF⟩ := trap_frame a b hab side
    rw [← hX] at hF
    obtain ⟨w, hw⟩ := trap_way (e.symm i)
    obtain ⟨w', rfl⟩ := cf_surj F 0 w
    refine ⟨w', ?_⟩
    have h1 : (fun j => F.toLocal ((x ∘ e) j) - 0) = xq := funext hF
    rw [← h1] at hw
    have := way_perm squareVocab_ok x e _ _
      ((squareVocab_wayFrame F 0 (x ∘ e) _ _ (hx.comp e.injective)).1 hw)
    rwa [Equiv.apply_symm_apply] at this

end Exit

/-! ## Labelled thin hexagons in coordinates -/

/-- Four robots with main diagonal `e 0`, `e 1` and the inner robots `e 2` at `(s, h)` and `e 3` at
`(t, k)` in the closed thin hexagon, at distinct positions. The two inner robots may stand on
adjacent beacons. -/
structure TwCfg (x : Config 4) (e : Fin 4 ≃ Fin 4) (s h t k : ℝ) : Prop where
  ab : x (e 0) ≠ x (e 1)
  z : x (e 2) = twPt (x (e 0)) (x (e 1)) s h
  u : x (e 3) = twPt (x (e 0)) (x (e 1)) t k
  hz : twHex s h
  hu : twHex t k
  ne : ¬ (s = t ∧ h = k)
  z0 : h = 0 → 0 < s ∧ s < 1
  u0 : k = 0 → 0 < t ∧ t < 1

/-- The labelling with the two inner robots exchanged. -/
def twSwap (e : Fin 4 ≃ Fin 4) : Fin 4 ≃ Fin 4 := (Equiv.swap 2 3).trans e

private theorem sw0 (e : Fin 4 ≃ Fin 4) : twSwap e 0 = e 0 := rfl
private theorem sw1 (e : Fin 4 ≃ Fin 4) : twSwap e 1 = e 1 := rfl
theorem sw2 (e : Fin 4 ≃ Fin 4) : twSwap e 2 = e 3 := rfl
private theorem sw3 (e : Fin 4 ≃ Fin 4) : twSwap e 3 = e 2 := rfl

theorem cfg_swap {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) : TwCfg x (twSwap e) t k s h :=
  ⟨c.ab, c.u, c.z, c.hu, c.hz, fun hh => c.ne ⟨hh.1.symm, hh.2.symm⟩, c.u0, c.z0⟩

private theorem cfg_01 {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) : 0 < s ∧ s < 1 := by
  by_cases h0 : h = 0
  · exact c.z0 h0
  · exact hex_ne c.hz h0

theorem cfg_of {x : Config 4} (hx : Function.Injective x) {e : Fin 4 ≃ Fin 4}
    (hl : LabelledClass 2 (x ∘ e)) : ∃ s h t k, TwCfg x e s h t k := by
  obtain ⟨h1, h2, -⟩ : ThinHexagon (x ∘ e) := hl
  have hne : ∀ i j : Fin 4, i ≠ j → x (e i) ≠ x (e j) := fun i j h h' => h (e.injective (hx h'))
  have hab := hne 0 1 (by decide)
  obtain ⟨s, h, hz⟩ := pt_ex hab (x (e 2))
  obtain ⟨t, k, hu⟩ := pt_ex hab (x (e 3))
  have g1 : twHex s h := (hex_pt hab).1 (by rw [← hz]; exact h1)
  have g2 : twHex t k := (hex_pt hab).1 (by rw [← hu]; exact h2)
  have key : ∀ i s h, x (e i) = twPt (x (e 0)) (x (e 1)) s h → i ≠ 0 → i ≠ 1 → twHex s h →
      h = 0 → 0 < s ∧ s < 1 := by
    rintro i s h hi i0 i1 g rfl
    refine ⟨lt_of_le_of_ne g.1 fun hh => hne i 0 i0 ?_, lt_of_le_of_ne g.2.1 fun hh =>
      hne i 1 i1 ?_⟩
    · rw [hi, ← hh, pt_a]
    · rw [hi, hh, pt_b]
  refine ⟨s, h, t, k, hab, hz, hu, g1, g2, fun hh => hne 2 3 (by decide) ?_,
    key 2 s h hz (by decide) (by decide) g1, key 3 t k hu (by decide) (by decide) g2⟩
  rw [hz, hu, hh.1, hh.2]

private theorem cfg_inj {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) : Function.Injective x := by
  obtain ⟨s0, s1⟩ := cfg_01 c
  obtain ⟨t0, t1⟩ := cfg_01 (cfg_swap c)
  obtain ⟨hab, hz, hu, -, -, hne, -, -⟩ := c
  have a2 : x (e 0) ≠ x (e 2) := fun hh => by
    rw [hz] at hh; nth_rewrite 1 [← pt_a (a := x (e 0)) (b := x (e 1))] at hh
    exact s0.ne ((pt_inj hab).1 hh).1
  have a3 : x (e 0) ≠ x (e 3) := fun hh => by
    rw [hu] at hh; nth_rewrite 1 [← pt_a (a := x (e 0)) (b := x (e 1))] at hh
    exact t0.ne ((pt_inj hab).1 hh).1
  have b2 : x (e 1) ≠ x (e 2) := fun hh => by
    rw [hz] at hh; nth_rewrite 1 [← pt_b (a := x (e 0)) (b := x (e 1))] at hh
    exact s1.ne' ((pt_inj hab).1 hh).1
  have b3 : x (e 1) ≠ x (e 3) := fun hh => by
    rw [hu] at hh; nth_rewrite 1 [← pt_b (a := x (e 0)) (b := x (e 1))] at hh
    exact t1.ne' ((pt_inj hab).1 hh).1
  have c3 : x (e 2) ≠ x (e 3) := fun hh => by
    rw [hz, hu] at hh; exact hne ((pt_inj hab).1 hh)
  have key : Function.Injective (x ∘ e) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij hab
      | exact absurd hij hab.symm
      | exact absurd hij a2
      | exact absurd hij a2.symm
      | exact absurd hij a3
      | exact absurd hij a3.symm
      | exact absurd hij b2
      | exact absurd hij b2.symm
      | exact absurd hij b3
      | exact absurd hij b3.symm
      | exact absurd hij c3
      | exact absurd hij c3.symm
  have := key.comp e.symm.injective
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-! ## The class of such a configuration -/

private theorem no_perp {s h t k : ℝ} (h1 : twHex s h) (h2 : twHex t k) (s0 : 0 < s)
    (t1 : t < 1) : s * (1 - t) ≠ h * k := by
  obtain ⟨c1, -, s1, s2⟩ := cb
  intro e
  have a := mul_le_mul h1.2.2.2.1 h2.2.2.2.2 (by positivity) (mul_nonneg (by linarith) s0.le)
  have b : h * k ≤ |h| * |k| := by rw [← abs_mul]; exact le_abs_self _
  have p : 0 < s * (1 - t) := mul_pos s0 (by linarith)
  have q := mul_le_mul_of_nonneg_left b (sq_nonneg thinCos)
  have r : (thinCos ^ 2 - thinSin ^ 2) * (s * (1 - t)) ≤ 0 := by
    rw [e] at p ⊢; nlinarith
  have : 0 < thinCos ^ 2 - thinSin ^ 2 := by nlinarith
  linarith [mul_pos this p]

private theorem cross_zero {h k m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (H : h + m * (k - h) = 0) :
    h * k ≤ 0 := by
  by_contra hh
  have hh := not_le.1 hh
  have e : (1 - m) * h ^ 2 + m * (h * k) = 0 := by linear_combination h * H
  have e1 := mul_nonneg (by linarith : 0 ≤ 1 - m) (sq_nonneg h)
  have e2 := mul_nonneg m0 hh.le
  have m2 : m = 0 := (mul_eq_zero.1 (by linarith : m * (h * k) = 0)).resolve_right hh.ne'
  rw [m2] at H
  have : h = 0 := by linarith
  rw [this, zero_mul] at hh
  exact lt_irrefl _ hh

private theorem ortho_lab {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h k : ℝ}
    (c : TwCfg x e s h s k) (hk : h * k ≤ 0) :
    LabelledClass 1 (x ∘ ((Equiv.swap 1 2).trans e)) := by
  obtain ⟨s0, s1⟩ := cfg_01 c
  obtain ⟨hab, hz, hu, g1, g2, hne, -, -⟩ := c
  change sqDot (x (e 1) - x (e 0)) (x (e 3) - x (e 2)) = 0 ∧
    ∃ c ∈ segment ℝ (x (e 0)) (x (e 1)), c ∈ segment ℝ (x (e 2)) (x (e 3))
  rw [hz, hu]
  generalize x (e 0) = a at *
  generalize x (e 1) = b at *
  constructor
  · have := dot_pts (a := a) (b := b) 1 0 0 0 s k s h
    rw [pt_a, pt_b] at this
    rw [this]; ring
  · have hd : 0 < |h - k| := abs_pos.2 fun hh => hne ⟨rfl, by linarith⟩
    refine ⟨twPt a b s 0, ?_, ?_⟩
    · have : twPt a b s 0 ∈ segment ℝ (twPt a b 0 0) (twPt a b 1 0) :=
        seg_pt.2 ⟨s, s0.le, s1.le, by congr 1 <;> ring⟩
      rwa [pt_a, pt_b] at this
    · have hhk : h - k ≠ 0 := abs_pos.1 hd
      refine seg_pt.2 ⟨h / (h - k), ?_, ?_, ?_⟩
      · rw [← mul_div_mul_right _ _ hhk]
        exact div_nonneg (by nlinarith [sq_nonneg h]) (mul_self_nonneg _)
      · have : 1 - h / (h - k) = -k * (h - k) / ((h - k) * (h - k)) := by
          field_simp; ring
        have h2 : 0 ≤ -k * (h - k) / ((h - k) * (h - k)) :=
          div_nonneg (by nlinarith [sq_nonneg k]) (mul_self_nonneg _)
        linarith
      · have := div_mul_cancel₀ h hhk
        congr 1
        · ring
        · linear_combination this

/-- Such a configuration is Orthogonal exactly when the inner robots have the same foot and are
not strictly on one side. -/
private theorem fits_one {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) : FitsClass 1 x ↔ s = t ∧ h * k ≤ 0 := by
  obtain ⟨s0, s1⟩ := cfg_01 c
  obtain ⟨t0, t1⟩ := cfg_01 (cfg_swap c)
  have P1 := no_perp c.hz c.hu s0 t1
  have P2 := no_perp c.hu c.hz t0 s1
  have c' := c
  obtain ⟨hab, hz, hu, g1, g2, hne, -, -⟩ := c
  have hW := wpos hab
  constructor
  · rintro ⟨e', hp, q, hq1, hq2⟩
    have hσ : ∀ i, x (e' i) = x (e ((e'.trans e.symm) i)) := fun i => by simp
    have hp : sqDot (x (e' 2) - x (e' 0)) (x (e' 3) - x (e' 1)) = 0 := hp
    have hq1 : q ∈ segment ℝ (x (e' 0)) (x (e' 2)) := hq1
    have hq2 : q ∈ segment ℝ (x (e' 1)) (x (e' 3)) := hq2
    rw [hσ, hσ, hσ 3, hσ 1] at hp
    rw [hσ, hσ 2] at hq1
    rw [hσ, hσ 3] at hq2
    have hE : ∃ a b, a ≠ b ∧ ∀ i, x (e i) = twPt a b ((![0, 1, s, t] : Fin 4 → ℝ) i)
        ((![0, 0, h, k] : Fin 4 → ℝ) i) := by
      refine ⟨x (e 0), x (e 1), hab, fun i => ?_⟩
      fin_cases i
      exacts [pt_a.symm, pt_b.symm, hz, hu]
    clear hz hu hW hab
    obtain ⟨a, b, hab, hX⟩ := hE
    have hW := wpos hab
    rw [hX, hX, hX ((e'.trans e.symm) 3), hX ((e'.trans e.symm) 1), dot_pts] at hp
    have hp := (mul_eq_zero.1 hp).resolve_right hW.ne'
    rw [hX, hX ((e'.trans e.symm) 2)] at hq1
    rw [hX, hX ((e'.trans e.symm) 3)] at hq2
    obtain ⟨l, l0, l1, el⟩ := seg_pt.1 hq1
    obtain ⟨m, m0, m1, em⟩ := seg_pt.1 hq2
    have em := ((pt_inj hab).1 (el.symm.trans em)).2
    clear hq1 hq2 el hX hσ
    generalize e'.trans e.symm = σ at *
    rcases SquareThinExit.perm24 σ with H | H | H | H | H | H | H | H | H | H | H | H | H | H |
      H | H | H | H | H | H | H | H | H | H <;>
    · obtain ⟨r0, r1, r2, r3⟩ := H
      simp only [r0, r1, r2, r3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hp em
      first
        | exact absurd (by linarith) P1
        | exact absurd (by linarith) P2
        | exact ⟨by linarith, cross_zero m0 m1 (by linarith)⟩
        | exact ⟨by linarith, cross_zero l0 l1 (by linarith)⟩
        | exact ⟨by linarith, by rw [mul_comm]; exact cross_zero m0 m1 (by linarith)⟩
        | exact ⟨by linarith, by rw [mul_comm]; exact cross_zero l0 l1 (by linarith)⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨_, ortho_lab c' hk⟩

private theorem cls_one {x : Config 4} (h : FitsClass 1 x) : squareVocab.cls x = 1 := by
  change classOf x = 1
  unfold classOf
  exact ite_eq_left h

private theorem cls_two {x : Config 4} (h : ¬ FitsClass 1 x) (h' : FitsClass 2 x) :
    squareVocab.cls x = 2 := by
  change classOf x = 2
  unfold classOf
  rw [ite_eq_right h, ite_eq_left h']

private theorem not_one {x : Config 4} (h : squareVocab.cls x = 2) : ¬ FitsClass 1 x :=
  fun h' => absurd ((cls_one h').symm.trans h) (by decide)

/-- The three possible classes. In class 5 the inner robots stand on adjacent beacons. -/
theorem cfg_cls {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) :
    (squareVocab.cls x = 1 ∧ s = t ∧ h * k ≤ 0) ∨
    (squareVocab.cls x = 2 ∧ ¬ (s = t ∧ h * k ≤ 0) ∧ LabelledClass 2 (x ∘ e)) ∨
    (squareVocab.cls x = 5 ∧ (∀ i, ∃ w, Way squareVocab x i w) ∧
      ∃ n, s = twCol n ∧ t = twCol (!n) ∧ |h| = thinSin ∧ h = k) := by
  by_cases h1 : FitsClass 1 x
  · exact Or.inl ⟨cls_one h1, (fits_one c).1 h1⟩
  have hx := cfg_inj c
  by_cases ht : ∃ n side : Bool, x (e 2) = SquareClasses.beacon (x (e 0)) (x (e 1)) n side ∧
      x (e 3) = SquareClasses.beacon (x (e 0)) (x (e 1)) (!n) side
  · right; right
    obtain ⟨n, side, e1, e2⟩ := ht
    have hs : 0 < thinSin := by have := cb; linarith [this.2.2.1]
    have f1 := (pt_inj c.ab).1 (c.z.symm.trans (e1.trans (beacon_pt n side)))
    have f2 := (pt_inj c.ab).1 (c.u.symm.trans (e2.trans (beacon_pt (!n) side)))
    have hw : squareVocab.cls x = 5 ∧ ∀ i, ∃ w, Way squareVocab x i w := by
      cases n
      · refine exit_way hx (twSwap e) (side := side) c.ab (funext fun i => ?_)
        fin_cases i
        exacts [rfl, rfl, e2, e1]
      · refine exit_way hx e (side := side) c.ab (funext fun i => ?_)
        fin_cases i
        exacts [rfl, rfl, e1, e2]
    refine ⟨hw.1, hw.2, n, f1.1, f2.1, ?_, f1.2.trans f2.2.symm⟩
    rw [f1.2]
    cases side
    · simp [abs_of_pos hs]
    · simp [abs_of_pos hs]
  · right; left
    have hl : LabelledClass 2 (x ∘ e) := by
      refine ⟨?_, ?_, ht⟩
      · change InThin (x (e 0)) (x (e 1)) (x (e 2))
        rw [c.z]; exact (hex_pt c.ab).2 c.hz
      · change InThin (x (e 0)) (x (e 1)) (x (e 3))
        rw [c.u]; exact (hex_pt c.ab).2 c.hu
    exact ⟨cls_two h1 ⟨e, hl⟩, fun hh => h1 ((fits_one c).2 hh), hl⟩

private theorem way_mk {x : Config 4} {e : Fin 4 ≃ Fin 4} (h2 : squareVocab.cls x = 2)
    (hl : LabelledClass 2 (x ∘ e)) {j : Fin 4} {w : P} (h : ThinRule squareVocab (x ∘ e) j w) :
    Way squareVocab x (e j) w := by
  refine Or.inr ⟨by rw [h2]; decide, e, ?_, ?_⟩
  · rw [h2]; exact hl
  · rw [h2, Equiv.symm_apply_apply]; exact h

/-- Every robot has a waypoint, whichever of the three classes it is. -/
private theorem way_any {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) (i : Fin 4) : ∃ w, Way squareVocab x i w := by
  have hx := cfg_inj c
  rcases cfg_cls c with ⟨h1, -⟩ | ⟨h2, hno, hl⟩ | ⟨-, H, -⟩
  · obtain ⟨e', d, a1, a2⟩ := paper_plan_exists hx
    have h1' : classOf x = 1 := h1
    refine ⟨d (e'.symm i), Or.inl ⟨h1, ?_⟩⟩
    change PaperWaypoint x i _
    unfold PaperWaypoint
    refine ⟨e', d, a1, a2, ?_⟩
    rw [ite_eq_left h1']
  · obtain ⟨j, rfl⟩ := e.surjective i
    have key : ∃ w, ThinRule squareVocab (x ∘ e) j w := by
      have a2 : ∃ w, InnerWay squareVocab (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) w := by
        rw [c.z, c.u]
        exact inner_exists c.ab (cfg_01 c).1 (cfg_01 c).2 c.hu hno
      have a3 : ∃ w, InnerWay squareVocab (x (e 0)) (x (e 1)) (x (e 3)) (x (e 2)) w := by
        rw [c.z, c.u]
        exact inner_exists c.ab (cfg_01 (cfg_swap c)).1 (cfg_01 (cfg_swap c)).2 c.hz
          fun hh => hno ⟨hh.1.symm, by linarith [hh.2]⟩
      obtain ⟨w2, a2⟩ := a2
      obtain ⟨w3, a3⟩ := a3
      fin_cases j
      · exact ⟨_, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      · exact ⟨_, Or.inl ⟨Or.inr rfl, rfl⟩⟩
      · exact ⟨w2, Or.inr (Or.inl ⟨rfl, a2⟩)⟩
      · exact ⟨w3, Or.inr (Or.inr ⟨rfl, a3⟩)⟩
    obtain ⟨w, hw⟩ := key
    exact ⟨w, way_mk h2 hl hw⟩
  · exact H i

private theorem held_rest {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) (i : Fin 4) : Held squareVocab x i (x i) := by
  obtain ⟨w, hw⟩ := way_any c i
  exact Or.inl ⟨w, hw, left_mem_segment ℝ _ _⟩

theorem len_x (x : ℝ) : twLen x 0 = |x| := by
  unfold twLen; rw [← Real.sqrt_sq_eq_abs]; congr 1; ring

private theorem len_y (y : ℝ) : twLen 0 y = |y| := by
  unfold twLen; rw [← Real.sqrt_sq_eq_abs]; congr 1; ring

/-- The nominal plan of the Orthogonal class in coordinates, for inner robots strictly on both
sides. The radius is `r` in units of the main diagonal. -/
private theorem ortho_plan {y : Config 4} {a b : P} {t h k r : ℝ} (hab : a ≠ b)
    (hl : LabelledClass 1 y) (y0 : y 0 = a) (y1 : y 1 = twPt a b t h) (y2 : y 2 = b)
    (y3 : y 3 = twPt a b t k) (hk : h * k < 0) (t0 : 0 < t) (t1 : t < 1) (r1 : t ≤ r)
    (r2 : 1 - t ≤ r) (r3 : r = t ∨ r = 1 - t) (r4 : |h| ≤ r) (r5 : |k| ≤ r) :
    ∃ d, OrthogonalPlan y d ∧ d 1 = twPt a b t (r / |h| * h) := by
  have h0 : h ≠ 0 := fun hh => by rw [hh, zero_mul] at hk; exact lt_irrefl _ hk
  have k0 : k ≠ 0 := fun hh => by rw [hh, mul_zero] at hk; exact lt_irrefl _ hk
  have hY : ∃ S H m : Fin 4 → ℝ, (∀ i, y i = twPt a b (S i) (H i)) ∧
      (∀ i, twLen (S i - t) (H i) = m i) ∧ (∀ i, 0 < m i ∧ m i ≤ r) ∧ (∃ i, m i = r) ∧
      S 1 = t ∧ H 1 = h ∧ m 1 = |h| := by
    refine ⟨![0, t, 1, t], ![0, h, 0, k], ![t, |h|, 1 - t, |k|], fun i => ?_, fun i => ?_,
      fun i => ?_, ?_, rfl, rfl, rfl⟩
    · fin_cases i
      exacts [y0.trans pt_a.symm, y1, y2.trans pt_b.symm, y3]
    · fin_cases i
      · change twLen (0 - t) 0 = t
        rw [len_x, zero_sub, abs_neg, abs_of_pos t0]
      · change twLen (t - t) h = |h|
        rw [sub_self, len_y]
      · change twLen (1 - t) 0 = 1 - t
        rw [len_x, abs_of_pos (by linarith)]
      · change twLen (t - t) k = |k|
        rw [sub_self, len_y]
    · fin_cases i
      exacts [⟨t0, r1⟩, ⟨abs_pos.2 h0, r4⟩, ⟨sub_pos.2 t1, r2⟩, ⟨abs_pos.2 k0, r5⟩]
    · rcases r3 with r3 | r3
      exacts [⟨0, r3.symm⟩, ⟨2, r3.symm⟩]
  obtain ⟨S, H, m, hy, hm, hr, ⟨i0, hi0⟩, S1, H1, m1⟩ := hY
  obtain ⟨-, c, hc1, hc2⟩ := hl
  have hc : ∃ c ∈ segment ℝ (y 0) (y 2), c ∈ segment ℝ (y 1) (y 3) ∧ c = twPt a b t 0 := by
    refine ⟨_, ?_, ?_, rfl⟩
    · have : twPt a b t 0 ∈ segment ℝ (twPt a b 0 0) (twPt a b 1 0) :=
        seg_pt.2 ⟨t, t0.le, t1.le, by congr 1 <;> ring⟩
      rw [pt_a, pt_b] at this
      rw [y0, y2]
      exact this
    · rw [y1, y3]
      have hhk : h - k ≠ 0 := fun hh => by
        rw [show h = k by linarith] at hk; nlinarith [mul_self_nonneg k]
      have hp : 0 < (h - k) * (h - k) := mul_self_pos.2 hhk
      have e1 := div_mul_cancel₀ h hhk
      refine seg_pt.2 ⟨h / (h - k), ?_, ?_, ?_⟩
      · rw [← mul_div_mul_right _ _ hhk]
        exact div_nonneg (by nlinarith [sq_nonneg h]) hp.le
      · rw [← mul_div_mul_right _ _ hhk, div_le_one hp]
        nlinarith [sq_nonneg k]
      · congr 1
        · ring
        · linear_combination e1
  clear hc1 hc2 c
  obtain ⟨c, hc1, hc2, rfl⟩ := hc
  have hR := rpos hab
  have hd : ∀ i, dist (y i) (twPt a b t 0) = √(sqDot (b - a) (b - a)) * m i := fun i => by
    rw [hy i, dist_pt, sub_zero, hm]
  refine ⟨fun i => twPt a b t 0 + (r / m i) • (y i - twPt a b t 0), ?_, ?_⟩
  · refine ⟨_, hc1, hc2, √(sqDot (b - a) (b - a)) * r, fun i => ?_, ⟨i0, by rw [hd, hi0]⟩,
      fun i => ⟨r / m i, div_pos ((hr i).1.trans_le (hr i).2) (hr i).1, ?_, ?_⟩⟩
    · rw [hd]; exact mul_le_mul_of_nonneg_left (hr i).2 hR.le
    · have : y i ≠ twPt a b t 0 := fun hh => by
        have := hd i
        rw [hh, dist_self] at this
        exact (mul_pos hR (hr i).1).ne this
      rw [ite_eq_right this]
    · change dist (twPt a b t 0 + (r / m i) • (y i - twPt a b t 0)) _ = _
      rw [hy i, pt_line, dist_pt]
      congr 1
      rw [show t + r / m i * (S i - t) - t = r / m i * (S i - t) by ring,
        show 0 + r / m i * (H i - 0) - 0 = r / m i * H i by ring,
        len_smul (div_pos ((hr i).1.trans_le (hr i).2) (hr i).1).le, hm,
        div_mul_cancel₀ _ (hr i).1.ne']
  · change twPt a b t 0 + (r / m 1) • (y 1 - twPt a b t 0) = _
    rw [hy 1, pt_line, S1, H1, m1]
    congr 1 <;> ring

/-- In the Orthogonal class a short move away from the crossing point is on the way to the nominal
destination. -/
private theorem ortho_held {x : Config 4} {e : Fin 4 ≃ Fin 4} {h t k h' : ℝ}
    (c : TwCfg x e t h t k) (h1 : squareVocab.cls x = 1) (hk : h * k < 0) (a1 : 0 ≤ h * h')
    (a2 : |h| ≤ |h'|) (a3 : |h'| ≤ thinSin) :
    Held squareVocab x (e 2) (twPt (x (e 0)) (x (e 1)) t h') := by
  obtain ⟨-, -, -, s2⟩ := cb
  obtain ⟨t0, t1⟩ := cfg_01 c
  have h0 : h ≠ 0 := fun hh => by rw [hh, zero_mul] at hk; exact lt_irrefl _ hk
  have hr : ∃ r : ℝ, 1 / 2 ≤ r ∧ t ≤ r ∧ 1 - t ≤ r ∧ (r = t ∨ r = 1 - t) := by
    rcases le_total t (1 / 2) with h | h
    · exact ⟨1 - t, by linarith, by linarith, le_rfl, Or.inr rfl⟩
    · exact ⟨t, h, le_rfl, by linarith, Or.inl rfl⟩
  obtain ⟨r, r0, r1, r2, r3⟩ := hr
  have hl := ortho_lab c hk.le
  obtain ⟨d, hd, hd1⟩ := ortho_plan c.ab hl rfl c.z rfl c.u hk t0 t1 r1 r2 r3
    (by linarith [c.hz.2.2.1]) (by linarith [c.hu.2.2.1])
  have h1' : classOf x = 1 := h1
  have hs : ((Equiv.swap 1 2).trans e).symm (e 2) = 1 := by
    rw [Equiv.symm_apply_eq]; rfl
  refine Or.inl ⟨d 1, Or.inl ⟨h1, ?_⟩, ?_⟩
  · change PaperWaypoint x (e 2) _
    unfold PaperWaypoint
    refine ⟨(Equiv.swap 1 2).trans e, d, ?_, ?_, ?_⟩
    · rw [h1']; exact hl
    · rw [h1']; exact hd
    · rw [ite_eq_left h1', hs]
  · rw [hd1, c.z]
    have hp : 0 < |h| := abs_pos.2 h0
    have hq : 0 < r - |h| := by linarith
    have e1 : h' * |h| = |h'| * h := by
      rcases lt_or_gt_of_ne h0 with hh | hh
      · have : h' ≤ 0 := by by_contra h2; nlinarith [mul_neg_of_neg_of_pos hh (not_le.1 h2)]
        rw [abs_of_neg hh, abs_of_nonpos this]; ring
      · have : 0 ≤ h' := by by_contra h2; nlinarith [mul_neg_of_pos_of_neg hh (not_le.1 h2)]
        rw [abs_of_pos hh, abs_of_nonneg this]
    refine seg_pt.2 ⟨(|h'| - |h|) / (r - |h|), div_nonneg (by linarith) hq.le,
      (div_le_one hq).2 (by linarith), ?_⟩
    congr 1
    · ring
    · have e2 := div_mul_cancel₀ (|h'| - |h|) hq.ne'
      have e3 : r / |h| * h - h = (r - |h|) * (h / |h|) := by field_simp
      have e4 : h' = |h'| * (h / |h|) := by field_simp; linarith
      have e5 : h = |h| * (h / |h|) := by field_simp
      rw [e3, ← mul_assoc, e2]
      linear_combination e4 - e5

private theorem gap_col (n : Bool) :
    twGap (twCol n) thinSin = if n then -(1 - 2 * thinCos) else 1 - 2 * thinCos := by
  obtain ⟨-, c2, -, -⟩ := cb
  unfold twGap twCol
  rw [sub_self]
  cases n
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, len_x, abs_zero, sub_zero]
    rw [abs_of_pos (by linarith)]; ring
  · simp only [↓reduceIte, sub_self, len_x, abs_zero, zero_sub]
    rw [abs_of_neg (by linarith)]; ring

/-- Every move that is held in coordinates is held in the sense of the invariant, whichever of the
three classes the configuration has. -/
private theorem hold_held {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k s' h' : ℝ}
    (c : TwCfg x e s h t k) (H : twHold s h t k s' h') (hs : s = t → h * k ≠ 0) :
    Held squareVocab x (e 2) (twPt (x (e 0)) (x (e 1)) s' h') := by
  obtain ⟨c1, c2, s1, s2⟩ := cb
  have rest : s' = s → h' = h → Held squareVocab x (e 2) (twPt (x (e 0)) (x (e 1)) s' h') := by
    rintro rfl rfl
    have := held_rest c (e 2)
    rwa [c.z] at this
  rcases cfg_cls c with ⟨h1, rfl, hk⟩ | ⟨h2, hno, hl⟩ | ⟨-, -, n, hn, hn', ht, rfl⟩
  · have hk : h * k < 0 := lt_of_le_of_ne hk (hs rfl)
    have h0 : h ≠ 0 := fun hh => by rw [hh, zero_mul] at hk; exact lt_irrefl _ hk
    rcases H with ⟨rfl, H⟩ | ⟨-, l, l0, l1, e1, e2, H⟩ | ⟨hk', -⟩
    · exact ortho_held c h1 hk H.2.1 H.2.2.1 (esc_top' H)
    · have hv : s' = s → Held squareVocab x (e 2) (twPt (x (e 0)) (x (e 1)) s' h') := by
        rintro rfl
        have a0 := c.hz.2.2.1
        have a1 := (abs_top h0 a0 l0).1
        have a2 := mul_nonneg l0 (sub_nonneg.2 a0)
        have a3 := mul_le_mul_of_nonneg_right l1 (sub_nonneg.2 a0)
        rw [← e2] at a1
        refine ortho_held c h1 hk ?_ (by rw [a1]; linarith) (by rw [a1]; linarith)
        rw [e2]
        have : 0 ≤ h * twTop h := by
          unfold twTop
          split_ifs with hh
          · exact mul_nonneg hh.le (by linarith)
          · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hh) (by linarith)
        nlinarith [mul_nonneg l0 this, mul_nonneg (sub_nonneg.2 l1) (sq_nonneg h)]
      rcases H with H | ⟨-, H⟩
      · have : s = 1 / 2 := by nlinarith [mul_self_nonneg (s - 1 / 2)]
        exact hv (by rw [e1, this]; ring)
      · rcases l0.lt_or_eq with l0 | l0
        · exact absurd (by ring) (H 0 le_rfl l0)
        · exact hv (by rw [e1, ← l0]; ring)
    · exact absurd hk' hk.not_gt
  · rcases hold_inner c.ab hno H with ⟨w, hw, hp⟩ | hp
    · rw [← c.z, ← c.u] at hw
      rw [← c.z] at hp
      exact Or.inl ⟨w, way_mk (j := 2) h2 hl (Or.inr (Or.inl ⟨rfl, hw⟩)), hp⟩
    · rw [← c.z, ← c.u] at hp
      exact Or.inr (Or.inl ⟨h2, e, hl, Or.inl ⟨rfl, hp⟩⟩)
  · rcases H with ⟨-, H⟩ | ⟨hk, -⟩ | ⟨-, n', l, l0, l1, e1, e2, H⟩
    · exact absurd (esc_top H) (by linarith [H.2.2.1])
    · exact absurd (mul_self_nonneg h) hk.not_ge
    · have hnn : n' = n := by
        unfold twPick at H
        rw [ht, hn, hn', gap_col, gap_col] at H
        cases n <;> cases n' <;> simp at H ⊢ <;> linarith
      refine rest (by rw [e1, hnn, ← hn]; ring) ?_
      have : twTop h = h := by
        unfold twTop
        split_ifs with hh
        · rw [← ht, abs_of_pos hh]
        · rw [← ht, abs_of_nonpos (not_lt.1 hh), neg_neg]
      rw [e2, this]; ring

/-! ## The labelling is unique up to the half turn and the exchange of the inner robots -/

private theorem hex_lt {s h : ℝ} (g : twHex s h) (s0 : 0 < s) (s1 : s < 1) :
    s ^ 2 + h ^ 2 < 1 := by
  obtain ⟨c1, c2, d1, d2⟩ := cb
  have a := mul_le_mul g.2.2.2.1 g.2.2.2.2 (mul_nonneg (by linarith) (abs_nonneg h))
    (mul_nonneg (by linarith) s0.le)
  have b : |h| * |h| = h ^ 2 := by rw [abs_mul_abs_self]; ring
  have p := mul_pos s0 (sub_pos.2 s1)
  have q : h ^ 2 < s * (1 - s) := by
    by_contra hh
    have e1 := mul_le_mul_of_nonneg_left (not_lt.1 hh) (sq_nonneg thinCos)
    have : 0 < thinCos ^ 2 - thinSin ^ 2 := by nlinarith
    nlinarith [mul_pos this p]
  nlinarith

private theorem hex_lt2 {s h t k : ℝ} (g : twHex s h) (g' : twHex t k) (s0 : 0 < s)
    (t1 : t < 1) (hst : s ≤ t) : (s - t) ^ 2 + (h - k) ^ 2 < 1 := by
  obtain ⟨c1, c2, d1, d2⟩ := cb
  have a : thinCos * |h - k| ≤ thinSin * (s + (1 - t)) := by
    have := mul_le_mul_of_nonneg_left (abs_sub h k) (by linarith : 0 ≤ thinCos)
    linarith [g.2.2.2.1, g'.2.2.2.2]
  have v0 : 0 < s + (1 - t) := by linarith
  have b : |h - k| < s + (1 - t) := by
    by_contra hh
    have e1 := mul_le_mul_of_nonneg_left (not_lt.1 hh) (by linarith : 0 ≤ thinCos)
    nlinarith [mul_pos (by linarith : 0 < thinCos - thinSin) v0]
  have b2 : (h - k) ^ 2 < (s + (1 - t)) ^ 2 := by
    rw [← sq_abs (h - k)]
    exact pow_lt_pow_left₀ b (abs_nonneg _) two_ne_zero
  nlinarith [mul_nonneg (sub_nonneg.2 hst) v0.le]

private theorem diam {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ} (c : TwCfg x e s h t k)
    (i j : Fin 4) (hij : i ≠ j) : (i = e 0 ∧ j = e 1) ∨ (i = e 1 ∧ j = e 0) ∨
      dist (x i) (x j) < dist (x (e 0)) (x (e 1)) := by
  obtain ⟨s0, s1⟩ := cfg_01 c
  obtain ⟨t0, t1⟩ := cfg_01 (cfg_swap c)
  have hturn : ∀ {s h}, twHex s h → twHex (1 - s) (-h) := by
    rintro s h ⟨a1, a2, a3, a4, a5⟩
    refine ⟨by linarith, by linarith, by rwa [abs_neg], by rwa [abs_neg], ?_⟩
    rw [abs_neg]; linarith
  have hD : ∃ a b, a ≠ b ∧ x (e 0) = twPt a b 0 0 ∧ x (e 1) = twPt a b 1 0 ∧
      x (e 2) = twPt a b s h ∧ x (e 3) = twPt a b t k :=
    ⟨x (e 0), x (e 1), c.ab, pt_a.symm, pt_b.symm, c.z, c.u⟩
  obtain ⟨a, b, hab, X0, X1, X2, X3⟩ := hD
  have hR := rpos hab
  have key : ∀ {s h t k : ℝ}, (s - t) ^ 2 + (h - k) ^ 2 < 1 →
      dist (twPt a b s h) (twPt a b t k) < dist (x (e 0)) (x (e 1)) := by
    intro s h t k hh
    rw [X0, X1, dist_pt, dist_pt]
    exact mul_lt_mul_of_pos_left (len_lt (by linarith)) hR
  have d02 : dist (x (e 0)) (x (e 2)) < dist (x (e 0)) (x (e 1)) := by
    nth_rewrite 1 [X0]
    rw [X2]; exact key (by linarith [hex_lt c.hz s0 s1])
  have d03 : dist (x (e 0)) (x (e 3)) < dist (x (e 0)) (x (e 1)) := by
    nth_rewrite 1 [X0]
    rw [X3]; exact key (by linarith [hex_lt c.hu t0 t1])
  have d12 : dist (x (e 1)) (x (e 2)) < dist (x (e 0)) (x (e 1)) := by
    nth_rewrite 1 [X1]
    rw [X2]
    exact key (by linarith [hex_lt (hturn c.hz) (by linarith) (by linarith)])
  have d13 : dist (x (e 1)) (x (e 3)) < dist (x (e 0)) (x (e 1)) := by
    nth_rewrite 1 [X1]
    rw [X3]
    exact key (by linarith [hex_lt (hturn c.hu) (by linarith) (by linarith)])
  have d23 : dist (x (e 2)) (x (e 3)) < dist (x (e 0)) (x (e 1)) := by
    rw [X2, X3]
    refine key ?_
    rcases le_total s t with hst | hst
    · exact hex_lt2 c.hz c.hu s0 t1 hst
    · linarith [hex_lt2 c.hu c.hz t0 s1 hst]
  obtain ⟨m, rfl⟩ := e.surjective i
  obtain ⟨n, rfl⟩ := e.surjective j
  fin_cases m <;> fin_cases n <;> first
    | exact absurd rfl hij
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr d02)
    | exact Or.inr (Or.inr d03)
    | exact Or.inr (Or.inr d12)
    | exact Or.inr (Or.inr d13)
    | exact Or.inr (Or.inr d23)
    | exact Or.inr (Or.inr ((dist_comm _ _).trans_lt d02))
    | exact Or.inr (Or.inr ((dist_comm _ _).trans_lt d03))
    | exact Or.inr (Or.inr ((dist_comm _ _).trans_lt d12))
    | exact Or.inr (Or.inr ((dist_comm _ _).trans_lt d13))
    | exact Or.inr (Or.inr ((dist_comm _ _).trans_lt d23))

theorem ends_eq {x : Config 4} {e e' : Fin 4 ≃ Fin 4} {s h t k s1 h1 t1 k1 : ℝ}
    (c : TwCfg x e s h t k) (c' : TwCfg x e' s1 h1 t1 k1) :
    (e' 0 = e 0 ∧ e' 1 = e 1) ∨ (e' 0 = e 1 ∧ e' 1 = e 0) := by
  have h01 : ∀ f : Fin 4 ≃ Fin 4, f 0 ≠ f 1 := fun f hh => absurd (f.injective hh) (by decide)
  rcases diam c _ _ (h01 e') with H | H | H
  · exact Or.inl H
  · exact Or.inr H
  · rcases diam c' _ _ (h01 e) with H' | H' | H'
    · exact Or.inl ⟨H'.1.symm, H'.2.symm⟩
    · exact Or.inr ⟨H'.2.symm, H'.1.symm⟩
    · exact absurd H H'.not_gt

/-- A held move of the other inner robot, read in the labelling of the mover. -/
theorem hold_transfer {x : Config 4} {e e' : Fin 4 ≃ Fin 4}
    {s h t k s1 h1 t1 k1 s' h' : ℝ} (c : TwCfg x e s h t k) (c' : TwCfg x e' s1 h1 t1 k1)
    (hne : e' 2 ≠ e 2) (H : twHold s1 h1 t1 k1 s' h') : e' 2 = e 3 ∧
      ∃ s'' h'', twPt (x (e' 0)) (x (e' 1)) s' h' = twPt (x (e 0)) (x (e 1)) s'' h'' ∧
        twHold t k s h s'' h'' := by
  have hE := ends_eq c c'
  have hi : ∀ i j : Fin 4, i ≠ j → e' i ≠ e' j := fun i j hh h2 => hh (e'.injective h2)
  have key : ∀ i, e' i ≠ e' 0 → e' i ≠ e' 1 → e' i = e 2 ∨ e' i = e 3 := by
    intro i i0 i1
    obtain ⟨m, hm⟩ := e.surjective (e' i)
    rw [← hm] at i0 i1 ⊢
    rcases hE with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at i0 <;> rw [b] at i1 <;> fin_cases m
    · exact absurd rfl i0
    · exact absurd rfl i1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl i1
    · exact absurd rfl i0
    · exact Or.inl rfl
    · exact Or.inr rfl
  have e2 := (key 2 (hi _ _ (by decide)) (hi _ _ (by decide))).resolve_left hne
  have e3 : e' 3 = e 2 := (key 3 (hi _ _ (by decide)) (hi _ _ (by decide))).resolve_right
    fun hh => hi 2 3 (by decide) (e2.trans hh.symm)
  have hz := c'.z
  have hu := c'.u
  rw [e2, c.u] at hz
  rw [e3, c.z] at hu
  refine ⟨e2, ?_⟩
  rcases hE with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hz hu ⊢
  · obtain ⟨rfl, rfl⟩ := (pt_inj c.ab).1 hz
    obtain ⟨rfl, rfl⟩ := (pt_inj c.ab).1 hu
    exact ⟨s', h', rfl, H⟩
  · rw [pt_turn (a := x (e 0)) (b := x (e 1))] at hz hu ⊢
    obtain ⟨rfl, rfl⟩ := (pt_inj c.ab).1 hz
    obtain ⟨rfl, rfl⟩ := (pt_inj c.ab).1 hu
    exact ⟨_, _, rfl, hold_turn H⟩

theorem lab_swap {x : Config 4} {e : Fin 4 ≃ Fin 4} (h : LabelledClass 2 (x ∘ e)) :
    LabelledClass 2 (x ∘ twSwap e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rintro ⟨n, side, a1, a2⟩
  exact h3 ⟨!n, side, a2, by rw [Bool.not_not]; exact a1⟩

theorem not_ortho {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (c : TwCfg x e s h t k) (h2 : squareVocab.cls x = 2) : ¬ (s = t ∧ h * k ≤ 0) :=
  fun hh => not_one h2 ((fits_one c).2 hh)

/-- A reservation held in class 2 is trivial or a held move in coordinates, in a labelling where
the robot is `e 2`. -/
theorem held_split {x : Config 4} (hx : Function.Injective x)
    (h2 : squareVocab.cls x = 2) {i : Fin 4} {p : P} (H : Held squareVocab x i p) :
    p = x i ∨ ∃ e s h t k s' h', TwCfg x e s h t k ∧ i = e 2 ∧
      p = twPt (x (e 0)) (x (e 1)) s' h' ∧ twHold s h t k s' h' := by
  have way : ∀ {e : Fin 4 ≃ Fin 4} {w : P}, LabelledClass 2 (x ∘ e) →
      InnerWay squareVocab (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) w →
      p ∈ segment ℝ (x (e 2)) w → p = x (e 2) ∨ ∃ e' s h t k s' h', TwCfg x e' s h t k ∧
        e 2 = e' 2 ∧ p = twPt (x (e' 0)) (x (e' 1)) s' h' ∧ twHold s h t k s' h' := by
    intro e w hl hw hp
    obtain ⟨s, h, t, k, c⟩ := cfg_of hx hl
    obtain ⟨s', h', rfl⟩ := pt_ex c.ab p
    rw [c.z, c.u] at hw
    rw [c.z] at hp ⊢
    rcases inner_hold c.ab (not_ortho c h2) hw hp with ⟨rfl, rfl⟩ | H
    · exact Or.inl rfl
    · exact Or.inr ⟨e, s, h, t, k, s', h', c, rfl, rfl, H⟩
  have carry : ∀ {e : Fin 4 ≃ Fin 4}, LabelledClass 2 (x ∘ e) →
      ThinCarry squareVocab (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) p →
      p = x (e 2) ∨ ∃ e' s h t k s' h', TwCfg x e' s h t k ∧
        e 2 = e' 2 ∧ p = twPt (x (e' 0)) (x (e' 1)) s' h' ∧ twHold s h t k s' h' := by
    intro e hl hw
    obtain ⟨s, h, t, k, c⟩ := cfg_of hx hl
    obtain ⟨s', h', rfl⟩ := pt_ex c.ab p
    rw [c.z, c.u] at hw
    refine Or.inr ⟨e, s, h, t, k, s', h', c, rfl, rfl, ?_⟩
    rcases hw with hw | ⟨a1, a2, a3⟩
    · exact Or.inl ((esc_pt c.ab).1 hw)
    · rw [haven_pt c.ab] at a3
      obtain ⟨l, l0, l1, el⟩ := seg_pt.1 a3
      obtain ⟨e1, e2⟩ := (pt_inj c.ab).1 el
      unfold Straddle at a2
      rw [foot_pt c.ab, foot_pt c.ab] at a2
      exact Or.inr (Or.inl ⟨(o_lt c.ab).1 a1, l, l0, l1, e1, e2, Or.inl a2⟩)
  rcases H with ⟨w, hw, hp⟩ | ⟨-, e, hl, H⟩ | ⟨h4, -⟩
  · rcases hw with ⟨h1, -⟩ | ⟨-, e, hl, hw⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · rw [h2] at hl hw
      rcases hw with ⟨-, hw⟩ | ⟨hi, hw⟩ | ⟨hi, hw⟩
      · have hw : w = x (e (e.symm i)) := hw
        rw [hw, Equiv.apply_symm_apply, segment_same] at hp
        exact Or.inl hp
      · rw [Equiv.symm_apply_eq] at hi
        subst hi
        exact way hl hw hp
      · rw [Equiv.symm_apply_eq] at hi
        subst hi
        exact way (e := twSwap e) (lab_swap hl) hw hp
  · rcases H with ⟨rfl, H⟩ | ⟨rfl, H⟩
    · exact carry hl H
    · exact carry (e := twSwap e) (lab_swap hl) H
  · rw [h2] at h4
    exact absurd h4 (by decide)

/-! ## One held move -/

theorem move_cfg {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k s' h' m : ℝ}
    (c : TwCfg x e s h t k) (hno : ¬ (s = t ∧ h * k ≤ 0)) (H : twHold s h t k s' h')
    (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    TwCfg (Function.update x (e 2)
      (twPt (x (e 0)) (x (e 1)) (s + m * (s' - s)) (h + m * (h' - h)))) e
      (s + m * (s' - s)) (h + m * (h' - h)) t k := by
  have hi : ∀ i : Fin 4, i ≠ 2 → e i ≠ e 2 := fun i hh h2 => hh (e.injective h2)
  obtain ⟨a1, a2⟩ := hold_safe c.hz hno c.ne H m0 m1
  refine ⟨?_, ?_, ?_, hex_mix c.hz (hold_hex c.hz H) m0 m1, c.hu, a1, fun h0 => ?_, c.u0⟩
  · rw [Function.update_of_ne (hi 0 (by decide)), Function.update_of_ne (hi 1 (by decide))]
    exact c.ab
  · rw [Function.update_of_ne (hi 0 (by decide)), Function.update_of_ne (hi 1 (by decide)),
      Function.update_self]
  · rw [Function.update_of_ne (hi 0 (by decide)), Function.update_of_ne (hi 1 (by decide)),
      Function.update_of_ne (hi 3 (by decide))]
    exact c.u
  · rcases a2 with ⟨b1, b2⟩ | ⟨b1, -⟩
    · rw [b1]; exact c.z0 (b2.symm.trans h0)
    · exact absurd h0 b1

/-! ## The nominal plan -/

private theorem esc_hex {a b z u w : P} (hab : a ≠ b) (H : EscapeOK squareVocab a b z u w) :
    InThin a b w := by
  obtain ⟨s, h, rfl⟩ := pt_ex hab z
  obtain ⟨t, k, rfl⟩ := pt_ex hab u
  obtain ⟨s', h', rfl⟩ := pt_ex hab w
  obtain ⟨rfl, H⟩ := (esc_pt hab).1 H
  exact (hex_pt hab).2 (hex_half H.2.2.2.1)

/-- A waypoint of the inner robot `2` lies on the way to its destination in a nominal plan. -/
private theorem inner_nominal {y : Config 4} (hy : Function.Injective y)
    (hl : LabelledClass 2 y) {w : P}
    (H : InnerWay squareVocab (y 0) (y 1) (y 2) (y 3) w) :
    ∃ d, ThinPlan y d ∧ w ∈ segment ℝ (y 2) (d 2) := by
  have hab : y 0 ≠ y 1 := fun hh => absurd (hy hh) (by decide)
  obtain ⟨d0, hd0⟩ : ∃ d, ThinPlan y d := thin_plan_exists hy hl
  have stay : w = y 2 → ∃ d, ThinPlan y d ∧ w ∈ segment ℝ (y 2) (d 2) := by
    rintro rfl
    exact ⟨d0, hd0, left_mem_segment ℝ _ _⟩
  rcases H with ⟨z0, u0, hw, H⟩ | ⟨z0, u0, hw, H, H'⟩ | ⟨-, -, hw⟩ | ⟨hs, H⟩ | ⟨hs, σ, hσ, H⟩
  · refine ⟨![y 0, y 1, w, d0 3], ?_, right_mem_segment ℝ _ _⟩
    obtain ⟨-, -, hd⟩ := hd0
    dsimp only at hd
    rw [ite_eq_left z0, ite_eq_left u0] at hd
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left z0, ite_eq_left u0]
    exact ⟨⟨esc_hex hab H, hw, H.1⟩, hd.2⟩
  · refine ⟨![y 0, y 1, w, y 3], ?_, right_mem_segment ℝ _ _⟩
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left z0, ite_eq_right u0]
    exact ⟨⟨esc_hex hab H, hw, H.1⟩, H', rfl⟩
  · exact stay hw
  · rcases H with ⟨H, hw, -⟩ | ⟨-, hw⟩
    · refine ⟨d0, hd0, ?_⟩
      obtain ⟨-, -, hd⟩ := hd0
      dsimp only at hd
      have z0 : orient (y 0) (y 1) (y 2) ≠ 0 := fun hh => by
        rw [hh, zero_mul] at hs; exact lt_irrefl _ hs
      have u0 : orient (y 0) (y 1) (y 3) ≠ 0 := fun hh => by
        rw [hh, mul_zero] at hs; exact lt_irrefl _ hs
      rw [ite_eq_right z0, ite_eq_right u0, ite_eq_left hs] at hd
      have hc : y 3 = havenOf squareVocab (y 0) (y 1) (y 3) ∨
          dist (y 2) (havenOf squareVocab (y 0) (y 1) (y 2)) ≤
            dist (y 3) (havenOf squareVocab (y 0) (y 1) (y 3)) := by
        rcases H with H | H | H
        exacts [Or.inl H, Or.inr H.le, Or.inr H.1.le]
      have := hd.1.trans (ite_eq_left hc)
      rw [this]
      exact hw
    · exact stay hw
  · have z0 : orient (y 0) (y 1) (y 2) ≠ 0 := fun hh => by
      rw [hh, zero_mul] at hs; exact lt_irrefl _ hs
    have u0 : orient (y 0) (y 1) (y 3) ≠ 0 := fun hh => by
      rw [hh, mul_zero] at hs; exact lt_irrefl _ hs
    have hσ' : σ = decide (0 < orient (y 0) (y 1) (y 2)) := by
      rw [Bool.eq_iff_iff, hσ, decide_eq_true_eq]
    have key : ∀ n : Bool, w = SquareClasses.beacon (y 0) (y 1) n σ →
        dist (y 2) (SquareClasses.beacon (y 0) (y 1) n σ) +
            dist (y 3) (SquareClasses.beacon (y 0) (y 1) (!n) σ) ≤
          dist (y 2) (SquareClasses.beacon (y 0) (y 1) (!n) σ) +
            dist (y 3) (SquareClasses.beacon (y 0) (y 1) n σ) →
        ∃ d, ThinPlan y d ∧ w ∈ segment ℝ (y 2) (d 2) := by
      intro n hw hn
      refine ⟨![y 0, y 1, w, SquareClasses.beacon (y 0) (y 1) (!n) σ], ?_,
        right_mem_segment ℝ _ _⟩
      refine ⟨rfl, rfl, ?_⟩
      dsimp only
      rw [ite_eq_right z0, ite_eq_right u0, ite_eq_right hs.not_gt]
      refine ⟨n, ?_⟩
      rw [← hσ']
      exact ⟨hw, rfl, hn⟩
    have g : ∀ z, beaconGap squareVocab (y 0) (y 1) σ z =
      dist z (SquareClasses.beacon (y 0) (y 1) true σ) -
        dist z (SquareClasses.beacon (y 0) (y 1) false σ) := fun z => rfl
    rw [g, g] at H
    rcases H with ⟨H, hw⟩ | ⟨H, hw⟩ | ⟨H, ⟨-, n, hw⟩ | ⟨-, hw⟩⟩
    · exact key true hw (by simp only [Bool.not_true]; linarith)
    · exact key false hw (by simp only [Bool.not_false]; linarith)
    · refine key n hw ?_
      cases n
      · simp only [Bool.not_false]; linarith
      · simp only [Bool.not_true]; linarith
    · exact stay hw

private theorem nominal_mk {x d : Config 4} {e : Fin 4 ≃ Fin 4} {w : P} {i : Fin 4}
    (h2 : squareVocab.cls x = 2) (hl : LabelledClass 2 (x ∘ e)) (hd : ThinPlan (x ∘ e) d)
    (hw : w ∈ segment ℝ (x i) (d (e.symm i))) : squareVocab.nominal x i w := by
  have h2' : classOf x = 2 := h2
  change PaperWaypoint x i w
  unfold PaperWaypoint
  refine ⟨e, d, ?_, ?_, ?_⟩
  · rw [h2']; exact hl
  · rw [h2']; exact hd
  · rw [ite_eq_right (by rw [h2']; decide)]; exact hw

/-! ## The three proof tasks of class 2 -/

theorem cfg_two {x : Config 4} (hx : Function.Injective x)
    (h2 : squareVocab.cls x = 2) :
    ∃ (e : Fin 4 ≃ Fin 4) (s h t k : ℝ), LabelledClass 2 (x ∘ e) ∧ TwCfg x e s h t k := by
  have h2' : classOf x = 2 := h2
  obtain ⟨-, -, e, he⟩ := classOf_valid hx
  rw [h2'] at he
  obtain ⟨s, h, t, k, c⟩ := cfg_of hx he
  exact ⟨e, s, h, t, k, he, c⟩

/-- In the Thin Hexagon class every robot has a waypoint, and every waypoint lies on the way to a
destination of a nominal plan. -/
theorem squareVocab_way_two : WayAt squareVocab 2 := by
  intro x i hx h2
  obtain ⟨e₀, s, h, t, k, -, c⟩ := cfg_two hx h2
  refine ⟨way_any c i, ?_⟩
  rintro w (⟨h1, -⟩ | ⟨-, e, hl, hw⟩)
  · exact absurd (h1.symm.trans h2) (by decide)
  rw [h2] at hl hw
  rcases hw with ⟨-, hw⟩ | ⟨hi, hw⟩ | ⟨hi, hw⟩
  · obtain ⟨d, hd⟩ : ∃ d, ThinPlan (x ∘ e) d := thin_plan_exists (hx.comp e.injective) hl
    have hw : w = x (e (e.symm i)) := hw
    rw [Equiv.apply_symm_apply] at hw
    exact nominal_mk h2 hl hd (hw ▸ left_mem_segment ℝ _ _)
  · obtain ⟨d, hd, hs⟩ := inner_nominal (hx.comp e.injective) hl hw
    refine nominal_mk h2 hl hd ?_
    rw [hi]
    rw [Equiv.symm_apply_eq] at hi
    rw [hi]; exact hs
  · obtain ⟨d, hd, hs⟩ := inner_nominal (y := x ∘ twSwap e) (hx.comp (twSwap e).injective)
      (lab_swap hl) hw
    rw [Equiv.symm_apply_eq] at hi
    have hi' : (twSwap e).symm i = 2 := by rw [Equiv.symm_apply_eq, hi]; rfl
    refine nominal_mk h2 (lab_swap hl) hd ?_
    rw [hi', hi]; exact hs

/-- In the Thin Hexagon class a held move causes no collision, and the class afterwards is
Orthogonal, Thin Hexagon or Scissors. -/
theorem squareVocab_step_two : StepAt squareVocab 2 := by
  intro x j p q hx h2 hp hq
  rcases held_split hx h2 hp with rfl | ⟨e, s, h, t, k, s', h', c, rfl, rfl, H⟩
  · rw [segment_same] at hq
    obtain rfl : q = x j := hq
    rw [Function.update_eq_self]
    exact ⟨hx, Or.inl h2.le⟩
  · rw [c.z] at hq
    obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
    have c' := move_cfg c (not_ortho c h2) H m0 m1
    refine ⟨cfg_inj c', ?_⟩
    rcases cfg_cls c' with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (by rw [h1]; decide)
    · exact Or.inl h1.le
    · exact Or.inr ⟨rfl, h1⟩

/-- In the Thin Hexagon class a held move keeps the reservations of all robots held, also when the
class changes. -/
theorem squareVocab_keep_two : KeepAt squareVocab 2 := by
  intro x j p q hx h2 hp hq
  rcases held_split hx h2 hp with rfl | ⟨e, s, h, t, k, s', h', c, rfl, rfl, H⟩
  · rw [segment_same] at hq
    obtain rfl : q = x j := hq
    rw [Function.update_eq_self]
    exact ⟨hp, fun _ _ _ hi => hi⟩
  · rw [c.z] at hq
    obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
    have hno := not_ortho c h2
    have c' := move_cfg c hno H m0 m1
    have hi : ∀ i : Fin 4, i ≠ 2 → e i ≠ e 2 := fun i hh h2 => hh (e.injective h2)
    rcases (hold_safe c.hz hno c.ne H m0 m1).2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [b1, b2, ← c.z, Function.update_eq_self]
      exact ⟨hp, fun _ _ _ hi => hi⟩
    · have y0 := Function.update_of_ne (hi 0 (by decide)) (twPt (x (e 0)) (x (e 1))
        (s + m * (s' - s)) (h + m * (h' - h))) x
      have y1 := Function.update_of_ne (hi 1 (by decide)) (twPt (x (e 0)) (x (e 1))
        (s + m * (s' - s)) (h + m * (h' - h))) x
      constructor
      · have := hold_held c' (hold_self c.hz H m0 m1) fun hh => mul_ne_zero b1 (b2 hh)
        rwa [y0, y1] at this
      · intro i p' hij hp'
        rcases held_split hx h2 hp' with rfl | ⟨e', s1, h1, t1, k1, s2, h3, d, rfl, rfl, H'⟩
        · have := held_rest c' i
          rwa [Function.update_of_ne hij] at this
        · obtain ⟨e2, s'', h'', e3, H''⟩ := hold_transfer c d hij H'
          rw [e2, e3]
          have := hold_held (cfg_swap c') (hold_other c.hz hno H H'' m0 m1)
            fun hh => mul_ne_zero (b2 hh.symm) b1
          rw [sw0, sw1, sw2, y0, y1] at this
          exact this

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
