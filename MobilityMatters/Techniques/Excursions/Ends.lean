module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Excursions with given ends

A robot that makes excursions from the origin is at the origin at the ends
`E 0 = 0 < E 1 < E 2 < …`; during excursion `j` (from `E j` to `E (j + 1)`) it goes out for half of
the time and comes back. This file holds the facts on the ends that do not depend on where the robot
moves: the excursion that contains a time (`exIdx`), the depth at a time (`ePos`, the distance from the
time to the nearest end), and the geometric ends `E_j = 2 (q^j - 1)/(q - 1)` (`gEnd`).

The declarations were moved verbatim from `Survey/MovingTargetSearch/RaysTwo.lean` (hub task 4648).
They are used there (paired excursions on rays) and in `Survey/LinearSearch/TwoSpeedsBampas.lean` (the
cow path on the line).

| Item | Lean | Status |
|---|---|---|
| index of the excursion that contains a time | `exIdx`, `exIdx_spec`, `exIdx_eq`, `exIdx_mono` | PROVED |
| depth on the excursions | `ePos`, `ePos_nonneg`, `ePos_le`, `ePos_at`, `ePos_lip`, `ePos_leg` | PROVED |
| geometric ends | `gEnd`, `gEnd_zero`, `gEnd_succ`, `gEnd_strictMono`, `gEnd_nonneg`, `gEnd_unbounded` | PROVED |
-/

namespace MobilityMatters.Techniques.Excursions

/-! ## Excursions with general ends -/

section ends

variable {E : ℕ → ℝ}

open Classical in
/-- The index of the excursion that contains the time `t`. -/
noncomputable def exIdx (E : ℕ → ℝ) (t : ℝ) : ℕ :=
  if h : ∃ j, t < E (j + 1) then Nat.find h else 0

/-- The depth on the excursions: the distance from the time to the nearest end. -/
noncomputable def ePos (E : ℕ → ℝ) (t : ℝ) : ℝ := Metric.infDist t (Set.range E)

/-- For `E 0 = 0` and ends unbounded (`∀ t, ∃ j, t < E (j + 1)`), every time `t ≥ 0` lies in the excursion `exIdx E t`: `E (exIdx E t) ≤ t < E (exIdx E t + 1)`. -/
lemma exIdx_spec (hE0 : E 0 = 0) (hunb : ∀ t, ∃ j, t < E (j + 1)) {t : ℝ} (ht : 0 ≤ t) :
    E (exIdx E t) ≤ t ∧ t < E (exIdx E t + 1) := by
  classical
  have h := hunb t
  unfold exIdx
  rw [dite_eq_left h]
  refine ⟨?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, hE0]; exact ht
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    push Not at this
    rwa [show Nat.find h - 1 + 1 = Nat.find h by omega] at this

/-- Uniqueness of the excursion index: if `E 0 = 0`, `E` is strictly increasing, the ends are unbounded, `t ≥ 0` and `E j ≤ t < E (j + 1)`, then `exIdx E t = j`. -/
lemma exIdx_eq (hE0 : E 0 = 0) (hE : StrictMono E) (hunb : ∀ t, ∃ j, t < E (j + 1))
    {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (h1 : E j ≤ t) (h2 : t < E (j + 1)) : exIdx E t = j := by
  obtain ⟨h3, h4⟩ := exIdx_spec hE0 hunb ht
  rcases lt_trichotomy (exIdx E t) j with h | h | h
  · have := hE.monotone (show exIdx E t + 1 ≤ j by omega); linarith
  · exact h
  · have := hE.monotone (show j + 1 ≤ exIdx E t by omega); linarith

/-- The excursion index is monotone in time: for `E 0 = 0`, `E` strictly increasing with unbounded ends, and `0 ≤ s ≤ t`, we have `exIdx E s ≤ exIdx E t`. -/
lemma exIdx_mono (hE0 : E 0 = 0) (hE : StrictMono E) (hunb : ∀ t, ∃ j, t < E (j + 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : exIdx E s ≤ exIdx E t := by
  by_contra h
  push Not at h
  have h1 := exIdx_spec hE0 hunb hs
  have h2 := exIdx_spec hE0 hunb (hs.trans hst)
  have := hE.monotone (show exIdx E t + 1 ≤ exIdx E s by omega)
  linarith [h1.1, h2.2]

/-- The depth is nonnegative, being a distance. -/
lemma ePos_nonneg (E : ℕ → ℝ) (t : ℝ) : 0 ≤ ePos E t := Metric.infDist_nonneg

/-- The depth at `t` is at most the distance from `t` to any single end `E j`. -/
lemma ePos_le (E : ℕ → ℝ) (t : ℝ) (j : ℕ) : ePos E t ≤ |t - E j| := by
  have := Metric.infDist_le_dist_of_mem (x := t) (Set.mem_range_self (f := E) j)
  rwa [Real.dist_eq] at this

/-- The depth is `0` at each end `E j`. -/
lemma ePos_at (E : ℕ → ℝ) (j : ℕ) : ePos E (E j) = 0 :=
  Metric.infDist_zero_of_mem ⟨j, rfl⟩

/-- The depth is 1-Lipschitz in time: `|ePos E t - ePos E s| ≤ |t - s|`. -/
lemma ePos_lip (E : ℕ → ℝ) (s t : ℝ) : |ePos E t - ePos E s| ≤ |t - s| := by
  have := (Metric.lipschitz_infDist_pt (Set.range E)).dist_le_mul t s
  unfold ePos
  simpa [Real.dist_eq] using this

/-- On the way out of excursion `j`, the depth is the time since its start. -/
lemma ePos_leg (hE : Monotone E) (j : ℕ) {t : ℝ} (h1 : E j ≤ t)
    (h2 : t ≤ E j + (E (j + 1) - E j) / 2) : ePos E t = t - E j := by
  have hk := hE (Nat.le_succ j)
  apply le_antisymm
  · have := ePos_le E t j
    rwa [abs_of_nonneg (by linarith)] at this
  · rw [ePos, Metric.le_infDist ⟨_, Set.mem_range_self (f := E) 0⟩]
    rintro _ ⟨i, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt i j with hi | hi
    · have := hE hi
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := hE (Nat.succ_le_of_lt hi)
      rw [abs_of_nonpos (by linarith)]; linarith

end ends

/-! ## Geometric ends -/

section geometric

variable {q : ℝ}

/-- The ends of the geometric excursions, `E_j = 2(q^j - 1)/(q - 1)`. -/
noncomputable def gEnd (q : ℝ) (j : ℕ) : ℝ := 2 * (q ^ j - 1) / (q - 1)

/-- The first geometric end is `0`. -/
lemma gEnd_zero (q : ℝ) : gEnd q 0 = 0 := by simp [gEnd]

/-- For `q > 1`, consecutive geometric ends differ by `2 q ^ j`, the length of excursion `j`. -/
lemma gEnd_succ (hq1 : 1 < q) (j : ℕ) : gEnd q (j + 1) - gEnd q j = 2 * q ^ j := by
  unfold gEnd
  have : q - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `q > 1`, the geometric ends are strictly increasing. -/
lemma gEnd_strictMono (hq1 : 1 < q) : StrictMono (gEnd q) := by
  intro a b hab
  unfold gEnd
  have := pow_lt_pow_right₀ hq1 hab
  exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)

/-- For `q > 1`, every geometric end is nonnegative. -/
lemma gEnd_nonneg (hq1 : 1 < q) (j : ℕ) : 0 ≤ gEnd q j := by
  rw [← gEnd_zero q]; exact (gEnd_strictMono hq1).monotone (Nat.zero_le j)

/-- For `q > 1`, the geometric ends are unbounded: every time `t` is below some `gEnd q (j + 1)`. -/
lemma gEnd_unbounded (hq1 : 1 < q) (t : ℝ) : ∃ j, t < gEnd q (j + 1) := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt t hq1
  refine ⟨j, ?_⟩
  have h1 := gEnd_succ hq1 j
  have h2 := gEnd_nonneg hq1 j
  have h3 : 0 < q ^ j := pow_pos (by linarith) j
  linarith

end geometric

end MobilityMatters.Techniques.Excursions
