module

public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The rest and search windows of Arv-noD: arithmetic (hub task #6890)

Piece S2 of the approved Step-1 contract of #6890: the cases P4, P5 and P6 of the proof of
[Miller2025Fast] Theorem 5.31, p. 62.  In each case one agent rests in Stage 0 of a phase while the
other one searches.  This file contains inequalities between integers only: `epochT s a q` is the first
round of the epoch of phase `q` (`phaseStart_two_pow` in `ArvSchedule.lean`), and `Good` is the premise
of `sched_search`.  `δ` is the difference of the two wake-up rounds.

| source | Lean name | status |
|---|---|---|
| P4: equal units (compare Lemmas 5.15 to 5.18) | `same_window` | PROVED |
| P5: units `a < b`, `5 b ≤ 8 a`; the fast agent rests | `fast_rest_window` | PROVED |
| P6: `8 a ≤ 5 b`; the slow agent rests in phase `8 x` or `9 x` | `slow_rest_window` | PROVED |

P5 and P6 replace the case analysis of Lemmas 5.19 to 5.29, p. 49-61 (ruling of 24 Dec 2026).
**Remark.**  Those lemmas use epochs whose index contains `log μ`, a ratio of two `log*` values, or
`log log* ℓ`; these indices are in general not integers, and the text gives no rounding.  We do not claim
that a lemma is false.  Here all indices are integers.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD

/-- First round of the epoch that starts with phase `q = 2^M`, for the unit `a`
(`phaseStart_two_pow` of `ArvSchedule.lean`). -/
def epochT (s a q : ℤ) : ℤ := a * ((50 + 8 * s) * q ^ 2 - 2 * q - 48 - 2 * s)

/-- First round of that epoch after Stage 1 and the excursion of its first phase. -/
def searchT (s a q : ℤ) : ℤ := epochT s a q + 76 * a * q + 24 * s * a * q ^ 2

/-- The round `u` of an agent with the unit `a` satisfies the premises of `sched_search`. -/
def Good (s a : ℤ) (M : ℕ) (u : ℤ) : Prop :=
  searchT s a (2 ^ M) ≤ u ∧ u + 8 * 2 ^ M ≤ epochT s a (2 * 2 ^ M)

/-- **Case P4**, equal units: one agent rests at the start of the epoch of phase `2 x`, the other one,
`τ` rounds behind, searches in the epoch before. -/
theorem same_window {s a x τ : ℤ} (hs : s = 0 ∨ s = 1) (ha : 1 ≤ a) (hx : 2 ≤ x)
    (h1 : 72 * a * x ≤ τ) (h2 : τ ≤ a * (50 + 8 * s) * x ^ 2) :
    searchT s a x ≤ epochT s a (2 * x) - τ ∧ epochT s a (2 * x) - τ + 8 * x ≤ epochT s a (2 * x) := by
  have e1 : x ≤ a * x := by nlinarith
  have e2 : 2 * (a * x) ≤ a * x ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by nlinarith : 0 ≤ x ^ 2 - 2 * x)]
  unfold searchT epochT
  rcases hs with rfl | rfl <;> constructor <;> nlinarith

/-- **Case P5**, `5 b ≤ 8 a`: the fast agent (unit `a`) rests at the start of the epoch of phase
`2 q = x y`, the slow one (unit `b = κ L`) searches in the epoch before. -/
theorem fast_rest_window {s a b κ L x y q δ : ℤ} (hs : s = 0 ∨ s = 1) (hκ : 1 ≤ κ) (ha : 1 ≤ a)
    (hab : a + κ ≤ b) (hb : b = κ * L) (h58 : 5 * b ≤ 8 * a) (hLy : L ≤ y) (hy : 4 ≤ y) (hx : 2 ≤ x)
    (hq : 2 * q = x * y) (hδ : |δ| ≤ b * (50 + 8 * s) * x ^ 2) :
    searchT s b q ≤ epochT s a (2 * q) + δ ∧ epochT s a (2 * q) + δ + 8 * q ≤ epochT s b (2 * q) := by
  rw [abs_le] at hδ
  have hxq : 2 * x ≤ q := by nlinarith
  have hq4 : 4 ≤ q := by linarith
  have hb0 : 1 ≤ b := by linarith
  have e0 : 4 * x ^ 2 ≤ q ^ 2 := by nlinarith
  have e1 : b * (4 * x ^ 2) ≤ b * q ^ 2 := mul_le_mul_of_nonneg_left e0 (by linarith)
  have e2 : 5 * b * q ^ 2 ≤ 8 * a * q ^ 2 := mul_le_mul_of_nonneg_right h58 (by positivity)
  have e3 : 5 * b * q ≤ 8 * a * q := mul_le_mul_of_nonneg_right h58 (by linarith)
  have e4 : 4 * (a * q) ≤ a * q ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by nlinarith : 0 ≤ q ^ 2 - 4 * q)]
  have e5 : x ^ 2 * y ≤ q ^ 2 := by nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ y * (y - 4))]
  have e6 : b * x ^ 2 ≤ κ * q ^ 2 := by
    rw [hb]
    have : x ^ 2 * L ≤ q ^ 2 := (mul_le_mul_of_nonneg_left hLy (sq_nonneg x)).trans e5
    nlinarith
  have e7 : 4 * (κ * q) ≤ κ * q ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ κ) (by nlinarith : 0 ≤ q ^ 2 - 4 * q)]
  have e8 : q ≤ κ * q := by nlinarith
  have e9 : 4 * κ ≤ κ * q := by nlinarith
  unfold searchT epochT
  rcases hs with rfl | rfl
  · refine ⟨by nlinarith, ?_⟩
    have := mul_le_mul_of_nonneg_right (by linarith : κ ≤ b - a) (by nlinarith : 0 ≤ 200 * q ^ 2 - 4 * q - 48)
    nlinarith
  · refine ⟨by nlinarith, ?_⟩
    have := mul_le_mul_of_nonneg_right (by linarith : κ ≤ b - a) (by nlinarith : 0 ≤ 232 * q ^ 2 - 4 * q - 50)
    nlinarith

/-- Rounds between the phases `8 x` and `9 x` of an agent with the unit `b`. -/
def gapT (s b x : ℤ) : ℤ := 1536 * s * b * x ^ 2 + 1186 * b * x ^ 2 - 2 * b * x

section Slow

variable {s a b x δ Z : ℤ} (hs : s = 0 ∨ s = 1) (ha : 1 ≤ a) (h58 : 8 * a ≤ 5 * b) (hx : 2 ≤ x)
  (hδ : |δ| ≤ b * (50 + 8 * s) * x ^ 2)
include hs ha h58 hx hδ

/-- The fast agent is past the start of the searches of every epoch up to that of phase `8 x`. -/
theorem slow_low (h1 : 1 ≤ Z) (h2 : Z ≤ 8 * x) : searchT s a Z ≤ epochT s b (8 * x) + δ := by
  rw [abs_le] at hδ
  have e1 : a * Z ^ 2 ≤ a * (64 * x ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have e2 : a * Z ≤ a * (8 * x) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have e3 : 8 * a * x ^ 2 ≤ 5 * b * x ^ 2 := mul_le_mul_of_nonneg_right h58 (by positivity)
  have e4 : 8 * a * x ≤ 5 * b * x := mul_le_mul_of_nonneg_right h58 (by linarith)
  have e5 : 2 * (b * x) ≤ b * x ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ b) (by nlinarith : 0 ≤ x ^ 2 - 2 * x)]
  have e6 : 2 * b ≤ b * x := by nlinarith
  unfold searchT epochT
  rcases hs with rfl | rfl <;> nlinarith

/-- The search of the fast agent is not longer than the rest of the slow one. -/
theorem slow_radius (h1 : 1 ≤ Z) (h2 : epochT s a Z - 4 * Z ≤ epochT s b (8 * x) + δ) :
    88 * a * Z ≤ 576 * b * x := by
  rw [abs_le] at hδ
  have hb : 1 ≤ b := by linarith
  by_contra hlt
  rw [not_le] at hlt
  have hA : 0 < a * Z := by positivity
  have he : 0 < b * x := by positivity
  have h3 : a * (a * (50 + 8 * s) * Z ^ 2) ≤ a * (65 * (b * (50 + 8 * s) * x ^ 2) + 6 * a * Z + 50 * a) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : Z ≤ a * Z := by nlinarith
    unfold epochT at h2
    rcases hs with rfl | rfl <;> nlinarith
  have f1 : 8 * (a * b * x ^ 2) ≤ 5 * (b * x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h58 (by positivity : 0 ≤ b * x ^ 2)
    nlinarith
  have f2 : 16 * a ≤ 5 * (b * x) := by nlinarith
  have f3 : 16 * a * (a * Z) ≤ 5 * (b * x) * (a * Z) := mul_le_mul_of_nonneg_right f2 hA.le
  have f4 : (16 * a) * (16 * a) ≤ (5 * (b * x)) * (5 * (b * x)) := mul_le_mul f2 f2 (by linarith) (by linarith)
  have f5 : 0 < 88 * (a * Z) - 576 * (b * x) := by linarith
  have f6 := mul_pos f5 he
  have f7 := mul_pos f5 f5
  generalize hAA : a * Z = A at *
  generalize hee : b * x = e at *
  have g1 : a * (a * (50 + 8 * s) * Z ^ 2) = (50 + 8 * s) * A ^ 2 := by rw [← hAA]; ring
  have g2 : a * (65 * (b * (50 + 8 * s) * x ^ 2) + 6 * a * Z + 50 * a) =
      65 * (50 + 8 * s) * (a * b * x ^ 2) + 6 * (a * A) + 50 * a ^ 2 := by rw [← hAA]; ring
  rw [g1, g2] at h3
  rcases hs with rfl | rfl <;> nlinarith

/-- If the fast agent is between two search windows when the slow one starts phase `8 x`, it is in the
next one when the slow one starts phase `9 x`. -/
theorem slow_second (h1 : 8 * x ≤ Z) (h2 : epochT s a Z - 4 * Z ≤ epochT s b (8 * x) + δ)
    (h3 : epochT s b (8 * x) + δ ≤ searchT s a Z) :
    searchT s a Z ≤ epochT s b (8 * x) + gapT s b x + δ ∧
      epochT s b (8 * x) + gapT s b x + δ + 8 * Z ≤ epochT s a (2 * Z) := by
  rw [abs_le] at hδ
  have e1 : Z ≤ a * Z := by nlinarith
  have e2 : 16 * (a * Z) ≤ a * Z ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by nlinarith : 0 ≤ Z ^ 2 - 16 * Z)]
  have e3 : 16 * a ≤ a * Z := by nlinarith
  have e5 : 2 * (b * x) ≤ b * x ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ b) (by nlinarith : 0 ≤ x ^ 2 - 2 * x)]
  have e6 : 2 * b ≤ b * x := by nlinarith
  unfold searchT at h3 ⊢
  unfold epochT at h2 h3 ⊢
  unfold gapT
  rcases hs with rfl | rfl <;> constructor <;> nlinarith

/-- **Case P6**, `8 a ≤ 5 b`: the slow agent (unit `b`) rests at the start of phase `8 x` and of phase
`9 x`, where `x = 2^d`; in one of the two rests the fast one (unit `a`) has time for a search. -/
theorem slow_rest_window {d : ℕ} (hd : x = 2 ^ d) : ∃ M, d ≤ M ∧ 88 * a * 2 ^ M ≤ 576 * b * x ∧
    (Good s a M (epochT s b (8 * x) + δ) ∨ Good s a M (epochT s b (8 * x) + gapT s b x + δ)) := by
  classical
  set u := epochT s b (8 * x) + δ with hu
  have hp : ∀ M : ℕ, (1 : ℤ) ≤ 2 ^ M := fun M => one_le_pow₀ (by norm_num)
  have hex : ∃ M : ℕ, u < searchT s a (2 ^ (M + 1)) := by
    refine ⟨u.toNat, ?_⟩
    have h1 : u.toNat < 2 ^ (u.toNat + 1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : u < 2 ^ (u.toNat + 1) := by
      have : ((u.toNat : ℕ) : ℤ) < 2 ^ (u.toNat + 1) := by exact_mod_cast h1
      have := Int.self_le_toNat u
      omega
    have h3 := hp (u.toNat + 1)
    refine h2.trans_le ?_
    generalize (2 : ℤ) ^ (u.toNat + 1) = Z at h3
    have e1 : a * Z ≤ a * Z ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by nlinarith : 0 ≤ Z ^ 2 - Z)]
    have e2 : a ≤ a * Z := by nlinarith
    have e3 : Z ≤ a * Z := by nlinarith
    unfold searchT epochT
    rcases hs with rfl | rfl <;> nlinarith
  obtain ⟨M, h1, h2⟩ : ∃ M : ℕ, searchT s a (2 ^ M) ≤ u ∧ u < searchT s a (2 ^ (M + 1)) := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero]; exact slow_low hs ha h58 hx hδ le_rfl (by linarith)
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega, not_lt] at this
  have hZ : 8 * x < 2 ^ (M + 1) := by
    by_contra hle
    have := slow_low hs ha h58 hx hδ (hp (M + 1)) (not_lt.1 hle)
    omega
  have hdM : d ≤ M := by
    have h3 : (2 : ℤ) ^ d < 2 ^ (M + 1) := by rw [← hd]; linarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h3
    omega
  have hle : ∀ Z : ℤ, 1 ≤ Z → epochT s a Z - 4 * Z ≤ searchT s a Z := by
    intro Z hZ
    have e1 : 0 ≤ a * Z := by positivity
    have e2 : 0 ≤ a * Z ^ 2 := by positivity
    unfold searchT
    rcases hs with rfl | rfl <;> nlinarith
  by_cases h4 : u + 8 * 2 ^ M ≤ epochT s a (2 * 2 ^ M)
  · exact ⟨M, hdM, slow_radius hs ha h58 hx hδ (hp M) ((hle _ (hp M)).trans h1), Or.inl ⟨h1, h4⟩⟩
  · have h5 : epochT s a (2 ^ (M + 1)) - 4 * 2 ^ (M + 1) ≤ u := by
      rw [pow_succ, mul_comm (2 ^ M) 2]; linarith
    exact ⟨M + 1, by omega, slow_radius hs ha h58 hx hδ (hp _) h5,
      Or.inr (slow_second hs ha h58 hx hδ hZ.le h5 h2.le)⟩

end Slow

end MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD
