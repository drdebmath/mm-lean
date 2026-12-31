module

public import MobilityMatters.Survey.GrayHoleExploration.RingCoords

@[expose] public section

/-!
# Shared coordinates of the ring lower rows with unknown n (hub task #6479)

The ring `ringG`, the projection `pr` of the integer line onto it, the line moves `mv`, `ent`,
the home `home` and the arithmetic used by `Rows/RingF2fUnknownLower` and
`Rows/RingWhiteboardsUnknownLower`; the rows files do not import each other. No survey row is stated here.

| Content | Lean name | Status |
|---|---|---|
| divisibility by `n` in a window | `dvd_two`, `ndvd`, `first_fail` | PROVED |
| the oriented ring, the projection of the line | `ringG`, `ringG_oriented`, `pr`, `pr_val`, `pr_iff`, `pr_zero` | DEFINED, PROVED |
| line moves | `mv`, `ent`, `mv_bound`, `mv_neg`, `moveTo_pr` | DEFINED, PROVED |
| the home | `home` | DEFINED |
-/

namespace MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

/-! ## Arithmetic -/

/-- For integers `n` and `x` satisfying the strict bounds `-n < x` (`h1`) and `x < 2 * n` (`h2`),
-- `n ∣ x` holds if and only if `x = 0` or `x = n`. -/
theorem dvd_two {n x : ℤ} (h1 : -n < x) (h2 : x < 2 * n) : n ∣ x ↔ x = 0 ∨ x = n := by
  constructor
  · rintro ⟨c, rfl⟩
    have hn : 0 < n := by omega
    have c1 : -1 < c := by
      by_contra hc
      have : n * c ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have c2 : c < 2 := by
      by_contra hc
      have : n * 2 ≤ n * c := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · exact .inl (by simp)
    · exact .inr (by simp)
  · rintro (rfl | rfl)
    · exact dvd_zero _
    · exact dvd_refl _

/-- The last index before a property fails for the first time. -/
theorem first_fail {p : ℕ → Prop} (h0 : p 0) (h : ¬ ∀ j, p j) :
    ∃ i, (∀ j, j ≤ i → p j) ∧ ¬ p (i + 1) := by
  classical
  push Not at h
  have hs := Nat.find_spec h
  have hm := fun m => Nat.find_min h (m := m)
  generalize Nat.find h = r at hs hm
  cases r with
  | zero => exact absurd h0 hs
  | succ r => exact ⟨r, fun j hj => not_not.1 (hm j (by omega)), hs⟩

/-! ## The ring as a projection of the line -/

/-- The oriented ring of size `n`. -/
def ringG (n : ℕ) (hn : 3 ≤ n) : PortGraph (Fin n) 2 :=
  haveI : NeZero n := ⟨by omega⟩
  MobilityMatters.Papers.Dieudonne2014Mischief.ring n hn

/-- For `n` with `3 ≤ n` (`hn`), the ring `ringG n hn` is an oriented ring. -/
theorem ringG_oriented {n : ℕ} (hn : 3 ≤ n) : OrientedRing (ringG n hn) :=
  haveI : NeZero n := ⟨by omega⟩
  ring_oriented hn

/-- The node with line coordinate `z`; `s = 1` or `s = -1` is the direction of the line. -/
def pr (n : ℕ) (hn : 3 ≤ n) (s z : ℤ) : Fin n :=
  ⟨(s * z % n).toNat, by
    have h1 := Int.emod_nonneg (s * z) (b := (n : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos (s * z) (b := (n : ℤ)) (by omega)
    omega⟩

/-- For `n` with `3 ≤ n` (`hn`) and any integers `s` and `z`, the value of the node
-- `pr n hn s z`, cast to `ℤ`, is `s * z % n`. -/
theorem pr_val {n : ℕ} (hn : 3 ≤ n) (s z : ℤ) : ((pr n hn s z).val : ℤ) = s * z % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- For `n` with `3 ≤ n` (`hn`) and `s = 1 ∨ s = -1` (`hs`), two line coordinates `z` and `z'`
-- project to the same node under `pr n hn s` if and only if `(n : ℤ) ∣ z - z'`, that is, if and only if
-- `z` and `z'` differ by a multiple of `n`. -/
theorem pr_iff {n : ℕ} (hn : 3 ≤ n) {s : ℤ} (hs : s = 1 ∨ s = -1) (z z' : ℤ) :
    pr n hn s z = pr n hn s z' ↔ (n : ℤ) ∣ z - z' := by
  have h : pr n hn s z = pr n hn s z' ↔ s * z % n = s * z' % n := by
    rw [← pr_val hn, ← pr_val hn, Fin.ext_iff]
    omega
  rw [h]
  refine (Int.modEq_iff_dvd (n := (n : ℤ)) (a := s * z) (b := s * z')).trans ?_
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, dvd_sub_comm]
  · rw [show -1 * z' - -1 * z = z - z' by ring]

/-- The displacement on the line of a move. -/
def mv (s : ℤ) : Option ℕ → ℤ
  | some 0 => s
  | some 1 => -s
  | _ => 0

/-- The entry port after a move. -/
def ent (e : Option ℕ) : Option ℕ → Option ℕ
  | some 0 => some 1
  | some 1 => some 0
  | _ => e

/-- For `s = 1 ∨ s = -1` (`hs`) and any move `p`, the line displacement `mv s p` lies in
-- the interval `[-1, 1]`: `-1 ≤ mv s p ∧ mv s p ≤ 1`. -/
theorem mv_bound {s : ℤ} (hs : s = 1 ∨ s = -1) (p : Option ℕ) : -1 ≤ mv s p ∧ mv s p ≤ 1 := by
  unfold mv
  split <;> omega

/-- For any integer `s` and any move `p`, reversing the line direction negates the
-- displacement: `mv (-s) p = -mv s p`. -/
theorem mv_neg (s : ℤ) (p : Option ℕ) : mv (-s) p = -mv s p := by
  unfold mv
  split <;> simp

/-- For `n` with `3 ≤ n` (`hn`) and `s = 1 ∨ s = -1` (`hs`), a move `p` from the node
-- `pr n hn s z` with entry `e` on the ring `ringG n hn` lands at the node `pr n hn s (z + mv s p)`,
-- with new entry `ent e p`. -/
theorem moveTo_pr {n : ℕ} (hn : 3 ≤ n) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℤ) (e p : Option ℕ) :
    moveTo (ringG n hn) (pr n hn s z) e p = (pr n hn s (z + mv s p), ent e p) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  obtain ⟨hdeg, hports⟩ := (ringG_oriented hn).2 (pr n hn s z)
  match p with
  | none => simp [moveTo, mv, ent]
  | some 0 =>
    unfold moveTo; dsimp only
    rw [dite_eq_left (by omega)]
    refine Prod.ext (Fin.ext ?_) rfl
    refine ((hports _).1 rfl).trans ?_
    zify
    rw [pr_val, pr_val, Int.emod_add_emod, show s * (z + mv s (some 0)) = s * z + 1 by
      show s * (z + s) = _
      rw [mul_add, hss]]
  | some 1 =>
    unfold moveTo; dsimp only
    rw [dite_eq_left (by omega)]
    refine Prod.ext (Fin.ext ?_) rfl
    refine ((hports _).2 rfl).trans ?_
    zify [show 1 ≤ n by omega]
    rw [pr_val, pr_val, Int.emod_add_emod, show s * (z + mv s (some 1)) = s * z - 1 by
      show s * (z + -s) = _
      rw [mul_add, mul_neg, hss]; rfl]
    rw [show s * z + ((n : ℤ) - 1) = s * z - 1 + n by ring, Int.add_emod_right]
  | some (p + 2) =>
    unfold moveTo; dsimp only
    rw [dite_eq_right (by omega)]
    simp [mv, ent]

theorem ndvd {n x : ℤ} (h1 : -n < x) (h2 : x < n) (h0 : x ≠ 0) : ¬ n ∣ x := by
  rw [dvd_two h1 (by omega)]
  omega

/-- The home. -/
def home (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩

variable {s : ℤ}

theorem pr_zero {n : ℕ} (hn : 3 ≤ n) : pr n hn s 0 = home n hn := by
  apply Fin.ext
  simp [pr, home]

end MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower
