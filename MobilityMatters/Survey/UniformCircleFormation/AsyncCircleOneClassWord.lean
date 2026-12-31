module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# UCF ASYNC: a cyclic gap word with one reflection class alternates

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (analogy classes) and the proof of
Lemma 5.3.8, p. 63. Real-valued list argument, independent of points: if every rotation of the
cyclic word of positive angular gaps has the same lexicographic minimum with its reversal as the
initial word, then every rotation is the initial word or its reversal; the rotations by one and by
two then force period two (period one for odd `n`), and telescoping the gaps through one full turn
gives either equal gaps `2π/n` or alternating gaps `δ, 4π/n - δ` with `δ < 2π/n`, starting at the
smaller gap (`k = 0` or `1`).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemmas 5.3.7–5.3.8 | `one_class_gap_pattern` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The `i`-th angular gap of a clockwise angle lift `a`. -/
def oneClassGap (a : ℕ → ℝ) (i : ℕ) : ℝ := a i - a (i + 1)

/-- The lexicographic minimum of a word and its reversal is one of the two. -/
theorem oneClassWord_min_cases (x y : List ℝ) : min x y = x ∨ min x y = y := by
  exact min_choice x y

/-- Two words with the same minimum against their reversals agree up to reversal. -/
theorem oneClassWord_rot_cases (x w : List ℝ) (h : min x x.reverse = min w w.reverse) :
    x = w ∨ x = w.reverse := by
  rcases oneClassWord_min_cases x x.reverse with h1 | h1 <;>
    rcases oneClassWord_min_cases w w.reverse with h2 | h2 <;> rw [h1, h2] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by rw [← h, List.reverse_reverse])
  · exact Or.inl (List.reverse_injective h)

/-- An `n`-periodic sequence that agrees with its shift by `c` on one window of length `n`
agrees with it everywhere. -/
theorem oneClassGap_shift {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ} (hg : ∀ i, g (i + n) = g i)
    {s c : ℕ} (h : ∀ j, j < n → g (s + c + j) = g (s + j)) (i : ℕ) : g (i + c) = g i := by
  have hk : ∀ x k, g (x + n * k) = g x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih => rw [show x + n * (k + 1) = x + n * k + n by ring, hg, ih]
  have hle : s ≤ n * s := Nat.le_mul_of_pos_left s hn
  obtain ⟨q, j, hj, e⟩ : ∃ q j, j < n ∧ i + n * s = s + j + n * q := by
    refine ⟨(i + n * s - s) / n, (i + n * s - s) % n, Nat.mod_lt _ hn, ?_⟩
    have h1 := Nat.div_add_mod (i + n * s - s) n
    generalize n * ((i + n * s - s) / n) = B at h1 ⊢
    generalize n * s = A at h1 hle ⊢
    generalize (i + A - s) % n = C at h1 ⊢
    omega
  calc g (i + c) = g (i + c + n * s) := (hk _ _).symm
    _ = g (s + c + j + n * q) := by
        congr 1
        generalize n * s = A at e ⊢
        generalize n * q = B at e ⊢
        omega
    _ = g (s + c + j) := hk _ _
    _ = g (s + j) := h j hj
    _ = g (s + j + n * q) := (hk _ _).symm
    _ = g (i + n * s) := by rw [e]
    _ = g i := hk _ _

theorem one_class_gap_pattern {n : ℕ} (hn : 5 ≤ n) {a : ℕ → ℝ}
    (hcycle : ∀ i, a (i + n) = a i - 2 * Real.pi)
    (hpos : ∀ i, 0 < a i - a (i + 1))
    (hclass : ∀ i,
      min (List.ofFn fun j : Fin n => a (i + j) - a (i + j + 1))
        (List.ofFn fun j : Fin n => a (i + j) - a (i + j + 1)).reverse =
      min (List.ofFn fun j : Fin n => a j - a (j + 1))
        (List.ofFn fun j : Fin n => a j - a (j + 1)).reverse) :
    (∀ i, a i = a 0 - 2 * Real.pi * i / n) ∨
      ∃ (k : ℕ) (δ : ℝ), Even n ∧ 0 < δ ∧ δ < 2 * Real.pi / n ∧
        (∀ j : ℕ, a (k + 2 * j) = a k - 2 * (2 * Real.pi / n) * j) ∧
        (∀ j : ℕ, a (k + (2 * j + 1)) = a k - δ - 2 * (2 * Real.pi / n) * j) := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG : ∀ i, 0 < oneClassGap a i := fun i => hpos i
  have hgp : ∀ i, oneClassGap a (i + n) = oneClassGap a i := by
    intro i
    unfold oneClassGap
    rw [show i + n + 1 = (i + 1) + n by omega, hcycle, hcycle]
    ring
  have hstep : ∀ i, a (i + 1) = a i - oneClassGap a i := by
    intro i; unfold oneClassGap; ring
  have hcyc0 : a n = a 0 - 2 * Real.pi := by simpa using hcycle 0
  -- every rotation is the initial word or its reversal; rotations by one and two give period two
  have c1 := oneClassWord_rot_cases _ _ (hclass 1)
  have c2 := oneClassWord_rot_cases _ _ (hclass 2)
  have hP2 : ∀ i, oneClassGap a (i + 2) = oneClassGap a i := by
    rcases c2 with c2 | c2
    · exact oneClassGap_shift hn0 hgp (s := 0) (c := 2) (fun j hj => by
        have := congrFun (List.ofFn_inj.mp c2) ⟨j, hj⟩
        simp only [oneClassGap, zero_add]
        exact this)
    · have h1 : ∀ i, oneClassGap a (i + 1) = oneClassGap a i := by
        rcases c1 with c1 | c1
        · exact oneClassGap_shift hn0 hgp (s := 0) (c := 1) (fun j hj => by
            have := congrFun (List.ofFn_inj.mp c1) ⟨j, hj⟩
            simp only [oneClassGap, zero_add]
            exact this)
        · have h12 := c1.trans c2.symm
          exact oneClassGap_shift hn0 hgp (s := 1) (c := 1) (fun j hj => by
            have := congrFun (List.ofFn_inj.mp h12) ⟨j, hj⟩
            show a (1 + 1 + j) - a (1 + 1 + j + 1) = a (1 + j) - a (1 + j + 1)
            rw [show 1 + 1 + j = 2 + j by omega]
            exact this.symm)
      intro i
      rw [show i + 2 = (i + 1) + 1 by omega, h1, h1]
  have hPer : ∀ i j, oneClassGap a (i + 2 * j) = oneClassGap a i := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih => rw [show i + 2 * (j + 1) = i + 2 * j + 2 by ring, hP2, ih]
  have hE : ∀ k j : ℕ, a (k + 2 * j) =
      a k - (j : ℝ) * (oneClassGap a k + oneClassGap a (k + 1)) := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have p1 := hPer k j
      have p2 := hPer (k + 1) j
      rw [show k + 1 + 2 * j = k + 2 * j + 1 by ring] at p2
      have e1 := hstep (k + 2 * j)
      have e2 := hstep (k + 2 * j + 1)
      rw [p1] at e1
      rw [p2] at e2
      rw [show k + 2 * (j + 1) = k + 2 * j + 1 + 1 by ring, e2, e1, ih]
      push_cast
      ring
  have hE0 : ∀ j : ℕ, a (2 * j) = a 0 - (j : ℝ) * (oneClassGap a 0 + oneClassGap a 1) := by
    intro j; have := hE 0 j; simpa only [zero_add] using this
  by_cases huv : oneClassGap a 0 = oneClassGap a 1
  · -- equal gaps
    left
    have hlin : ∀ i : ℕ, a i = a 0 - (i : ℝ) * oneClassGap a 0 := by
      intro i
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
      · subst hk
        rw [hE0, ← huv]
        push_cast
        ring
      · subst hk
        have p := hPer 0 k
        rw [zero_add] at p
        rw [hstep (2 * k), p, hE0, ← huv]
        push_cast
        ring
    have hn2 : (n : ℝ) * oneClassGap a 0 = 2 * Real.pi := by
      have := hlin n
      linarith
    have hu : oneClassGap a 0 = 2 * Real.pi / n := by
      rw [eq_div_iff hn']
      linarith
    intro i
    rw [hlin i, hu]
    ring
  · -- alternating gaps: n is even
    right
    have heven : Even n := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨m, hm⟩ := hodd
      apply huv
      have h1 := hgp 0
      have h2 := hPer 1 m
      rw [zero_add] at h1
      rw [show 1 + 2 * m = n by omega] at h2
      rw [← h1, h2]
    obtain ⟨m, hm⟩ := heven
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmsum : (m : ℝ) * (oneClassGap a 0 + oneClassGap a 1) = 2 * Real.pi := by
      have := hE0 m
      rw [show 2 * m = n by omega] at this
      linarith
    have hn_eq : (n : ℝ) = m + m := by rw [hm]; push_cast; ring
    set c := 2 * Real.pi / (n : ℝ) with hcdef
    have hc : c * n = 2 * Real.pi := div_mul_cancel₀ _ hn'
    have hsum : oneClassGap a 0 + oneClassGap a 1 = 2 * c := by
      apply mul_left_cancel₀ hm0
      linear_combination hmsum - hc + c * hn_eq
    have h20 : oneClassGap a 2 = oneClassGap a 0 := by simpa using hP2 0
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨0, oneClassGap a 0, ⟨m, hm⟩, hG 0, by linarith, ?_, ?_⟩
      · intro j
        rw [zero_add, hE0, hsum]
        ring
      · intro j
        have p := hPer 0 j
        rw [zero_add] at p
        rw [zero_add, hstep (2 * j), p, hE0, hsum]
        ring
    · refine ⟨1, oneClassGap a 1, ⟨m, hm⟩, hG 1, by linarith, ?_, ?_⟩
      · intro j
        rw [hE 1 j, show (1 : ℕ) + 1 = 2 from rfl, h20,
          show oneClassGap a 1 + oneClassGap a 0 = 2 * c by linarith]
        ring
      · intro j
        have p := hPer 1 j
        rw [show 1 + (2 * j + 1) = 1 + 2 * j + 1 by ring, hstep (1 + 2 * j), p, hE 1 j,
          show (1 : ℕ) + 1 = 2 from rfl, h20,
          show oneClassGap a 1 + oneClassGap a 0 = 2 * c by linarith]
        ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
