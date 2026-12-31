module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsTours

@[expose] public section

/-!
# Symmetric rendezvous search on `n` locations: the first letters of correlated tours (hub task #7287)

The finite combinatorics behind `LocationsFaster.lean`, for [Cembrano2026Faster].  In that paper a
player who tours in three consecutive rounds correlates only the **first locations** of the three
tours.  This file studies that correlation (`corr`) and the probability `startMiss` that two tours
with given first locations do not meet.

**Our proof.**  The paper computes the probabilities with shifted derangement numbers.  Here only
three facts are used: the correlation sums to zero over each of its three arguments (`sum_corr`); as
a function of the two first locations, `startMiss` takes three values `x₁ ≤ x₂ ≤ x₃`
(`startMiss_eq_kern`, `startMiss_mono`); and the product of three such kernels against the
correlation is an explicit cubic (`triSum_kern`), which is negative as soon as `n ≥ 5`
(`gainForm_ge`).

| Statement | Lean | Status |
|---|---|---|
| three correlated letters are pairwise independent and uniform | `sum_corr`, `corr_swap`, `corr_rot` | PROVED |
| the three values of the probability of not meeting | `startMiss_eq_kern`, `startMiss_mono` | PROVED |
| a lower bound on the largest value | `two_div_le_startMiss` | PROVED |
| the cubic form of the gain and its sign | `triSum_kern`, `gainForm_ge` | PROVED |
| the values for `n = 4` | `startMiss_three` | PROVED |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open Finset
open scoped BigOperators

/-! ### The correlation of three letters -/

section Corr

variable {m : ℕ}

/-- `m³` times the difference between the probability of the first letters `a, b, c` in three
correlated tours and the uniform probability `1 / m³`. -/
noncomputable def corr (a b c : Fin m) : ℝ :=
  if a = b then (if b = c then (m : ℝ) - 1 else -1)
  else if a = c ∨ b = c then -1 else 2 / ((m : ℝ) - 2)

theorem corr_swap (a b c : Fin m) : corr a b c = corr a c b := by
  unfold corr
  by_cases h1 : a = b <;> by_cases h2 : b = c <;> by_cases h3 : a = c <;>
    simp_all [eq_comm]

theorem corr_rot (a b c : Fin m) : corr a b c = corr b a c := by
  unfold corr
  by_cases h1 : a = b <;> by_cases h2 : b = c <;> by_cases h3 : a = c <;>
    simp_all [eq_comm]

theorem corr_perm (σ : Equiv.Perm (Fin m)) (a b c : Fin m) :
    corr (σ a) (σ b) (σ c) = corr a b c := by
  simp only [corr, σ.injective.eq_iff]

/-- The correlation and any function of it, with the three equalities separated. -/
theorem corr_expand (f : ℝ → ℝ) (a b c : Fin m) :
    f (corr a b c) = f (2 / ((m : ℝ) - 2)) +
      (f (-1) - f (2 / ((m : ℝ) - 2))) *
        ((if a = b then 1 else 0) + (if b = c then 1 else 0) + (if a = c then 1 else 0)) +
      (f ((m : ℝ) - 1) - 3 * f (-1) + 2 * f (2 / ((m : ℝ) - 2))) *
        ((if a = b then 1 else 0) * (if b = c then 1 else 0)) := by
  unfold corr
  by_cases h1 : a = b <;> by_cases h2 : b = c <;> by_cases h3 : a = c <;>
    (simp_all; try ring)

/-- The sum over the last letter. -/
theorem sum_corr_expand (f : ℝ → ℝ) (a b : Fin m) :
    ∑ c, f (corr a b c) = m * f (2 / ((m : ℝ) - 2)) +
      (f (-1) - f (2 / ((m : ℝ) - 2))) * (m * (if a = b then 1 else 0) + 2) +
      (f ((m : ℝ) - 1) - 3 * f (-1) + 2 * f (2 / ((m : ℝ) - 2))) * (if a = b then 1 else 0) := by
  simp_rw [corr_expand f a b]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **Two of the three letters are independent and uniform.** -/
theorem sum_corr (hm : 3 ≤ m) (a b : Fin m) : ∑ c, corr a b c = 0 := by
  have h2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := sum_corr_expand (fun x => x) a b
  rw [h]
  split_ifs <;> field_simp <;> ring

theorem sum_corr_mid (hm : 3 ≤ m) (a c : Fin m) : ∑ b, corr a b c = 0 := by
  simp_rw [fun b => corr_swap a b c]; exact sum_corr hm a c

theorem sum_corr_first (hm : 3 ≤ m) (b c : Fin m) : ∑ a, corr a b c = 0 := by
  simp_rw [fun a => corr_rot a b c]; exact sum_corr_mid hm b c

theorem corr_self (a : Fin m) : corr a a a = (m : ℝ) - 1 := by simp [corr]

theorem sum_corr_sq (hm : 3 ≤ m) (a b : Fin m) :
    ∑ c, corr a b c ^ 2 = if a = b then (m : ℝ) * (m - 1) else 2 + 4 / ((m : ℝ) - 2) := by
  have h2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := sum_corr_expand (fun x => x ^ 2) a b
  rw [h]
  split_ifs <;> field_simp <;> ring

theorem sum_sum_corr_sq (hm : 3 ≤ m) (a : Fin m) :
    ∑ b, ∑ c, corr a b c ^ 2 = ((m : ℝ) - 1) * m ^ 2 / (m - 2) := by
  have h2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h : ∀ b, ∑ c, corr a b c ^ 2 = (2 + 4 / ((m : ℝ) - 2)) +
      ((m : ℝ) * (m - 1) - (2 + 4 / ((m : ℝ) - 2))) * (if a = b then 1 else 0) := by
    intro b
    rw [sum_corr_sq hm]
    split_ifs <;> ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp
  ring

theorem sum_sum_sum_corr_sq (hm : 3 ≤ m) :
    ∑ a : Fin m, ∑ b, ∑ c, corr a b c ^ 2 = ((m : ℝ) - 1) * m ^ 3 / (m - 2) := by
  simp_rw [sum_sum_corr_sq hm]
  simp
  ring

end Corr

/-! ### Kernels with three values -/

section Kernel

variable {m : ℕ}

/-- A function of two first letters with the value `x₁` at `(p, p)`, `x₂` when one letter is `p`,
`x₃` at two different letters, and `0` at two equal letters other than `p`. -/
noncomputable def kern (p : Fin m) (x₁ x₂ x₃ : ℝ) (a b : Fin m) : ℝ :=
  if a = b then (if a = p then x₁ else 0) else if a = p ∨ b = p then x₂ else x₃

theorem kern_expand (p : Fin m) (x₁ x₂ x₃ : ℝ) (a b : Fin m) :
    kern p x₁ x₂ x₃ a b = x₃ + (x₂ - x₃) * (if a = p then 1 else 0) +
      (x₂ - x₃) * (if b = p then 1 else 0) +
      (x₁ - 2 * x₂ + 2 * x₃) * ((if a = p then 1 else 0) * (if b = p then 1 else 0)) -
      x₃ * (if a = b then 1 else 0) := by
  unfold kern
  by_cases h1 : a = b <;> by_cases h2 : a = p <;> by_cases h3 : b = p <;>
    (simp_all; try ring)

/-- Against functions that sum to zero, a kernel has only two terms left. -/
theorem sum_kern (p : Fin m) (x₁ x₂ x₃ : ℝ) {f g : Fin m → ℝ} (hf : ∑ a, f a = 0)
    (hg : ∑ b, g b = 0) :
    ∑ a, ∑ b, f a * g b * kern p x₁ x₂ x₃ a b =
      (x₁ - 2 * x₂ + 2 * x₃) * (f p * g p) - x₃ * ∑ a, f a * g a := by
  have h : ∀ a, ∑ b, f a * g b * kern p x₁ x₂ x₃ a b =
      (x₂ - x₃) * g p * f a +
        (x₁ - 2 * x₂ + 2 * x₃) * g p * (f a * (if a = p then 1 else 0)) -
          x₃ * (f a * g a) := by
    intro a
    have e : ∀ b, f a * g b * kern p x₁ x₂ x₃ a b =
        f a * (x₃ + (x₂ - x₃) * (if a = p then 1 else 0)) * g b +
        f a * ((x₂ - x₃) + (x₁ - 2 * x₂ + 2 * x₃) * (if a = p then 1 else 0)) *
          (g b * (if b = p then 1 else 0)) -
        x₃ * f a * (g b * (if a = b then 1 else 0)) := by
      intro b; rw [kern_expand]; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hg]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hf]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The correlation of both players against one function of the two letters per round. -/
noncomputable def triSum (k₁ k₂ k₃ : Fin m → Fin m → ℝ) : ℝ :=
  ∑ a, ∑ a', (∑ b, ∑ b', (∑ c, ∑ c', corr a b c * corr a' b' c' * k₃ c c') * k₂ b b') * k₁ a a'

/-- The cubic form of the gain, scaled. -/
noncomputable def gainForm (m : ℕ) (g₁ g₂ g₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  y₁ * y₂ * y₃ * (((m : ℝ) - 1) * m ^ 3 / (m - 2)) -
    (g₁ * y₂ * y₃ + y₁ * g₂ * y₃ + y₁ * y₂ * g₃) * (((m : ℝ) - 1) * m ^ 2 / (m - 2)) +
    (g₁ * g₂ * y₃ + g₁ * y₂ * g₃ + y₁ * g₂ * g₃) * (m * (m - 1)) -
    g₁ * g₂ * g₃ * ((m : ℝ) - 1) ^ 2

theorem triSum_kern (hm : 3 ≤ m) (p : Fin m) (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ) :
    triSum (kern p x₁ x₂ x₃) (kern p y₁ y₂ y₃) (kern p z₁ z₂ z₃) =
      -gainForm m (x₁ - 2 * x₂ + 2 * x₃) (y₁ - 2 * y₂ + 2 * y₃) (z₁ - 2 * z₂ + 2 * z₃)
        x₃ y₃ z₃ := by
  set gx := x₁ - 2 * x₂ + 2 * x₃ with hgx
  set gy := y₁ - 2 * y₂ + 2 * y₃ with hgy
  set gz := z₁ - 2 * z₂ + 2 * z₃ with hgz
  -- the last round
  have h3 : ∀ a a' b b', ∑ c, ∑ c', corr a b c * corr a' b' c' * kern p z₁ z₂ z₃ c c' =
      gz * (corr a b p * corr a' b' p) - z₃ * ∑ c, corr a b c * corr a' b' c := fun a a' b b' =>
    sum_kern p z₁ z₂ z₃ (sum_corr hm a b) (sum_corr hm a' b')
  -- the second round
  have h2 : ∀ a a', ∑ b, ∑ b',
      (gz * (corr a b p * corr a' b' p) - z₃ * ∑ c, corr a b c * corr a' b' c) *
        kern p y₁ y₂ y₃ b b' =
      gz * (gy * (corr a p p * corr a' p p) - y₃ * ∑ b, corr a b p * corr a' b p) -
        z₃ * ∑ c, (gy * (corr a p c * corr a' p c) - y₃ * ∑ b, corr a b c * corr a' b c) := by
    intro a a'
    have e : ∀ b b', (gz * (corr a b p * corr a' b' p) -
        z₃ * ∑ c, corr a b c * corr a' b' c) * kern p y₁ y₂ y₃ b b' =
        gz * (corr a b p * corr a' b' p * kern p y₁ y₂ y₃ b b') -
          z₃ * ∑ c, corr a b c * corr a' b' c * kern p y₁ y₂ y₃ b b' := by
      intro b b'; rw [← Finset.sum_mul]; ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_kern p y₁ y₂ y₃ (sum_corr_mid hm a p) (sum_corr_mid hm a' p)]
    congr 2
    have e2 : ∑ b, ∑ b', ∑ c, corr a b c * corr a' b' c * kern p y₁ y₂ y₃ b b' =
        ∑ c, ∑ b, ∑ b', corr a b c * corr a' b' c * kern p y₁ y₂ y₃ b b' := by
      rw [Finset.sum_comm]
      simp_rw [fun b' => Finset.sum_comm (s := univ) (t := univ)
        (f := fun b c => corr a b c * corr a' b' c * kern p y₁ y₂ y₃ b b')]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [e2, Finset.sum_congr rfl fun c _ =>
      sum_kern p y₁ y₂ y₃ (sum_corr_mid hm a c) (sum_corr_mid hm a' c), ← hgy,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- the first round, for one pair of the two other letters
  have h1 : ∀ b c, ∑ a, ∑ a', corr a b c * corr a' b c * kern p x₁ x₂ x₃ a a' =
      gx * corr p b c ^ 2 - x₃ * ∑ a, corr a b c ^ 2 := by
    intro b c
    rw [sum_kern p x₁ x₂ x₃ (sum_corr_first hm b c) (sum_corr_first hm b c), ← hgx]
    simp only [sq]
  unfold triSum
  simp_rw [h3, h2]
  have e : ∀ a a', (gz * (gy * (corr a p p * corr a' p p) - y₃ * ∑ b, corr a b p * corr a' b p) -
        z₃ * ∑ c, (gy * (corr a p c * corr a' p c) - y₃ * ∑ b, corr a b c * corr a' b c)) *
        kern p x₁ x₂ x₃ a a' =
      gz * gy * (corr a p p * corr a' p p * kern p x₁ x₂ x₃ a a') -
        gz * y₃ * ∑ b, corr a b p * corr a' b p * kern p x₁ x₂ x₃ a a' -
        z₃ * gy * ∑ c, corr a p c * corr a' p c * kern p x₁ x₂ x₃ a a' +
        z₃ * y₃ * ∑ c, ∑ b, corr a b c * corr a' b c * kern p x₁ x₂ x₃ a a' := by
    intro a a'
    simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∀ F : Fin m → Fin m → Fin m → ℝ, ∑ a, ∑ a', ∑ b, F a a' b =
      ∑ b, ∑ a, ∑ a', F a a' b := by
    intro F
    rw [Finset.sum_comm]
    simp_rw [fun a' => Finset.sum_comm (s := univ) (t := univ) (f := fun a b => F a a' b)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have t1 : ∑ a, ∑ a', ∑ b, corr a b p * corr a' b p * kern p x₁ x₂ x₃ a a' =
      gx * ∑ b, corr p b p ^ 2 - x₃ * ∑ b, ∑ a, corr a b p ^ 2 := by
    rw [s1 fun a a' b => corr a b p * corr a' b p * kern p x₁ x₂ x₃ a a',
      Finset.sum_congr rfl fun b _ => h1 b p, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have t2 : ∑ a, ∑ a', ∑ c, corr a p c * corr a' p c * kern p x₁ x₂ x₃ a a' =
      gx * ∑ c, corr p p c ^ 2 - x₃ * ∑ c, ∑ a, corr a p c ^ 2 := by
    rw [s1 fun a a' c => corr a p c * corr a' p c * kern p x₁ x₂ x₃ a a',
      Finset.sum_congr rfl fun c _ => h1 p c, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have t3 : ∑ a, ∑ a', ∑ c, ∑ b, corr a b c * corr a' b c * kern p x₁ x₂ x₃ a a' =
      gx * ∑ c, ∑ b, corr p b c ^ 2 - x₃ * ∑ c : Fin m, ∑ b, ∑ a, corr a b c ^ 2 := by
    rw [s1 fun a a' c => ∑ b, corr a b c * corr a' b c * kern p x₁ x₂ x₃ a a', Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [s1 fun a a' b => corr a b c * corr a' b c * kern p x₁ x₂ x₃ a a',
      Finset.sum_congr rfl fun b _ => h1 b c, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [t1, t2, t3, h1]
  -- the norms
  have n0 : corr p p p ^ 2 = ((m : ℝ) - 1) ^ 2 := by rw [corr_self]
  have n1 : ∑ c, corr p p c ^ 2 = (m : ℝ) * (m - 1) := by rw [sum_corr_sq hm, ite_eq_left rfl]
  have n1b : ∑ b, corr p b p ^ 2 = (m : ℝ) * (m - 1) := by
    simp_rw [fun b => corr_swap p b p]; exact n1
  have n1a : ∑ a, corr a p p ^ 2 = (m : ℝ) * (m - 1) := by
    simp_rw [fun a => corr_rot a p p]; exact n1b
  have n2 := sum_sum_corr_sq hm p
  have n2a : ∑ c, ∑ b, corr p b c ^ 2 = ((m : ℝ) - 1) * m ^ 2 / (m - 2) := by
    rw [Finset.sum_comm]; exact n2
  have n2b : ∑ b, ∑ a, corr a b p ^ 2 = ((m : ℝ) - 1) * m ^ 2 / (m - 2) := by
    rw [← n2]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [corr_swap a b p, corr_rot a p b, corr_swap p a b]
  have n2c : ∑ c, ∑ a, corr a p c ^ 2 = ((m : ℝ) - 1) * m ^ 2 / (m - 2) := by
    rw [← n2]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [corr_rot a p c, corr_swap p a c]
  have n3 : ∑ c : Fin m, ∑ b, ∑ a, corr a b c ^ 2 = ((m : ℝ) - 1) * m ^ 3 / (m - 2) := by
    rw [← sum_sum_sum_corr_sq hm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [corr_swap a b c, corr_rot a c b, corr_swap c a b]
  rw [n0, n1, n1a, n1b, n2a, n2b, n2c, n3]
  unfold gainForm
  ring

/-- **The sign of the gain**: for `n ≥ 5` the cubic form is positive when every `g` lies between
`0` and `2 y`. -/
theorem gainForm_ge (hm : 4 ≤ m) {g₁ g₂ g₃ y₁ y₂ y₃ : ℝ} (h1 : 0 ≤ g₁) (h1' : g₁ ≤ 2 * y₁)
    (h2 : 0 ≤ g₂) (h2' : g₂ ≤ 2 * y₂) (h3 : 0 ≤ g₃) (h3' : g₃ ≤ 2 * y₃) :
    y₁ * y₂ * y₃ * (((m : ℝ) - 1) * ((m : ℝ) ^ 3 - 2 * m ^ 2 - 16) / (m - 2)) ≤
      gainForm m g₁ g₂ g₃ y₁ y₂ y₃ := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have a1 : 0 ≤ 2 * y₁ - g₁ := by linarith
  have a2 : 0 ≤ 2 * y₂ - g₂ := by linarith
  have a3 : 0 ≤ 2 * y₃ - g₃ := by linarith
  have key : gainForm m g₁ g₂ g₃ y₁ y₂ y₃ -
      y₁ * y₂ * y₃ * (((m : ℝ) - 1) * ((m : ℝ) ^ 3 - 2 * m ^ 2 - 16) / (m - 2)) =
      ((m : ℝ) - 1) / (8 * (m - 2)) *
        ((2 * y₁ - g₁) * (2 * y₂ - g₂) * (2 * y₃ - g₃) * (2 * m ^ 2 + 16) +
        (g₁ * (2 * y₂ - g₂) * (2 * y₃ - g₃) + (2 * y₁ - g₁) * g₂ * (2 * y₃ - g₃) +
          (2 * y₁ - g₁) * (2 * y₂ - g₂) * g₃) * 16 +
        (g₁ * g₂ * (2 * y₃ - g₃) + g₁ * (2 * y₂ - g₂) * g₃ + (2 * y₁ - g₁) * g₂ * g₃) *
          (2 * m ^ 2 - 8 * m + 16)) := by
    unfold gainForm
    field_simp
    ring
  have hq : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2 - 8 * m + 16 := by nlinarith
  have hpos : 0 ≤ ((m : ℝ) - 1) / (8 * (m - 2)) := by
    apply div_nonneg <;> linarith
  have := mul_nonneg hpos (show 0 ≤
        ((2 * y₁ - g₁) * (2 * y₂ - g₂) * (2 * y₃ - g₃) * (2 * (m : ℝ) ^ 2 + 16) +
        (g₁ * (2 * y₂ - g₂) * (2 * y₃ - g₃) + (2 * y₁ - g₁) * g₂ * (2 * y₃ - g₃) +
          (2 * y₁ - g₁) * (2 * y₂ - g₂) * g₃) * 16 +
        (g₁ * g₂ * (2 * y₃ - g₃) + g₁ * (2 * y₂ - g₂) * g₃ + (2 * y₁ - g₁) * g₂ * g₃) *
          (2 * m ^ 2 - 8 * m + 16)) by positivity)
  linarith

end Kernel

/-! ### Two tours with given first letters -/

section Start

variable {m : ℕ} [NeZero m]

/-- The tour `τ` with its first location exchanged for `a`.  When `τ` is uniform, this is a uniform
tour among those that start at `a`. -/
def startAt (a : Fin m) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  Equiv.swap (τ 0) a * τ

theorem startAt_zero (a : Fin m) (τ : Equiv.Perm (Fin m)) : startAt a τ 0 = a := by
  simp [startAt]

theorem startAt_mul (σ : Equiv.Perm (Fin m)) (a : Fin m) (τ : Equiv.Perm (Fin m)) :
    startAt (σ a) (σ * τ) = σ * startAt a τ := by
  unfold startAt
  rw [Equiv.Perm.mul_apply, ← mul_assoc, ← mul_assoc, Equiv.mul_swap_eq_swap_mul]

/-- A uniform first letter and a uniform tour from it make a uniform tour. -/
theorem expect_startAt (f : Equiv.Perm (Fin m) → ℝ) :
    𝔼 a : Fin m, 𝔼 τ, f (startAt a τ) = 𝔼 τ, f τ := by
  have h : ∀ a : Fin m, 𝔼 τ, f (startAt a τ) =
      m * 𝔼 τ : Equiv.Perm (Fin m), (if τ 0 = a then f τ else 0) := by
    intro a
    have e1 : ∀ τ : Equiv.Perm (Fin m), f (startAt a τ) =
        ∑ c : Fin m, if (Equiv.swap c a * τ) 0 = a then f (Equiv.swap c a * τ) else 0 := by
      intro τ
      have : ∀ c : Fin m, (Equiv.swap c a * τ) 0 = a ↔ τ 0 = c := by
        intro c
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      simp_rw [this]
      simp [startAt]
    simp_rw [e1]
    rw [Finset.expect_sum_comm]
    have e3 : ∀ c : Fin m, 𝔼 τ : Equiv.Perm (Fin m), (if (Equiv.swap c a * τ) 0 = a then
        f (Equiv.swap c a * τ) else 0) = 𝔼 τ : Equiv.Perm (Fin m), if τ 0 = a then f τ else 0 :=
      fun c => Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap c a)) _ _ fun τ => rfl
    rw [Finset.sum_congr rfl fun c _ => e3 c]
    simp
  simp_rw [h]
  rw [← Finset.mul_expect, Finset.expect_comm]
  have e2 : ∀ τ : Equiv.Perm (Fin m), 𝔼 a : Fin m, (if τ 0 = a then f τ else 0) = f τ / m := by
    intro τ
    rw [Fintype.expect_eq_sum_div_card]; simp
  simp_rw [e2, div_eq_mul_inv]
  rw [← Finset.expect_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

/-- The tours `e` and `e'` do not meet in `s` steps; at the location `p` they never meet (it is the
home of the other player). -/
def TourMiss (p : Fin m) (s : ℕ) (e e' : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, (i : ℕ) < s → e i = e' i → e i = p

instance (p : Fin m) (s : ℕ) (e e' : Equiv.Perm (Fin m)) : Decidable (TourMiss p s e e') := by
  unfold TourMiss; infer_instance

/-- The probability that uniform tours from `a` and from `c` do not meet in `s` steps. -/
noncomputable def startMiss (p : Fin m) (s : ℕ) (a c : Fin m) : ℝ :=
  𝔼 τ, 𝔼 τ', ind (TourMiss p s (startAt a τ) (startAt c τ'))

theorem startMiss_nonneg (p : Fin m) (s : ℕ) (a c : Fin m) : 0 ≤ startMiss p s a c :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ind_nonneg _

theorem startMiss_perm (σ : Equiv.Perm (Fin m)) (p : Fin m) (s : ℕ) (a c : Fin m) :
    startMiss (σ p) s (σ a) (σ c) = startMiss p s a c := by
  symm
  refine Fintype.expect_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  refine Fintype.expect_equiv (Equiv.mulLeft σ) _ _ fun τ' => ?_
  simp only [Equiv.coe_mulLeft, startAt_mul, TourMiss, Equiv.Perm.mul_apply, σ.injective.eq_iff]

theorem startMiss_symm (p : Fin m) (s : ℕ) (a c : Fin m) :
    startMiss p s a c = startMiss p s c a := by
  unfold startMiss
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun τ _ => Finset.expect_congr rfl fun τ' _ => ?_
  congr 1
  refine propext (forall_congr' fun i => forall_congr' fun _ => ?_)
  constructor
  · intro h e; rw [e]; exact h e.symm
  · intro h e; rw [e]; exact h e.symm

/-- **Starting at the home of the other player makes a meeting more likely.** -/
theorem startMiss_mono {p : Fin m} (s : ℕ) {a c : Fin m} (hac : a ≠ c) :
    startMiss p s a p ≤ startMiss p s a c := by
  have h : startMiss p s a c = 𝔼 τ, 𝔼 τ',
      ind (TourMiss p s (startAt a τ) (Equiv.swap p c * startAt p τ')) := by
    refine Finset.expect_congr rfl fun τ _ => ?_
    symm
    refine Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap p c)) _ _ fun τ' => ?_
    rw [Equiv.coe_mulLeft, ← startAt_mul, Equiv.swap_apply_left]
  rw [h]
  refine Finset.expect_le_expect fun τ _ => Finset.expect_le_expect fun τ' _ => ind_mono ?_
  intro hm i hi he
  rw [Equiv.Perm.mul_apply] at he
  by_cases h1 : startAt p τ' i = p
  · have i0 : i = 0 := (startAt p τ').injective (h1.trans (startAt_zero p τ').symm)
    rw [h1, Equiv.swap_apply_left, i0, startAt_zero] at he
    exact absurd he hac
  · by_cases h2 : startAt p τ' i = c
    · rw [he, h2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at he
      exact hm i hi he

theorem startMiss_same {p : Fin m} {s : ℕ} (hs : 0 < s) {a : Fin m} (ha : a ≠ p) :
    startMiss p s a a = 0 := by
  unfold startMiss
  refine Finset.expect_eq_zero fun τ _ => Finset.expect_eq_zero fun τ' _ => ind_false fun h => ha ?_
  have := h 0 (by simpa using hs) (by rw [startAt_zero, startAt_zero])
  rwa [startAt_zero] at this

theorem startMiss_zero (p a c : Fin m) : startMiss p 0 a c = 1 := by
  unfold startMiss
  simp [TourMiss, ind_true]

theorem startMiss_one {p a c : Fin m} (hac : a ≠ c) : startMiss p 1 a c = 1 := by
  unfold startMiss
  have : ∀ τ τ', TourMiss p 1 (startAt a τ) (startAt c τ') := by
    intro τ τ' i hi he
    have i0 : i = 0 := Fin.ext (by simpa using hi)
    rw [i0, startAt_zero, startAt_zero] at he
    exact absurd he hac
  simp [ind_true (this _ _)]

theorem startMiss_one_self (p : Fin m) : startMiss p 1 p p = 1 := by
  unfold startMiss
  have : ∀ τ τ', TourMiss p 1 (startAt p τ) (startAt p τ') := by
    intro τ τ' i hi _
    have i0 : i = 0 := Fin.ext (by simpa using hi)
    rw [i0, startAt_zero]
  simp [ind_true (this _ _)]

/-- **The probability of not meeting takes three values.** -/
theorem startMiss_eq_kern {p c d : Fin m} (hc : c ≠ p) (hd : d ≠ p) (hcd : c ≠ d) {s : ℕ}
    (hs : 0 < s) (a b : Fin m) :
    startMiss p s a b =
      kern p (startMiss p s p p) (startMiss p s p c) (startMiss p s c d) a b := by
  have key : ∀ x, x ≠ p → startMiss p s p x = startMiss p s p c := by
    intro x hx
    have := startMiss_perm (Equiv.swap c x) p s p c
    rwa [Equiv.swap_apply_of_ne_of_ne hc.symm hx.symm, Equiv.swap_apply_left] at this
  unfold kern
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = p
    · simp [h2]
    · simp [h2, startMiss_same hs h2]
  · rw [ite_eq_right h1]
    by_cases h2 : a = p
    · subst h2
      simpa using key b (Ne.symm h1)
    · by_cases h3 : b = p
      · subst h3
        rw [startMiss_symm]
        simpa using key a h1
      · rw [ite_eq_right (by tauto)]
        have e1 := startMiss_perm (Equiv.swap c a) p s c d
        rw [Equiv.swap_apply_of_ne_of_ne hc.symm (Ne.symm h2), Equiv.swap_apply_left] at e1
        set d' := Equiv.swap c a d with hd'
        have hda : d' ≠ a := by
          rw [hd']; intro h
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
          exact hcd h.symm
        have hdp : d' ≠ p := by
          rw [hd']; intro h
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hc.symm (Ne.symm h2)] at h
          exact hd h
        have e2 := startMiss_perm (Equiv.swap d' b) p s a d'
        rw [Equiv.swap_apply_of_ne_of_ne hdp.symm (Ne.symm h3),
          Equiv.swap_apply_of_ne_of_ne hda.symm h1, Equiv.swap_apply_left] at e2
        rw [e2, e1]

/-! ### A lower bound -/

/-- A later position of a tour from `c` is uniform over the other locations. -/
theorem expect_startAt_eq {c l : Fin m} (hl : l ≠ c) {j : Fin m} (hj : j ≠ 0) :
    𝔼 τ, ind (startAt c τ j = l) = 1 / ((m : ℝ) - 1) := by
  have h1 : ∀ l', l' ≠ c → 𝔼 τ, ind (startAt c τ j = l') = 𝔼 τ, ind (startAt c τ j = l) := by
    intro l' hl'
    refine Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap l' l)) _ _ fun τ => ?_
    have := startAt_mul (Equiv.swap l' l) c τ
    rw [Equiv.swap_apply_of_ne_of_ne hl'.symm hl.symm] at this
    rw [Equiv.coe_mulLeft, this, Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]
  have h2 : ∑ l' ∈ univ.erase c, 𝔼 τ, ind (startAt c τ j = l') = 1 := by
    rw [← Finset.expect_sum_comm]
    rw [Finset.expect_congr rfl (g := fun _ => (1 : ℝ)), Fintype.expect_const]
    intro τ _
    have hne : startAt c τ j ≠ c := fun h =>
      hj ((startAt c τ).injective (h.trans (startAt_zero c τ).symm))
    rw [Finset.sum_eq_single (startAt c τ j)]
    · exact ind_true rfl
    · intro b _ hb; exact ind_false (Ne.symm hb)
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h
  rw [Finset.sum_congr rfl fun l' hl' => h1 l' (Finset.ne_of_mem_erase hl'), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)), Nat.cast_one] at h2
  exact eq_one_div_of_mul_eq_one_right h2

/-- Tours from two different locations, none the home of the other player, miss each other with
probability at least `2 / (n - 2)`. -/
theorem two_div_le_startMiss {p c d : Fin m} (hc : c ≠ p) (hd : d ≠ p) (hcd : c ≠ d)
    (hm : 3 ≤ m) (s : ℕ) : 2 / ((m : ℝ) - 1) ≤ startMiss p s c d := by
  have m1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set S : Finset (Fin m) := ((univ.erase p).erase c).erase d with hS
  have hcard : (S.card : ℝ) = (m : ℝ) - 3 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hd, hcd.symm]),
      Finset.card_erase_of_mem (by simp [hc]), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  have h1 : ∀ τ τ', 1 - ∑ l ∈ S, ind (startAt c τ ((startAt d τ').symm l) = l) ≤
      ind (TourMiss p s (startAt c τ) (startAt d τ')) := by
    intro τ τ'
    by_cases h : TourMiss p s (startAt c τ) (startAt d τ')
    · rw [ind_true h]
      have : 0 ≤ ∑ l ∈ S, ind (startAt c τ ((startAt d τ').symm l) = l) :=
        Finset.sum_nonneg fun _ _ => ind_nonneg _
      linarith
    · rw [ind_false h]
      unfold TourMiss at h
      push Not at h
      obtain ⟨i, _, he, hp⟩ := h
      have hmem : startAt c τ i ∈ S := by
        rw [hS, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, hp, Finset.mem_univ _⟩
        · intro h
          have i0 : i = 0 := (startAt d τ').injective
            ((he.symm.trans h).trans (startAt_zero d τ').symm)
          rw [i0, startAt_zero] at h
          exact hcd h
        · intro h
          have i0 : i = 0 := (startAt c τ).injective (h.trans (startAt_zero c τ).symm)
          rw [h, i0, startAt_zero] at he
          exact hcd he
      have := Finset.single_le_sum
        (f := fun l => ind (startAt c τ ((startAt d τ').symm l) = l))
        (fun l _ => ind_nonneg _) hmem
      rw [ind_true (by rw [he, Equiv.symm_apply_apply, he])] at this
      linarith
  have h2 : 𝔼 τ', 𝔼 τ, (1 - ∑ l ∈ S, ind (startAt c τ ((startAt d τ').symm l) = l)) =
      2 / ((m : ℝ) - 1) := by
    have : ∀ τ' : Equiv.Perm (Fin m),
        𝔼 τ, (1 - ∑ l ∈ S, ind (startAt c τ ((startAt d τ').symm l) = l)) =
          2 / ((m : ℝ) - 1) := by
      intro τ'
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm,
        Finset.sum_congr rfl (g := fun _ => 1 / ((m : ℝ) - 1))]
      · rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp; ring
      · intro l hl
        rw [hS, Finset.mem_erase, Finset.mem_erase] at hl
        refine expect_startAt_eq hl.2.1 fun h => hl.1 ?_
        rw [Equiv.symm_apply_eq, startAt_zero] at h
        exact h
    simp_rw [this]
    exact Fintype.expect_const _
  rw [← h2, startMiss, Finset.expect_comm]
  exact Finset.expect_le_expect fun τ _ => Finset.expect_le_expect fun τ' _ => h1 τ τ'

theorem startMiss_le_one (p : Fin m) (s : ℕ) (a c : Fin m) : startMiss p s a c ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => ind_le_one _

end Start

/-! ### Four locations -/

theorem startMiss_eq_card {m : ℕ} [NeZero m] (p : Fin m) (s : ℕ) (a c : Fin m) :
    startMiss p s a c = ((univ.filter fun q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
      TourMiss p s (startAt a q.1) (startAt c q.2)).card : ℝ) / (m.factorial : ℝ) ^ 2 := by
  unfold startMiss
  rw [← Finset.expect_product' univ univ fun τ τ' =>
    ind (TourMiss p s (startAt a τ) (startAt c τ')), Finset.expect_eq_sum_div_card,
    Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_filter]
  push_cast
  rw [sq, Finset.univ_product_univ]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : TourMiss p s (startAt a q.1) (startAt c q.2)
  · rw [ind_true h, ite_eq_left h]
  · rw [ind_false h, ite_eq_right h]

theorem startMiss_three_zero :
    startMiss (0 : Fin 3) 2 0 0 = 1 / 2 ∧ startMiss (0 : Fin 3) 2 0 1 = 3 / 4 ∧
    startMiss (0 : Fin 3) 3 0 0 = 1 / 2 ∧ startMiss (0 : Fin 3) 3 0 1 = 1 / 2 := by
  have h1 : (univ.filter fun q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      TourMiss 0 2 (startAt 0 q.1) (startAt 0 q.2)).card = 18 := by decide +kernel
  have h2 : (univ.filter fun q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      TourMiss 0 2 (startAt 0 q.1) (startAt 1 q.2)).card = 27 := by decide +kernel
  have h3 : (univ.filter fun q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      TourMiss 0 3 (startAt 0 q.1) (startAt 0 q.2)).card = 18 := by decide +kernel
  have h4 : (univ.filter fun q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      TourMiss 0 3 (startAt 0 q.1) (startAt 1 q.2)).card = 18 := by decide +kernel
  simp only [startMiss_eq_card, h1, h2, h3, h4, Nat.factorial]
  norm_num

/-- The values for `n = 4`, for any home `p` of the other player and any `c ≠ p`. -/
theorem startMiss_three {p c : Fin 3} (hc : c ≠ p) :
    startMiss p 2 p p = 1 / 2 ∧ startMiss p 2 p c = 3 / 4 ∧
    startMiss p 3 p p = 1 / 2 ∧ startMiss p 3 p c = 1 / 2 := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = p ∧ σ 1 = c := by
    revert p c; decide
  have := startMiss_three_zero
  rw [← startMiss_perm σ, ← startMiss_perm σ 0 2 0 1, ← startMiss_perm σ 0 3 0 0,
    ← startMiss_perm σ 0 3 0 1, h0, h1] at this
  exact this

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
