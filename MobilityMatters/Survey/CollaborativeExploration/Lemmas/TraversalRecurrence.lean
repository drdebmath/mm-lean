module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The recurrence of the traversal lower bound (piece Q3)

Hub task #7528. Source: Bubeck, Coester, Rabani, arXiv 2211.05753v2, Sec. 3.1-3.6 (pp. 8-11), adapted: whole-number
edges, `m = ⌈8C⌉` copies, and an elementary bound for `E|S_m|` (the papers use a central limit estimate).

| Source | Lean | status |
|---|---|---|
| `E|d + S_j|`, `S_j` a sum of `j` fair signs, by its recursion | `eabs` | definition |
| `0 ≤ E|d + S_j| ≤ |d| + j` | `eabs_nonneg`, `eabs_le` | PROVED |
| second and fourth moment bound (own) | `eabs_ge` | PROVED |
| `8u² ≤ m → 8u/5 ≤ E|S_m|`, slightly weaker than `E|S_m| ≥ √(m/3)` | `eabs_zero_ge` | PROVED |
| one level raises `C` by at least `√C / 60` | `gain` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- `eabs j d` is the mean of `|d + S_j|`, where `S_j` is a sum of `j` fair signs. -/
noncomputable def eabs : ℕ → ℝ → ℝ
  | 0, d => |d|
  | j + 1, d => (eabs j (d + 1) + eabs j (d - 1)) / 2

theorem eabs_zero (d : ℝ) : eabs 0 d = |d| := rfl

theorem eabs_succ (j : ℕ) (d : ℝ) : eabs (j + 1) d = (eabs j (d + 1) + eabs j (d - 1)) / 2 := rfl

theorem eabs_nonneg (j : ℕ) (d : ℝ) : 0 ≤ eabs j d := by
  induction j generalizing d with
  | zero => exact abs_nonneg d
  | succ j ih => rw [eabs_succ]; linarith [ih (d + 1), ih (d - 1)]

theorem eabs_le (j : ℕ) (d : ℝ) : eabs j d ≤ |d| + j := by
  induction j generalizing d with
  | zero => rw [eabs_zero, Nat.cast_zero, add_zero]
  | succ j ih =>
    have h1 : |d + 1| ≤ |d| + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le d], by linarith [le_abs_self d]⟩
    have h2 : |d - 1| ≤ |d| + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le d], by linarith [le_abs_self d]⟩
    rw [eabs_succ]
    push_cast
    linarith [ih (d + 1), ih (d - 1)]

/-- Lower bound by the second and fourth moments, from `2y ≥ 3cy² - c³y⁴` for `y ≥ 0`. -/
theorem eabs_ge (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (d : ℝ) :
    (3 * c * (d ^ 2 + j) - c ^ 3 * (d ^ 4 + 6 * j * d ^ 2 + 3 * (j : ℝ) ^ 2 - 2 * j)) / 2 ≤ eabs j d := by
  induction j generalizing d with
  | zero =>
    have key : 0 ≤ |d| * ((c * |d| - 1) ^ 2 * (c * |d| + 2)) := by positivity
    have h2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
    have h4 : d ^ 4 = |d| ^ 4 := by
      calc d ^ 4 = (d ^ 2) ^ 2 := by ring
        _ = (|d| ^ 2) ^ 2 := by rw [h2]
        _ = |d| ^ 4 := by ring
    rw [eabs_zero, h2, h4, Nat.cast_zero]
    nlinarith [key]
  | succ j ih =>
    rw [eabs_succ]
    push_cast
    linarith [ih (d + 1), ih (d - 1)]

/-- A slightly weaker form of `E|S_m| ≥ √(m/3)`, without the root: `8u² ≤ m` gives `8u/5 ≤ E|S_m|`. -/
theorem eabs_zero_ge (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (hu : 8 * u ^ 2 ≤ m) : 8 / 5 * u ≤ eabs m 0 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < 3 * m := by linarith
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 ≤ c ∧ 3 * c ^ 2 * m = 1 := by
    refine ⟨√(1 / (3 * m)), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h1 := eabs_ge c hc m 0
  have h3 : 0 ≤ c ^ 3 * m := by positivity
  have h4 : c ^ 3 * (3 * (m : ℝ) ^ 2) = c * m := by
    calc c ^ 3 * (3 * (m : ℝ) ^ 2) = (3 * c ^ 2 * m) * (c * m) := by ring
      _ = c * m := by rw [hc2, one_mul]
  have h5 : c * m ≤ eabs m 0 := by nlinarith [h1, h3, h4]
  have h6 : c * m * (c * m) * 3 = m := by
    calc c * m * (c * m) * 3 = (3 * c ^ 2 * m) * m := by ring
      _ = m := by rw [hc2, one_mul]
  refine le_trans ?_ h5
  by_contra hlt
  have h7 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ c * m) (not_le.1 hlt)
  nlinarith [h7, h6, hu, sq_nonneg u]

/-- **One level of the recurrence**: with `m = ⌈8C⌉` and the branch edge `⌈C⌉ · D`, the constant grows by at
least `√C / 60`. -/
theorem gain (C : ℝ) (hC : 1 ≤ C) : ∃ m k : ℕ, 1 ≤ m ∧ C ≤ m ∧ 1 ≤ k ∧ C ≤ k ∧
    C + √C / 60 ≤ C * m * (3 * m + eabs m 0 / 2) / (k + 3 * m * m) := by
  have hm1 : 8 * C ≤ (⌈8 * C⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈8 * C⌉₊ : ℝ) < 8 * C + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈8 * C⌉₊ = m at hm1 hm2
  generalize ⌈C⌉₊ = k at hk1 hk2
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hk : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  refine ⟨m, k, hm, by linarith, hk, hk1, ?_⟩
  have hu2 : √C ^ 2 = C := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ √C := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hC
  have hh : 8 / 5 * √C ≤ eabs m 0 := eabs_zero_ge m hm _ (by rw [hu2]; exact hm1)
  generalize √C = u at hu2 hu1 hh
  generalize eabs m 0 = h at hh
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (1 : ℝ) ≤ k := by linarith
  have hCm : 0 ≤ C * m := mul_nonneg (by linarith) hm0
  have hum : 0 ≤ u * m := mul_nonneg (by linarith) hm0
  have a1 : C * k ≤ C * (m / 4) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : C * m * 1 ≤ C * m * u := mul_le_mul_of_nonneg_left hu1 hCm
  have b1 : u * k ≤ u * (m / 4) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b2 : u * m * 1 ≤ u * m * C := mul_le_mul_of_nonneg_left hC hum
  have c1 : u * m * m ≤ u * m * (9 * C) := mul_le_mul_of_nonneg_left (by linarith) hum
  have d1 : C * m * (8 / 5 * u) ≤ C * m * h := mul_le_mul_of_nonneg_left hh hCm
  have p : 0 ≤ C * m * u := mul_nonneg hCm (by linarith)
  have hpos : (0 : ℝ) < k + 3 * m * m := by nlinarith [mul_nonneg hm0 hm0]
  rw [le_div_iff₀ hpos]
  linarith [a1, a2, b1, b2, c1, d1, p]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
