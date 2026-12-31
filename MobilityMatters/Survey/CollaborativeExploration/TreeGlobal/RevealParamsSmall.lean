module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: parameters of [Disser2020General] Thm 2.1 for `k log₂² n ≤ n` (subtask of hub task 481)

The regime of small teams in the parameter choice of the proof of Thm 2.1 (p.10).  The paper
reduces `k < √n` to [Dynia et al.]; here `m` is chosen from `k` instead, so one choice covers
every `k` with `k log₂² n ≤ n`.  The conditions are the size hypothesis of
`TreeGlobalReveal.reveal_adversary_K` (`TreeGlobal/RevealGeneral.lean`) and the round bound
`log₂ k (⌈n/k⌉ + L m) ≤ C max(1, log₂ log₂ k) L ⌊m(m-1)/2⌋ + C`.

Suggested choice (any choice is fine): `m` = the largest `m ≥ 2` with `m^m ≤ k` (or `m = 2`),
`r = m`, `L = (r n - r) / (2 r^m + k m²)`.  Then `r + L (2 r^m + k m²) ≤ r n`; `L ≥ 1` since
`m ≤ log₂ k`, `k m² ≤ k log₂² n ≤ n`; `L m(m-1)/2 ≳ n (m-1)/(3k)`, and
`log₂ k ≤ (m+1) log₂(m+1) ≲ m max(1, log₂ log₂ k)`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

/-! ### Helpers (hub task 485)

| Source | Lean name | Status |
|---|---|---|
| [Disser2020General] Thm 2.1 proof p.10, parameter choice for `k log₂² n ≤ n` (small teams, without [Dynia]) | `reveal_params_small` | PROVED (standard axioms only) |

Route: `m = rpsSmallM k` (the largest `m ≤ k` with `m^m ≤ k`, at least `2`), `r = m`,
`L = (m n - m) / (2 m^m + k m²)`, `C = 168`, `N0 = 64`.  Then `m ≤ log₂ n` (from `2^m ≤ m^m ≤ k ≤ n`),
so `k m² ≤ n`, the denominator is at most `3 k m²` and at most `m n - m`, whence `L ≥ 1`, the size
bound `m + L(2 m^m + k m²) ≤ m n`, `⌈n/k⌉ ≤ 3 m (L+1)` and `⌈n/k⌉ + L m ≤ 7 m L`.  From
`k < (m+1)^(m+1)`: `log₂ k < (m+1)(log₂(m+1)+1) ≤ 6 m max(1, log₂ log₂ k)` (`log₂(m+1) ≤ 2 max(1, log₂ log₂ k)`
because `m ≤ log₂ k` when `m ≥ 3`), and `m² ≤ 4 ⌊m(m-1)/2⌋`.
-/

/-- The team-size exponent: the largest `m ≤ k` with `m^m ≤ k`, at least `2`. -/
def rpsSmallM (k : ℕ) : ℕ := max 2 (Nat.findGreatest (fun m => m ^ m ≤ k) k)

lemma rpsSmallM_two_le (k : ℕ) : 2 ≤ rpsSmallM k := le_max_left _ _

/-- `m^m ≤ k` once `m ≥ 3`. -/
lemma rpsSmallM_pow_le (k : ℕ) (h : 3 ≤ rpsSmallM k) : rpsSmallM k ^ rpsSmallM k ≤ k := by
  unfold rpsSmallM at *
  have hg : 3 ≤ Nat.findGreatest (fun m => m ^ m ≤ k) k := by
    rcases le_total 2 (Nat.findGreatest (fun m => m ^ m ≤ k) k) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h; omega
  rw [max_eq_right (by omega)]
  have hne : Nat.findGreatest (fun m => m ^ m ≤ k) k ≠ 0 := by omega
  exact (Nat.findGreatest_eq_iff.mp rfl).2.1 hne

/-- `m^m ≤ 4 k`. -/
lemma rpsSmallM_pow_le' (k : ℕ) (hk : 1 ≤ k) : rpsSmallM k ^ rpsSmallM k ≤ 4 * k := by
  rcases Nat.lt_or_ge (rpsSmallM k) 3 with h | h
  · have : rpsSmallM k = 2 := le_antisymm (by omega) (rpsSmallM_two_le k)
    rw [this]; norm_num; omega
  · have := rpsSmallM_pow_le k h; omega

/-- `k < (m+1)^(m+1)`. -/
lemma rpsSmallM_lt (k : ℕ) : k < (rpsSmallM k + 1) ^ (rpsSmallM k + 1) := by
  by_cases hk : rpsSmallM k + 1 ≤ k
  · have hg : Nat.findGreatest (fun m => m ^ m ≤ k) k < rpsSmallM k + 1 := by
      unfold rpsSmallM; omega
    have := Nat.findGreatest_is_greatest hg hk
    simpa using this
  · have h1 : k < rpsSmallM k + 1 := by omega
    calc k < rpsSmallM k + 1 := h1
      _ = (rpsSmallM k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (rpsSmallM k + 1) ^ (rpsSmallM k + 1) := Nat.pow_le_pow_right (by omega) (by omega)


/-- `log₂ k < (m+1)(log₂(m+1)+1)`. -/
lemma log2_lt_rpsSmallM (k : ℕ) (hk : k ≠ 0) :
    Nat.log2 k < (rpsSmallM k + 1) * (Nat.log2 (rpsSmallM k + 1) + 1) := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  apply Nat.log_lt_of_lt_pow hk
  calc k < (rpsSmallM k + 1) ^ (rpsSmallM k + 1) := rpsSmallM_lt k
    _ ≤ (2 ^ (Nat.log 2 (rpsSmallM k + 1) + 1)) ^ (rpsSmallM k + 1) :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) _).le _
    _ = 2 ^ ((rpsSmallM k + 1) * (Nat.log 2 (rpsSmallM k + 1) + 1)) := by
        rw [← pow_mul, mul_comm]

/-- `log₂ k ≤ 6 m max(1, log₂ log₂ k)`. -/
lemma log2_le_rpsSmallM (k : ℕ) (hk : 1 ≤ k) :
    Nat.log2 k ≤ 6 * rpsSmallM k * max 1 (Nat.log2 (Nat.log2 k)) := by
  set m := rpsSmallM k with hmdef
  set A := Nat.log2 k
  set B := max 1 (Nat.log2 A)
  have hm2 : 2 ≤ m := rpsSmallM_two_le k
  have hB : 1 ≤ B := le_max_left _ _
  have hlt := log2_lt_rpsSmallM k (by omega)
  have hlm : Nat.log2 (m + 1) ≤ 2 * B := by
    rcases Nat.lt_or_ge m 3 with h | h
    · have : m = 2 := by omega
      have h3 : Nat.log2 3 = 1 := by decide
      rw [this, h3]; omega
    · -- 2^m ≤ m^m ≤ k, so m ≤ A and m + 1 ≤ 2 A
      have h1 : 2 ^ m ≤ k := (Nat.pow_le_pow_left hm2 m).trans (rpsSmallM_pow_le k h)
      have h2 : m ≤ A := by
        simp only [A, Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) h1
      have h3 : Nat.log2 (m + 1) ≤ Nat.log2 (2 * A) := by
        simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
      have h4 : Nat.log2 (2 * A) = Nat.log2 A + 1 := by
        simp only [Nat.log2_eq_log_two]
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have h5 : Nat.log2 A ≤ B := le_max_right _ _
      omega
  calc A ≤ (m + 1) * (Nat.log2 (m + 1) + 1) := hlt.le
    _ ≤ (m + 1) * (2 * B + B) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 6 * m * B := by nlinarith


/-- **Parameters for small teams** (proof of [Disser2020General] Thm 2.1, p.10, without
[Dynia]): for `k log₂² n ≤ n`. -/
theorem reveal_params_small :
    ∃ C : ℕ, 0 < C ∧ ∃ N0 : ℕ, ∀ n k : ℕ, N0 ≤ n → 1 ≤ k → k * (Nat.log2 n) ^ 2 ≤ n →
      ∃ L m r : ℕ, 1 ≤ L ∧ 2 ≤ m ∧ 2 ≤ r ∧
        r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n ∧
        Nat.log2 k * ((n + k - 1) / k + L * m) ≤
          C * max 1 (Nat.log2 (Nat.log2 k)) * (L * (m * (m - 1) / 2)) + C := by
  refine ⟨168, by norm_num, 64, fun n k hn hk hkn => ?_⟩
  set m := rpsSmallM k with hmdef
  have hm2 : 2 ≤ m := rpsSmallM_two_le k
  -- log₂ n ≥ 6 and m ≤ log₂ n
  have hl6 : 6 ≤ Nat.log2 n := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hkle : k ≤ n := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * Nat.log2 n ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ ≤ n := hkn
  have hk36 : 36 * k ≤ n := by
    calc 36 * k = k * 6 ^ 2 := by ring
      _ ≤ k * Nat.log2 n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl6 2)
      _ ≤ n := hkn
  have hmlog : m ≤ Nat.log2 n := by
    rcases Nat.lt_or_ge m 3 with h | h
    · omega
    · have h1 : 2 ^ m ≤ n :=
        ((Nat.pow_le_pow_left hm2 m).trans (rpsSmallM_pow_le k h)).trans hkle
      rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) h1
  have hkm : k * m ^ 2 ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmlog 2)).trans hkn
  have hmm : m ^ m ≤ 4 * k := rpsSmallM_pow_le' k hk
  set D := 2 * m ^ m + k * m ^ 2 with hD
  have hDpos : 0 < D := by positivity
  have hD3 : D ≤ 3 * k * m ^ 2 := by
    have : 4 ≤ m ^ 2 := by nlinarith
    nlinarith
  have hDle : D ≤ m * n - m := by
    have : 2 * n - 2 ≤ m * n - m := by
      have h1 : 2 * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right _ hm2
      rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at h1
      exact h1
    omega
  set L := (m * n - m) / D with hL
  have hL1 : 1 ≤ L := (Nat.le_div_iff_mul_le hDpos).mpr (by omega)
  have hpow : m * m ^ (m - 1) = m ^ m := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨L, m, m, hL1, hm2, hm2, ?_, ?_⟩
  · -- size
    have h1 : L * D ≤ m * n - m := Nat.div_mul_le_self _ _
    have h2 : m ≤ m * n := Nat.le_mul_of_pos_right _ (by omega)
    calc m * (1 + 2 * L * m ^ (m - 1)) + L * k * m ^ 2
        = m + L * D := by rw [hD]; rw [← hpow]; ring
      _ ≤ m * n := by omega
  · -- rounds
    set A := Nat.log2 k
    set B := max 1 (Nat.log2 A)
    set q := m * (m - 1) / 2 with hq
    have hA : A ≤ 6 * m * B := log2_le_rpsSmallM k hk
    -- n ≤ 3 k m (L + 1)
    have hn3 : n - 1 < 3 * k * m * (L + 1) := by
      have h1 : m * n - m < D * (L + 1) := Nat.lt_mul_div_succ _ hDpos
      have h2 : m * (n - 1) < m * (3 * k * m * (L + 1)) := by
        calc m * (n - 1) = m * n - m := by rw [Nat.mul_sub, mul_one]
          _ < D * (L + 1) := h1
          _ ≤ 3 * k * m ^ 2 * (L + 1) := Nat.mul_le_mul_right _ hD3
          _ = m * (3 * k * m * (L + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have hceil : (n + k - 1) / k ≤ 3 * m * (L + 1) := by
      have := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr
        (show n + k - 1 < (3 * m * (L + 1) + 1) * k by
          have : 3 * k * m * (L + 1) = 3 * m * (L + 1) * k := by ring
          rw [add_mul, one_mul]; omega)
      omega
    have hsum : (n + k - 1) / k + L * m ≤ 7 * (m * L) := by nlinarith
    have hq4 : m * m ≤ 4 * q := by
      have h1 : m * (m - 1) < 2 * q + 2 := by omega
      have h2 : m * m = m * (m - 1) + m := by
        rw [Nat.mul_sub, mul_one]; have : m ≤ m * m := Nat.le_mul_self m; omega
      rcases Nat.lt_or_ge m 3 with h | h
      · have : m = 2 := by omega
        simp [hq, this]
      · nlinarith
    calc A * ((n + k - 1) / k + L * m) ≤ A * (7 * (m * L)) := Nat.mul_le_mul_left _ hsum
      _ ≤ (6 * m * B) * (7 * (m * L)) := Nat.mul_le_mul_right _ hA
      _ = 42 * B * L * (m * m) := by ring
      _ ≤ 42 * B * L * (4 * q) := Nat.mul_le_mul_left _ hq4
      _ = 168 * B * (L * q) := by ring
      _ ≤ 168 * B * (L * q) + 168 := Nat.le_add_right _ _

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal
