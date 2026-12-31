module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: parameters of [Disser2020General] Thm 2.1 for `n < k log₂² n` and `k ≤ n log₂^κ n` (subtask of hub task 481)

The regime of large teams in the parameter choice of the proof of Thm 2.1 (p.10): `n < k log₂² n`
and `k ≤ n log₂^κ n` (the paper's `c = κ`).  The conditions are the size hypothesis of
`TreeGlobalReveal.reveal_adversary_K` (`TreeGlobal/RevealGeneral.lean`) and the round bound
`log₂ k (⌈n/k⌉ + L m) ≤ C max(1, log₂ log₂ k) L ⌊m(m-1)/2⌋ + C`; `C` and `N0` may depend on `κ`.

Suggested choice (any choice is fine; checked numerically for `κ ≤ 3`):
`m ≈ log₂ n / ((κ + 4) log₂ log₂ n)`, `L = ⌈n/(m k)⌉`, `r ≈ 2m + 2 k m² / n + 2`.  Then
`L k m² ≤ n m + k m² ≤ r n / 2`, `r ≤ log₂^(κ+3) n` so `r^m ≤ n^((κ+3)/(κ+4))` and
`2 L r^m ≤ r n / 2` for large `n`; `L m ≥ n/k`, `log₂ k ≤ (κ+1) log₂ n` and
`m log₂ log₂ k ≳ log₂ n / (κ + 4)`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

/-! ### Helpers (hub task 486)

| Source | Lean name | Status |
|---|---|---|
| [Disser2020General] Thm 2.1 proof p.10, parameter choice for `n < k log₂² n`, `k ≤ n log₂^κ n` (large teams) | `reveal_params_large` | PROVED (standard axioms only) |

Route, with `ℓ = log₂ n`, `g = log₂ ℓ`: `C = 128 (κ + 4)`, `N0 = 2^(2^(4κ+24))` (so `g ≥ 4κ + 24`
and `(4κ+24) g ≤ g² ≤ ℓ`); `m = ℓ / (2 (κ+4) g)`, `L = ⌈n/(m k)⌉`, `r = 4m + 4 ⌊k m²/n⌋ + 4`.
Then `L < ℓ²`, `4 L k m² ≤ 4(m n + k m²) ≤ r n`, `r ≤ ℓ^(κ+3) ≤ 2^((κ+4) g)` so
`r^(m-1) ≤ 2^(ℓ/2)` and `2 (1 + 2 L r^(m-1)) ≤ 2 + 4 ℓ² 2^(ℓ/2) ≤ 2^ℓ ≤ n` (`rpl_main_exp`);
`⌈n/k⌉ ≤ L m`, `log₂ k ≤ 2ℓ` (`rpl_A_le`), `g ≤ 2 max(1, log₂ log₂ k)` (`rpl_g_le`, from
`log₂ k ≥ ℓ - 2g - 2 ≥ ℓ/2`), `ℓ ≤ 8 (κ+4) max(1, log₂ log₂ k) m` and `m² ≤ 4 ⌊m(m-1)/2⌋`
(`rpl_round`).  The constants are not optimised.
-/

/-- `g² ≤ 2^g` for `g ≥ 4`. -/
lemma rpl_sq_le_two_pow (g : ℕ) (hg : 4 ≤ g) : g ^ 2 ≤ 2 ^ g := by
  induction g, hg using Nat.le_induction with
  | base => norm_num
  | succ g hg ih =>
    rw [pow_succ 2]
    have : (g + 1) ^ 2 ≤ 2 * g ^ 2 := by nlinarith
    omega

/-- `h⁴ ≤ 2^h` for `h ≥ 16`. -/
lemma rpl_pow4_le_two_pow (h : ℕ) (hh : 16 ≤ h) : h ^ 4 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ 2]
    have : (h + 1) ^ 4 ≤ 2 * h ^ 4 := by
      have h1 : (h + 1) ^ 4 = h^4 + 4*h^3 + 6*h^2 + 4*h + 1 := by ring
      have h2 : 4*h^3 + 6*h^2 + 4*h + 1 ≤ h ^ 4 := by
        have : 16 * h ^ 3 ≤ h ^ 4 := by
          calc 16 * h ^ 3 ≤ h * h ^ 3 := Nat.mul_le_mul_right _ hh
            _ = h ^ 4 := by ring
        have : 6 * h^2 ≤ h^3 := by nlinarith
        have : 4 * h + 1 ≤ h^3 := by nlinarith
        nlinarith
      omega
    omega

/-- `2 + 4 ℓ² 2^(ℓ/2) ≤ 2^ℓ` for `ℓ ≥ 64`. -/
lemma rpl_main_exp (l : ℕ) (hl : 64 ≤ l) : 2 + 4 * l ^ 2 * 2 ^ (l / 2) ≤ 2 ^ l := by
  set h := l / 2 with hh
  have hh32 : 32 ≤ h := by omega
  have hl2 : l ≤ 2 * h + 1 := by omega
  have h4 := rpl_pow4_le_two_pow h (by omega)
  have hX : 4 * l ^ 2 + 2 ≤ 2 ^ h := by
    have : l ^ 2 ≤ (2 * h + 1) ^ 2 := Nat.pow_le_pow_left hl2 2
    have : 4 * (2 * h + 1) ^ 2 + 2 ≤ h ^ 4 := by
      have e1 : 4 * (2 * h + 1) ^ 2 + 2 ≤ 40 * h ^ 2 := by nlinarith
      have e2 : 40 * h ^ 2 ≤ h ^ 4 := by
        have : 40 ≤ h ^ 2 := by nlinarith
        calc 40 * h ^ 2 ≤ h ^ 2 * h ^ 2 := Nat.mul_le_mul_right _ this
          _ = h ^ 4 := by ring
      omega
    omega
  have hsq : 2 ^ h * 2 ^ h ≤ 2 ^ l := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  nlinarith


/-- `m² ≤ 4 ⌊m(m-1)/2⌋` for `m ≥ 2`. -/
lemma rpl_sq_le_four_tri (m : ℕ) (hm : 2 ≤ m) : m * m ≤ 4 * (m * (m - 1) / 2) := by
  set q := m * (m - 1) / 2 with hq
  have h1 : m * (m - 1) < 2 * q + 2 := by omega
  have h2 : m * m = m * (m - 1) + m := by
    rw [Nat.mul_sub, mul_one]; have : m ≤ m * m := Nat.le_mul_self m; omega
  rcases Nat.lt_or_ge m 3 with h | h
  · have : m = 2 := by omega
    simp [hq, this]
  · nlinarith

/-- `log₂ k ≤ 2 ℓ` when `k ≤ n ℓ^κ`, `n < 2^(ℓ+1)`, `ℓ < 2^(g+1)` and `(g+1) κ + 1 ≤ ℓ`. -/
lemma rpl_A_le (n k l g κ : ℕ) (hk0 : k ≠ 0) (hhi : k ≤ n * l ^ κ) (hn : n < 2 ^ (l + 1))
    (hlg : l < 2 ^ (g + 1)) (hlin : (g + 1) * κ + 1 ≤ l) (hκ : 1 ≤ κ) :
    Nat.log2 k ≤ 2 * l := by
  have h1 : l ^ κ < 2 ^ ((g + 1) * κ) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hlg (by omega)
  have h3 : k < 2 ^ (l + 1 + (g + 1) * κ) := by
    rw [pow_add]
    calc k ≤ n * l ^ κ := hhi
      _ < 2 ^ (l + 1) * 2 ^ ((g + 1) * κ) := Nat.mul_lt_mul'' hn h1
  have h4 : Nat.log2 k < l + 1 + (g + 1) * κ := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_lt_of_lt_pow hk0 h3
  omega

/-- `g ≤ 2 max(1, log₂ log₂ k)` when `2^ℓ ≤ n < k ℓ²`, `2^g ≤ ℓ < 2^(g+1)` and `4g + 4 ≤ ℓ`. -/
lemma rpl_g_le (n k l g : ℕ) (hlo : n < k * l ^ 2) (h2l : 2 ^ l ≤ n) (hlg : l < 2 ^ (g + 1))
    (h2g : 2 ^ g ≤ l) (hlin : 4 * g + 4 ≤ l) (hg : 2 ≤ g) :
    g ≤ 2 * max 1 (Nat.log2 (Nat.log2 k)) := by
  have h1 : k < 2 ^ (Nat.log2 k + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : l ^ 2 < 2 ^ (2 * g + 2) := by
    have : 2 ^ (2 * g + 2) = (2 ^ (g + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [this]; exact Nat.pow_lt_pow_left hlg (by norm_num)
  have h3 : 2 ^ l < 2 ^ (Nat.log2 k + 1 + (2 * g + 2)) := by
    rw [pow_add]
    calc 2 ^ l ≤ n := h2l
      _ < k * l ^ 2 := hlo
      _ ≤ 2 ^ (Nat.log2 k + 1) * 2 ^ (2 * g + 2) := Nat.mul_le_mul h1.le h2.le
  have h4 : l < Nat.log2 k + 1 + (2 * g + 2) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
  have h5 : 2 ^ (g - 1) ≤ Nat.log2 k := by
    have : 2 * 2 ^ (g - 1) = 2 ^ g := by
      rw [← pow_succ']; congr 1; omega
    omega
  have h6 : g - 1 ≤ Nat.log2 (Nat.log2 k) := by
    rw [Nat.log2_eq_log_two (n := Nat.log2 k)]; exact Nat.le_log_of_pow_le (by norm_num) h5
  have h7 : Nat.log2 (Nat.log2 k) ≤ max 1 (Nat.log2 (Nat.log2 k)) := le_max_right _ _
  omega

/-- The final estimate of the round bound. -/
lemma rpl_round (A B L m l c κ : ℕ) (hA : A ≤ 2 * l) (hlB : l ≤ 8 * (κ + 4) * B * m)
    (hc : c ≤ L * m) (hq4 : m * m ≤ 4 * (m * (m - 1) / 2)) :
    A * (c + L * m) ≤ 128 * (κ + 4) * B * (L * (m * (m - 1) / 2)) + 128 * (κ + 4) := by
  calc A * (c + L * m) ≤ (2 * l) * (2 * (L * m)) := Nat.mul_le_mul hA (by omega)
    _ = 4 * (L * m) * l := by ring
    _ ≤ 4 * (L * m) * (8 * (κ + 4) * B * m) := Nat.mul_le_mul_left _ hlB
    _ = 32 * (κ + 4) * B * L * (m * m) := by ring
    _ ≤ 32 * (κ + 4) * B * L * (4 * (m * (m - 1) / 2)) := Nat.mul_le_mul_left _ hq4
    _ = 128 * (κ + 4) * B * (L * (m * (m - 1) / 2)) := by ring
    _ ≤ 128 * (κ + 4) * B * (L * (m * (m - 1) / 2)) + 128 * (κ + 4) := Nat.le_add_right _ _


/-- **Parameters for large teams** (proof of [Disser2020General] Thm 2.1, p.10): for
`n < k log₂² n` and `k ≤ n log₂^κ n`. -/
theorem reveal_params_large (κ : ℕ) (hκ : 1 ≤ κ) :
    ∃ C : ℕ, 0 < C ∧ ∃ N0 : ℕ, ∀ n k : ℕ, N0 ≤ n → n < k * (Nat.log2 n) ^ 2 →
      k ≤ n * (Nat.log2 n) ^ κ →
      ∃ L m r : ℕ, 1 ≤ L ∧ 2 ≤ m ∧ 2 ≤ r ∧
        r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n ∧
        Nat.log2 k * ((n + k - 1) / k + L * m) ≤
          C * max 1 (Nat.log2 (Nat.log2 k)) * (L * (m * (m - 1) / 2)) + C := by
  refine ⟨128 * (κ + 4), by positivity, 2 ^ (2 ^ (4 * κ + 24)),
    fun n k hn hlo hhi => ?_⟩
  set l := Nat.log2 n with hl
  set g := Nat.log2 l with hgdef
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 2 ^ (4 * κ + 24)); omega
  -- sizes of `l` and `g`
  have hlT : 2 ^ (4 * κ + 24) ≤ l := by
    rw [hl, Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hl0 : l ≠ 0 := by have := Nat.one_le_two_pow (n := 4 * κ + 24); omega
  have hgT : 4 * κ + 24 ≤ g := by
    rw [hgdef, Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) hlT
  have h2l : 2 ^ l ≤ n := by
    rw [hl, Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hn0
  have h2g : 2 ^ g ≤ l := by
    rw [hgdef, Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hl0
  have hlg : l < 2 ^ (g + 1) := by
    rw [hgdef, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hgsq : g * g ≤ l := by
    have := rpl_sq_le_two_pow g (by omega); rw [sq] at this; omega
  have hlin : (4 * κ + 24) * g ≤ l := (Nat.mul_le_mul_right _ hgT).trans hgsq
  have hl64 : 64 ≤ l := by
    have : 2 ^ 6 ≤ 2 ^ (4 * κ + 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hg1 : 1 ≤ g := by omega
  -- `k ≥ 1`
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hlo
    · exact h
  -- the depth `m`
  set w := 2 * (κ + 4) * g with hw
  have hwpos : 0 < w := by positivity
  set m := l / w with hm
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hwpos).mpr (by nlinarith)
  have hml : m ≤ l := Nat.div_le_self _ _
  have hmw : m * w ≤ l := Nat.div_mul_le_self _ _
  have hlw : l < w * (m + 1) := Nat.lt_mul_div_succ _ hwpos
  -- the width `L`
  set d := m * k with hd
  have hdpos : 0 < d := by positivity
  set L := (n + d - 1) / d with hL
  have hLd : n ≤ d * L := by
    have h1 := Nat.div_add_mod (n + d - 1) d
    have h2 := Nat.mod_lt (n + d - 1) hdpos
    rw [← hL] at h1; omega
  have hLd' : d * L < n + d := by
    have := Nat.div_mul_le_self (n + d - 1) d
    rw [← hL] at this; rw [mul_comm]; omega
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hLd; omega
    · exact h
  have hLl : L < l ^ 2 := by
    have h1 : k * (L * m) < k * (l ^ 2 + m) := by
      calc k * (L * m) = d * L := by rw [hd]; ring
        _ < n + d := hLd'
        _ < k * l ^ 2 + d := by omega
        _ = k * (l ^ 2 + m) := by rw [hd]; ring
    have h2 : L * m < l ^ 2 + m := Nat.lt_of_mul_lt_mul_left h1
    have h3 : L * 2 ≤ L * m := Nat.mul_le_mul_left _ hm2
    have h4 : l ≤ l ^ 2 := by nlinarith
    omega
  -- the branching `r`
  set r := 4 * m + 4 * (k * m ^ 2 / n) + 4 with hr
  have hr2 : 2 ≤ r := by omega
  have hrn : 4 * (L * k * m ^ 2) ≤ r * n := by
    have h1 : L * k * m ^ 2 < m * n + k * m ^ 2 := by
      have : m * (d * L) < m * (n + d) := Nat.mul_lt_mul_of_pos_left hLd' (by omega)
      calc L * k * m ^ 2 = m * (d * L) := by rw [hd]; ring
        _ < m * (n + d) := this
        _ = m * n + k * m ^ 2 := by rw [hd]; ring
    have h2 : k * m ^ 2 < k * m ^ 2 / n * n + n := Nat.lt_div_mul_add (by omega)
    have h3 : r * n = 4 * (m * n) + 4 * (k * m ^ 2 / n * n) + 4 * n := by rw [hr]; ring
    omega
  have hrl : r ≤ l ^ (κ + 3) := by
    have h1 : k * m ^ 2 / n ≤ l ^ κ * l ^ 2 := by
      apply Nat.div_le_of_le_mul
      calc k * m ^ 2 ≤ (n * l ^ κ) * l ^ 2 :=
            Nat.mul_le_mul hhi (Nat.pow_le_pow_left hml 2)
        _ = n * (l ^ κ * l ^ 2) := by ring
    have h2 : l ≤ l ^ (κ + 2) := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ (κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : l ^ κ * l ^ 2 = l ^ (κ + 2) := by rw [← pow_add]
    have h4 : l ^ (κ + 3) = l * l ^ (κ + 2) := by rw [pow_succ']
    have h5 : 12 * l ^ (κ + 2) ≤ l * l ^ (κ + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hr2pow : r ≤ 2 ^ ((κ + 4) * g) := by
    calc r ≤ l ^ (κ + 3) := hrl
      _ ≤ (2 ^ (g + 1)) ^ (κ + 3) := Nat.pow_le_pow_left hlg.le _
      _ = 2 ^ ((g + 1) * (κ + 3)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((κ + 4) * g) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hP : r ^ (m - 1) ≤ 2 ^ (l / 2) := by
    calc r ^ (m - 1) ≤ r ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 ^ ((κ + 4) * g)) ^ m := Nat.pow_le_pow_left hr2pow _
      _ = 2 ^ ((κ + 4) * g * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (l / 2) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 2 * ((κ + 4) * g * m) = m * w := by rw [hw]; ring
        omega
  have hsizeX : 2 * (1 + 2 * L * r ^ (m - 1)) ≤ n := by
    have h1 := rpl_main_exp l hl64
    have h2 : 2 * L * r ^ (m - 1) ≤ 2 * l ^ 2 * 2 ^ (l / 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hLl.le) hP
    have h3 : 4 * l ^ 2 * 2 ^ (l / 2) = 2 * (2 * l ^ 2 * 2 ^ (l / 2)) := by ring
    omega
  refine ⟨L, m, r, hL1, hm2, hr2, ?_, ?_⟩
  · have h1 : 2 * (r * (1 + 2 * L * r ^ (m - 1))) ≤ r * n := by
      calc 2 * (r * (1 + 2 * L * r ^ (m - 1))) = r * (2 * (1 + 2 * L * r ^ (m - 1))) := by ring
        _ ≤ r * n := Nat.mul_le_mul_left _ hsizeX
    omega
  · have hk0 : k ≠ 0 := by omega
    have hceil : (n + k - 1) / k ≤ L * m := by
      have : (n + k - 1) / k < L * m + 1 := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        have : d * L = L * m * k := by rw [hd]; ring
        rw [add_mul, one_mul]; omega
      omega
    have hn1 : n < 2 ^ (l + 1) := by
      rw [hl, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have e1 : (g + 1) * κ + 1 = g * κ + κ + 1 := by ring
    have e2 : (4 * κ + 24) * g = 4 * (g * κ) + 24 * g := by ring
    have e3 : κ ≤ g * κ := Nat.le_mul_of_pos_left _ hg1
    have hAup := rpl_A_le n k l g κ hk0 hhi hn1 hlg (by omega) hκ
    have hgB := rpl_g_le n k l g hlo h2l hlg h2g (by omega) (by omega)
    have hlB : l ≤ 8 * (κ + 4) * max 1 (Nat.log2 (Nat.log2 k)) * m := by
      have h1 : w * (m + 1) ≤ w * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      have h2 : w * (2 * m) ≤ 2 * (κ + 4) * (2 * max 1 (Nat.log2 (Nat.log2 k))) * (2 * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgB)
      have h3 : 2 * (κ + 4) * (2 * max 1 (Nat.log2 (Nat.log2 k))) * (2 * m)
          = 8 * (κ + 4) * max 1 (Nat.log2 (Nat.log2 k)) * m := by ring
      omega
    exact rpl_round _ _ _ _ _ _ _ hAup hlB hceil (rpl_sq_le_four_tri m hm2)

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal
