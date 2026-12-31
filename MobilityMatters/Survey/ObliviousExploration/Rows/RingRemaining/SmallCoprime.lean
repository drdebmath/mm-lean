module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! Part C of hub task 905: the least admissible coprime team is `O(log n)`.

Route: Mathlib's Chebyshev bound `Chebyshev.theta_ge` gives `2^x ≤ (x#)^3` for `x ≥ 2560000`. If every
prime `17 ≤ p ≤ X` divided `n`, then `X# ∣ 16# * n < 2^32 * 2^(log2 n + 1)`, impossible for
`X = 2560000 * (log2 n + 1)`. So some prime `p` in that range is coprime to `n`; when `n ≤ X + 1` the team
`k = n - 1` works instead.

| Declaration | Status | `#print axioms` |
|---|---|---|
| `two_pow_le_primorial_cube` | PROVED | propext, Classical.choice, Quot.sound |
| `two_pow_le_primorial` | PROVED | propext, Classical.choice, Quot.sound |
| `small_coprime_team` (C = 2560000, N = 18) | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining

open Real in
/-- Chebyshev-type lower bound from Mathlib's `Chebyshev.theta_ge`: `2^x ≤ (x#)^3` for `x ≥ 2560000`. -/
theorem two_pow_le_primorial_cube (x : ℕ) (hx : 2560000 ≤ x) : 2 ^ x ≤ (primorial x) ^ 3 := by
  have hP : (0 : ℝ) < (primorial x : ℝ) := by exact_mod_cast primorial_pos x
  have H := Chebyshev.theta_ge x
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at H
  have hx0 : (2560000 : ℝ) ≤ x := by exact_mod_cast hx
  set s := √(x : ℝ) with hsdef
  set t := √s with htdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs : s ^ 2 = x := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = s := Real.sq_sqrt hs0
  have hxt : (x : ℝ) = t ^ 4 := by rw [← hs, ← ht]; ring
  have ht20 : 40 ≤ t := by
    by_contra h
    push Not at h
    have : s < 1600 := by nlinarith
    have : (x : ℝ) < 2560000 := by nlinarith
    linarith
  have hlogx : log (x : ℝ) = 4 * log t := by
    rw [hxt, Real.log_pow]; push_cast; ring
  have hlogt : log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog1 : log ((x : ℝ) + 1) ≤ log 2 + log x := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  have hl2' : log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  have h1 : s * log (x : ℝ) ≤ 4 * t ^ 3 := by
    rw [hlogx, ← ht]
    nlinarith [mul_le_mul_of_nonneg_left hlogt (sq_nonneg t)]
  have h2 : 1 / 2 * t ^ 4 ≤ (x : ℝ) * log 2 := by
    rw [hxt]; nlinarith [mul_le_mul_of_nonneg_left hl2 (pow_nonneg ht0 4)]
  have h3 : (x : ℝ) * log 2 ≤ 3 * log (primorial x : ℝ) := by
    have h4 : 0 ≤ t ^ 3 * (t - 40) := mul_nonneg (pow_nonneg ht0 3) (by linarith)
    nlinarith
  have h5 : ((2 ^ x : ℕ) : ℝ) ≤ ((primorial x ^ 3 : ℕ) : ℝ) := by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith
  exact_mod_cast h5

/-- `2^(m+32) ≤ (2560000 m)#` for every `m ≥ 1`. -/
theorem two_pow_le_primorial (m : ℕ) (hm : 1 ≤ m) : 2 ^ (m + 32) ≤ primorial (2560000 * m) := by
  have h := two_pow_le_primorial_cube (2560000 * m) (by omega)
  have h' : (2 ^ (m + 32)) ^ 3 ≤ (primorial (2560000 * m)) ^ 3 := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h'

/-- Every large `n` has a coprime team size `17 ≤ k < n` of size `O(log n)` (the arithmetic half of
[Flocchini2013Ring] Theorem 4.1(1), p.20). -/
theorem small_coprime_team : ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ k : ℕ, 17 ≤ k ∧ k < n ∧ Nat.Coprime n k ∧ k ≤ C * Nat.log2 n + C := by
  refine ⟨2560000, 18, fun n hn => ?_⟩
  set L := Nat.log2 n
  by_cases h : n ≤ 2560000 * L + 2560000 + 1
  · exact ⟨n - 1, by omega, by omega, (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right n),
      by omega⟩
  · push Not at h
    have hlt : n < 2 ^ (L + 1) := Nat.lt_log2_self
    obtain ⟨p, hp, h17, hpX, hnd⟩ : ∃ p, p.Prime ∧ 17 ≤ p ∧ p ≤ 2560000 * L + 2560000 ∧ ¬ p ∣ n := by
      by_contra hcon
      push Not at hcon
      have hdvd : primorial (2560000 * (L + 1)) ∣ primorial 16 * n := by
        rw [primorial_eq_prod_primesLE]
        apply Finset.prod_primes_dvd
        · intro a ha
          exact (Nat.prime_of_mem_primesLE ha).prime
        · intro a ha
          have hap := Nat.prime_of_mem_primesLE ha
          have hale := Nat.le_of_mem_primesLE ha
          by_cases h16 : a ≤ 16
          · exact dvd_mul_of_dvd_left (hap.dvd_primorial_iff.2 h16) n
          · exact dvd_mul_of_dvd_right (hcon a hap (by omega) (by linarith)) _
      have hle := Nat.le_of_dvd (Nat.mul_pos (primorial_pos 16) (by omega)) hdvd
      have hb := two_pow_le_primorial (L + 1) (by omega)
      have h16 : primorial 16 ≤ 2 ^ 32 := by
        have := primorial_le_four_pow 16
        norm_num at this ⊢; omega
      have : primorial 16 * n < 2 ^ 32 * 2 ^ (L + 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right n h16) (Nat.mul_lt_mul_of_pos_left hlt (by positivity))
      rw [← pow_add, Nat.add_comm 32 (L + 1)] at this
      omega
    exact ⟨p, h17, by omega, (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)), hpX⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining
