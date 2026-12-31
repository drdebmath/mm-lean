module

public import MobilityMatters.Techniques.Excursions.Ends
public import MobilityMatters.Techniques.Search.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Paired excursions on the star of `m` rays, and growth bounds

Robots that make excursions from the junction of the star of `m` rays with the ends `E` (see
`Techniques/Excursions/Ends.lean`): during excursion `j`, robot `i` goes out on ray
`(2j + i) mod m` to the depth `ePos E t` and back (`basePt`). This walk has unit speed
(`basePt_lip`), and any `⌈m/2⌉` consecutive excursions of two robots visit every ray
(`kVisit_spec`). The file also holds elementary growth bounds (`M^n` against `M^n log² M` and
`N^n log² N log log N`) used to put doubly exponential ratios in the survey's O-form.

The declarations were moved verbatim from `Survey/MovingTargetSearch/RaysTwo.lean` (hub task 4675);
only the names of three star-distance lemmas, used in three proofs (`basePt_at`, `dist_rayPoint_le`,
`basePt_lip`), now point to `Techniques/Search/Star.lean`. The doubly exponential ends `aSeq` and
`exEnd` were moved verbatim from `Survey/MovingTargetSearch/Strategies.lean` and `RaysTwo.lean`
(hub task 4699). Nothing here reads a model, a goal or a claim.

| Item | Lean | Status |
|---|---|---|
| common walk of robot `i` on `m` rays | `basePt`, `basePt_at` | DEFINED / PROVED |
| distance through the junction | `dist_rayPoint_le` | PROVED |
| the walk has unit speed | `basePt_lip` | PROVED |
| every ray within `⌈m/2⌉` excursions | `kVisit`, `kVisit_spec` | DEFINED / PROVED |
| `a_k = 2^(2^k)` and its growth | `aSeq`, `aSeq_succ`, `aSeq_add`, `two_le_aSeq`, `aSeq_mono`, `aSeq_strictMono`, `exists_aSeq_ge`, `aSeq_find_le`, `aSeq_visit_le` | DEFINED / PROVED |
| the ends `c (a_k - 2)` | `exEnd`, `exEnd_zero`, `exEnd_mono`, `exEnd_strictMono`, `exEnd_unbounded` | DEFINED / PROVED |
| growth bounds | `two_rpow_half`, `pow_le_log_bound`, `exp_exp_le`, `log_loglog_ge`, `pow_le_loglog_bound` | PROVED |
-/

namespace MobilityMatters.Techniques.Excursions

open MobilityMatters.Assemble.Search (rayPoint)
open MobilityMatters.Techniques.Search.Star (rayPoint_zero dist_rayPoint_same dist_rayPoint_zero)

section ends

variable {E : ℕ → ℝ}

/-- The common walk of robot `i` on the star of `m` rays: during excursion `j`, on ray
`(2j + i) mod m` at the depth `ePos`. -/
noncomputable def basePt (m : ℕ) (E : ℕ → ℝ) (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rayPoint m ((2 * exIdx E t + i) % m) (ePos E t)

/-- At each end `E j` the common walk is at the junction `0`, on every ray assignment. -/
lemma basePt_at (m : ℕ) (E : ℕ → ℝ) (i j : ℕ) : basePt m E i (E j) = 0 := by
  rw [basePt, ePos_at, rayPoint_zero]

/-- Two points on any rays of the star of `m` rays, at signed depths `a` and `b`, are at distance at most `|a| + |b|` (the path through the junction). -/
lemma dist_rayPoint_le (m r r' : ℕ) (a b : ℝ) :
    dist (rayPoint m r a) (rayPoint m r' b) ≤ |a| + |b| := by
  have := dist_triangle (rayPoint m r a) 0 (rayPoint m r' b)
  rw [dist_rayPoint_zero, dist_comm 0, dist_rayPoint_zero] at this
  exact this

/-- The common walk has unit speed: for `E 0 = 0`, `E` strictly monotone and unbounded, and `0 ≤ s ≤ t`, the points `basePt m E i s` and `basePt m E i t` are at distance at most `t - s`. Same excursion: depth is 1-Lipschitz; different excursions: the walk returns through the junction. -/
lemma basePt_lip (m : ℕ) (hE0 : E 0 = 0) (hE : StrictMono E) (hunb : ∀ t, ∃ j, t < E (j + 1))
    (i : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (basePt m E i s) (basePt m E i t) ≤ t - s := by
  have hmono := exIdx_mono hE0 hE hunb hs hst
  rcases eq_or_lt_of_le hmono with h | h
  · rw [basePt, basePt, h, dist_rayPoint_same, abs_sub_comm]
    exact (ePos_lip E s t).trans (le_of_eq (abs_of_nonneg (by linarith)))
  · have hs' := exIdx_spec hE0 hunb hs
    have ht' := exIdx_spec hE0 hunb (hs.trans hst)
    have hle := hE.monotone (show exIdx E s + 1 ≤ exIdx E t by omega)
    have e1 := ePos_le E s (exIdx E s + 1)
    have e2 := ePos_le E t (exIdx E t)
    rw [abs_of_nonpos (by linarith)] at e1
    rw [abs_of_nonneg (by linarith)] at e2
    refine (dist_rayPoint_le _ _ _ _ _).trans ?_
    rw [abs_of_nonneg (ePos_nonneg E s), abs_of_nonneg (ePos_nonneg E t)]
    linarith

end ends

/-! ## Every ray within `⌈m/2⌉` excursions -/

/-- The first excursion from `k₀` on which a robot visits ray `r`. -/
def kVisit (m r k₀ : ℕ) : ℕ := k₀ + ((r + m - (2 * k₀) % m) % m) / 2

/-- For `0 < m` and a ray `r < m`, `kVisit m r k₀` is at least `k₀`, satisfies `kVisit m r k₀ + 1 ≤ k₀ + ⌈m/2⌉`, and one of the two robots `i` has `(2 * kVisit m r k₀ + i) % m = r` (it is on ray `r` in that excursion). -/
lemma kVisit_spec {m r : ℕ} (hm : 0 < m) (hr : r < m) (k₀ : ℕ) :
    k₀ ≤ kVisit m r k₀ ∧ kVisit m r k₀ + 1 ≤ k₀ + (m + 1) / 2 ∧
      ∃ i : Fin 2, (2 * kVisit m r k₀ + (i : ℕ)) % m = r := by
  set y := (2 * k₀) % m with hy
  set x := (r + m - y) % m with hx
  have hylt : y < m := Nat.mod_lt _ hm
  have hxlt : x < m := Nat.mod_lt _ hm
  refine ⟨Nat.le_add_right _ _, show k₀ + x / 2 + 1 ≤ k₀ + (m + 1) / 2 by omega, ⟨x % 2, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  show (2 * (k₀ + x / 2) + x % 2) % m = r
  have e1 : 2 * (k₀ + x / 2) + x % 2 = 2 * k₀ + x := by omega
  have e2 : Nat.ModEq m (2 * k₀ + x) (y + (r + m - y)) :=
    Nat.ModEq.add (Nat.mod_modEq (2 * k₀) m).symm (Nat.mod_modEq (r + m - y) m)
  have e3 : y + (r + m - y) = r + m := by omega
  rw [e1, e2, e3, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-! ## The doubly exponential ends

`a_k = 2^(2^k)` (`aSeq`, so `a_{k+1} = a_k²`) and the ends `c (a_k - 2)` of excursions in the unit
`c` (`exEnd`). Moved verbatim from `Survey/MovingTargetSearch/Strategies.lean` and
`Survey/MovingTargetSearch/RaysTwo.lean` (hub task 4699), which re-export the names. -/

/-- `a_k = 2^(2^k)`. -/
noncomputable def aSeq (k : ℕ) : ℝ := 2 ^ (2 ^ k)

/-- `a_{k+1} = a_k ^ 2`. -/
lemma aSeq_succ (k : ℕ) : aSeq (k + 1) = aSeq k ^ 2 := by
  unfold aSeq; rw [pow_succ, pow_mul]

/-- Every `a_k` is at least `2`. -/
lemma two_le_aSeq (k : ℕ) : 2 ≤ aSeq k := by
  unfold aSeq
  exact le_self_pow₀ (by norm_num) (by positivity)

/-- `a_k` is monotone in `k`: `j ≤ k` gives `a_j ≤ a_k`. -/
lemma aSeq_mono {j k : ℕ} (h : j ≤ k) : aSeq j ≤ aSeq k := by
  unfold aSeq
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-- The sequence `a_k` is unbounded: every real `x` is at most some `a_k`. -/
lemma exists_aSeq_ge (x : ℝ) : ∃ k, x ≤ aSeq k := by
  refine ⟨⌈x⌉₊, ?_⟩
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) < 2 ^ (⌈x⌉₊) := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ (⌈x⌉₊) ≤ aSeq ⌈x⌉₊ := by
    unfold aSeq
    exact pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le
  linarith [Nat.le_ceil x]

/-- The first `k` with `x ≤ a_k` has `a_k ≤ x²` (when `x ≥ 2`). -/
lemma aSeq_find_le (x : ℝ) (hx : 2 ≤ x) : aSeq (Nat.find (exists_aSeq_ge x)) ≤ x ^ 2 := by
  rcases Nat.eq_zero_or_pos (Nat.find (exists_aSeq_ge x)) with h | h
  · rw [h, show aSeq 0 = 2 by norm_num [aSeq]]; nlinarith
  · have hlt := Nat.find_min (exists_aSeq_ge x)
      (show Nat.find (exists_aSeq_ge x) - 1 < Nat.find (exists_aSeq_ge x) by omega)
    push Not at hlt
    have he : Nat.find (exists_aSeq_ge x) = (Nat.find (exists_aSeq_ge x) - 1) + 1 := by omega
    rw [he, aSeq_succ]
    have := two_le_aSeq (Nat.find (exists_aSeq_ge x) - 1)
    nlinarith

/-- The ends of the excursions, in the unit `c`. -/
noncomputable def exEnd (c : ℝ) (k : ℕ) : ℝ := c * (aSeq k - 2)

/-- The first end is `0`: `exEnd c 0 = 0` (since `a_0 = 2`). -/
lemma exEnd_zero (c : ℝ) : exEnd c 0 = 0 := by norm_num [exEnd, aSeq]

/-- For `c ≥ 0` the ends `exEnd c k` are monotone in `k`. -/
lemma exEnd_mono {c : ℝ} (hc : 0 ≤ c) {j k : ℕ} (h : j ≤ k) : exEnd c j ≤ exEnd c k :=
  mul_le_mul_of_nonneg_left (by linarith [aSeq_mono h]) hc

/-- `a_{k+n} = a_k ^ (2 ^ n)`. -/
lemma aSeq_add (k n : ℕ) : aSeq (k + n) = aSeq k ^ (2 ^ n) := by
  unfold aSeq; rw [pow_add, pow_mul]

/-- `a_k` is strictly increasing in `k`. -/
lemma aSeq_strictMono : StrictMono aSeq :=
  strictMono_nat_of_lt_succ (fun j => by rw [aSeq_succ]; nlinarith [two_le_aSeq j])

/-- For `c > 0` the ends `exEnd c` are strictly increasing. -/
lemma exEnd_strictMono {c : ℝ} (hc : 0 < c) : StrictMono (exEnd c) :=
  fun _ _ h => mul_lt_mul_of_pos_left (by linarith [aSeq_strictMono h]) hc

/-- For `c > 0` and every time `t`, some end `exEnd c (j + 1)` exceeds `t`. -/
lemma exEnd_unbounded {c : ℝ} (hc : 0 < c) (t : ℝ) : ∃ j, t < exEnd c (j + 1) := by
  obtain ⟨j, hj⟩ := exists_aSeq_ge (t / c + 3)
  refine ⟨j, ?_⟩
  have h1 := aSeq_mono (Nat.le_succ j)
  have h2 : c * (t / c) = t := by field_simp
  unfold exEnd
  nlinarith

/-- `a_{K+1} ≤ x^(2^(⌈m/2⌉+1))` when `K + 1 ≤ k₀ + ⌈m/2⌉` and `a_{k₀}` is the first `a_k ≥ x`. -/
lemma aSeq_visit_le {x : ℝ} (hx : 2 ≤ x) {K H : ℕ}
    (hK : K + 1 ≤ Nat.find (exists_aSeq_ge x) + H) :
    aSeq (K + 1) ≤ x ^ (2 ^ (H + 1)) := by
  have h1 : aSeq (K + 1) ≤ aSeq (Nat.find (exists_aSeq_ge x) + H) := aSeq_mono hK
  rw [aSeq_add (Nat.find (exists_aSeq_ge x)) H] at h1
  have h2 := aSeq_find_le x hx
  have h3 : aSeq (Nat.find (exists_aSeq_ge x)) ^ (2 ^ H) ≤ (x ^ 2) ^ (2 ^ H) :=
    pow_le_pow_left₀ (by linarith [two_le_aSeq (Nat.find (exists_aSeq_ge x))]) h2 _
  rw [← pow_mul, show 2 * 2 ^ H = 2 ^ (H + 1) by ring] at h3
  linarith

/-- `(2:ℝ)^(x/2)` for `x/2` a natural number. -/
lemma two_rpow_half {x : ℝ} {n : ℕ} (h : x / 2 = n) : (2 : ℝ) ^ (x / 2) = ((2 ^ n : ℕ) : ℝ) := by
  rw [h, Real.rpow_natCast]; push_cast; ring

/-- For `M ≥ 1`: `M ^ n ≤ 3 ^ n * max 1 (M ^ n * log M ^ 2)`. Small `M ≤ 3` is bounded by `3^n`; for larger `M`, `log M ≥ 1`. -/
lemma pow_le_log_bound (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    M ^ n ≤ 3 ^ n * max 1 (M ^ n * Real.log M ^ 2) := by
  have hmax := le_max_right 1 (M ^ n * Real.log M ^ 2)
  have hone := le_max_left 1 (M ^ n * Real.log M ^ 2)
  have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  by_cases h : M ≤ 3
  · have : M ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by linarith) h n
    nlinarith
  · push Not at h
    have hl : 1 ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have hl2 : 1 ≤ Real.log M ^ 2 := by nlinarith
    have hp := pow_pos (by linarith : (0 : ℝ) < M) n
    have : M ^ n ≤ M ^ n * Real.log M ^ 2 := by nlinarith
    nlinarith

/-- `exp (exp 1) ≤ 27`, from `exp 1 < 3`. -/
lemma exp_exp_le : Real.exp (Real.exp 1) ≤ 27 := by
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.2 he1
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
    _ = 27 := by norm_num

/-- For `N > 27`: `log N ≥ 1` and `log log N ≥ 1`. -/
lemma log_loglog_ge {N : ℝ} (h : 27 < N) : 1 ≤ Real.log N ∧ 1 ≤ Real.log (Real.log N) := by
  have hl : Real.exp 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_exp_le]
  have hl1 : 1 ≤ Real.log N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hl
  exact ⟨hl1, by rw [Real.le_log_iff_exp_le (by linarith)]; exact hl⟩

/-- For `N ≥ 1`: `N ^ n ≤ 27 ^ n * max 1 (N ^ n * log N ^ 2 * log (log N))`. Small `N ≤ 27` is bounded by `27^n`; for larger `N`, `log N ≥ 1` and `log log N ≥ 1`. -/
lemma pow_le_loglog_bound (n : ℕ) {N : ℝ} (hN : 1 ≤ N) :
    N ^ n ≤ 27 ^ n * max 1 (N ^ n * Real.log N ^ 2 * Real.log (Real.log N)) := by
  have hmax := le_max_right 1 (N ^ n * Real.log N ^ 2 * Real.log (Real.log N))
  have hone := le_max_left 1 (N ^ n * Real.log N ^ 2 * Real.log (Real.log N))
  have h3 : (1 : ℝ) ≤ 27 ^ n := one_le_pow₀ (by norm_num)
  by_cases h : N ≤ 27
  · have : N ^ n ≤ 27 ^ n := pow_le_pow_left₀ (by linarith) h n
    nlinarith
  · push Not at h
    obtain ⟨hl, hll⟩ := log_loglog_ge h
    have hl2 : 1 ≤ Real.log N ^ 2 := by nlinarith
    have hp := pow_pos (by linarith : (0 : ℝ) < N) n
    have h1 : N ^ n ≤ N ^ n * Real.log N ^ 2 := by nlinarith
    have h2 : N ^ n * Real.log N ^ 2 ≤ N ^ n * Real.log N ^ 2 * Real.log (Real.log N) := by
      have : 0 ≤ N ^ n * Real.log N ^ 2 := by positivity
      nlinarith
    nlinarith

end MobilityMatters.Techniques.Excursions
