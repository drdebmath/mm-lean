module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.Proofs
public import MobilityMatters.Formalization.Claims.LinearSearch.LineRandomized
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The SmartCow strategy of [Kao1996Randomized] on a finite grid of phases (11 Nov 2026)

One robot on a line, randomised: the expected competitive ratio `≤ 4.5912`
(`obligation_Kao1996Randomized_line_randomized_0`, exactly as generated).

**The strategy.**  Fix `c = 1.2785` (`r = e^c ≈ 3.5912`, the expansion of the source) and
`N = 10⁶`.  The robot tosses a fair side `σ = ±1` and a phase `ε = j/N` (`j < N`, uniform),
`2N` equally likely outcomes, and walks the zig-zag with turning points `A r^i`, `A = r^ε`, on
the sides `σ(−1)^i`.

**The expected time.**  For a target at distance `D ≥ 1`, let `q = e^{c/N}` (`q^N = r`) and
`M = ⌈N ln D / c⌉` (`D ≤ q^M < qD`).  For the phase `j` take the trip `i` with
`j + N i = N⌊M/N⌋ + j (+ N if j < M mod N)`, so that its turning point `q^{j+Ni} ≥ q^M ≥ D`:
the robot reaches the target in the trip `i` or `i + 1` -- one of the two sides `σ` each --
and the two times add up to `2(D + turn + start) ≤ 2D + 2·turn·(r+1)/(r−1)`.  The turning
points of the `N` phases are `q^n` for `n` running over the `N` integers from
`N⌊M/N⌋ + M mod N = M` on, summing to `q^M (r−1)/(q−1) ≤ qD(r−1)/(q−1)`.  So the expected time
is at most `D (1 + (r+1) q/(N(q−1))) ≤ D (1 + (r+1)(1/N + 1/c))`, and with `e^c ≤ 3.591249`
(Taylor) this is `≤ 4.591127 D`.
-/

namespace MobilityMatters.Survey.LinearSearch.SmartCow

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Specs
open Finset

/-! ## 1. The constants -/

/-- `c = ln r`. -/
noncomputable def cc : ℝ := 12785 / 10000

/-- The number of phases (irreducible: the proofs never compute with it). -/
irreducible_def NN : ℕ := 1000000

/-- The constant `cc` is positive. -/
theorem cc_pos : 0 < cc := by norm_num [cc]

/-- The number of phases `NN` (defined as `1000000`) is positive. -/
theorem NN_pos : 0 < NN := by rw [NN_def]; norm_num

/-- **`e^c ≤ 3.591249`**: `e ≤ 2.7182818286` and Taylor's bound for `e^{0.2785}`. -/
theorem exp_cc_le : Real.exp cc ≤ 3591249 / 1000000 := by
  have h1 : Real.exp cc = Real.exp 1 * Real.exp (2785 / 10000) := by
    rw [← Real.exp_add]; norm_num [cc]
  have h2 := Real.exp_bound' (x := 2785 / 10000) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  have h3 := Real.exp_one_lt_d9
  rw [h1]
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  nlinarith [Real.exp_pos (2785 / 10000), Real.exp_pos 1]

/-- **The claimed ratio** `1 + (r+1)(1/N + 1/c)` is at most `4.5912`. -/
theorem ratio_le : 1 + (Real.exp cc + 1) * (1 / (NN : ℝ) + 1 / cc) ≤ 45912 / 10000 := by
  have h := exp_cc_le
  have h0 : 0 < 1 / (NN : ℝ) + 1 / cc := by
    have := cc_pos; have : (0 : ℝ) < NN := by exact_mod_cast NN_pos
    positivity
  calc 1 + (Real.exp cc + 1) * (1 / (NN : ℝ) + 1 / cc)
      ≤ 1 + (3591249 / 1000000 + 1) * (1 / (NN : ℝ) + 1 / cc) := by
        gcongr
    _ ≤ 45912 / 10000 := by rw [NN_def]; norm_num [cc]

/-! ## 2. The zig-zag with turning points `A r^i` -/

section zig

variable (A r : ℝ)

/-- The turning point of trip `i`. -/
noncomputable def turn (i : ℕ) : ℝ := A * r ^ i

/-- The start of trip `i` (the robot is back at the origin). -/
noncomputable def tstart (i : ℕ) : ℝ := 2 * ∑ l ∈ range i, A * r ^ l

/-- Trip `0` starts at time `0`: `tstart A r 0` is `2` times the empty sum
over `range 0`. -/
theorem tstart_zero : tstart A r 0 = 0 := by simp [tstart]

/-- The start of trip `i + 1` is the start of trip `i` plus the length
`2 * turn A r i` of trip `i` (out to `turn A r i` and back). -/
theorem tstart_succ (i : ℕ) : tstart A r (i + 1) = tstart A r i + 2 * turn A r i := by
  simp [tstart, turn, sum_range_succ]; ring

variable {A r}

/-- With `0 < A` and `1 < r`, every turning point `turn A r i = A * r ^ i`
is positive. -/
theorem turn_pos (hA : 0 < A) (hr : 1 < r) (i : ℕ) : 0 < turn A r i := by
  unfold turn; have : 0 < r := by linarith
  positivity

/-- With `0 < A` and `1 < r`, turning points are nondecreasing:
`turn A r i ≤ turn A r (i + 1)`. -/
theorem turn_mono (hA : 0 < A) (hr : 1 < r) (i : ℕ) : turn A r i ≤ turn A r (i + 1) := by
  unfold turn
  rw [pow_succ]
  have h0 : 0 < r := by linarith
  have : 0 ≤ A * r ^ i := by positivity
  nlinarith

/-- With `0 < A` and `1 < r`, trip starts are monotone in the trip index:
if `i ≤ j` then `tstart A r i ≤ tstart A r j`. -/
theorem tstart_mono (hA : 0 < A) (hr : 1 < r) {i j : ℕ} (h : i ≤ j) :
    tstart A r i ≤ tstart A r j := by
  unfold tstart
  have : ∑ l ∈ range i, A * r ^ l ≤ ∑ l ∈ range j, A * r ^ l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun l _ _ => by
      have : 0 < r := by linarith
      positivity)
  linarith

/-- With `0 < A` and `1 < r`, trip starts are unbounded: for every time
`t` there is a trip `i` whose next trip starts after `t`. -/
theorem exists_trip (hA : 0 < A) (hr : 1 < r) (t : ℝ) : ∃ i, t < tstart A r (i + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / (2 * A)) hr
  refine ⟨n, ?_⟩
  rw [tstart_succ]
  have h0 : 0 ≤ tstart A r n := by
    have := tstart_mono hA hr (Nat.zero_le n); rwa [tstart_zero] at this
  have : t < 2 * (A * r ^ n) := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  unfold turn; linarith

open Classical in
/-- The trip of the time `t`. -/
noncomputable def tripIdx (A r t : ℝ) : ℕ :=
  if h : ∃ i, t < tstart A r (i + 1) then Nat.find h else 0

/-- With `0 < A` and `1 < r` and `0 ≤ t`, `tripIdx A r t` is the trip
containing `t`: `tstart A r (tripIdx A r t) ≤ t < tstart A r (tripIdx A r t + 1)`. -/
theorem tripIdx_spec (hA : 0 < A) (hr : 1 < r) {t : ℝ} (ht : 0 ≤ t) :
    tstart A r (tripIdx A r t) ≤ t ∧ t < tstart A r (tripIdx A r t + 1) := by
  classical
  have hex := exists_trip hA hr t
  have hdef : tripIdx A r t = Nat.find hex := by unfold tripIdx; simp [hex]
  rw [hdef]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, tstart_zero]; exact ht
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact le_of_not_gt hmin

/-- With `0 < A` and `1 < r` and `0 ≤ t`, if trip `i` contains `t`
(`tstart A r i ≤ t < tstart A r (i + 1)`) then `tripIdx A r t = i`. -/
theorem tripIdx_eq (hA : 0 < A) (hr : 1 < r) {t : ℝ} (ht : 0 ≤ t) {i : ℕ}
    (h1 : tstart A r i ≤ t) (h2 : t < tstart A r (i + 1)) : tripIdx A r t = i := by
  obtain ⟨hs1, hs2⟩ := tripIdx_spec hA hr ht
  rcases Nat.lt_trichotomy (tripIdx A r t) i with h | h | h
  · have := tstart_mono hA hr (show tripIdx A r t + 1 ≤ i by omega); linarith
  · exact h
  · have := tstart_mono hA hr (show i + 1 ≤ tripIdx A r t by omega); linarith

/-- The position at the time `t` (side `+` on even trips). -/
noncomputable def pos (A r t : ℝ) : ℝ :=
  (-1) ^ tripIdx A r t * (turn A r (tripIdx A r t) -
    |t - (tstart A r (tripIdx A r t) + turn A r (tripIdx A r t))|)

/-- The position on a trip, its end included. -/
theorem pos_on (hA : 0 < A) (hr : 1 < r) {t : ℝ} {i : ℕ} (h1 : tstart A r i ≤ t)
    (h2 : t ≤ tstart A r (i + 1)) :
    pos A r t = (-1) ^ i * (turn A r i - |t - (tstart A r i + turn A r i)|) := by
  have ht : 0 ≤ t := by
    have := tstart_mono hA hr (Nat.zero_le i); rw [tstart_zero] at this; linarith
  rcases h2.lt_or_eq with h2 | h2
  · unfold pos; rw [tripIdx_eq hA hr ht h1 h2]
  · have hidx : tripIdx A r t = i + 1 := by
      apply tripIdx_eq hA hr ht (le_of_eq h2.symm)
      rw [h2, tstart_succ (i := i + 1)]; linarith [turn_pos hA hr (i + 1)]
    unfold pos
    rw [hidx, h2, tstart_succ]
    have e1 : |tstart A r i + 2 * turn A r i - (tstart A r i + 2 * turn A r i + turn A r (i + 1))|
        = turn A r (i + 1) := by
      rw [show tstart A r i + 2 * turn A r i - (tstart A r i + 2 * turn A r i + turn A r (i + 1))
        = -turn A r (i + 1) by ring, abs_neg, abs_of_pos (turn_pos hA hr _)]
    have e2 : |tstart A r i + 2 * turn A r i - (tstart A r i + turn A r i)| = turn A r i := by
      rw [show tstart A r i + 2 * turn A r i - (tstart A r i + turn A r i) = turn A r i by ring,
        abs_of_pos (turn_pos hA hr _)]
    rw [e1, e2]; ring

/-- With `0 < A` and `1 < r`, the robot is at the origin at time `0`:
`pos A r 0 = 0`. -/
theorem pos_zero (hA : 0 < A) (hr : 1 < r) : pos A r 0 = 0 := by
  rw [pos_on hA hr (i := 0) (by rw [tstart_zero]) (by
    rw [tstart_succ, tstart_zero]; linarith [turn_pos hA hr 0]), tstart_zero]
  rw [zero_sub, zero_add, abs_neg, abs_of_pos (turn_pos hA hr 0)]; ring

/-- **The zig-zag moves at speed at most `1`.** -/
theorem pos_lip (hA : 0 < A) (hr : 1 < r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |pos A r t - pos A r s| ≤ t - s := by
  obtain ⟨hs1, hs2⟩ := tripIdx_spec hA hr hs
  obtain ⟨ht1, ht2⟩ := tripIdx_spec hA hr (hs.trans hst)
  set i := tripIdx A r s
  set j := tripIdx A r t
  have hps := pos_on hA hr hs1 hs2.le
  have hpt := pos_on hA hr ht1 ht2.le
  have hsign : ∀ n : ℕ, |((-1 : ℝ)) ^ n| = 1 := fun n => by simp
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have hA' : |pos A r s| ≤ tstart A r (i + 1) - s := by
      rw [hps, abs_mul, hsign, one_mul, tstart_succ]
      have : |s - (tstart A r i + turn A r i)| ≤ turn A r i := by
        rw [abs_le]; constructor <;> [skip; skip] <;> rw [tstart_succ] at hs2 <;> linarith
      rw [abs_of_nonneg (by linarith)]
      linarith [le_abs_self (s - (tstart A r i + turn A r i)),
        neg_abs_le (s - (tstart A r i + turn A r i))]
    have hB : |pos A r t| ≤ t - tstart A r j := by
      rw [hpt, abs_mul, hsign, one_mul]
      have : |t - (tstart A r j + turn A r j)| ≤ turn A r j := by
        rw [abs_le]; constructor <;> rw [tstart_succ] at ht2 <;> linarith
      rw [abs_of_nonneg (by linarith)]
      linarith [neg_abs_le (t - (tstart A r j + turn A r j))]
    have hle := tstart_mono hA hr (show i + 1 ≤ j by omega)
    calc |pos A r t - pos A r s| ≤ |pos A r t| + |pos A r s| := abs_sub _ _
      _ ≤ t - s := by linarith
  · rw [hps, hpt, ← hij, ← mul_sub, abs_mul, hsign, one_mul]
    set c := tstart A r i + turn A r i
    have key := abs_abs_sub_abs_le (s - c) (t - c)
    rw [show s - c - (t - c) = -(t - s) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hst)] at key
    rw [show turn A r i - |t - c| - (turn A r i - |s - c|) = |s - c| - |t - c| by ring]
    exact key
  · have := tstart_mono hA hr (show j + 1 ≤ i by omega); linarith

/-- **The robot is at `(−1)^i D` at the time `tstart i + D`** when `D ≤ turn i`. -/
theorem pos_reach (hA : 0 < A) (hr : 1 < r) {i : ℕ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : D ≤ turn A r i) : pos A r (tstart A r i + D) = (-1) ^ i * D := by
  rw [pos_on hA hr (by linarith) (by rw [tstart_succ]; linarith)]
  rw [show tstart A r i + D - (tstart A r i + turn A r i) = -(turn A r i - D) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  ring

/-- The start of trip `i` is at most `2 turn i/(r−1)`. -/
theorem tstart_le (hA : 0 < A) (hr : 1 < r) (i : ℕ) :
    tstart A r i ≤ 2 * turn A r i / (r - 1) := by
  unfold tstart turn
  rw [← Finset.mul_sum, geom_sum_eq (by linarith : r ≠ 1)]
  have hr1 : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hr1]
  have : A * ((r ^ i - 1) / (r - 1)) * (r - 1) = A * (r ^ i - 1) := by field_simp
  nlinarith

end zig

/-! ## 3. The phases -/

/-- `q = e^{c/N}`. -/
noncomputable def qq : ℝ := Real.exp (cc / NN)

/-- `r = e^c`. -/
noncomputable def rr : ℝ := Real.exp cc

/-- The number of phases `NN` is positive as a real number. -/
theorem NN_pos' : (0 : ℝ) < NN := by exact_mod_cast NN_pos

theorem rr_gt : 1 < rr := Real.one_lt_exp_iff.mpr cc_pos

theorem qq_gt : 1 < qq := Real.one_lt_exp_iff.mpr (div_pos cc_pos NN_pos')

theorem qq_pow (n : ℕ) : qq ^ n = Real.exp (cc * n / NN) := by
  rw [qq, ← Real.exp_nat_mul]; ring_nf

theorem qq_pow_NN : qq ^ NN = rr := by
  rw [qq_pow, rr]; congr 1; field_simp [NN_pos'.ne']

/-- `q − 1 ≥ c/N`. -/
theorem qq_sub : cc / NN ≤ qq - 1 := by
  have := Real.add_one_le_exp (cc / NN); unfold qq; linarith

/-- The phase of the outcome `j`. -/
def phase (j : ℕ) : ℕ := j % NN

/-- The side of the outcome `j`. -/
noncomputable def side (j : ℕ) : ℝ := if j < NN then 1 else -1

/-- The first turning point `r^{phase/N} = q^{phase}` of the outcome `j`. -/
noncomputable def amp (j : ℕ) : ℝ := qq ^ phase j

theorem amp_pos (j : ℕ) : 0 < amp j := pow_pos (by linarith [qq_gt]) _

/-- The position of the robot in the outcome `j`. -/
noncomputable def zpos (j : ℕ) (t : ℝ) : ℝ := side j * pos (amp j) rr t

theorem abs_side (j : ℕ) : |side j| = 1 := by unfold side; split_ifs <;> simp

theorem turn_amp (j i : ℕ) : turn (amp j) rr i = qq ^ (phase j + NN * i) := by
  unfold turn amp; rw [← qq_pow_NN, ← pow_mul, ← pow_add]

/-! ## 4. The trip of each phase, for a target at distance `D ≥ 1` -/

section target

variable (D : ℝ)

/-- `M = ⌈N ln D / c⌉`: `D ≤ q^M < q D`. -/
noncomputable def MM : ℕ := ⌈Real.log D * NN / cc⌉₊

/-- The trip of the phase `p`. -/
noncomputable def idx (p : ℕ) : ℕ := if MM D % NN ≤ p then MM D / NN else MM D / NN + 1

variable {D}

theorem qq_MM_ge (hD : 1 ≤ D) : D ≤ qq ^ MM D := by
  rw [qq_pow]
  have hl := Nat.le_ceil (Real.log D * NN / cc)
  have : Real.log D ≤ cc * (MM D : ℝ) / NN := by
    rw [le_div_iff₀ NN_pos']
    have := mul_le_mul_of_nonneg_left hl cc_pos.le
    unfold MM
    calc Real.log D * NN = cc * (Real.log D * NN / cc) := by field_simp [cc_pos.ne']
      _ ≤ _ := this
  calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr this

theorem qq_MM_le (hD : 1 ≤ D) : qq ^ MM D ≤ qq * D := by
  rw [qq_pow]
  have h0 : 0 ≤ Real.log D * NN / cc :=
    div_nonneg (mul_nonneg (Real.log_nonneg hD) NN_pos'.le) cc_pos.le
  have hl := Nat.ceil_lt_add_one h0
  have : cc * (MM D : ℝ) / NN ≤ cc / NN + Real.log D := by
    rw [div_add' _ _ _ NN_pos'.ne', div_le_div_iff_of_pos_right NN_pos']
    have := mul_le_mul_of_nonneg_left hl.le cc_pos.le
    unfold MM
    calc cc * (⌈Real.log D * NN / cc⌉₊ : ℝ) ≤ cc * (Real.log D * NN / cc + 1) := this
      _ = cc + Real.log D * NN := by field_simp [cc_pos.ne']; ring
  calc Real.exp (cc * (MM D : ℝ) / NN) ≤ Real.exp (cc / NN + Real.log D) :=
        Real.exp_le_exp.mpr this
    _ = qq * D := by rw [Real.exp_add, Real.exp_log (by linarith)]; rfl

theorem expo_ge (p : ℕ) : MM D ≤ p + NN * idx D p := by
  have h := Nat.div_add_mod (MM D) NN
  have hm := Nat.mod_lt (MM D) NN_pos
  unfold idx; split_ifs with hp
  · nlinarith
  · rw [Nat.mul_succ]; omega

/-- The turning point of the trip of each phase reaches the target. -/
theorem turn_idx_ge (hD : 1 ≤ D) (j : ℕ) : D ≤ turn (amp j) rr (idx D (phase j)) := by
  rw [turn_amp]
  exact (qq_MM_ge hD).trans (pow_le_pow_right₀ qq_gt.le (expo_ge _))

/-- **The turning points of the `N` phases** sum to `q^M (r − 1)/(q − 1)`. -/
theorem sum_turn :
    ∑ p ∈ range NN, qq ^ (p + NN * idx D p) = qq ^ MM D * (rr - 1) / (qq - 1) := by
  set m := MM D % NN with hmdef
  set a := MM D / NN with hadef
  have hm : m < NN := Nat.mod_lt _ NN_pos
  have hq1 : qq - 1 ≠ 0 := by linarith [qq_gt]
  have hsplit := Finset.sum_range_add_sum_Ico (fun p => qq ^ (p + NN * idx D p)) hm.le
  rw [← hsplit]
  have h1 : ∑ p ∈ range m, qq ^ (p + NN * idx D p) = qq ^ (NN * a) * qq ^ NN *
      ((qq ^ m - 1) / (qq - 1)) := by
    rw [← geom_sum_eq (by linarith [qq_gt] : qq ≠ 1), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : p < m := Finset.mem_range.mp hp
    have : idx D p = a + 1 := by unfold idx; split_ifs <;> omega
    rw [this, ← pow_add, ← pow_add]; congr 1; ring
  have h2 : ∑ p ∈ Ico m NN, qq ^ (p + NN * idx D p) = qq ^ (NN * a) *
      ((qq ^ NN - qq ^ m) / (qq - 1)) := by
    rw [← geom_sum_Ico (by linarith [qq_gt] : qq ≠ 1) hm.le, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : m ≤ p := (Finset.mem_Ico.mp hp).1
    have : idx D p = a := by unfold idx; split_ifs <;> omega
    rw [this, ← pow_add]; congr 1; ring
  rw [h1, h2, qq_pow_NN.symm.trans rfl]
  have hM : qq ^ MM D = qq ^ (NN * a) * qq ^ m := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hM, qq_pow_NN]
  field_simp
  ring

/-- The sign of the target `y`. -/
noncomputable def sgn (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

/-- **The time of the outcome `j`**: the trip of its phase if it is on the target's side, the
next one otherwise. -/
noncomputable def tOut (y : ℝ) (j : ℕ) : ℝ :=
  if side j * (-1) ^ idx |y| (phase j) = sgn y then tstart (amp j) rr (idx |y| (phase j)) + |y|
  else tstart (amp j) rr (idx |y| (phase j) + 1) + |y|

theorem tOut_nonneg (y : ℝ) (j : ℕ) : 0 ≤ tOut y j := by
  have h := fun i => tstart_mono (amp_pos j) rr_gt (Nat.zero_le i)
  simp only [tstart_zero] at h
  unfold tOut; split_ifs
  · linarith [h (idx |y| (phase j)), abs_nonneg y]
  · linarith [h (idx |y| (phase j) + 1), abs_nonneg y]

theorem sgn_mul_abs (y : ℝ) : sgn y * |y| = y := by
  unfold sgn; split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem sign_cases (j i : ℕ) : side j * (-1 : ℝ) ^ i = 1 ∨ side j * (-1 : ℝ) ^ i = -1 := by
  unfold side
  rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> split_ifs <;> norm_num

theorem sgn_cases (y : ℝ) : sgn y = 1 ∨ sgn y = -1 := by unfold sgn; split_ifs <;> simp

/-- **In every outcome the robot is at the target at its time.** -/
theorem zpos_tOut {y : ℝ} (hy : 1 ≤ |y|) (j : ℕ) : zpos j (tOut y j) = y := by
  have hA := amp_pos j
  have hge := turn_idx_ge hy j
  have hmono := turn_mono hA rr_gt (idx |y| (phase j))
  unfold tOut zpos
  split_ifs with h
  · rw [pos_reach hA rr_gt (abs_nonneg y) hge, ← mul_assoc, h, sgn_mul_abs]
  · rw [pos_reach hA rr_gt (abs_nonneg y) (hge.trans hmono), pow_succ, ← mul_assoc,
      ← mul_assoc]
    have : side j * (-1) ^ idx |y| (phase j) * (-1) = sgn y := by
      rcases sign_cases j (idx |y| (phase j)) with h1 | h1 <;>
        rcases sgn_cases y with h2 | h2 <;> simp only [h1, h2] at h ⊢ <;> first | exact absurd trivial h | norm_num
    rw [this, sgn_mul_abs]

/-- **The two sides of a phase**: their times add up to at most
`2|y| + 2 turn (r+1)/(r−1)`. -/
theorem tOut_pair {y : ℝ} (p : ℕ) (hp : p < NN) :
    tOut y p + tOut y (NN + p) ≤
      2 * |y| + 2 * qq ^ (p + NN * idx |y| p) * ((rr + 1) / (rr - 1)) := by
  have hph : phase p = p := Nat.mod_eq_of_lt hp
  have hph' : phase (NN + p) = p := by unfold phase; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hp]
  have hs : side p = 1 := by unfold side; simp only [hp, ↓reduceIte]
  have hs' : side (NN + p) = -1 := by
    unfold side; simp only [show ¬ NN + p < NN by omega, ↓reduceIte]
  have hamp : amp (NN + p) = amp p := by unfold amp; rw [hph, hph']
  have key : tOut y p + tOut y (NN + p) =
      tstart (amp p) rr (idx |y| p) + tstart (amp p) rr (idx |y| p + 1) + 2 * |y| := by
    unfold tOut
    rw [hph, hph', hs, hs', hamp, one_mul]
    rcases neg_one_pow_eq_or ℝ (idx |y| p) with h | h <;> rcases sgn_cases y with h2 | h2 <;>
      simp only [h, h2] <;> norm_num <;> ring
  set i := idx |y| p
  rw [key, tstart_succ]
  have hle := tstart_le (amp_pos p) rr_gt i
  have hturn : turn (amp p) rr i = qq ^ (p + NN * i) := by rw [turn_amp, hph]
  rw [hturn] at hle ⊢
  have hr1 : 0 < rr - 1 := by linarith [rr_gt]
  have : 2 * qq ^ (p + NN * i) * ((rr + 1) / (rr - 1)) =
      2 * (2 * qq ^ (p + NN * i) / (rr - 1)) + 2 * qq ^ (p + NN * i) := by
    field_simp; ring
  linarith

end target

/-! ## 5. The expected time -/

theorem sum_tOut {y : ℝ} (hy : 1 ≤ |y|) :
    ∑ j ∈ range (2 * NN), tOut y j ≤ 2 * NN * |y| + 2 * (rr + 1) * (qq * |y| / (qq - 1)) := by
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hr1 : 0 < rr - 1 := by linarith [rr_gt]
  have hq1 : 0 < qq - 1 := by linarith [qq_gt]
  calc ∑ p ∈ range NN, (tOut y p + tOut y (NN + p))
      ≤ ∑ p ∈ range NN, (2 * |y| + 2 * qq ^ (p + NN * idx |y| p) * ((rr + 1) / (rr - 1))) :=
        Finset.sum_le_sum (fun p hp => tOut_pair p (Finset.mem_range.mp hp))
    _ = 2 * NN * |y| + 2 * ((rr + 1) / (rr - 1)) *
          ∑ p ∈ range NN, qq ^ (p + NN * idx |y| p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 2 * NN * |y| + 2 * (rr + 1) * (qq ^ MM |y| / (qq - 1)) := by
        rw [sum_turn]; field_simp
    _ ≤ 2 * NN * |y| + 2 * (rr + 1) * (qq * |y| / (qq - 1)) := by
        have := qq_MM_le hy
        have hr : 0 ≤ 2 * (rr + 1) := by linarith [rr_gt]
        gcongr

/-- **The expected time is at most `(1 + (r+1)(1/N + 1/c)) |y|`.** -/
theorem expected_le {y : ℝ} (hy : 1 ≤ |y|) :
    ∑ j ∈ range (2 * NN), 1 / (2 * (NN : ℝ)) * tOut y j ≤
      (1 + (rr + 1) * (1 / NN + 1 / cc)) * |y| := by
  rw [← Finset.mul_sum]
  have hs := sum_tOut hy
  have hN := NN_pos'
  have hq1 : 0 < qq - 1 := by linarith [qq_gt]
  have hqq : qq / (qq - 1) ≤ 1 + NN / cc := by
    have h := qq_sub
    rw [div_le_iff₀ hq1]
    have : 1 ≤ NN / cc * (qq - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ cc_pos]
      rw [div_le_iff₀ hN] at h; linarith
    nlinarith
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hr : 0 ≤ rr + 1 := by linarith [rr_gt]
  calc 1 / (2 * (NN : ℝ)) * ∑ j ∈ range (2 * NN), tOut y j
      ≤ 1 / (2 * (NN : ℝ)) * (2 * NN * |y| + 2 * (rr + 1) * (qq * |y| / (qq - 1))) := by
        gcongr
    _ = |y| + (rr + 1) * |y| / NN * (qq / (qq - 1)) := by field_simp
    _ ≤ |y| + (rr + 1) * |y| / NN * (1 + NN / cc) := by gcongr
    _ = (1 + (rr + 1) * (1 / NN + 1 / cc)) * |y| := by field_simp

/-! ## 6. The strategy -/

theorem list_sum_range (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The `2N` equally likely outcomes `j`, written as the real `j`. -/
noncomputable def cowDist : SearchDistribution 1 where
  support := (List.range (2 * NN)).map
    (fun j : ℕ => (((fun _ => (j : ℝ)) : Fin 1 → ℝ), (1 / (2 * (NN : ℝ)) : ℝ)))
  prob_nonneg := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨j, -, rfl⟩ := hp
    have := NN_pos'
    positivity
  prob_sum := by
    rw [List.map_map, list_sum_range]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := NN_pos'
    push_cast
    field_simp

/-- The outcome of the coins. -/
noncomputable def outcome (ρ : Fin 1 → ℝ) : ℕ := ⌊ρ 0⌋₊

/-- The trajectory in the outcome `ρ`. -/
noncomputable def cowPlan (ρ : Fin 1 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[zpos (outcome ρ) t, 0]

/-- **The SmartCow strategy** on `2N` outcomes, claiming `1 + (r+1)(1/N + 1/c)`. -/
noncomputable def cow : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ ρ _ t => cowPlan ρ t
  T := 1 + (rr + 1) * (1 / NN + 1 / cc)
  reports := fun w _ t => if cowPlan (fun _ => 0) t = w.hidden then some w.hidden else none
  dist := cowDist

theorem zpos_zero (j : ℕ) : zpos j 0 = 0 := by
  unfold zpos; rw [pos_zero (amp_pos j) rr_gt, mul_zero]

theorem cowPlan_lip (ρ : Fin 1 → ℝ) : SpeedBounded 1 (cowPlan ρ) := by
  intro s t hs hst
  unfold cowPlan
  rw [dist_line, one_mul, abs_sub_comm]
  unfold zpos
  rw [← mul_sub, abs_mul, abs_side, one_mul]
  exact pos_lip (amp_pos _) rr_gt hs hst

theorem cow_admissible : Admissible Models.parts_line_randomized cow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Problems.RobotsOne cow.k
    simp [Problems.RobotsOne, cow]
  · intro w hw r i
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    obtain ⟨-, -, -, hstart, -⟩ := hdom
    show cowPlan r 0 = w.start
    rw [hstart]
    ext i; fin_cases i <;> simp [cowPlan, zpos_zero]
  · intro w hw i
    exact cowPlan_lip _
  · intro w hw r i t ht
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    simp [lineAxis, cow, cowPlan]
  · intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · intro w hw i
    exact reports_reliable (fun _ _ => rfl) i
  · intro h
    exact absurd h (by decide)
  · intro h i
    rfl

/-- The SmartCow strategy as an algorithm of the model of `line-randomized`. -/
noncomputable def cowAlgorithm : Models.model_line_randomized.Algo := ⟨cow, cow_admissible⟩

/-- **The SmartCow strategy solves every instance**: in every outcome the robot reaches the
target, and the expected time is at most the claimed ratio times the distance. -/
theorem cow_solves (w : Models.model_line_randomized.World) :
    Models.model_line_randomized.Solves cowAlgorithm w := by
  have hw : WellFormed Models.parts_line_randomized w.1 := w.2
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  show LinearSearchRandomWithin cow w.1
  refine ⟨fun p _ i => cowPlan_lip p.1, fun p _ w' _ i s hne => absurd rfl hne,
    fun ρ => tOut (w.1.hidden 0) (outcome ρ), ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ (List.range (2 * NN)).map
        (fun j : ℕ => (((fun _ => (j : ℝ)) : Fin 1 → ℝ), (1 / (2 * (NN : ℝ)) : ℝ))) := hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨⟨0, by decide⟩, tOut_nonneg _ _, ?_⟩
    show cowPlan (fun _ => (j : ℝ)) (tOut (w.1.hidden 0) (outcome fun _ => (j : ℝ))) = w.1.hidden
    have ho : outcome (fun _ => (j : ℝ)) = j := Nat.floor_natCast j
    rw [ho]
    unfold cowPlan
    rw [ho, zpos_tOut hx]
    ext i; fin_cases i <;> simp [hh1]
  · show cowDist.expect (fun ρ => tOut (w.1.hidden 0) (outcome ρ)) ≤
      (1 + (rr + 1) * (1 / NN + 1 / cc)) * dist w.1.start w.1.hidden
    rw [dist_start_hidden w.1 hstart hh1]
    unfold SearchDistribution.expect cowDist
    simp only [List.map_map]
    rw [list_sum_range]
    have := expected_le hx
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun j _ => ?_)) this
    simp [outcome]

/-- The cost of the SmartCow strategy is its claimed ratio. -/
theorem cow_cost (w : Models.model_line_randomized.World) :
    Models.model_line_randomized.cost cowAlgorithm w = 1 + (rr + 1) * (1 / NN + 1 / cc) := by
  show cowDist.expect (fun _ => cow.T) = _
  rw [SearchDistribution.expect_const]
  rfl

/-- **[Kao1996Randomized], `line-randomized`** — the expected competitive ratio `≤ 4.5912`,
exactly as generated. -/
theorem obligation_Kao1996Randomized_line_randomized_0 :
    Claims.linear_search.obligation_Kao1996Randomized_line_randomized_0
      Models.model_line_randomized rfl := by
  refine ⟨cowAlgorithm, trivial, trivial, trivial, ?_,
    admits_line_instance _ _ _ rfl le_rfl rfl rfl trivial (fun h => nomatch h),
    fun w _ => cow_solves w⟩
  intro w
  show Models.model_line_randomized.cost cowAlgorithm w ≤ 45912 / 10000
  rw [cow_cost]
  exact ratio_le

#print axioms obligation_Kao1996Randomized_line_randomized_0

end MobilityMatters.Survey.LinearSearch.SmartCow
