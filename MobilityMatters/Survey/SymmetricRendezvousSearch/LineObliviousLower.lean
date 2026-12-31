module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# Every oblivious strategy on the line needs expected time `Ω(d²)` (hub task #6811)

Source: [Georgiou2026Symmetric] (ISAAC 2026, article 29), Theorem 12, p. 29:11: "For every `d ≥ 1`,
we have `R_d = Ω(d²)`", where `R_d` is the infimum of `E[T_d(a)]` over all admissible strategies,
which may depend on `d` (Section 2.1, p. 29:5).  The model is the one of `LineOblivious.lean`,
unchanged: this file defines no model.  It proves the survey's row, which has both bounds since 27 Dec 2026.  An admitted instance, a solver and a
failing algorithm of that model are in `model_line_oblivious_distinguishes`.

| Source | Lean | Status |
|---|---|---|
| Theorem 12, p. 29:11: `R_d = Ω(d²)` | `georgiou2026_theorem12` | PROVED |
| the same, for every admissible strategy | `georgiou2026_theorem12_forall`; `sq_div_eight_le_expectedTime` (constant `1/8`) | PROVED |
| the same, in the model's `cost` and `time` | `solver_time_lower` | PROVED |
| the survey's row, `Θ(L²)` | `georgiou2026_line_oblivious_row` | PROVED, with Theorem 15 of `LineOblivious.lean` |
| Lemma 11, p. 29:11 (commute time and effective resistance) | none (not used) | NOT STATED |

**The proof is our own; it is not the source's sketch.**  The sketch (p. 29:11) bounds the
probability of a rendezvous before time `d²/2`.  Its step from the *expected* commute time (Lemma 11)
to "a short commute is unlikely" does not follow as written.  This file does not repair that step:
it bounds the expectation directly by a potential and needs no tail estimate.  It keeps two ideas of
the sketch: at least one robot must reach distance `d` in the required direction, and the distance
chain is cut at `d` and read as an electrical path.

1. `potential_le_expectedTime`: a bounded potential that is `0` at the rendezvous and drops by at most
   one per round, in expectation, is at the start at most `E[T_d]`.
2. `exists_side`: for every strategy there is a function `w` of one robot's displacement with values
   in `[0,1]`, `w 0 = 1/2`, `w x = 0` for `x ≥ d`, and a mean drop of at most `1/d²` per round.
   Toward `+d` it is harmonic (`nearPot`); on the other side it is `1/2` plus a multiple of the mean
   return time to the start (`farPot`).  The two sides fit at the start because total conductance times
   total resistance is at least `d²` (`sq_le_beyond_mul_resist`, by Cauchy-Schwarz).  Probabilities
   near `0` or `1` are first moved into `[η, 1 - η]`, `η = 1/(2d²)`, which costs `η` per round; so
   strategies with `a_i = 0` or `a_i = 1` are included.
3. The potential of the two robots is `(d²/2) · w(x) · w(-y)`, which is `d²/8` at the start.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious

open MeasureTheory ProbabilityTheory MobilityMatters.Formalization
open scoped ENNReal unitInterval

/-! ### A bounded potential bounds the expected time from below -/

/-- `T_d` is at least the number of times `t` with no rendezvous up to `t`. -/
theorem le_meetTime (d : ℕ) (a : Strategy) (ω : Coins) :
    ∑' t, (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ meetTime d a ω := by
  classical
  refine le_iInf₂ fun t ht => ?_
  rw [tsum_eq_sum (s := Finset.range t)]
  · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun s _ =>
      Set.indicator_le_self _ _ ω).trans ?_
    simp
  · intro s hs
    have hs' : t ≤ s := by simpa using hs
    exact Set.indicator_of_notMem (fun h : ω ∈ Apart d a s => h t hs' ht) _

/-- **The lower potential bound**: if a bounded potential vanishes at the rendezvous and drops by at
most one per round, in expectation, then the expected rendezvous time is at least its value at the
start. -/
theorem potential_le_expectedTime (d : ℕ) (a : Strategy) (V : ℤ × ℤ → ℝ≥0∞) (M : ℝ≥0∞)
    (hM : M ≠ ∞) (hVM : ∀ z, V z ≤ M) (hmet : ∀ z, Met d z → V z = 0)
    (hV : ∀ z, V z ≤ 1 + ∫⁻ c, V (stepPair a z c)) :
    V (0, 0) ≤ expectedTime d a := by
  classical
  have hVm : Measurable V := Measurable.of_discrete
  let one := fun t => ∫⁻ ω, (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂coins
  let pot := fun t => ∫⁻ ω, (Apart d a t).indicator (fun ω => V (run a ω t)) ω ∂coins
  have hstep : ∀ t, pot t ≤ one t + pot (t + 1) := by
    intro t
    have h1 : ∫⁻ ω, (Apart d a t).indicator (fun ω => V (run a ω (t + 1))) ω ∂coins ≤
        pot (t + 1) := by
      refine lintegral_mono fun ω => ?_
      by_cases h : ω ∈ Apart d a t
      · rw [Set.indicator_of_mem h]
        by_cases h' : Met d (run a ω (t + 1))
        · rw [hmet _ h']; exact bot_le
        · have : ω ∈ Apart d a (t + 1) := by
            intro s hs
            rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
            · exact h s (by omega)
            · obtain rfl : s = t + 1 := by omega
              exact h'
          rw [Set.indicator_of_mem this]
      · rw [Set.indicator_of_notMem h]; exact bot_le
    refine le_trans ?_ (add_le_add le_rfl h1)
    rw [lintegral_next, ← lintegral_add_left
      (measurable_const.indicator (measurableSet_apart d a t))]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ Apart d a t
    · simp only [Set.indicator_of_mem h]
      exact hV _
    · simp [Set.indicator_of_notMem h]
  have hsum : ∀ N, pot 0 ≤ (∑ t ∈ Finset.range N, one t) + pot N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih.trans (add_le_add le_rfl (hstep N))
  have hpot : ∀ N, pot N ≤ M * one N := by
    intro N
    rw [← lintegral_const_mul _ (measurable_const.indicator (measurableSet_apart d a N))]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ Apart d a N
    · simp only [Set.indicator_of_mem h, mul_one]; exact hVM _
    · simp [Set.indicator_of_notMem h]
  have h0 : V (0, 0) ≤ pot 0 := by
    by_cases h : Met d (0, 0)
    · rw [hmet _ h]; exact bot_le
    · have : ∀ ω, (Apart d a 0).indicator (fun ω => V (run a ω 0)) ω = V (0, 0) := by
        intro ω
        refine Set.indicator_of_mem ?_ _
        intro s hs
        obtain rfl : s = 0 := by omega
        exact h
      simp only [pot, this, lintegral_const, measure_univ, mul_one, le_refl]
  have hE : ∑' t, one t ≤ expectedTime d a := by
    rw [← lintegral_tsum fun t =>
      (measurable_const.indicator (measurableSet_apart d a t)).aemeasurable]
    exact lintegral_mono (le_meetTime d a)
  refine le_trans ?_ hE
  by_cases hT : ∑' t, one t = ∞
  · rw [hT]; exact le_top
  have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT
  have hlim : Filter.Tendsto (fun N => (∑' t, one t) + M * one N) Filter.atTop
      (nhds ((∑' t, one t) + M * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hz (Or.inr hM))
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun N => h0.trans ((hsum N).trans
    (add_le_add (ENNReal.sum_le_tsum _) (hpot N)))

/-! ### The path `0, …, d` with conductances -/

/-- The conductance of the edge `{i, i+1}` of the distance chain with outward probabilities `p`. -/
noncomputable def conductance (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => conductance p i * p (i + 1) / (1 - p (i + 1))

/-- The resistance between `0` and `j`. -/
noncomputable def resist (c : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, 1 / c i

/-- The total conductance at the nodes `i+1, …, d` of the path that ends at `d`. -/
noncomputable def beyond (c : ℕ → ℝ) (d i : ℕ) : ℝ :=
  2 * (∑ k ∈ Finset.range d, c k - ∑ k ∈ Finset.range i, c k) - c i

/-- The mean time from `j` back to `0` on the path that ends at `d`. -/
noncomputable def back (c : ℕ → ℝ) (d j : ℕ) : ℝ := ∑ i ∈ Finset.range j, beyond c d i / c i

/-- The potential of one robot on the side of the other robot. -/
noncomputable def nearPot (c : ℕ → ℝ) (d j : ℕ) : ℝ :=
  1 / 2 * (1 - resist c (min j d) / resist c d)

/-- The potential of one robot on the far side. -/
noncomputable def farPot (c : ℕ → ℝ) (d : ℕ) (m : ℝ) (j : ℕ) : ℝ := 1 / 2 + m * back c d (min j d)

theorem conductance_pos {p : ℕ → ℝ} (h0 : ∀ i, 0 < p i) (h1 : ∀ i, p i < 1) (i : ℕ) :
    0 < conductance p i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact div_pos (mul_pos ih (h0 _)) (sub_pos.mpr (h1 _))

theorem conductance_succ {p : ℕ → ℝ} (h1 : ∀ i, p i < 1) (i : ℕ) :
    conductance p (i + 1) * (1 - p (i + 1)) = conductance p i * p (i + 1) :=
  div_mul_cancel₀ _ (sub_pos.mpr (h1 _)).ne'

section path
variable {c : ℕ → ℝ} (hc : ∀ i, 0 < c i)
include hc

theorem resist_mono {i j : ℕ} (h : i ≤ j) : resist c i ≤ resist c j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    fun k _ _ => (one_div_pos.mpr (hc k)).le

theorem resist_pos {d : ℕ} (hd : 0 < d) : 0 < resist c d :=
  Finset.sum_pos (fun k _ => one_div_pos.mpr (hc k)) ⟨0, Finset.mem_range.mpr hd⟩

theorem le_beyond {d i : ℕ} (h : i < d) : c i ≤ beyond c d i := by
  have : ∑ k ∈ Finset.range (i + 1), c k ≤ ∑ k ∈ Finset.range d, c k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun k _ _ => (hc k).le
  rw [Finset.sum_range_succ] at this
  unfold beyond
  linarith

theorem beyond_le (d i : ℕ) : beyond c d i ≤ beyond c d 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    refine le_trans ?_ ih
    unfold beyond
    rw [Finset.sum_range_succ]
    linarith [hc i, hc (i + 1)]

theorem back_mono {d i j : ℕ} (h : i ≤ j) (hj : j ≤ d) : back c d i ≤ back c d j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun k hk _ =>
    div_nonneg ((hc k).le.trans (le_beyond hc (by have := Finset.mem_range.mp hk; omega))) (hc k).le

theorem back_pos {d : ℕ} (hd : 0 < d) : 0 < back c d d :=
  Finset.sum_pos (fun k hk => div_pos ((hc k).trans_le (le_beyond hc (Finset.mem_range.mp hk)))
    (hc k)) ⟨0, Finset.mem_range.mpr hd⟩

/-- The mean return time is at most conductance times resistance. -/
theorem back_le (d : ℕ) : back c d d ≤ beyond c d 0 * resist c d := by
  unfold back resist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (beyond_le hc d k) (hc k).le

/-- **Conductance times resistance is at least `d²`** (Cauchy-Schwarz). -/
theorem sq_le_beyond_mul_resist {d : ℕ} (hd : 0 < d) : (d : ℝ) ^ 2 ≤ beyond c d 0 * resist c d := by
  have h1 : (d : ℝ) ^ 2 ≤ (∑ k ∈ Finset.range d, c k) * resist c d := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range d) (r := fun _ => (1 : ℝ))
      (f := c) (g := fun k => 1 / c k) (fun k _ => (hc k).le)
      (fun k _ => (one_div_pos.mpr (hc k)).le)
      (fun k _ => by rw [mul_one_div, div_self (hc k).ne', one_pow])
    simpa [resist] using this
  have h2 : ∑ k ∈ Finset.range d, c k ≤ beyond c d 0 := by
    have : c 0 ≤ ∑ k ∈ Finset.range d, c k :=
      Finset.single_le_sum (fun k _ => (hc k).le) (Finset.mem_range.mpr hd)
    simp only [beyond, Finset.range_zero, Finset.sum_empty]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (resist_pos hc hd).le)

theorem nearPot_mem {d : ℕ} (hd : 0 < d) (j : ℕ) : 0 ≤ nearPot c d j ∧ nearPot c d j ≤ 1 := by
  have h1 : resist c (min j d) / resist c d ≤ 1 :=
    (div_le_one (resist_pos hc hd)).mpr (resist_mono hc (min_le_right _ _))
  have h0 : 0 ≤ resist c (min j d) / resist c d :=
    div_nonneg (Finset.sum_nonneg fun k _ => (one_div_pos.mpr (hc k)).le) (resist_pos hc hd).le
  unfold nearPot
  constructor <;> linarith

theorem nearPot_eq_zero {d j : ℕ} (hd : 0 < d) (h : d ≤ j) : nearPot c d j = 0 := by
  rw [nearPot, min_eq_right h, div_self (resist_pos hc hd).ne']; ring

theorem farPot_mem {d : ℕ} {m : ℝ} (hm : 0 ≤ m) (hm' : m * back c d d ≤ 1 / 2) (j : ℕ) :
    0 ≤ farPot c d m j ∧ farPot c d m j ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (back_mono hc (min_le_right j d) le_rfl) hm
  have h0 := mul_le_mul_of_nonneg_left (back_mono hc (Nat.zero_le (min j d)) (min_le_right j d)) hm
  have : back c d 0 = 0 := by simp [back]
  rw [this, mul_zero] at h0
  unfold farPot
  constructor <;> linarith

/-- On the near side the potential does not drop. -/
theorem nearPot_step {d i : ℕ} (hd : 0 < d) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hq : c (i + 1) * (1 - q) = c i * q) :
    nearPot c d (i + 1) ≤ q * nearPot c d (i + 2) + (1 - q) * nearPot c d i := by
  rcases Nat.lt_or_ge (i + 1) d with h | h
  · have e : q * (1 / c (i + 1)) = (1 - q) * (1 / c i) := by
      have := (hc i).ne'; have := (hc (i + 1)).ne'
      field_simp; linarith
    have r1 : resist c (i + 1) = resist c i + 1 / c i := Finset.sum_range_succ _ _
    have r2 : resist c (i + 2) = resist c (i + 1) + 1 / c (i + 1) := Finset.sum_range_succ _ _
    simp only [nearPot, min_eq_left h.le, min_eq_left (show i + 2 ≤ d from h),
      min_eq_left (show i ≤ d by omega)]
    have : q * resist c (i + 2) + (1 - q) * resist c i = resist c (i + 1) := by
      rw [r2, r1]; linear_combination e
    rw [← this]
    apply le_of_eq
    ring
  · rw [nearPot_eq_zero hc hd h]
    have := mul_nonneg h0 (nearPot_mem hc hd (i + 2)).1
    have := mul_nonneg (sub_nonneg.mpr h1) (nearPot_mem hc hd i).1
    linarith

/-- On the far side the potential drops by at most `m`. -/
theorem farPot_step {d i : ℕ} {m q : ℝ} (hm : 0 ≤ m) (h0 : 0 ≤ q)
    (hq : c (i + 1) * (1 - q) = c i * q) :
    farPot c d m (i + 1) - m ≤ q * farPot c d m (i + 2) + (1 - q) * farPot c d m i := by
  have b1 : back c d (i + 1) = back c d i + beyond c d i / c i := Finset.sum_range_succ _ _
  rcases lt_trichotomy (i + 1) d with h | h | h
  · have b2 : back c d (i + 2) = back c d (i + 1) + beyond c d (i + 1) / c (i + 1) :=
      Finset.sum_range_succ _ _
    have s : beyond c d i = beyond c d (i + 1) + c i + c (i + 1) := by
      unfold beyond; rw [Finset.sum_range_succ]; ring
    have e : q * (beyond c d (i + 1) / c (i + 1)) - (1 - q) * (beyond c d i / c i) = -1 := by
      have := (hc i).ne'; have := (hc (i + 1)).ne'
      have hs : 0 < c i + c (i + 1) := add_pos (hc i) (hc (i + 1))
      have hq' : q = c (i + 1) / (c i + c (i + 1)) := by
        rw [eq_div_iff hs.ne']; linarith
      have hq'' : 1 - q = c i / (c i + c (i + 1)) := by
        rw [eq_div_iff hs.ne']; linarith
      rw [hq'', hq', s]
      field_simp
      ring
    simp only [farPot, min_eq_left h.le, min_eq_left (show i + 2 ≤ d from h),
      min_eq_left (show i ≤ d by omega)]
    rw [b2, b1]
    apply le_of_eq
    linear_combination (-m) * e
  · subst h
    simp only [farPot, min_self, min_eq_right (show i + 1 ≤ i + 2 by omega),
      min_eq_left (show i ≤ i + 1 by omega)]
    have s : beyond c (i + 1) i / c i = 1 := by
      have : beyond c (i + 1) i = c i := by unfold beyond; rw [Finset.sum_range_succ]; ring
      rw [this, div_self (hc i).ne']
    rw [b1, s]
    nlinarith [mul_nonneg hm h0]
  · simp only [farPot, min_eq_right h.le, min_eq_right (show d ≤ i + 2 by omega),
      min_eq_right (show d ≤ i by omega)]
    linarith

/-- At the own start the potential does not drop. -/
theorem start_step {d : ℕ} {m : ℝ} (hd : 0 < d) (hm : 1 / 2 ≤ m * (beyond c d 0 * resist c d)) :
    1 ≤ nearPot c d 1 + farPot c d m 1 := by
  have hR := resist_pos hc hd
  have h0 := hc 0
  have r : resist c 1 = 1 / c 0 := by simp [resist]
  have b : back c d 1 = beyond c d 0 / c 0 := by simp [back]
  simp only [nearPot, farPot, min_eq_left (show 1 ≤ d from hd), r, b]
  have : 1 / 2 * (1 / c 0 / resist c d) ≤ m * (beyond c d 0 / c 0) := by
    have e1 : 1 / 2 * (1 / c 0 / resist c d) = 1 / 2 / (c 0 * resist c d) := by field_simp
    have e2 : m * (beyond c d 0 / c 0) =
        m * (beyond c d 0 * resist c d) / (c 0 * resist c d) := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hm (mul_pos h0 hR).le
  linarith

end path

/-! ### The potential of one robot -/

/-- The mean of `w` after one step of a robot at displacement `x`. -/
noncomputable def stepMean (a : Strategy) (w : ℤ → ℝ) (x : ℤ) : ℝ :=
  a.up x * w (x + 1) + (1 - a.up x) * w (x - 1)

theorem up_succ (a : Strategy) (i : ℕ) : a.up ((i : ℤ) + 1) = a.away (i + 1) := by
  have h : (0 : ℤ) ≤ (i : ℤ) + 1 := by omega
  have e : ((i : ℤ) + 1).natAbs = i + 1 := by omega
  simp only [Strategy.up, h, ite_true, e]

theorem up_neg_succ (a : Strategy) (i : ℕ) :
    (a.up (-((i : ℤ) + 1)) : ℝ) = 1 - a.away (i + 1) := by
  have h : ¬ (0 : ℤ) ≤ -((i : ℤ) + 1) := by omega
  have e : (-((i : ℤ) + 1)).natAbs = i + 1 := by omega
  simp only [Strategy.up, h, ite_false, e, unitInterval.coe_symm_eq]

theorem up_zero (a : Strategy) : (a.up 0 : ℝ) = 1 / 2 := by
  simpa [Strategy.up] using a.away_zero

theorem up_neg (a : Strategy) (x : ℤ) : (a.up (-x) : ℝ) = 1 - a.up x := by
  obtain ⟨n, rfl | rfl⟩ := x.eq_nat_or_neg
  · rcases n with _ | i
    · simp only [Nat.cast_zero, neg_zero, up_zero]; norm_num
    · push_cast; rw [up_neg_succ, up_succ]
  · rcases n with _ | i
    · simp only [Nat.cast_zero, neg_zero, up_zero]; norm_num
    · push_cast; rw [neg_neg, up_neg_succ, up_succ]; ring

/-- The potential of one robot that has to reach `+d`: `nearPot` on that side, `farPot` on the other. -/
noncomputable def side (c : ℕ → ℝ) (d : ℕ) (m : ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then nearPot c d x.toNat else farPot c d m (-x).toNat

/-- Moving a probability by at most `η` changes a mean of values in `[0,1]` by at most `η`. -/
theorem mix_near {p q u v η : ℝ} (h1 : p - q ≤ η) (h2 : q - p ≤ η) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) : q * u + (1 - q) * v - η ≤ p * u + (1 - p) * v := by
  have hη : 0 ≤ η := by linarith
  rcases le_total u v with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]

/-- **The one-robot potential**: values in `[0,1]`, `1/2` at the own start, `0` from `+d` on, and a
mean drop of at most `1/d²` per round, for every strategy. -/
theorem exists_side (a : Strategy) {d : ℕ} (hd : 0 < d) :
    ∃ w : ℤ → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ w 0 = 1 / 2 ∧ (∀ x : ℤ, (d : ℤ) ≤ x → w x = 0) ∧
      ∀ x, w x - 1 / (d : ℝ) ^ 2 ≤ stepMean a w x := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd)
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * (d : ℝ) ^ 2) := ⟨_, rfl⟩
  have hηd : η * (d : ℝ) ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have hη2 : 1 / (d : ℝ) ^ 2 = η + η := by rw [hη]; field_simp; norm_num
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 2 := by nlinarith
  -- the outward probabilities, moved into `[η, 1 - η]`
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun i => max η (min (1 - η) (a.away i)) := ⟨_, rfl⟩
  have hp0 : ∀ i, 0 < p i := fun i => by rw [hp]; exact lt_max_of_lt_left hη0
  have hp1 : ∀ i, p i < 1 := fun i => by
    rw [hp]; exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hpa : ∀ i, (a.away i : ℝ) - p i ≤ η ∧ p i - a.away i ≤ η := by
    intro i
    have h0 := (a.away i).2.1
    have h1 := (a.away i).2.2
    rw [hp]
    dsimp only
    constructor
    · rcases le_total (1 - η) (a.away i : ℝ) with h | h
      · rw [min_eq_left h]; have := le_max_right η (1 - η); linarith
      · rw [min_eq_right h]; have := le_max_right η (a.away i : ℝ); linarith
    · have : max η (min (1 - η) (a.away i : ℝ)) ≤ a.away i + η :=
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = conductance p := ⟨_, rfl⟩
  have hc : ∀ i, 0 < c i := by rw [hcdef]; exact conductance_pos hp0 hp1
  have hcs : ∀ i, c (i + 1) * (1 - p (i + 1)) = c i * p (i + 1) := by
    rw [hcdef]; exact conductance_succ hp1
  have hB := back_pos hc hd
  obtain ⟨m, hm⟩ : ∃ m, m = min η (1 / (2 * back c d d)) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact le_min hη0.le (by positivity)
  have hmη : m ≤ η := by rw [hm]; exact min_le_left _ _
  have hmB : m * back c d d ≤ 1 / 2 := by
    calc m * back c d d ≤ 1 / (2 * back c d d) * back c d d :=
          mul_le_mul_of_nonneg_right (by rw [hm]; exact min_le_right _ _) hB.le
      _ = 1 / 2 := by field_simp
  have hmS : 1 / 2 ≤ m * (beyond c d 0 * resist c d) := by
    have h1 := sq_le_beyond_mul_resist hc hd
    have h2 := back_le hc d
    rcases min_choice η (1 / (2 * back c d d)) with h | h
    · rw [hm, h, ← hηd]; exact mul_le_mul_of_nonneg_left h1 hη0.le
    · rw [hm, h]
      calc (1 : ℝ) / 2 = 1 / (2 * back c d d) * back c d d := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hi := nearPot_mem hc hd
  have ho := farPot_mem hc hm0 hmB
  have wpos : ∀ n : ℕ, side c d m n = nearPot c d n := fun n => by simp [side]
  have wneg : ∀ n : ℕ, side c d m (-((n : ℤ) + 1)) = farPot c d m (n + 1) := fun n => by
    have h : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
    have e : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
    simp only [side, h, ite_false, e]
  have i0 : nearPot c d 0 = 1 / 2 := by simp [nearPot, resist]
  have o0 : farPot c d m 0 = 1 / 2 := by simp [farPot, back]
  have wneg' : ∀ n : ℕ, side c d m (-(n : ℤ)) = farPot c d m n := fun n => by
    rcases n with _ | n
    · have := wpos 0
      simp only [Nat.cast_zero, neg_zero] at this ⊢
      rw [this, i0, o0]
    · exact_mod_cast wneg n
  refine ⟨side c d m, fun x => ?_, ?_, fun x hx => ?_, fun x => ?_⟩
  · unfold side; split_ifs
    · exact hi _
    · exact ho _
  · have := wpos 0
    rw [Nat.cast_zero] at this
    rw [this, i0]
  · have h : (0 : ℤ) ≤ x := by omega
    simp only [side, h, ite_true]
    exact nearPot_eq_zero hc hd (by omega)
  · rw [hη2]
    unfold stepMean
    obtain ⟨n, rfl | rfl⟩ := x.eq_nat_or_neg
    · rcases n with _ | i
      · have h := start_step hc hd hmS
        have e1 := wpos 1
        have e2 := wneg' 1
        have e0 := wpos 0
        simp only [Nat.cast_zero, Nat.cast_one, zero_add, zero_sub, up_zero] at e1 e2 e0 ⊢
        rw [e0, e1, e2, i0]
        linarith
      · have e0 := wpos (i + 1)
        have e1 : side c d m (((i + 1 : ℕ) : ℤ) + 1) = nearPot c d (i + 2) := by
          exact_mod_cast wpos (i + 2)
        have e2 : side c d m (((i + 1 : ℕ) : ℤ) - 1) = nearPot c d i := by
          rw [← wpos i]; congr 1; push_cast; ring
        rw [e0, e1, e2]
        push_cast
        rw [up_succ]
        have h := nearPot_step hc hd (hp0 (i + 1)).le (hp1 (i + 1)).le (hcs i)
        have h' := mix_near (hpa (i + 1)).1 (hpa (i + 1)).2 (hi (i + 2)) (hi i)
        linarith
    · rcases n with _ | i
      · have h := start_step hc hd hmS
        have e1 := wpos 1
        have e2 := wneg' 1
        have e0 := wpos 0
        simp only [Nat.cast_zero, Nat.cast_one, neg_zero, zero_add, zero_sub, up_zero]
          at e1 e2 e0 ⊢
        rw [e0, e1, e2, i0]
        linarith
      · have e0 := wneg' (i + 1)
        have e1 : side c d m (-((i + 1 : ℕ) : ℤ) + 1) = farPot c d m i := by
          rw [← wneg' i]; congr 1; push_cast; ring
        have e2 : side c d m (-((i + 1 : ℕ) : ℤ) - 1) = farPot c d m (i + 2) := by
          rw [← wneg' (i + 2)]; congr 1
        rw [e0, e1, e2]
        push_cast
        rw [up_neg_succ]
        have h := farPot_step hc (d := d) hm0 (hp0 (i + 1)).le (hcs i)
        have h' := mix_near (hpa (i + 1)).1 (hpa (i + 1)).2 (ho (i + 2)) (ho i)
        linarith

/-! ### Theorem 12 -/

theorem stepMean_nonneg (a : Strategy) {w : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x) (x : ℤ) :
    0 ≤ stepMean a w x :=
  add_nonneg (mul_nonneg (a.up x).2.1 (hw _)) (mul_nonneg (sub_nonneg.mpr (a.up x).2.2) (hw _))

theorem stepMean_le_one (a : Strategy) {w : ℤ → ℝ} (hw : ∀ x, w x ≤ 1) (x : ℤ) :
    stepMean a w x ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (hw (x + 1)) (a.up x).2.1
  have h2 := mul_le_mul_of_nonneg_left (hw (x - 1)) (sub_nonneg.mpr (a.up x).2.2)
  unfold stepMean
  linarith

theorem lintegral_stepMean (a : Strategy) {w : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x) (x : ℤ) :
    ∫⁻ u : I, ENNReal.ofReal (w (stepOne a x u)) = ENNReal.ofReal (stepMean a w x) := by
  rw [lintegral_stepOne a x fun y => ENNReal.ofReal (w y), ← ENNReal.ofReal_mul (a.up x).2.1,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (a.up x).2.2),
    ← ENNReal.ofReal_add (mul_nonneg (a.up x).2.1 (hw _))
      (mul_nonneg (sub_nonneg.mpr (a.up x).2.2) (hw _))]
  rfl

theorem stepMean_neg (a : Strategy) (w : ℤ → ℝ) (y : ℤ) :
    stepMean a (fun y => w (-y)) y = stepMean a w (-y) := by
  simp only [stepMean, up_neg]
  rw [show -(y + 1) = -y - 1 by ring, show -(y - 1) = -y + 1 by ring]
  ring

/-- **Theorem 12 with an explicit constant**: `E[T_d(a)] ≥ d²/8` for every strategy `a`. -/
theorem sq_div_eight_le_expectedTime {d : ℕ} (hd : 0 < d) (a : Strategy) :
    ENNReal.ofReal (1 / 8 * (d : ℝ) ^ 2) ≤ expectedTime d a := by
  obtain ⟨w, hw, hw0, hwd, hstep⟩ := exists_side a hd
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (d : ℝ) ^ 2 / 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKd : K * (1 / (d : ℝ) ^ 2) = 1 / 2 := by rw [hK]; field_simp
  have key := potential_le_expectedTime d a
    (fun z => ENNReal.ofReal (K * w z.1 * w (-z.2))) (ENNReal.ofReal K) ENNReal.ofReal_ne_top
    (fun z => ENNReal.ofReal_le_ofReal ?_) (fun z hz => ?_) (fun z => ?_)
  · refine le_of_eq_of_le ?_ key
    simp only [neg_zero, hw0, hK]
    congr 1
    ring
  · have h1 := hw z.1
    have h2 := hw (-z.2)
    calc K * w z.1 * w (-z.2) ≤ K * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hK0) h2.2 h2.1 (by linarith)
      _ = K := by ring
  · have : w z.1 = 0 ∨ w (-z.2) = 0 := by
      unfold Met at hz
      rcases le_total (d : ℤ) z.1 with h | h
      · exact Or.inl (hwd _ h)
      · exact Or.inr (hwd _ (by omega))
    rcases this with h | h <;> simp [h]
  · have hE : ∫⁻ c, ENNReal.ofReal (K * w (stepPair a z c).1 * w (-(stepPair a z c).2)) =
        ENNReal.ofReal (K * stepMean a w z.1 * stepMean a w (-z.2)) := by
      rw [lintegral_stepPair a z fun z => ENNReal.ofReal (K * w z.1 * w (-z.2))]
      have hin : ∀ u : I, ∫⁻ v : I, ENNReal.ofReal
          (K * w (stepOne a z.1 u) * w (-(stepOne a z.2 v))) =
          ENNReal.ofReal (K * stepMean a w (-z.2)) * ENNReal.ofReal (w (stepOne a z.1 u)) := by
        intro u
        have h0 : 0 ≤ K * w (stepOne a z.1 u) := mul_nonneg hK0 (hw _).1
        simp_rw [ENNReal.ofReal_mul h0]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_stepMean a (w := fun y => w (-y)) (fun y => (hw _).1), stepMean_neg,
          ← ENNReal.ofReal_mul h0,
          ← ENNReal.ofReal_mul (mul_nonneg hK0 (stepMean_nonneg a (fun x => (hw x).1) _))]
        congr 1
        ring
      simp only [hin]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_stepMean a (fun x => (hw x).1),
        ← ENNReal.ofReal_mul (mul_nonneg hK0 (stepMean_nonneg a (fun x => (hw x).1) _))]
      congr 1
      ring
    rw [hE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (mul_nonneg (mul_nonneg hK0 (stepMean_nonneg a (fun x => (hw x).1) _))
        (stepMean_nonneg a (fun x => (hw x).1) _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have s1 := hstep z.1
    have s2 := hstep (-z.2)
    have n1 := stepMean_nonneg a (fun x => (hw x).1) z.1
    have hA := stepMean_le_one a (fun x => (hw x).2) z.1
    have h2 := hw (-z.2)
    have hε : 0 ≤ 1 / (d : ℝ) ^ 2 := by positivity
    generalize 1 / (d : ℝ) ^ 2 = ε at *
    generalize stepMean a w z.1 = A at *
    generalize stepMean a w (-z.2) = B at *
    generalize w z.1 = s at *
    generalize w (-z.2) = t at *
    have t1 : (s - ε) * t ≤ A * t := mul_le_mul_of_nonneg_right s1 h2.1
    have t2 : s * t - 2 * ε ≤ A * B := by
      nlinarith [mul_le_mul_of_nonneg_left s2 n1, mul_le_mul_of_nonneg_left h2.2 hε,
        mul_le_mul_of_nonneg_left hA hε]
    nlinarith [mul_le_mul_of_nonneg_left t2 hK0]

/-- `R_d ≥ d²/8` for every `d ≥ 1`. -/
theorem sq_div_eight_le_optimalTime {d : ℕ} (hd : 0 < d) :
    ENNReal.ofReal (1 / 8 * (d : ℝ) ^ 2) ≤ optimalTime d :=
  le_iInf fun a => sq_div_eight_le_expectedTime hd a

/-- **[Georgiou2026Symmetric], Theorem 12 (p. 29:11)**: `R_d = Ω(d²)`. -/
theorem georgiou2026_theorem12 : georgiou2026_theorem12_statement :=
  ⟨1 / 8, by norm_num, fun _ hd => sq_div_eight_le_optimalTime hd⟩

/-- **Theorem 12, for every strategy**: one constant serves every `d ≥ 1` and every admissible
strategy, also one that depends on `d`. -/
theorem georgiou2026_theorem12_forall :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ a : Strategy,
      ENNReal.ofReal (c * (d : ℝ) ^ 2) ≤ expectedTime d a :=
  ⟨1 / 8, by norm_num, fun _ hd a => sq_div_eight_le_expectedTime hd a⟩

/-- Theorem 12 in the model's measures: an algorithm that solves the instance `d` has an expected
time (`cost`), and so a rounded time, of at least `d²/8`. -/
theorem solver_time_lower (A : ℕ → Strategy) (w : LineWorld)
    (h : model_line_oblivious.Solves A w) :
    1 / 8 * (w.d : ℝ) ^ 2 ≤ model_line_oblivious.cost A w ∧
      1 / 8 * (w.d : ℝ) ^ 2 ≤ (model_line_oblivious.time A w : ℝ) := by
  have h1 : 1 / 8 * (w.d : ℝ) ^ 2 ≤ (expectedTime w.d (A w.d)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt h)).mp (sq_div_eight_le_expectedTime w.pos _)
  exact ⟨h1, h1.trans (Nat.le_ceil _)⟩

/-- **The survey's row**, `Θ(L²)` with `L = 2d`: the algorithm of Theorem 15 meets in expected time `O(L²)`, and every algorithm that
solves an instance needs expected time `Ω(L²)` on it (Theorem 12). -/
theorem georgiou2026_line_oblivious_row :
    Claims.symmetric_rendezvous_search.obligation_Georgiou2026Symmetric_line_oblivious_0
      model_line_oblivious model_line_oblivious_assumptions := by
  refine ⟨⟨truncatedAlgo, trivial, trivial, trivial, ⟨⟨22, fun w => ?_⟩, fun w _ => (truncatedAlgo_time w).1⟩,
    ⟨⟨1, one_pos⟩, trivial⟩, fun w _ => truncatedAlgo_solves w⟩, 32, fun a w _ h => ?_⟩
  · have h1 := (truncatedAlgo_time w).2.2
    show model_line_oblivious.time truncatedAlgo w ≤ 22 * (2 * w.d) ^ 2 + 22
    nlinarith [Nat.zero_le (w.d ^ 2)]
  · have h1 := (solver_time_lower a w h).2
    show (2 * w.d) ^ 2 ≤ 32 * model_line_oblivious.time a w
    have h2 : (((2 * w.d) ^ 2 : ℕ) : ℝ) ≤ ((32 * model_line_oblivious.time a w : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2

end MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious
