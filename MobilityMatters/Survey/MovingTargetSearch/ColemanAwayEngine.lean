module

public import MobilityMatters.Survey.MovingTargetSearch.ColemanAwayBounds
public import MobilityMatters.Survey.MovingTargetSearch.Shared.SourceInfdistLeg

@[expose] public section

/-!
Source: Coleman2024Linear, Algorithm 1, p.9; Lemma 2, p.6;
Lemmas 5–6, pp.9–10; Theorem 2, p.9 (upper-bound part).
| Source (Coleman2024Linear) | Lean name | Status |
| --- | --- | --- |
| Algorithm 1, p.9; Lemma 2, p.6: return and turning positions | SourcePlan | DEFINED |
| Algorithm 1, p.9: unit-speed alternating excursions | exists_sourcePlan, source_outward | PROVED |
| Lemmas 5–6, pp.9–10; Theorem 2, p.9: admissibility and distance-known capture upper bound | distance_engine | PROVED for SourcePlan |
SourcePlan fixes all return and turning positions, hence its unit-speed interpolation.
The trajectory keeps zigzagging after capture; the engine goal requires a meeting.
-/
namespace MobilityMatters.Survey.MovingTargetSearch.ColemanAway

open scoped BigOperators

open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Survey.MovingTargetSearch.Models

/-- A plan `p` is a source plan when, for every speed parameter `c` with `1 ≤ c`, the
  trajectory `p c` starts at `0`, is `1`-Lipschitz on times `s ≤ t` with `0 ≤ s` (the
  unit-speed condition), returns to `0` at each `c * returnTime guess n`, and reaches
  the turning position `(-1 : ℝ) ^ n * c * (guess n + (guess n - 1) * returnTime guess n)`
  at time `c * (returnTime guess n + (guess n + (guess n - 1) * returnTime guess n))`
  for every `n`. -/
def SourcePlan (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c →
    p c 0 = 0 ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → |p c t - p c s| ≤ t - s) ∧
    ∀ n : ℕ,
      p c (c * returnTime guess n) = 0 ∧
      p c (c * (returnTime guess n +
        (guess n + (guess n - 1) * returnTime guess n))) =
        (-1 : ℝ) ^ n * c * (guess n + (guess n - 1) * returnTime guess n)

/-- The index of the excursion containing time `t` for the end times `E`: when some
  `k` satisfies `t < E (k + 1)`, this is the least such `k`; otherwise it is `0`. -/
noncomputable def source_endIdx (E : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, t < E (k + 1) then Nat.find h else 0

/-- If `E` is unbounded in the sense that every `x` lies below some `E (k + 1)`, then
  the excursion index `source_endIdx E t` of `t` satisfies `t < E (source_endIdx E t + 1)`,
  i.e. `t` lies strictly before the end of its excursion. -/
lemma source_endIdx_lt {E : ℕ → ℝ} (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) (t : ℝ) : t < E (source_endIdx E t + 1) := by
  classical
  unfold source_endIdx
  rw [dite_eq_left (hunb t)]
  exact Nat.find_spec (hunb t)

/-- If `E` is unbounded (`hunb`) and `t < E (k + 1)`, then `source_endIdx E t ≤ k`:
  the least index whose next end exceeds `t` is no larger than any such `k`. -/
lemma source_endIdx_le {E : ℕ → ℝ} (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) {t : ℝ} {k : ℕ} (h : t < E (k + 1)) : source_endIdx E t ≤ k := by
  classical
  unfold source_endIdx
  rw [dite_eq_left (hunb t)]
  exact Nat.find_min' (hunb t) h

/-- If `E` is unbounded (`hunb`), `E 0 = 0`, and `0 ≤ t`, then
  `E (source_endIdx E t) ≤ t`: the start of the excursion containing `t` does not lie
  after `t`. -/
lemma source_endIdx_ge {E : ℕ → ℝ} (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) (hE0 : E 0 = 0) {t : ℝ} (ht : 0 ≤ t) : E (source_endIdx E t) ≤ t := by
  classical
  rcases Nat.eq_zero_or_pos (source_endIdx E t) with h | h
  · rw [h, hE0]; exact ht
  · have hmin : ¬ t < E (source_endIdx E t - 1 + 1) := by
      unfold source_endIdx
      rw [dite_eq_left (hunb t)]
      apply Nat.find_min (hunb t)
      have : source_endIdx E t = Nat.find (hunb t) := by unfold source_endIdx; rw [dite_eq_left (hunb t)]
      omega
    have he : source_endIdx E t - 1 + 1 = source_endIdx E t := by omega
    rw [he] at hmin
    exact not_lt.1 hmin

/-- If `E` is unbounded (`hunb`), monotone (`hmono`), and `E k ≤ t < E (k + 1)`, then
  the excursion index of `t` is exactly `k`. -/
lemma source_endIdx_eq {E : ℕ → ℝ} (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) (hmono : Monotone E) {t : ℝ} {k : ℕ} (h1 : E k ≤ t) (h2 : t < E (k + 1)) :
    source_endIdx E t = k := by
  apply le_antisymm (source_endIdx_le hunb h2)
  by_contra hlt
  push Not at hlt
  have := hmono (Nat.succ_le_of_lt hlt)
  have := source_endIdx_lt hunb t
  linarith

/-- On the way out of excursion `k`, the distance to the nearest end is the time since its
start (any monotone ends). -/
lemma source_infDist_leg {E : ℕ → ℝ} (hmono : Monotone E) (k : ℕ) {t : ℝ} (h1 : E k ≤ t)
    (h2 : t ≤ E k + (E (k + 1) - E k) / 2) : Metric.infDist t (Set.range E) = t - E k := by
  exact Shared.infDist_leg_of_monotone hmono k h1 h2

/-- The zigzag: excursion `k` on the side `(-1)^k`. -/
noncomputable def source_zzPos (E : ℕ → ℝ) (t : ℝ) : ℝ :=
  (-1) ^ (source_endIdx E t) * Metric.infDist t (Set.range E)

/-- The zigzag position `source_zzPos E` is `1`-Lipschitz on `0 ≤ s ≤ t`, provided
  `E 0 = 0`, `E` is monotone, and `E` is unbounded (`hunb`): the position moves at
  unit speed even across excursion boundaries. -/
lemma source_zzPos_lip {E : ℕ → ℝ} (hE0 : E 0 = 0) (hmono : Monotone E)
    (hunb : ∀ x : ℝ, ∃ k, x < E (k + 1)) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |source_zzPos E t - source_zzPos E s| ≤ t - s := by
  have hij : source_endIdx E s ≤ source_endIdx E t := source_endIdx_le hunb (lt_of_le_of_lt hst (source_endIdx_lt hunb t))
  have hlipD : |Metric.infDist t (Set.range E) - Metric.infDist s (Set.range E)| ≤ t - s := by
    have := (Metric.lipschitz_infDist_pt (Set.range E)).dist_le_mul t s
    have h' : |Metric.infDist t (Set.range E) - Metric.infDist s (Set.range E)| ≤ |t - s| := by
      simpa [Real.dist_eq] using this
    exact h'.trans (le_of_eq (abs_of_nonneg (by linarith)))
  rcases eq_or_lt_of_le hij with h | h
  · unfold source_zzPos
    rw [h, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact hlipD
  · unfold source_zzPos
    have h1 := source_endIdx_ge hunb hE0 (hs.trans hst)
    have h2 := source_endIdx_lt hunb s
    have h3 := hmono (Nat.succ_le_of_lt h)
    have hbt : Metric.infDist t (Set.range E) ≤ t - E (source_endIdx E t) := by
      have := Metric.infDist_le_dist_of_mem (x := t) (Set.mem_range_self (f := E) (source_endIdx E t))
      rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at this
    have hbs : Metric.infDist s (Set.range E) ≤ E (source_endIdx E s + 1) - s := by
      have := Metric.infDist_le_dist_of_mem (x := s)
        (Set.mem_range_self (f := E) (source_endIdx E s + 1))
      rwa [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at this
    calc |(-1) ^ source_endIdx E t * Metric.infDist t (Set.range E) -
          (-1) ^ source_endIdx E s * Metric.infDist s (Set.range E)|
        ≤ |(-1) ^ source_endIdx E t * Metric.infDist t (Set.range E)| +
          |(-1) ^ source_endIdx E s * Metric.infDist s (Set.range E)| := abs_sub _ _
      _ = Metric.infDist t (Set.range E) + Metric.infDist s (Set.range E) := by
          rw [abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, one_mul, one_mul,
            abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
      _ ≤ t - s := by linarith

/-- The `n`-th return time satisfies `(n : ℝ) ≤ returnTime guess n`; in particular
  return times grow at least linearly in `n`. -/
lemma source_time_ge (n : ℕ) : (n : ℝ) ≤ returnTime guess n := by
  induction n with
  | zero => simp [returnTime]
  | succ n ih =>
    have hg := four_le_guess n
    have ht := returnTime_nonneg (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k)) n
    have hm := mul_nonneg (by linarith : 0 ≤ guess n - 1) ht
    have hi := returnTime_increment guess n
    push_cast
    nlinarith

/-- For `1 ≤ c`, the scaled return times `fun n => c * returnTime guess n` are valid
  excursion end times: the first is `0`, the sequence is monotone, and it is
  unbounded in the sense that every `x` lies below some `c * returnTime guess (k + 1)`. -/
lemma source_ends (c : ℝ) (hc : 1 ≤ c) :
    (fun n => c * returnTime guess n) 0 = 0 ∧
    Monotone (fun n => c * returnTime guess n) ∧
    (∀ x : ℝ, ∃ k, x < c * returnTime guess (k + 1)) := by
  have ht := returnTime_nonneg (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k))
  refine ⟨by simp [returnTime], ?_, ?_⟩
  · exact (returnTime_mono (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k))).const_mul (by linarith)
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, ?_⟩
    have := source_time_ge (n + 1)
    have := mul_nonneg (by linarith : 0 ≤ c - 1) (ht (n + 1))
    push_cast at *
    nlinarith

/-- Some `p : ℝ → ℝ → ℝ` is a `SourcePlan`: the zigzag `source_zzPos` built from the
  scaled return times `fun n => c * returnTime guess n` satisfies all three
  requirements of `SourcePlan` for every `1 ≤ c`. -/
theorem exists_sourcePlan : ∃ p : ℝ → ℝ → ℝ, SourcePlan p := by
  refine ⟨fun c t => source_zzPos (fun n => c * returnTime guess n) t, ?_⟩
  intro c hc
  obtain ⟨hz, hm, hu⟩ := source_ends c hc
  refine ⟨?_, source_zzPos_lip hz hm hu, ?_⟩
  · have hzero : Metric.infDist (0 : ℝ) (Set.range (fun n => c * returnTime guess n)) = 0 :=
      Metric.infDist_zero_of_mem ⟨0, hz⟩
    simp only [source_zzPos, hzero, mul_zero]
  · intro n
    constructor
    · have hzero := Metric.infDist_zero_of_mem
        (Set.mem_range_self (f := fun n => c * returnTime guess n) n)
      simp only [source_zzPos, hzero, mul_zero]
    · let L := guess n + (guess n - 1) * returnTime guess n
      have hL : 0 < L := by
        have hg := four_le_guess n
        have ht := returnTime_nonneg (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k)) n
        have := mul_nonneg (by linarith : 0 ≤ guess n - 1) ht
        dsimp [L]; linarith
      have hi := returnTime_increment guess n
      have hc0 : 0 < c := by linarith
      have h1 : c * returnTime guess n ≤ c * (returnTime guess n + L) := by nlinarith
      have h2 : c * (returnTime guess n + L) < c * returnTime guess (n+1) := by
        dsimp [L] at *; nlinarith
      have h3 : c * (returnTime guess n + L) ≤ c * returnTime guess n +
          (c * returnTime guess (n+1) - c * returnTime guess n) / 2 := by
        dsimp [L] at *; nlinarith
      change (-1 : ℝ) ^ source_endIdx (fun n => c * returnTime guess n)
        (c * (returnTime guess n + L)) * Metric.infDist
        (c * (returnTime guess n + L)) (Set.range (fun n => c * returnTime guess n)) = _
      rw [source_endIdx_eq hu hm h1 h2, source_infDist_leg hm n h1 h3]
      dsimp [L]
      ring

/-- On the outward leg of excursion `n` — from `c * returnTime guess n` up to
  `c * (returnTime guess n + (guess n + (guess n - 1) * returnTime guess n))` — a
  source plan `p` moves at unit speed away from `0` on the side `(-1 : ℝ) ^ n`:
  `p c t = (-1 : ℝ) ^ n * (t - c * returnTime guess n)` for `t` in that interval,
  given `1 ≤ c`. -/
lemma source_outward (p : ℝ → ℝ → ℝ) (hp : SourcePlan p)
    (c : ℝ) (hc : 1 ≤ c) (n : ℕ) (t : ℝ)
    (hlo : c * returnTime guess n ≤ t)
    (hhi : t ≤ c * (returnTime guess n +
      (guess n + (guess n - 1) * returnTime guess n))) :
    p c t = (-1 : ℝ) ^ n * (t - c * returnTime guess n) := by
  obtain ⟨h0, hlip, he⟩ := hp c hc
  obtain ⟨ha, hb⟩ := he n
  have hnon : 0 ≤ c * returnTime guess n :=
    mul_nonneg (by linarith) (returnTime_nonneg
      (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k)) n)
  have h1 := hlip _ t hnon hlo
  have h2 := hlip t _ (hnon.trans hlo) hhi
  rw [ha, sub_zero, abs_le] at h1
  rw [hb, abs_le] at h2
  rcases neg_one_pow_eq_or ℝ n with hn | hn
  · rw [hn] at h2 ⊢; nlinarith [h1.2, h2.2]
  · rw [hn] at h2 ⊢; nlinarith [h1.1, h2.1]

/-- Any source plan `p` gives an admissible strategy for
  `axes_line_one_away_distance`, and that strategy captures every well-formed
  instance `w` (a target moving away on the line) within the engine's bound. -/
theorem distance_engine (p : ℝ → ℝ → ℝ) (hp : SourcePlan p) :
    Admissible axes_line_one_away_distance
      (lineStrategy 1 (fun w => p w.d) (fun w => speedBound w.u)) ∧
    ∀ w, WellFormed axes_line_one_away_distance w →
      CapturesWithin (lineStrategy 1 (fun w => p w.d) (fun w => speedBound w.u)) w := by
  constructor
  · apply lineStrategy_admissible axes_line_one_away_distance 1 rfl rfl
    · intro w hw
      exact (hp w.d hw.2.2.2.1).1
    · intro w hw
      exact (hp w.d hw.2.2.2.1).2.1
    · intro w w' _ _ hs
      have hd : w.d = w'.d := hs.2.2.1 rfl
      rw [hd]
  · intro w hw
    obtain ⟨hk, ⟨hm, hr⟩, ht, hd, hu, hu1⟩ := hw
    change w.toward = false at ht
    have hv : w.u < 1 := hu1 ht
    have hv0 : 0 < 1 - w.u := by linarith
    have hE : 1 ≤ 1 / (1 - w.u) := (le_div_iff₀ hv0).2 (by linarith)
    obtain ⟨n, hn, hg, hbound⟩ := round_bound (1 / (1-w.u)) hE w.ray hr
    have hsign : (-1 : ℝ) ^ n = side w := by
      rw [neg_one_pow_eq_pow_mod_two, hn]
      rcases (by omega : w.ray = 0 ∨ w.ray = 1) with h | h
      · simp [side, h]
      · simp [side, h]
    let tau := returnTime guess n
    let L := guess n + (guess n - 1) * tau
    let t := (w.d + w.d * tau) / (1 - w.u)
    have htau : 0 ≤ tau := returnTime_nonneg
      (fun k => (by linarith [four_le_guess k] : 1 ≤ guess k)) n
    have hguess : 1 ≤ (1 - w.u) * guess n := by
      have := (div_le_iff₀ hv0).1 hg
      nlinarith
    have hprod := mul_nonneg (by linarith : 0 ≤ (1-w.u) * guess n - 1)
      (by linarith : 0 ≤ 1 + tau)
    have ht0 : 0 ≤ t := div_nonneg
      (by nlinarith [mul_nonneg (by linarith : 0 ≤ w.d) htau]) hv0.le
    have hlo : w.d * tau ≤ t := by
      apply (le_div_iff₀ hv0).2
      have := mul_nonneg (by linarith : 0 ≤ w.d) (mul_nonneg hu htau)
      nlinarith
    have hhi : t ≤ w.d * (tau + L) := by
      apply (div_le_iff₀ hv0).2
      have := mul_nonneg (by linarith : 0 ≤ w.d) hprod
      dsimp [L] at *
      nlinarith
    have hpos := source_outward p hp w.d hd n t hlo hhi
    have heq : t - w.d * tau = w.d + w.u * t := by
      have hid : t * (1-w.u) = w.d + w.d * tau := div_mul_cancel₀ _ (ne_of_gt hv0)
      nlinarith
    refine ⟨t, ht0, ?_, ?_⟩
    · change t ≤ speedBound w.u * optTime w
      rw [optTime, ht]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb : 1 + tau ≤ speedBound w.u := by
        rw [speedBound_eq w.u hu hv]
        exact hbound
      calc t = (1 + tau) * (w.d / (1-w.u)) := capture_ratio_identity _ _ _
           _ ≤ speedBound w.u * (w.d / (1-w.u)) :=
             mul_le_mul_of_nonneg_right hb (div_nonneg (by linarith) hv0.le)
    · intro i
      change (!₂[p w.d t, 0] : EuclideanSpace ℝ (Fin 2)) = targetPos w t
      rw [targetPos_line hm hr, hpos, hsign, heq]
      simp [targetDist, ht]

end MobilityMatters.Survey.MovingTargetSearch.ColemanAway
