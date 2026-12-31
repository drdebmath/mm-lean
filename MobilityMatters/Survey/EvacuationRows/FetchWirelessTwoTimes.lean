module

public import MobilityMatters.Survey.EvacuationRows.FetchWirelessGap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Search-and-fetch with two wireless robots: Theorem 2.1 holds exactly for `α ≤ 2π/3` (hub task #7432)

[Georgiou2019SearchFetch] Theorem 2.1 (p. 6) claims the time `1 + π - α + 4 sin (α / 2)` for every known arc distance
`α ∈ [0, π]` of treasure and exit.  `FetchRows.lean` proves it for `α ≤ 2π/3`; `FetchWirelessRange.lean` and
`FetchWirelessGap.lean` refute it for `α ≥ 2.52`.  **It is false for every `α ∈ (2π/3, π]`**, for every algorithm
(`fetchWirelessTwoTimes_lower`), so at one `α ∈ [0, π]` it holds if and only if `α ≤ 2π/3`
(`fetchWirelessTwoTimes_wirelessRowAt_iff`).  No search attains the claimed time for any `α > 2π/3`.

**The argument** for `2π/3 < α ≤ 2.52`.  Let `β = π - α`, `c₁ = 2 sin (α / 2)`, `c₂ = 2 sin α`, `L = β + c₁ - c₂`, and
take a run in which nothing is found until just after `1 + L` (`fetchWirelessTwoTimes_exists_clear`).  The rules of
`FetchWirelessGap.lean` give (`FetchWirelessTwoTimesSilent`):
* one of `x - α, x, x + α` is visited by time `1 + L`, for every angle `x`;
* if a robot finds `x` at a time `Y > 1 + β` and `x - α`, `x + α` are unvisited, the other robot is within `1 + L - Y` of
  one of them.

1. A robot visits in a time `t` angles of measure at most `t` (`fetchWirelessTwoTimes_measure`).  The first rule needs
   measure `2π/3`, so no robot is away from the circle for longer than `2 L - 2π/3` (`fetchWirelessTwoTimes_gap`).
   Hence each robot stays in an arc of length `ℓ`, hardly more than `L` (`fetchWirelessTwoTimes_exists_hull`).
2. By the first rule the two arcs start at a distance `d ∈ [α - ℓ, ℓ]`.  In particular the robots are not nearly
   opposite, the case that was left open before.  All points between `d + ℓ - α` and `α`, measured from the start of the
   first arc, are visited, and their neighbours at arc distance `α` are not.
3. An arc of length `α - ℓ > β` at each end is visited by one robot only, so each robot makes a find after `1 + β` away
   from the end (`fetchWirelessTwoTimes_late`).  At the later of these two finds the second rule fails
   (`fetchWirelessTwoTimes_core`).

With `α = 2π/3 + η` all the margins are positive multiples of `η` to first order, so the argument reaches `2π/3`.

This supersedes the entries "OPEN" for `2π/3 < α < 2.52` in the docstrings of `FetchWirelessRange.lean` and
`FetchWirelessGap.lean`.  The value `-0.010` computed there for `α = 2.104` is an error of the grid, as was suspected.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] Theorem 2.1, p. 6, at one `α` | `fetchWirelessTwoTimes_not_wirelessRowAt` | FALSE; hypotheses `2π/3 < α`, `α ≤ π` |
| the same, both directions | `fetchWirelessTwoTimes_wirelessRowAt_iff` | PROVED: true iff `α ≤ 2π/3`; hypotheses `0 ≤ α`, `α ≤ π` |
| the same up to `A` | `fetchWirelessTwoTimes_wirelessRowUpTo_iff` | PROVED: true iff `A ≤ 2π/3`; hypothesis `A ≤ π` |
| the lower bound for one algorithm | `fetchWirelessTwoTimes_lower` | PROVED (ours); hypotheses: admissible, solves every placement at `α`, `2π/3 < α ≤ π` |
| a search that attains the bound for some `α > 2π/3` | `fetchWirelessTwoTimes_lower` | IMPOSSIBLE |
| the optimal time for `α > 2π/3` | — | NOT STATED |
-/

namespace MobilityMatters.Survey.EvacuationRows.FetchWirelessTwoTimes

open MeasureTheory
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationRows.Fetch
open MobilityMatters.Survey.EvacuationRows.FetchWirelessRange
open MobilityMatters.Survey.EvacuationRows.FetchWirelessGap
open MobilityMatters.Survey.EvacuationDisk (circlePoint dist_circlePoint_sq)
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion (norm_circlePoint)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-! ## Chords and arcs -/

/-- The distance of two points of the circle. -/
theorem fetchWirelessTwoTimes_dist (a b : ℝ) :
    dist (circlePoint a) (circlePoint b) = 2 * |Real.sin ((a - b) / 2)| := by
  have hsq : dist (circlePoint a) (circlePoint b) ^ 2 = (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [dist_circlePoint_sq, mul_pow, sq_abs]
    have h : Real.cos (a - b) = Real.cos (2 * ((a - b) / 2)) := by congr 1; ring
    rw [h, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp hsq

/-- Two points of the circle at distance at most `h` are at arc distance at most `(1 + h ^ 2 / 20) h`. -/
theorem fetchWirelessTwoTimes_near {a b h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1.02)
    (hd : dist (circlePoint a) (circlePoint b) ≤ h) :
    ∃ n : ℤ, |a - b - n * (2 * Real.pi)| ≤ (1 + h ^ 2 / 20) * h := by
  norm_num at h1
  refine exists_turn (by positivity) ?_
  have h2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_circlePoint_sq] at h2
  obtain ⟨y, hy⟩ : ∃ y, y = (1 + h ^ 2 / 20) * h := ⟨_, rfl⟩
  rw [← hy]
  have hc : 1 + h ^ 2 / 20 ≤ 1.053 := by norm_num; nlinarith
  have hc3 := pow_le_pow_left₀ (by positivity) hc 3
  norm_num at hc3
  have hy3 : y ^ 3 ≤ 6 / 5 * h ^ 3 := by
    rw [hy, mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs := Real.sin_ge_sub_cube (x := y / 2) (by rw [hy]; positivity)
  have hs' : h / 2 ≤ Real.sin (y / 2) := by
    have e : (y / 2) ^ 3 = y ^ 3 / 8 := by ring
    rw [e] at hs
    have e2 : y = h + h ^ 3 / 20 := by rw [hy]; ring
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) hs' 2
  have h4 : Real.cos y = Real.cos (2 * (y / 2)) := by congr 1; ring
  rw [h4, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (y / 2)]

/-- The angles of a point of the circle differ by full turns. -/
theorem fetchWirelessTwoTimes_same {a b : ℝ} (h : circlePoint a = circlePoint b) :
    ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := fetchWirelessTwoTimes_near (a := a) (b := b) le_rfl (by norm_num) (by rw [h, dist_self])
  refine ⟨n, ?_⟩
  rw [mul_zero] at hn
  linarith [abs_nonpos_iff.mp hn]

/-- Full turns do not change the point. -/
theorem fetchWirelessTwoTimes_turn (a : ℝ) (n : ℤ) : circlePoint (a + n * (2 * Real.pi)) = circlePoint a := by
  have h : dist (circlePoint (a + n * (2 * Real.pi))) (circlePoint a) ^ 2 = 0 := by
    rw [dist_circlePoint_sq, show a + n * (2 * Real.pi) - a = 0 + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
    ring
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

/-! ## The measure of what a robot visits -/

/-- A set of small diameter has a small measure of angles, away from the ends of the window. -/
theorem fetchWirelessTwoTimes_window {S : Set Point} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ h) (a : ℝ) :
    volume {φ : ℝ | a + 2 * h < φ ∧ φ < a + 2 * Real.pi - 2 * h ∧ circlePoint φ ∈ S} ≤
      ENNReal.ofReal ((1 + h ^ 2 / 20) * h) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨n, hn⟩ := fetchWirelessTwoTimes_near h0 (by norm_num; linarith) (hS _ x3 _ y3)
  have hC : (1 + h ^ 2 / 20) * h ≤ 2 * h := mul_le_mul_of_nonneg_right (by nlinarith) h0
  have hπ := Real.pi_pos
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
  subst hn0
  simpa using hn

/-- **A robot of speed `1` visits in a time `q - p` a set of angles of measure at most `q - p`.** -/
theorem fetchWirelessTwoTimes_measure {γ : ℝ → Point} (hγ : SpeedBounded 1 γ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (a : ℝ) :
    volume {φ : ℝ | a < φ ∧ φ < a + 2 * Real.pi ∧ ∃ t, p ≤ t ∧ t ≤ q ∧ γ t = circlePoint φ} ≤
      ENNReal.ofReal (q - p) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = q - p + ε / 2 := ⟨_, rfl⟩
  have l0 : 0 < l := by linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (l + l * (4 + l) * 2 / ε)
  have hz : 0 ≤ l * (4 + l) * 2 / (ε : ℝ) := by positivity
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = l / n := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have hnh : n * h = l := by rw [hh]; field_simp
  have h1 : h ≤ 1 := by rw [hh, div_le_one n0]; linarith
  have h2 : h * (4 + l) ≤ ε / 2 := by
    have h3 : l * (4 + l) * 2 / ε ≤ n := by linarith
    rw [div_le_iff₀ hε'] at h3
    rw [hh, div_mul_eq_mul_div, div_le_iff₀ n0]
    linarith
  let S : ℕ → Set Point := fun k => {x | ∃ t, p + k * h ≤ t ∧ t ≤ p + (k + 1) * h ∧ γ t = x}
  have hS : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, dist x y ≤ h := by
    rintro k x ⟨t, t1, t2, rfl⟩ y ⟨u, u1, u2, rfl⟩
    have hk : 0 ≤ k * h := by positivity
    rcases le_total t u with htu | htu
    · have := hγ t u (by linarith) htu
      linarith
    · have := hγ u t (by linarith) htu
      rw [dist_comm]
      linarith
  have hsub : {φ : ℝ | a < φ ∧ φ < a + 2 * Real.pi ∧ ∃ t, p ≤ t ∧ t ≤ q ∧ γ t = circlePoint φ} ⊆
      (Set.Icc a (a + 2 * h) ∪ Set.Icc (a + 2 * Real.pi - 2 * h) (a + 2 * Real.pi)) ∪
        ⋃ k ∈ Finset.range n, {φ : ℝ | a + 2 * h < φ ∧ φ < a + 2 * Real.pi - 2 * h ∧ circlePoint φ ∈ S k} := by
    rintro φ ⟨f1, f2, t, t1, t2, ht⟩
    by_cases c1 : φ ≤ a + 2 * h
    · exact Or.inl (Or.inl ⟨f1.le, c1⟩)
    by_cases c2 : a + 2 * Real.pi - 2 * h ≤ φ
    · exact Or.inl (Or.inr ⟨c2, f2.le⟩)
    refine Or.inr ?_
    have hx0 : 0 ≤ (t - p) / h := div_nonneg (by linarith) h0.le
    have k1 := Nat.floor_le hx0
    have k2 := Nat.lt_floor_add_one ((t - p) / h)
    rw [le_div_iff₀ h0] at k1
    rw [div_lt_iff₀ h0] at k2
    have k3 : ⌊(t - p) / h⌋₊ < n := by
      rw [Nat.floor_lt hx0, div_lt_iff₀ h0, hnh]
      linarith
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨_, k3, not_le.mp c1, not_le.mp c2, t, by linarith, by linarith, ht⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  have e1 : volume (Set.Icc a (a + 2 * h) ∪ Set.Icc (a + 2 * Real.pi - 2 * h) (a + 2 * Real.pi)) ≤
      ENNReal.ofReal (4 * h) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e2 : volume (⋃ k ∈ Finset.range n,
      {φ : ℝ | a + 2 * h < φ ∧ φ < a + 2 * Real.pi - 2 * h ∧ circlePoint φ ∈ S k}) ≤
      ENNReal.ofReal (n * ((1 + h ^ 2 / 20) * h)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => fetchWirelessTwoTimes_window h0.le h1 (hS k) a).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul n0.le, ENNReal.ofReal_natCast]
  refine (add_le_add e1 e2).trans ?_
  have e3 : ENNReal.ofReal (q - p) + (ε : ENNReal) = ENNReal.ofReal (q - p + ε) := by
    rw [ENNReal.ofReal_add (by linarith) hε'.le, ENNReal.ofReal_coe_nnreal]
  rw [e3, ← ENNReal.ofReal_add (by linarith) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e4 : n * ((1 + h ^ 2 / 20) * h) = l + h ^ 2 / 20 * l := by rw [← hnh]; ring
  have e5 : h ^ 2 / 20 * l ≤ h * l := mul_le_mul_of_nonneg_right (by nlinarith) l0.le
  rw [e4]
  linarith

/-- The angles within `σ` of a point. -/
theorem fetchWirelessTwoTimes_ball (x : Point) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) (a : ℝ) :
    volume {φ : ℝ | a < φ ∧ φ < a + 2 * Real.pi ∧ dist (circlePoint φ) x ≤ σ} ≤ ENNReal.ofReal (12 * σ) := by
  have hS : ∀ y ∈ {y : Point | dist y x ≤ σ}, ∀ z ∈ {y : Point | dist y x ≤ σ}, dist y z ≤ 2 * σ := by
    intro y hy z hz
    have hy : dist y x ≤ σ := hy
    have hz : dist z x ≤ σ := hz
    linarith [dist_triangle_right y z x]
  have hsub : {φ : ℝ | a < φ ∧ φ < a + 2 * Real.pi ∧ dist (circlePoint φ) x ≤ σ} ⊆
      (Set.Icc a (a + 2 * (2 * σ)) ∪ Set.Icc (a + 2 * Real.pi - 2 * (2 * σ)) (a + 2 * Real.pi)) ∪
        {φ : ℝ | a + 2 * (2 * σ) < φ ∧ φ < a + 2 * Real.pi - 2 * (2 * σ) ∧
          circlePoint φ ∈ {y : Point | dist y x ≤ σ}} := by
    rintro φ ⟨f1, f2, hφ⟩
    by_cases c1 : φ ≤ a + 2 * (2 * σ)
    · exact Or.inl (Or.inl ⟨f1.le, c1⟩)
    by_cases c2 : a + 2 * Real.pi - 2 * (2 * σ) ≤ φ
    · exact Or.inl (Or.inr ⟨c2, f2.le⟩)
    exact Or.inr ⟨not_le.mp c1, not_le.mp c2, hφ⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _)
    (fetchWirelessTwoTimes_window (by linarith) (by linarith) hS a)).trans ?_
  have hp : 0 ≤ (1 + (2 * σ) ^ 2 / 20) * (2 * σ) := by positivity
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 + (2 * σ) ^ 2 / 20) * (2 * σ) ≤ 2 * (2 * σ) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  linarith

/-- Turning the window. -/
theorem fetchWirelessTwoTimes_shift (Q : ℝ → Prop) (c : ℝ) :
    volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ Q (φ + c)} = volume {φ : ℝ | c < φ ∧ φ < c + 2 * Real.pi ∧ Q φ} := by
  rw [← measure_preimage_add_right volume c {φ : ℝ | c < φ ∧ φ < c + 2 * Real.pi ∧ Q φ}]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- The measure of a union of two conditions. -/
theorem fetchWirelessTwoTimes_or {P Q : ℝ → Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ P φ} ≤ ENNReal.ofReal a)
    (hQ : volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ Q φ} ≤ ENNReal.ofReal b) :
    volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ (P φ ∨ Q φ)} ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hP hQ))
  rintro φ ⟨h1, h2, h | h⟩
  · exact Or.inl ⟨h1, h2, h⟩
  · exact Or.inr ⟨h1, h2, h⟩

/-- Sets that cover the circle have total measure at least `2 π`. -/
theorem fetchWirelessTwoTimes_count {ι : Type} [Fintype ι] (P : ι → ℝ → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hP : ∀ k, volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ P k φ} ≤ ENNReal.ofReal b)
    (h : ∀ φ, ∃ k, P k φ) : 2 * Real.pi ≤ Fintype.card ι * b := by
  have h1 : Set.Ioo 0 (2 * Real.pi) ⊆ ⋃ k, {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ P k φ} := by
    rintro φ ⟨f1, f2⟩
    obtain ⟨k, hk⟩ := h φ
    exact Set.mem_iUnion.mpr ⟨k, f1, f2, hk⟩
  have h2 := (measure_mono (μ := volume) h1).trans ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun k _ => hP k))
  rw [Real.volume_Ioo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), sub_zero] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-! ## The silent run -/

/-- Robot `i` is at the angle `φ` at some time in `[1, T)`. -/
def fetchWirelessTwoTimes_Seen (r : Fin 2 → ℝ → Point) (T : ℝ) (i : Fin 2) (φ : ℝ) : Prop :=
  ∃ t, 1 ≤ t ∧ t < T ∧ r i t = circlePoint φ

/-- **What a silent run satisfies** up to time `1 + L₁`, `L₁ > L = M - c 2 - 1`. -/
structure FetchWirelessTwoTimesSilent (r : Fin 2 → ℝ → Point) (α β L L₁ : ℝ) : Prop where
  speed : ∀ i, SpeedBounded 1 (r i)
  early : ∀ i t x, 0 ≤ t → t < 1 → r i t ≠ circlePoint x
  triple : ∀ x, ∃ i, fetchWirelessTwoTimes_Seen r (1 + L₁) i (x - α) ∨ fetchWirelessTwoTimes_Seen r (1 + L₁) i x ∨
    fetchWirelessTwoTimes_Seen r (1 + L₁) i (x + α)
  middle : ∀ i j x Y, j ≠ i → 1 + β < Y → Y < 1 + L₁ → r i Y = circlePoint x →
    fetchWirelessGap_Avoid r (circlePoint x) Y → fetchWirelessGap_Avoid r (circlePoint (x - α)) Y →
    fetchWirelessGap_Avoid r (circlePoint (x + α)) Y →
    dist (r j Y) (circlePoint (x + α)) ≤ 1 + L - Y ∨ dist (r j Y) (circlePoint (x - α)) ≤ 1 + L - Y

/-- The placement with the treasure at the angle `x` and the exit at `x + α`. -/
theorem fetchWirelessTwoTimes_wf (x : ℝ) {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) :
    (⟨circlePoint x, circlePoint (x + α), α⟩ : FetchInstance).WellFormed := by
  have h := fetchWirelessGap_pt_wf x h0 hπ 0
  unfold fetchWirelessGap_pt at h
  simpa using h

/-- **A run can stay silent until `1 + y`**, for `y = n / 200` with `n ≤ 281`. -/
theorem fetchWirelessTwoTimes_exists_clear {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ} (h0 : 0 ≤ α)
    (hπ : α ≤ Real.pi) (n : ℕ) (hn : n ≤ 281) :
    ∃ w : FetchInstance, w.WellFormed ∧ w.α = α ∧ Clear A w (1 + n / 200) := by
  induction n with
  | zero =>
    refine ⟨_, fetchWirelessTwoTimes_wf 0 h0 hπ, rfl, ?_⟩
    simpa using clear_one hA (fetchWirelessTwoTimes_wf 0 h0 hπ)
  | succ n ih =>
    obtain ⟨w, hw, hα, hc⟩ := ih (by omega)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = n / 200 := ⟨_, rfl⟩
    have hn' : (n : ℝ) ≤ 280 := by exact_mod_cast (by omega : n ≤ 280)
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have y1 : y ≤ 7 / 5 := by rw [hy]; linarith
    rw [← hy] at hc
    have e : 1 + ((n + 1 : ℕ) : ℝ) / 200 = 1 + y + 1 / 200 := by rw [hy]; push_cast; ring
    rw [e]
    obtain ⟨φ, hφ⟩ : ∃ φ, ∀ k : Fin 2 × Fin 2,
        ¬ ((∃ t, 1 ≤ t ∧ t ≤ 1 + y ∧ A.γ w k.2 t = circlePoint (φ + (k.1 : ℕ) * α)) ∨
          dist (circlePoint (φ + (k.1 : ℕ) * α)) (A.γ w k.2 (1 + y)) ≤ 1 / 200) := by
      by_contra hno
      push Not at hno
      have h := fetchWirelessTwoTimes_count (b := y + 12 * (1 / 200)) (fun (k : Fin 2 × Fin 2) φ =>
        (∃ t, 1 ≤ t ∧ t ≤ 1 + y ∧ A.γ w k.2 t = circlePoint (φ + (k.1 : ℕ) * α)) ∨
          dist (circlePoint (φ + (k.1 : ℕ) * α)) (A.γ w k.2 (1 + y)) ≤ 1 / 200) (by linarith)
        (fun k => ?_) hno
      · simp only [Fintype.card_prod, Fintype.card_fin] at h
        push_cast at h
        linarith [Real.pi_gt_three]
      · refine fetchWirelessTwoTimes_or y0 (by norm_num) ?_ ?_
        · rw [fetchWirelessTwoTimes_shift
            (fun φ => ∃ t, 1 ≤ t ∧ t ≤ 1 + y ∧ A.γ w k.2 t = circlePoint φ)]
          have h := fetchWirelessTwoTimes_measure (hA.speedBounded hw k.2) (p := 1) (q := 1 + y) (by norm_num)
            (by linarith) ((k.1 : ℕ) * α)
          rwa [add_sub_cancel_left] at h
        · rw [fetchWirelessTwoTimes_shift (fun φ => dist (circlePoint φ) (A.γ w k.2 (1 + y)) ≤ 1 / 200)]
          exact fetchWirelessTwoTimes_ball _ (by norm_num) (by norm_num) _
    have hw' := fetchWirelessTwoTimes_wf φ h0 hπ
    refine ⟨_, hw', rfl, ?_⟩
    have hbad : ∀ j v, 0 ≤ v → v < 1 + y + 1 / 200 → Clear A ⟨circlePoint φ, circlePoint (φ + α), α⟩ v →
        ∀ k : Fin 2, A.γ ⟨circlePoint φ, circlePoint (φ + α), α⟩ j v ≠ circlePoint (φ + (k : ℕ) * α) := by
      intro j v hv hvu hcl k hk
      have hv1 : 1 ≤ v := by
        by_contra hlt
        have h := hA.speedBounded hw' j 0 v le_rfl hv
        rw [hA.start _ hw' j, dist_zero_left, hk, norm_circlePoint] at h
        linarith
      have hφ' := hφ (k, j)
      simp only [not_or, not_exists, not_and, not_le] at hφ'
      rcases le_total v (1 + y) with h | h
      · have hag := agree_of_clear hA hw hw' hα hv (fun i t a b => hc i t a (b.trans_le h)) hcl j v hv le_rfl
        exact hφ'.1 v hv1 h (hag.trans hk)
      · have hag := agree_of_clear hA hw hw' hα (by linarith : 0 ≤ 1 + y) hc
          (fun i t a b => hcl i t a (b.trans_le h)) j (1 + y) (by linarith) le_rfl
        have h1 := hA.speedBounded hw' j (1 + y) v (by linarith) h
        rw [hk, ← hag, dist_comm] at h1
        linarith [hφ'.2]
    intro j v hv hvu
    by_contra hno
    have hno' : A.γ ⟨circlePoint φ, circlePoint (φ + α), α⟩ j v = circlePoint φ ∨
        A.γ ⟨circlePoint φ, circlePoint (φ + α), α⟩ j v = circlePoint (φ + α) := by
      by_contra h
      exact hno ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩
    obtain ⟨Y, hY0, ⟨i, hi⟩, hmin⟩ := exists_first_visit
      (γ := A.γ ⟨circlePoint φ, circlePoint (φ + α), α⟩) (fun j => hA.speedBounded hw' j) ⟨v, hv, j, hno'⟩
    have hYv : Y ≤ v := by
      by_contra hlt
      have h := hmin j v hv (not_le.mp hlt)
      exact hno'.elim h.1 h.2
    rcases hi with hi | hi
    · exact hbad i Y hY0 (hYv.trans_lt hvu) hmin 0 (by simpa using hi)
    · exact hbad i Y hY0 (hYv.trans_lt hvu) hmin 1 (by simpa using hi)

/-- **The silent run of an algorithm that meets the claimed time.** -/
theorem fetchWirelessTwoTimes_silent {A : FetchStrategy} (hA : A.Admissible .wireless) {α β L L₁ : ℝ}
    (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) (hβ : β = Real.pi - α)
    (hL : L = β + 2 * Real.sin (α / 2) - 2 * Real.sin α) (hsin : Real.sin α ≤ Real.sin (α / 2)) (hLL : L < L₁)
    (hL1 : L₁ ≤ 7 / 5) (hR : fetchWirelessGap_Reaches A α (1 + Real.pi - α + 2 * Real.sin (α / 2))) :
    ∃ r, FetchWirelessTwoTimesSilent r α β L L₁ := by
  obtain ⟨w, hw, hα, hc⟩ := fetchWirelessTwoTimes_exists_clear hA h0 hπ 280 (by norm_num)
  have hc : Clear A w (1 + L₁) := fun j v h1 h2 => hc j v h1 (by push_cast; linarith)
  have s0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have s1 : 0 ≤ Real.sin (α / 2) := s0.trans hsin
  have hL0 : 0 ≤ L := by rw [hL, hβ]; linarith
  have hM : 1 + Real.pi - α + 2 * Real.sin (α / 2) = 1 + β + 2 * Real.sin (α / 2) := by rw [hβ]; ring
  rw [hM] at hR
  have c1 : fetchWirelessGap_chord α 1 = 2 * Real.sin (α / 2) := by
    unfold fetchWirelessGap_chord
    rw [Nat.cast_one, one_mul, abs_of_nonneg (by linarith)]
  have c2 : fetchWirelessGap_chord α 2 = 2 * Real.sin α := by
    unfold fetchWirelessGap_chord
    rw [show ((2 : ℕ) : ℝ) * α / 2 = α by push_cast; ring, abs_of_nonneg (by linarith)]
  have early : ∀ i t x, 0 ≤ t → t < 1 → A.γ w i t ≠ circlePoint x := by
    intro i t x ht ht1 h
    have h1 := hA.speedBounded hw i 0 t le_rfl ht
    rw [hA.start _ hw i, dist_zero_left, h, norm_circlePoint] at h1
    linarith
  refine ⟨A.γ w, fun i => hA.speedBounded hw i, early, ?_, ?_⟩
  · intro x
    by_contra hno
    push Not at hno
    have av : ∀ k, k ≤ 2 → fetchWirelessGap_Avoid (A.γ w) (fetchWirelessGap_pt (x - α) α k) (1 + L₁) := by
      intro k hk i t ht ht1 h
      have h1 : 1 ≤ t := by
        by_contra hlt
        exact early i t _ ht (not_le.mp hlt) h
      unfold fetchWirelessGap_pt at h
      interval_cases k
      · exact (hno i).1 ⟨t, h1, ht1, by rw [h]; congr 1; push_cast; ring⟩
      · exact (hno i).2.1 ⟨t, h1, ht1, by rw [h]; congr 1; push_cast; ring⟩
      · exact (hno i).2.2 ⟨t, h1, ht1, by rw [h]; congr 1; push_cast; ring⟩
    have hwf := fetchWirelessGap_pt_wf (x - α) h0 hπ
    obtain ⟨ι, τ, V, D, H⟩ := fetchWirelessGap_exists_run hA (s := 0) (N := 2) hR (by norm_num)
      (fetchWirelessGap_dist_pt (x - α) α) hwf hw hα hc le_rfl (by linarith) (by linarith)
      (fun k hk => fetchWirelessGap_transfer hA hw (hwf k) hα hc (av k (by omega)) (av (k + 1) (by omega)))
    obtain ⟨v, -, hv, ht⟩ := fetchWirelessGap_triple H (by rw [c1]; linarith) (by rw [c1, c2]; linarith) (a := 0)
      (by norm_num)
    have h1 := H.late v hv
    rw [c2] at ht
    linarith
  · intro i j x Y hij hY hY1 hi hx hm hp
    have hwp := wf_symm (fetchWirelessTwoTimes_wf x h0 hπ)
    have hwm := fetchWirelessTwoTimes_wf (x - α) h0 hπ
    rw [sub_add_cancel] at hwm
    have hd : 2 * Real.sin α ≤ dist (circlePoint (x + α)) (circlePoint (x - α)) := by
      rw [fetchWirelessTwoTimes_dist, show (x + α - (x - α)) / 2 = α by ring, abs_of_nonneg s0]
    have hβ0 : 0 ≤ β := by rw [hβ]; linarith
    have h := fetchWirelessGap_middle hA hR hw hα (by linarith : 0 ≤ Y)
      (fun k t a b => hc k t a (b.trans hY1)) hwp hwm hd hij hi hx hp hm (by linarith)
    have e : 1 + β + 2 * Real.sin (α / 2) - 2 * Real.sin α - Y = 1 + L - Y := by rw [hL]; ring
    rwa [e] at h

/-! ## Each robot stays within an arc hardly longer than its walk -/

/-- **A robot is not away from the circle for long**: the triples `x - α, x, x + α` need `2 π / 3` of visited angles. -/
theorem fetchWirelessTwoTimes_gap {r : Fin 2 → ℝ → Point} {α β L L₁ g : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (hg0 : 0 ≤ g) (hg : 2 * L₁ - g < 2 * Real.pi / 3) (i : Fin 2) {s : ℝ}
    (hs : 1 ≤ s) (hs' : s + g ≤ 1 + L₁) : ∃ t φ, s ≤ t ∧ t ≤ s + g ∧ r i t = circlePoint φ := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := ⟨1 - i, by omega⟩
  let c : Fin 3 → ℝ := ![-α, 0, α]
  let Q : ℝ → Prop := fun φ => ((∃ t, 1 ≤ t ∧ t ≤ s ∧ r i t = circlePoint φ) ∨
    (∃ t, s + g ≤ t ∧ t ≤ 1 + L₁ ∧ r i t = circlePoint φ)) ∨ (∃ t, 1 ≤ t ∧ t ≤ 1 + L₁ ∧ r j t = circlePoint φ)
  have hQ : ∀ k φ, fetchWirelessTwoTimes_Seen r (1 + L₁) k φ → Q φ := by
    rintro k φ ⟨t, t1, t2, ht⟩
    by_cases hk : k = i
    · subst hk
      left
      rcases le_total t s with h | h
      · exact Or.inl ⟨t, t1, h, ht⟩
      · refine Or.inr ⟨t, ?_, t2.le, ht⟩
        by_contra h'
        exact hno t φ h (not_le.mp h').le ht
    · obtain rfl : k = j := by omega
      exact Or.inr ⟨t, t1, t2.le, ht⟩
  have h := fetchWirelessTwoTimes_count (b := s - 1 + (1 + L₁ - (s + g)) + (1 + L₁ - 1))
    (fun (k : Fin 3) φ => Q (φ + c k)) (by linarith) (fun k => ?_) (fun φ => ?_)
  · simp only [Fintype.card_fin] at h
    push_cast at h
    linarith
  · have m : ∀ (l : Fin 2) (p q : ℝ), 1 ≤ p → p ≤ q →
        volume {φ : ℝ | 0 < φ ∧ φ < 2 * Real.pi ∧ ∃ t, p ≤ t ∧ t ≤ q ∧ r l t = circlePoint (φ + c k)} ≤
          ENNReal.ofReal (q - p) := by
      intro l p q hp hpq
      rw [fetchWirelessTwoTimes_shift (fun φ => ∃ t, p ≤ t ∧ t ≤ q ∧ r l t = circlePoint φ)]
      exact fetchWirelessTwoTimes_measure (H.speed l) (by linarith) hpq _
    exact fetchWirelessTwoTimes_or (by linarith) (by linarith)
      (fetchWirelessTwoTimes_or (by linarith) (by linarith) (m i 1 s le_rfl hs) (m i _ _ (by linarith) hs'))
      (m j 1 _ le_rfl (by linarith))
  · obtain ⟨k, h | h | h⟩ := H.triple φ
    · exact ⟨0, hQ k _ (by simpa [c, sub_eq_add_neg] using h)⟩
    · exact ⟨1, hQ k _ (by simpa [c] using h)⟩
    · exact ⟨2, hQ k _ (by simpa [c] using h)⟩

/-- Between two visits the angle changes by little more than the time. -/
theorem fetchWirelessTwoTimes_span {r : Fin 2 → ℝ → Point} {α β L L₁ g : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (hg0 : 0 < g) (hg1 : 3 / 2 * g ≤ 1.02)
    (hg : 2 * L₁ - g < 2 * Real.pi / 3) (i : Fin 2) (n : ℕ) : ∀ t t' φ φ', 1 ≤ t → t ≤ t' → t' ≤ 1 + L₁ →
      r i t = circlePoint φ → r i t' = circlePoint φ' → t' - t ≤ 3 / 2 * g + n * (g / 2) →
      ∃ k : ℤ, |φ' - φ - k * (2 * Real.pi)| ≤ (1 + (3 / 2 * g) ^ 2 / 20) * (t' - t) := by
  have short : ∀ t t' φ φ', 1 ≤ t → t ≤ t' → r i t = circlePoint φ → r i t' = circlePoint φ' →
      t' - t ≤ 3 / 2 * g → ∃ k : ℤ, |φ' - φ - k * (2 * Real.pi)| ≤ (1 + (3 / 2 * g) ^ 2 / 20) * (t' - t) := by
    intro t t' φ φ' h1 h2 h3 h4 h5
    have hd := H.speed i t t' (by linarith) h2
    rw [h3, h4, dist_comm, one_mul] at hd
    obtain ⟨k, hk⟩ := fetchWirelessTwoTimes_near (by linarith) (h5.trans hg1) hd
    refine ⟨k, hk.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))⟩
    have := pow_le_pow_left₀ (by linarith) h5 2
    linarith
  induction n with
  | zero =>
    intro t t' φ φ' h1 h2 _ h3 h4 h5
    exact short t t' φ φ' h1 h2 h3 h4 (by simpa using h5)
  | succ n ih =>
    intro t t' φ φ' h1 h2 h2' h3 h4 h5
    by_cases hs : t' - t ≤ 3 / 2 * g
    · exact short t t' φ φ' h1 h2 h3 h4 hs
    have hs := not_le.mp hs
    obtain ⟨u, ψ, u1, u2, hu⟩ := fetchWirelessTwoTimes_gap H hg0.le hg i (s := t + g / 2) (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := short t u φ ψ h1 (by linarith) h3 hu (by linarith)
    push_cast at h5
    obtain ⟨l, hl⟩ := ih u t' ψ φ' (by linarith) (by linarith) h2' hu h4 (by linarith)
    refine ⟨k + l, ?_⟩
    have e : φ' - φ - ((k + l : ℤ) : ℝ) * (2 * Real.pi) =
        (φ' - ψ - l * (2 * Real.pi)) + (ψ - φ - k * (2 * Real.pi)) := by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add hl hk).trans (le_of_eq ?_))
    ring

/-- All angles of robot `i` before time `T` are in the arc `[a, a + ℓ]`. -/
def fetchWirelessTwoTimes_Hull (r : Fin 2 → ℝ → Point) (T : ℝ) (i : Fin 2) (a ℓ : ℝ) : Prop :=
  ∀ φ, fetchWirelessTwoTimes_Seen r T i φ → ∃ n : ℤ, a ≤ φ + n * (2 * Real.pi) ∧ φ + n * (2 * Real.pi) ≤ a + ℓ

/-- **The arc of a robot.** -/
theorem fetchWirelessTwoTimes_exists_hull {r : Fin 2 → ℝ → Point} {α β L L₁ g ℓ : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (hg0 : 0 < g) (hg1 : 3 / 2 * g ≤ 1.02)
    (hg : 2 * L₁ - g < 2 * Real.pi / 3) (hℓ : (1 + (3 / 2 * g) ^ 2 / 20) * L₁ ≤ ℓ) (hℓ3 : 3 * ℓ < 2 * Real.pi)
    (i : Fin 2) : ∃ a, fetchWirelessTwoTimes_Hull r (1 + L₁) i a ℓ := by
  have pair : ∀ φ φ', fetchWirelessTwoTimes_Seen r (1 + L₁) i φ → fetchWirelessTwoTimes_Seen r (1 + L₁) i φ' →
      ∃ k : ℤ, |φ' - φ - k * (2 * Real.pi)| ≤ ℓ := by
    rintro φ φ' ⟨t, t1, t2, ht⟩ ⟨t', t1', t2', ht'⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (L₁ / (g / 2))
    rw [div_le_iff₀ (by linarith)] at hn
    have hC : 0 ≤ 1 + (3 / 2 * g) ^ 2 / 20 := by positivity
    rcases le_total t t' with h | h
    · obtain ⟨k, hk⟩ := fetchWirelessTwoTimes_span H hg0 hg1 hg i n t t' φ φ' t1 h t2'.le ht ht' (by linarith)
      exact ⟨k, hk.trans ((mul_le_mul_of_nonneg_left (by linarith) hC).trans hℓ)⟩
    · obtain ⟨k, hk⟩ := fetchWirelessTwoTimes_span H hg0 hg1 hg i n t' t φ' φ t1' h t2.le ht' ht (by linarith)
      refine ⟨-k, ?_⟩
      have e : φ' - φ - ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(φ - φ' - k * (2 * Real.pi)) := by push_cast; ring
      rw [e, abs_neg]
      exact hk.trans ((mul_le_mul_of_nonneg_left (by linarith) hC).trans hℓ)
  by_cases hne : ∃ φ₀, fetchWirelessTwoTimes_Seen r (1 + L₁) i φ₀
  swap
  · exact ⟨0, fun φ hφ => absurd ⟨φ, hφ⟩ hne⟩
  obtain ⟨φ₀, h₀⟩ := hne
  let U : Set ℝ := {u | |u - φ₀| ≤ ℓ ∧ fetchWirelessTwoTimes_Seen r (1 + L₁) i u}
  have hbdd : BddBelow U := ⟨φ₀ - ℓ, fun u hu => by linarith [(abs_le.mp hu.1).1]⟩
  have hℓ0 : 0 ≤ ℓ := by
    obtain ⟨k, hk⟩ := pair _ _ h₀ h₀
    exact (abs_nonneg _).trans hk
  have hU0 : U.Nonempty := ⟨φ₀, by simpa using hℓ0, h₀⟩
  refine ⟨sInf U, fun φ hφ => ?_⟩
  obtain ⟨k, hk⟩ := pair _ _ h₀ hφ
  obtain ⟨t, t1, t2, ht⟩ := hφ
  have hu : φ + (-k : ℤ) * (2 * Real.pi) ∈ U := by
    refine ⟨?_, t, t1, t2, by rw [ht, fetchWirelessTwoTimes_turn]⟩
    have e : φ + ((-k : ℤ) : ℝ) * (2 * Real.pi) - φ₀ = φ - φ₀ - k * (2 * Real.pi) := by push_cast; ring
    rwa [e]
  refine ⟨-k, csInf_le hbdd hu, ?_⟩
  have h2 : φ + (-k : ℤ) * (2 * Real.pi) - ℓ ≤ sInf U := by
    refine le_csInf hU0 fun v hv => ?_
    obtain ⟨m, hm⟩ := pair _ _ hv.2 hu.2
    obtain ⟨m1, m2⟩ := abs_le.mp hm
    obtain ⟨u1, u2⟩ := abs_le.mp hu.1
    obtain ⟨v1, v2⟩ := abs_le.mp hv.1
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith [Real.pi_pos]
    subst hm0
    simp only [Int.cast_zero, zero_mul, sub_zero] at m2
    linarith
  linarith

/-- An angle outside the arc is not visited. -/
theorem fetchWirelessTwoTimes_Hull.unseen {r : Fin 2 → ℝ → Point} {T a ℓ φ : ℝ} {i : Fin 2}
    (h : fetchWirelessTwoTimes_Hull r T i a ℓ) (m : ℤ) (h1 : a + ℓ < φ + m * (2 * Real.pi))
    (h2 : φ + m * (2 * Real.pi) < a + 2 * Real.pi) : ¬ fetchWirelessTwoTimes_Seen r T i φ := by
  intro hs
  obtain ⟨n, n1, n2⟩ := h φ hs
  have hπ := Real.pi_pos
  rcases le_or_gt m n with hl | hl
  · have : (m : ℝ) ≤ n := by exact_mod_cast hl
    nlinarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : n + 1 ≤ m)
    nlinarith

/-! ## The contradiction -/

/-- **The numbers** of the argument: `ℓ` bounds the arcs of the robots, `lam` is the length left out at an end. -/
structure FetchWirelessTwoTimesNumbers (α β L L₁ ℓ lam : ℝ) : Prop where
  beta : β = Real.pi - α
  alpha₀ : 2 * Real.pi / 3 < α
  alpha₁ : α < Real.pi
  lt : L < L₁
  beta_lt : β < L₁
  small : L₁ < 1.73
  small' : 2 * (L₁ - β) < 1.73
  arc₀ : 0 ≤ ℓ
  arc₁ : ℓ < 2 * α - Real.pi
  arc₂ : α + ℓ ≤ 4 * Real.pi / 3
  lam₀ : 0 < lam
  lam₁ : lam < α - ℓ - β
  chord : L - β ≤ 2 * Real.sin lam

/-- Two points at an angle between `2 π / 3` and `4 π / 3` are far apart. -/
theorem fetchWirelessTwoTimes_far {x y : ℝ} (h1 : 2 * Real.pi / 3 ≤ x - y) (h2 : x - y ≤ 4 * Real.pi / 3) :
    1.73 < dist (circlePoint x) (circlePoint y) := by
  rw [fetchWirelessTwoTimes_dist]
  have hπ := Real.pi_pos
  have h3 : Real.sin (Real.pi / 3) ≤ Real.sin ((x - y) / 2) := by
    rcases le_total ((x - y) / 2) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub ((x - y) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_three] at h3
  have h4 : (1.7301 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5 := le_abs_self (Real.sin ((x - y) / 2))
  norm_num at h4 ⊢
  linarith

/-- A robot that visits `e` cannot be near a point far from `e` after a find. -/
theorem fetchWirelessTwoTimes_no_far {r : Fin 2 → ℝ → Point} {α β L L₁ ℓ lam : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (N : FetchWirelessTwoTimesNumbers α β L L₁ ℓ lam) {i : Fin 2}
    {e : ℝ} (he : fetchWirelessTwoTimes_Seen r (1 + L₁) i e) {Y : ℝ} (hY : 1 + β < Y) (hY1 : Y < 1 + L₁) {z : Point}
    (hz : dist (r i Y) z ≤ 1 + L - Y) (hfar : 1.73 < dist (circlePoint e) z) : False := by
  obtain ⟨v, v1, v2, hv⟩ := he
  have hβ : 0 < β := by linarith [N.beta, N.alpha₁]
  have ht := dist_triangle (circlePoint e) (r i Y) z
  have s1 := N.small
  have s2 := N.small'
  have s3 := N.lt
  norm_num at s1 s2 hfar
  rcases le_total v Y with h | h
  · have hd := H.speed i v Y (by linarith) h
    rw [hv] at hd
    linarith
  · have hd := H.speed i Y v (by linarith) h
    rw [hv, dist_comm] at hd
    linarith

/-- **A late find**: on an arc longer than `β` that only robot `i` visits, some point is found after time `1 + β`. -/
theorem fetchWirelessTwoTimes_late {r : Fin 2 → ℝ → Point} {α β L L₁ u v : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (hβ : 0 ≤ β) {i j : Fin 2} (hij : j ≠ i) (huv : u + β < v)
    (hv : v ≤ u + 2 * Real.pi)
    (hi : ∀ x, u < x → x < v → fetchWirelessTwoTimes_Seen r (1 + L₁) i x)
    (hj : ∀ x, u < x → x < v → ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) j x) :
    ∃ x Y, u < x ∧ x < v ∧ 1 + β < Y ∧ Y < 1 + L₁ ∧ r i Y = circlePoint x ∧
      fetchWirelessGap_Avoid r (circlePoint x) Y := by
  obtain ⟨x, x1, x2, hx⟩ : ∃ x, u < x ∧ x < v ∧ ∀ t, 1 ≤ t → t ≤ 1 + β → r i t ≠ circlePoint x := by
    by_contra hno
    push Not at hno
    have h1 : Set.Ioo u v ⊆ {φ : ℝ | u < φ ∧ φ < u + 2 * Real.pi ∧ ∃ t, 1 ≤ t ∧ t ≤ 1 + β ∧ r i t = circlePoint φ} :=
      fun x hx => ⟨hx.1, hx.2.trans_le hv, hno x hx.1 hx.2⟩
    have h2 := (measure_mono (μ := volume) h1).trans
      (fetchWirelessTwoTimes_measure (H.speed i) (by norm_num) (by linarith) u)
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    linarith
  obtain ⟨t, t1, t2, ht⟩ := hi x x1 x2
  obtain ⟨Y, hY0, ⟨k, hk⟩, hmin⟩ := exists_first_visit (γ := r) H.speed (p := circlePoint x) (q := circlePoint x)
    ⟨t, by linarith, i, Or.inl ht⟩
  have hk : r k Y = circlePoint x := hk.elim id id
  have hYt : Y ≤ t := by
    by_contra h
    exact (hmin i t (by linarith) (not_le.mp h)).1 ht
  have hY1 : 1 ≤ Y := by
    by_contra h
    exact H.early k Y x hY0 (not_le.mp h) hk
  have hki : k = i := by
    by_contra h
    obtain rfl : k = j := by omega
    exact hj x x1 x2 ⟨Y, hY1, by linarith, hk⟩
  subst hki
  refine ⟨x, Y, x1, x2, ?_, by linarith, hk, fun l s h0 h1 => (hmin l s h0 h1).1⟩
  by_contra h
  exact hx Y hY1 (not_lt.mp h) hk

/-- An unseen point is avoided. -/
theorem fetchWirelessTwoTimes_avoid {r : Fin 2 → ℝ → Point} {α β L L₁ x Y : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (hY : Y ≤ 1 + L₁)
    (h : ∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k x) : fetchWirelessGap_Avoid r (circlePoint x) Y := by
  intro k t h0 h1 he
  refine h k ⟨t, ?_, by linarith, he⟩
  by_contra hlt
  exact H.early k t x h0 (not_le.mp hlt) he

/-- **No silent run**: the arcs of the robots are `[a, a + ℓ]` and `[a + d, a + d + ℓ]`, `0 ≤ d ≤ π`. -/
theorem fetchWirelessTwoTimes_core {r : Fin 2 → ℝ → Point} {α β L L₁ ℓ lam a d : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (N : FetchWirelessTwoTimesNumbers α β L L₁ ℓ lam) {i j : Fin 2}
    (hij : j ≠ i) (hi : fetchWirelessTwoTimes_Hull r (1 + L₁) i a ℓ)
    (hj : fetchWirelessTwoTimes_Hull r (1 + L₁) j (a + d) ℓ) (d0 : 0 ≤ d) (d1 : d ≤ Real.pi) : False := by
  obtain ⟨hβ, a0, a1, hLL, hβL, s1, s2, l0, l1, l2, m0, m1, hch⟩ := N
  have N : FetchWirelessTwoTimesNumbers α β L L₁ ℓ lam := ⟨hβ, a0, a1, hLL, hβL, s1, s2, l0, l1, l2, m0, m1, hch⟩
  have hπ := Real.pi_pos
  have both : ∀ x (m n : ℤ), a + ℓ < x + m * (2 * Real.pi) → x + m * (2 * Real.pi) < a + 2 * Real.pi →
      a + d + ℓ < x + n * (2 * Real.pi) → x + n * (2 * Real.pi) < a + d + 2 * Real.pi →
      ∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k x := by
    intro x m n h1 h2 h3 h4 k
    by_cases hk : k = i
    · rw [hk]; exact hi.unseen m h1 h2
    · obtain rfl : k = j := by omega
      exact hj.unseen n h3 h4
  have no : ∀ x, (∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k (x - α)) →
      (∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k x) →
      (∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k (x + α)) → False := by
    intro x h1 h2 h3
    obtain ⟨k, h | h | h⟩ := H.triple x
    · exact h1 k h
    · exact h2 k h
    · exact h3 k h
  by_cases c1 : ℓ < d
  · -- the arcs leave a gap on both sides
    obtain ⟨z, z1, z2⟩ := exists_between (max_lt (lt_min c1 (by linarith : ℓ < α))
      (lt_min (by linarith : d + ℓ - α < d) (by linarith : d + ℓ - α < α)))
    obtain ⟨z1, z3⟩ := max_lt_iff.mp z1
    obtain ⟨z2, z4⟩ := lt_min_iff.mp z2
    refine no (a + z) (both _ 1 1 ?_ ?_ ?_ ?_) (both _ 0 1 ?_ ?_ ?_ ?_) (both _ 0 0 ?_ ?_ ?_ ?_) <;> push_cast <;>
      linarith
  have c1 := not_lt.mp c1
  by_cases c2 : d < α - ℓ
  · -- the arcs together are shorter than `α`
    refine no (a + d + ℓ + (α - ℓ - d) / 2 - α) (both _ 1 1 ?_ ?_ ?_ ?_) (both _ 1 1 ?_ ?_ ?_ ?_)
      (both _ 0 0 ?_ ?_ ?_ ?_) <;> push_cast <;> linarith
  have c2 := not_lt.mp c2
  -- the points between are all visited, and their neighbours are not
  have up : ∀ x, a + d + ℓ - α < x → x < a + α → ∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k (x + α) := by
    intro x h1 h2
    refine both _ 0 0 ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have down : ∀ x, a + d + ℓ - α < x → x < a + α → ∀ k, ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) k (x - α) := by
    intro x h1 h2
    refine both _ 1 1 ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have seen : ∀ x, a + d + ℓ - α < x → x < a + α → ∃ k, fetchWirelessTwoTimes_Seen r (1 + L₁) k x := by
    intro x h1 h2
    by_contra h
    exact no x (down x h1 h2) (not_exists.mp h) (up x h1 h2)
  have ej : ∀ x, a + d + ℓ - α < x → x < a + d → ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) j x := by
    intro x h1 h2
    refine hj.unseen 1 ?_ ?_ <;> push_cast <;> linarith
  have ei : ∀ x, a + ℓ < x → x < a + α → ¬ fetchWirelessTwoTimes_Seen r (1 + L₁) i x := by
    intro x h1 h2
    refine hi.unseen 0 ?_ ?_ <;> push_cast <;> linarith
  have si : ∀ x, a + d + ℓ - α < x → x < a + d → fetchWirelessTwoTimes_Seen r (1 + L₁) i x := by
    intro x h1 h2
    obtain ⟨k, hk⟩ := seen x h1 (by linarith)
    by_cases h : k = i
    · rwa [← h]
    · obtain rfl : k = j := by omega
      exact absurd hk (ej x h1 h2)
  have sj : ∀ x, a + ℓ < x → x < a + α → fetchWirelessTwoTimes_Seen r (1 + L₁) j x := by
    intro x h1 h2
    obtain ⟨k, hk⟩ := seen x (by linarith) h2
    by_cases h : k = i
    · exact absurd (h ▸ hk) (ei x h1 h2)
    · obtain rfl : k = j := by omega
      exact hk
  obtain ⟨x, X, x1, x2, X1, X2, hX, aX⟩ := fetchWirelessTwoTimes_late H (by linarith) hij
    (u := a + d + ℓ - α + lam) (v := a + d) (by linarith) (by linarith)
    (fun x h1 h2 => si x (by linarith) h2) (fun x h1 h2 => ej x (by linarith) h2)
  obtain ⟨y, Y, y1, y2, Y1, Y2, hY, aY⟩ := fetchWirelessTwoTimes_late H (by linarith) hij.symm
    (u := a + ℓ) (v := a + α - lam) (by linarith) (by linarith)
    (fun x h1 h2 => sj x h1 (by linarith)) (fun x h1 h2 => ei x h1 (by linarith))
  -- `x + α` and `y` are far apart
  have hD : 2 * Real.sin lam < dist (circlePoint (x + α)) (circlePoint y) := by
    rw [fetchWirelessTwoTimes_dist]
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := lam) (y := (x + α - y) / 2) (by linarith) (by linarith)
      (by linarith)
    linarith [le_abs_self (Real.sin ((x + α - y) / 2))]
  have hD' : dist (circlePoint x) (circlePoint (y - α)) = dist (circlePoint (x + α)) (circlePoint y) := by
    rw [fetchWirelessTwoTimes_dist, fetchWirelessTwoTimes_dist]
    congr 4
    ring
  rcases le_total X Y with h | h
  · rcases H.middle j i y Y hij.symm Y1 Y2 hY aY
      (fetchWirelessTwoTimes_avoid H Y2.le (down y (by linarith) (by linarith)))
      (fetchWirelessTwoTimes_avoid H Y2.le (up y (by linarith) (by linarith))) with m | m
    · refine fetchWirelessTwoTimes_no_far H N (si (a + d - lam) (by linarith) (by linarith)) Y1 Y2 m ?_
      rw [dist_comm]
      exact fetchWirelessTwoTimes_far (by linarith) (by linarith)
    · have hd := H.speed i X Y (by linarith) h
      rw [hX] at hd
      linarith [dist_triangle (circlePoint x) (r i Y) (circlePoint (y - α))]
  · rcases H.middle i j x X hij X1 X2 hX aX
      (fetchWirelessTwoTimes_avoid H X2.le (down x (by linarith) (by linarith)))
      (fetchWirelessTwoTimes_avoid H X2.le (up x (by linarith) (by linarith))) with m | m
    · have hd := H.speed j Y X (by linarith) h
      rw [hY] at hd
      rw [dist_comm] at hD
      linarith [dist_triangle (circlePoint y) (r j X) (circlePoint (x + α))]
    · refine fetchWirelessTwoTimes_no_far H N (sj (a + ℓ + lam) (by linarith) (by linarith)) X1 X2 m ?_
      exact fetchWirelessTwoTimes_far (by linarith) (by linarith)

/-- **No run satisfies the rules of a silent run.** -/
theorem fetchWirelessTwoTimes_false {r : Fin 2 → ℝ → Point} {α β L L₁ ℓ lam g : ℝ}
    (H : FetchWirelessTwoTimesSilent r α β L L₁) (N : FetchWirelessTwoTimesNumbers α β L L₁ ℓ lam)
    (hg0 : 0 < g) (hg1 : 3 / 2 * g ≤ 1.02) (hg : 2 * L₁ - g < 2 * Real.pi / 3)
    (hℓ : (1 + (3 / 2 * g) ^ 2 / 20) * L₁ ≤ ℓ) : False := by
  have hℓ3 : 3 * ℓ < 2 * Real.pi := by linarith [N.arc₂, N.alpha₀]
  obtain ⟨a, ha⟩ := fetchWirelessTwoTimes_exists_hull H hg0 hg1 hg hℓ hℓ3 0
  obtain ⟨b, hb⟩ := fetchWirelessTwoTimes_exists_hull H hg0 hg1 hg hℓ hℓ3 1
  obtain ⟨n, hn⟩ := exists_turn (h := Real.pi) (y := b - a) Real.pi_pos.le
    (by rw [Real.cos_pi]; exact Real.neg_one_le_cos _)
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  have hb' : fetchWirelessTwoTimes_Hull r (1 + L₁) 1 (b - n * (2 * Real.pi)) ℓ := by
    intro φ hφ
    obtain ⟨k, k1, k2⟩ := hb φ hφ
    refine ⟨k - n, ?_, ?_⟩ <;> push_cast <;> linarith
  rcases le_total a (b - n * (2 * Real.pi)) with h | h
  · refine fetchWirelessTwoTimes_core H N (i := 0) (j := 1) (by decide) ha (d := b - n * (2 * Real.pi) - a) ?_
      (by linarith) (by linarith)
    rwa [add_sub_cancel]
  · refine fetchWirelessTwoTimes_core H N (i := 1) (j := 0) (by decide) hb' (d := a - (b - n * (2 * Real.pi))) ?_
      (by linarith) (by linarith)
    rwa [add_sub_cancel]

/-! ## The numbers -/

/-- The time `c 1 - c 2` that is left after `1 + β`, for `α = 2 π / 3 + η`. -/
theorem fetchWirelessTwoTimes_rest {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 0.4257) :
    2 * Real.sin ((2 * Real.pi / 3 + η) / 2) - 2 * Real.sin (2 * Real.pi / 3 + η) ≤ 1.5 * η + 0.66 * η ^ 2 := by
  norm_num at h1
  have e1 : Real.sin ((2 * Real.pi / 3 + η) / 2) = √3 / 2 * Real.cos (η / 2) + 1 / 2 * Real.sin (η / 2) := by
    rw [show (2 * Real.pi / 3 + η) / 2 = Real.pi / 3 + η / 2 by ring, Real.sin_add, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
  have e2 : Real.sin (2 * Real.pi / 3 + η) = √3 / 2 * Real.cos η - 1 / 2 * Real.sin η := by
    rw [show 2 * Real.pi / 3 + η = Real.pi - (Real.pi / 3 - η) by ring, Real.sin_pi_sub, Real.sin_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
  have b1 := (abs_le.mp (Real.cos_bound (x := η / 2) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
  rw [abs_of_nonneg (by linarith : 0 ≤ η / 2)] at b1
  have b2 := Real.one_sub_sq_div_two_le_cos (x := η)
  have b3 := Real.sin_le (x := η) h0.le
  have b4 := Real.sin_le (x := η / 2) (by linarith)
  have s0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have s1 : √3 ≤ 1.7321 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  norm_num at s1
  have h2 : η ^ 2 ≤ 0.1813 := by norm_num; nlinarith
  have h4 : η ^ 4 ≤ 0.1813 * η ^ 2 := by
    have : η ^ 4 = η ^ 2 * η ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h5 : Real.cos (η / 2) - Real.cos η ≤ 0.3757 * η ^ 2 := by
    have e : (η / 2) ^ 4 = η ^ 4 / 16 := by ring
    rw [e] at b1
    norm_num at h4 ⊢
    nlinarith [sq_nonneg η]
  have h6 : √3 * (Real.cos (η / 2) - Real.cos η) ≤ 0.66 * η ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h5 s0).trans ?_
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right s1 (sq_nonneg η), sq_nonneg η]
  rw [e1, e2]
  norm_num at h6 ⊢
  linarith

/-! ## The lower bound -/

/-- **Theorem 2.1 of [Georgiou2019SearchFetch] fails for `2 π / 3 < α ≤ 2.52`.** -/
theorem fetchWirelessTwoTimes_reaches_false {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (h1 : 2 * Real.pi / 3 < α) (h2 : α ≤ 252 / 100)
    (hR : fetchWirelessGap_Reaches A α (1 + Real.pi - α + 2 * Real.sin (α / 2))) : False := by
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  norm_num at p1 p2
  obtain ⟨η, hη⟩ : ∃ η, η = α - 2 * Real.pi / 3 := ⟨_, rfl⟩
  have e0 : 0 < η := by linarith
  have e1 : η ≤ 4257 / 10000 := by linarith
  have hα : α = 2 * Real.pi / 3 + η := by linarith
  have hsin : Real.sin α ≤ Real.sin (α / 2) := by
    have h3 : Real.cos (α / 2) ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h4 : 0 ≤ Real.sin (α / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h5 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    rw [h5]
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.pi - α := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = β + 2 * Real.sin (α / 2) - 2 * Real.sin α := ⟨_, rfl⟩
  have ht := fetchWirelessTwoTimes_rest e0 (by norm_num; exact e1)
  rw [← hα] at ht
  norm_num at ht
  have q0 : 0 < η ^ 2 := by positivity
  have q1 : η ^ 2 ≤ 4257 / 10000 * η := by nlinarith
  have hβ' : β = Real.pi / 3 - η := by linarith
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = L + η / 100 := ⟨_, rfl⟩
  have hu : L₁ ≤ Real.pi / 3 + 51 / 100 * η + 33 / 50 * η ^ 2 := by linarith
  have hu' : L₁ ≤ 1.385 := by norm_num; linarith
  norm_num at hu'
  obtain ⟨r, H⟩ := fetchWirelessTwoTimes_silent hA (α := α) (β := β) (L := L) (L₁ := L₁) (by linarith) (by linarith)
    hβ hL hsin (by linarith) (by linarith) hR
  obtain ⟨g, hg⟩ : ∃ g, g = (103 / 100 + 33 / 25 * η) * η := ⟨_, rfl⟩
  have hg' : g = 103 / 100 * η + 33 / 25 * η ^ 2 := by rw [hg]; ring
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 148 / 100 * η - 106 / 100 * η ^ 2 := ⟨_, rfl⟩
  have m0 : 0 < lam := by linarith
  have hgs : g ^ 2 ≤ 2.5353 * η ^ 2 := by
    rw [hg, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ q0.le
    have := pow_le_pow_left₀ (by positivity) (by linarith : 103 / 100 + 33 / 25 * η ≤ 1.59225) 2
    norm_num at this ⊢
    linarith
  norm_num at hgs
  have L0 : 0 ≤ L₁ := by linarith
  refine fetchWirelessTwoTimes_false (g := g) (ℓ := Real.pi / 3 + 51 / 100 * η + 106 / 100 * η ^ 2) (lam := lam) H
    ⟨hβ, h1, by linarith, by linarith, by linarith, by norm_num; linarith, by norm_num; linarith, by positivity,
      by linarith, by linarith, m0, by linarith, ?_⟩ g0 (by norm_num; linarith) (by linarith) ?_
  · have hs := Real.sin_ge_sub_cube (x := lam) m0.le
    have hc : lam ^ 3 ≤ 1.381 * η ^ 2 := by
      have h3 : lam ^ 3 ≤ (148 / 100 * η) ^ 3 := pow_le_pow_left₀ m0.le (by linarith) 3
      have h4 : η ^ 3 ≤ 4257 / 10000 * η ^ 2 := by
        have : η ^ 3 = η * η ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right e1 q0.le
      rw [mul_pow] at h3
      norm_num at h3 ⊢
      linarith
    norm_num at hc
    linarith
  · have h3 : (3 / 2 * g) ^ 2 / 20 * L₁ ≤ 2 / 5 * η ^ 2 := by
      have h4 : (3 / 2 * g) ^ 2 / 20 ≤ 0.28523 * η ^ 2 := by
        norm_num
        linarith
      refine (mul_le_mul h4 hu' L0 (by positivity)).trans ?_
      norm_num
      linarith
    linarith

/-- **Theorem 2.1 of [Georgiou2019SearchFetch] fails at every `α ∈ (2 π / 3, π]`**: every algorithm for two wireless
robots that solves all placements at the arc distance `α` needs more than the claimed time. -/
theorem fetchWirelessTwoTimes_lower {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (h1 : 2 * Real.pi / 3 < α) (h2 : α ≤ Real.pi)
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α)) :
    1 + Real.pi - α + 4 * Real.sin (α / 2) < A.T α := by
  rcases le_total (252 / 100) α with h | h
  · exact fetchWirelessGap_lower hA h h2 hS
  by_contra hT
  exact fetchWirelessTwoTimes_reaches_false hA h1 h (fetchWirelessGap_reaches hA (not_lt.mp hT) hS)

/-- **The wireless row is false at every `α ∈ (2 π / 3, π]`.** -/
theorem fetchWirelessTwoTimes_not_wirelessRowAt {α : ℝ} (h1 : 2 * Real.pi / 3 < α) (h2 : α ≤ Real.pi) :
    ¬ WirelessRowAt α := by
  intro h
  obtain ⟨⟨A, hA⟩, -, -, -, -, hsol⟩ := h
  have hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α) := by
    intro w hw hα
    have hd : A.Delivers w (A.T w.α) := (hsol ⟨w, hw⟩ trivial hα).1
    rwa [hα] at hd
  have hw := fetchWirelessTwoTimes_wf 0 (by linarith [Real.pi_pos] : 0 ≤ α) h2
  have hcost : A.T α ≤ 1 + Real.pi - α + 4 * Real.sin (α / 2) := (hsol ⟨_, hw⟩ trivial rfl).2
  linarith [fetchWirelessTwoTimes_lower hA h1 h2 hS]

/-- **Theorem 2.1 holds at an arc distance `α ∈ [0, π]` exactly if `α ≤ 2 π / 3`.** -/
theorem fetchWirelessTwoTimes_wirelessRowAt_iff {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi) :
    WirelessRowAt α ↔ α ≤ 2 * Real.pi / 3 := by
  constructor
  · intro h
    by_contra hlt
    exact fetchWirelessTwoTimes_not_wirelessRowAt (not_le.mp hlt) h1 h
  · exact fun h => wireless_upTo α h0 h

/-- **The wireless row up to `A ≤ π` holds exactly if `A ≤ 2 π / 3`.** -/
theorem fetchWirelessTwoTimes_wirelessRowUpTo_iff {A : ℝ} (h1 : A ≤ Real.pi) :
    WirelessRowUpTo A ↔ A ≤ 2 * Real.pi / 3 := by
  constructor
  · intro h
    by_contra hlt
    have hlt := not_le.mp hlt
    exact fetchWirelessTwoTimes_not_wirelessRowAt hlt h1 (h A (by linarith [Real.pi_pos]) le_rfl)
  · exact fun h α h2 h3 => wireless_upTo α h2 (h3.trans h)

end MobilityMatters.Survey.EvacuationRows.FetchWirelessTwoTimes
