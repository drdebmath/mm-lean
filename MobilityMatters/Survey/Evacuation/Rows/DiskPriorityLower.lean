module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MobilityMatters.Search.Domains
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Grid

@[expose] public section

/-!
# Priority evacuation of the disk: the lower bound of [Czyzowicz2018Priority] Theorem 5

Hub task 427 (subtask). A **queen family** is the family of runs, indexed by the exit `p` on the
unit circle, of `k` unit-speed robots that start at the centre of the unit disk and whose runs for
two exits agree as long as no robot has reached the exit of either run (the causal reading of
wireless communication: before the first discovery nothing distinguishes the two runs); robot `q`
(the queen) reaches the exit `p` of its run by the time `T`. The other `n = k - 1` robots are the
servants.

[Czyzowicz2018Priority] Theorem 5 (p. 13, proof pp. 13-18): for `n ≥ 4` servants the queen cannot
be evacuated in time less than `1 + (2/n) arccos(-2/n) + √(1 - 4/n²)`. Here `n = k - 1`, so
`k ≥ 5`.
-/

/-!
## Proof and source correspondence

| source | Lean | status |
|---|---|---|
| Thm 5 (p. 13, proof pp. 13-18) | `queen_lower_bound` / `main_bound` | PROVED |
| Lemma 1 + Observation 6 + Lemma 6 (unexplored points near the queen) | `windowA`, `windowB`, `window_card` | PROVED (grid form) |
| Lower bound when the queen stays inside the disk until `t_c` | case `t = tc` of `core` | PROVED (grid and angular window) |
| Lemma 7 (queen searching before `t_c`) | case `1 ≤ ‖Q‖` of `core`, `concave_margin` | PROVED (other route) |

The case `t = tc` uses the grid and angular window in place of the paper's Lemmas 2–3.
The proof bounds the explored portion of the boundary using `M` equally spaced exits and the packing
bound `counting_bound` (as in `EvacuationDiskWirelessLower/Abstract.lean`), with `M → ∞`.
The paper's Lemma 7 dismisses the case of a queen that searches before
`t_c = 1 + (2/n) arccos (-2/n)` informally (p. 17); here that case is closed rigorously: at the
first time `t < t_c` the queen is at distance `1` from the centre, every unexplored exit is
within `T - t` of her, so they lie in an arc of length `4 arcsin ((T - t)/2)`, and the margin
`2π - n (t - 1) - 4 arcsin ((T - t)/2)` is concave in `ψ = arcsin ((T - t)/2)` and positive at
both ends of its range when `T < 1 + (2/n) arccos (-2/n) + √(1 - 4/n²)`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Lower

open MobilityMatters.Search

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- **A queen family** of `k` robots with the queen `q` and the deadline `T`. -/
structure QueenFamily (k : ℕ) (run : E → Fin k → ℝ → E) (q : Fin k) (T : ℝ) : Prop where
  /-- every robot starts at the centre -/
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  /-- every robot has speed at most `1` -/
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  /-- the runs of two exits agree while no robot has reached the exit of either run -/
  agree : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
    (∀ j u, 0 ≤ u → u ≤ s → run q j u ≠ q) → ∀ i, run p i s = run q i s
  /-- the queen reaches the exit by `T` -/
  queen : ∀ p ∈ S1, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p q t = p

/-- An angle whose cosine is at least `cos w` is within `w` of a multiple of `2π`. -/
theorem angle_reduce {w x : ℝ} (hw0 : 0 ≤ w) (hwπ : w ≤ Real.pi)
    (hcos : Real.cos w ≤ Real.cos x) :
    |x - (round (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi)| ≤ w := by
  set y := x - (round (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi) with hy
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hyπ : |y| ≤ Real.pi := by
    have h := abs_sub_round (x / (2 * Real.pi))
    have : y = (x / (2 * Real.pi) - round (x / (2 * Real.pi))) * (2 * Real.pi) := by
      rw [hy]; field_simp
    rw [this, abs_mul, abs_of_pos h2pi]
    nlinarith
  have hcy : Real.cos y = Real.cos x := Real.cos_sub_int_mul_two_pi x _
  by_contra hc
  push Not at hc
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hw0 hyπ hc
  rw [Real.cos_abs, hcy] at this
  linarith

/-- **Grid points in an angular window**: at most `M w / π + 1` of the `M` angles
`2π l / M` are within `w` of `α` modulo `2π`. -/
theorem window_card {M : ℕ} (hM : 0 < M) (α w : ℝ) (hw0 : 0 ≤ w) (hwπ : w ≤ Real.pi)
    (U : Finset ℕ)
    (hU : ∀ l ∈ U, l < M ∧ Real.cos w ≤ Real.cos (2 * Real.pi * l / M - α)) :
    (U.card : ℝ) ≤ M * w / Real.pi + 1 := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hπ := Real.pi_pos
  let j : ℕ → ℤ := fun l => round ((2 * Real.pi * l / M - α) / (2 * Real.pi))
  let m : ℕ → ℤ := fun l => (l : ℤ) - (M : ℤ) * j l
  have hm : ∀ l ∈ U, |2 * Real.pi * (m l : ℝ) / M - α| ≤ w := by
    intro l hl
    have h := angle_reduce hw0 hwπ (hU l hl).2
    have : 2 * Real.pi * (m l : ℝ) / M - α =
        (2 * Real.pi * l / M - α) - (j l : ℝ) * (2 * Real.pi) := by
      simp only [m]; push_cast; field_simp; ring
    rw [this]; exact h
  set A : ℝ := M * (α - w) / (2 * Real.pi)
  set B : ℝ := M * (α + w) / (2 * Real.pi)
  have hmem : ∀ l ∈ U, m l ∈ Finset.Icc ⌈A⌉ ⌊B⌋ := by
    intro l hl
    have h := abs_le.mp (hm l hl)
    rw [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.mpr
      show M * (α - w) / (2 * Real.pi) ≤ (m l : ℝ)
      rw [div_le_iff₀ (by positivity)]
      have h1 : α - w ≤ 2 * Real.pi * (m l : ℝ) / M := by linarith [h.1]
      rw [le_div_iff₀ hMr] at h1
      nlinarith
    · apply Int.le_floor.mpr
      show (m l : ℝ) ≤ M * (α + w) / (2 * Real.pi)
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * Real.pi * (m l : ℝ) / M ≤ α + w := by linarith [h.2]
      rw [div_le_iff₀ hMr] at h1
      nlinarith
  have hinj : Set.InjOn m U := by
    intro a ha b hb hab
    have ha' := (hU a ha).1
    have hb' := (hU b hb).1
    simp only [m] at hab
    have hD : (a : ℤ) - b = (M : ℤ) * (j a - j b) := by linarith
    have hMz : (0 : ℤ) < M := by exact_mod_cast hM
    have haz : (a : ℤ) < M := by exact_mod_cast ha'
    have hbz : (b : ℤ) < M := by exact_mod_cast hb'
    have hD0 : j a - j b = 0 := by
      rcases lt_trichotomy (j a - j b) 0 with h | h | h
      · have : (M : ℤ) * (j a - j b) ≤ -(M : ℤ) := by nlinarith
        omega
      · exact h
      · have : (M : ℤ) ≤ (M : ℤ) * (j a - j b) := by nlinarith
        omega
    rw [hD0, mul_zero] at hD
    omega
  have hcard : U.card ≤ (Finset.Icc ⌈A⌉ ⌊B⌋).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun z hz => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
      exact hmem l hl)
  rw [Int.card_Icc] at hcard
  have hBA : B - A = M * w / Real.pi := by
    simp only [A, B]; field_simp; ring
  have hfl := Int.floor_le B
  have hce := Int.le_ceil A
  rcases le_or_gt 0 (⌊B⌋ + 1 - ⌈A⌉) with hpos | hneg
  · have : ((U.card : ℤ) : ℝ) ≤ ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      have := (Int.toNat_of_nonneg hpos)
      exact_mod_cast (by omega : (U.card : ℤ) ≤ ⌊B⌋ + 1 - ⌈A⌉)
    push_cast at this
    linarith
  · have : (⌊B⌋ + 1 - ⌈A⌉).toNat = 0 := Int.toNat_of_nonpos hneg.le
    rw [this] at hcard
    have hU0 : U.card = 0 := by omega
    rw [hU0, Nat.cast_zero]
    have : 0 ≤ M * w / Real.pi := by positivity
    linarith

/-- Polar coordinates of a point of the plane, and its squared distance to a point of
the unit circle. -/
theorem polar (Q : E) : ∃ ρ α : ℝ, 0 ≤ ρ ∧ ‖Q‖ = ρ ∧ ∀ θ : ℝ,
    dist Q (EvacuationDisk.circlePoint θ) ^ 2 = ρ ^ 2 + 1 - 2 * ρ * Real.cos (θ - α) := by
  let z : ℂ := ⟨Q 0, Q 1⟩
  refine ⟨‖z‖, Complex.arg z, norm_nonneg _, ?_, fun θ => ?_⟩
  · have h1 : ‖Q‖ ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h2 : ‖z‖ ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have := (sq_eq_sq₀ (norm_nonneg Q) (norm_nonneg z)).mp (by rw [h1, h2])
    exact this
  · have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    have h2 : ‖z‖ ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hzr : z.re = Q 0 := rfl
    have hzi : z.im = Q 1 := rfl
    rw [hzr] at hc; rw [hzi] at hs
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      EvacuationDisk.circlePoint_zero, EvacuationDisk.circlePoint_one, Real.cos_sub]
    have hpy := Real.cos_sq_add_sin_sq θ
    linear_combination (-1 : ℝ) * h2 + hpy + (2 * Real.cos θ) * hc + (2 * Real.sin θ) * hs

open EvacuationDisk WirelessLower in
/-- **Case of an interior queen**: grid points within `r < 1` of any point lie in an
angular window of half-width `arcsin r`. -/
theorem windowA {M : ℕ} (hM : 0 < M) (Q : E) {r : ℝ} (hr1 : r < 1) (U : Finset ℕ)
    (hU : ∀ l ∈ U, l < M ∧ dist Q (gridPt M l) ≤ r) :
    (U.card : ℝ) ≤ M * Real.arcsin (max r 0) / Real.pi + 1 := by
  rcases U.eq_empty_or_nonempty with hU0 | ⟨l₀, hl₀⟩
  · rw [hU0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.arcsin (max r 0) := Real.arcsin_nonneg.mpr (le_max_right _ _)
    have : 0 ≤ M * Real.arcsin (max r 0) / Real.pi := by positivity
    linarith
  have hr0 : 0 ≤ r := le_trans dist_nonneg (hU l₀ hl₀).2
  rw [max_eq_left hr0]
  obtain ⟨ρ, α, hρ0, -, hd⟩ := polar Q
  set a := Real.sqrt (1 - r ^ 2) with ha
  have ha2 : a ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by nlinarith
  have hw : Real.arccos a = Real.arcsin r := by
    rw [Real.arccos_eq_arcsin ha0, ha2, show (1 : ℝ) - (1 - r ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr0]
  rw [← hw]
  apply window_card hM α _ (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  intro l hl
  refine ⟨(hU l hl).1, ?_⟩
  rw [Real.cos_arccos (by linarith) ha1]
  have hdl := (hU l hl).2
  have hsq : dist Q (gridPt M l) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
  have := hd (2 * Real.pi * l / M)
  unfold gridPt at hsq
  rw [this] at hsq
  have hρpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq; nlinarith
  nlinarith [sq_nonneg (ρ - a)]

open EvacuationDisk WirelessLower in
/-- **Case of a queen on or outside the circle**: grid points within `r < 2` of a point
at distance at least `1` from the centre lie in a window of half-width `2 arcsin (r/2)`. -/
theorem windowB {M : ℕ} (hM : 0 < M) (Q : E) (hQ : 1 ≤ ‖Q‖) {r : ℝ} (hr2 : r < 2)
    (U : Finset ℕ) (hU : ∀ l ∈ U, l < M ∧ dist Q (gridPt M l) ≤ r) :
    (U.card : ℝ) ≤ M * (2 * Real.arcsin (max r 0 / 2)) / Real.pi + 1 := by
  rcases U.eq_empty_or_nonempty with hU0 | ⟨l₀, hl₀⟩
  · rw [hU0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.arcsin (max r 0 / 2) :=
      Real.arcsin_nonneg.mpr (by have := le_max_right r 0; linarith)
    have : 0 ≤ M * (2 * Real.arcsin (max r 0 / 2)) / Real.pi := by positivity
    linarith
  have hr0 : 0 ≤ r := le_trans dist_nonneg (hU l₀ hl₀).2
  rw [max_eq_left hr0]
  obtain ⟨ρ, α, hρ0, hρQ, hd⟩ := polar Q
  rw [hρQ] at hQ
  set ψ := Real.arcsin (r / 2) with hψ
  have hsψ : Real.sin ψ = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hψ0 : 0 ≤ ψ := Real.arcsin_nonneg.mpr (by linarith)
  have hψ1 : ψ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hcos : Real.cos (2 * ψ) = 1 - r ^ 2 / 2 := by
    rw [Real.cos_two_mul]
    have := Real.cos_sq_add_sin_sq ψ
    rw [hsψ] at this
    nlinarith
  apply window_card hM α _ (by linarith) (by linarith)
  intro l hl
  refine ⟨(hU l hl).1, ?_⟩
  rw [hcos]
  have hdl := (hU l hl).2
  have hsq : dist Q (gridPt M l) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
  have := hd (2 * Real.pi * l / M)
  unfold gridPt at hsq
  rw [this] at hsq
  have hρ1 : 0 ≤ ρ - 1 := by linarith
  nlinarith [sq_nonneg (ρ - 1), mul_nonneg (sq_nonneg r) hρ1]

/-- The first time some robot of a team reaches `p`, when one robot does. -/
theorem first_hit {k : ℕ} {γ : Fin k → ℝ → E} {p : E} (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (hex : ∃ i t, 0 ≤ t ∧ γ i t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ i, γ i F = p) ∧ ∀ i t, 0 ≤ t → γ i t = p → F ≤ t := by
  classical
  let J := Finset.univ.filter (fun i => ∃ t, 0 ≤ t ∧ γ i t = p)
  have hJ : ∀ i ∈ J, ∃ a, 0 ≤ a ∧ γ i a = p ∧ ∀ t, 0 ≤ t → γ i t = p → a ≤ t :=
    fun i hi => EvacuationDisk.WirelessLower.hit_spec (hspeed i) (Finset.mem_filter.mp hi).2
  choose! a ha0 hap hamin using hJ
  obtain ⟨i₀, hi₀⟩ := hex
  have hne : J.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image J a hne
  refine ⟨a j, ha0 j hj, ⟨j, hap j hj⟩, ?_⟩
  intro i t ht0 ht
  have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, ht⟩
  exact (hjmin i hi).trans (hamin i hi t ht0 ht)

open EvacuationDisk WirelessLower in
/-- **The counting core.** For `M` equally spaced exits there is a time `t ∈ [1, tc]` with
the queen at `Q`, either `t = tc` or `Q` at distance at least `1` from the centre, such that
the exits not yet found by `t` (the set `U`) are all within `T - t` of `Q`, and the exits
found by `t` number at most `n (t - 1 + d)/d + 1`, `d = 2 sin (π/M)`. -/
theorem core {n : ℕ} (hn : 1 ≤ n) {run : E → Fin (n + 1) → ℝ → E} {q : Fin (n + 1)} {T : ℝ}
    (h : QueenFamily (n + 1) run q T) {M : ℕ} (hM : 2 ≤ M) {tc : ℝ} (htc : 1 ≤ tc) :
    ∃ t : ℝ, ∃ Q : E, 1 ≤ t ∧ t ≤ tc ∧ (t = tc ∨ 1 ≤ ‖Q‖) ∧ ∃ U : Finset ℕ,
      (∀ l ∈ U, l < M ∧ dist Q (gridPt M l) ≤ T - t) ∧
      ((M : ℝ) - U.card) * (2 * Real.sin (Real.pi / M)) ≤
        (n : ℝ) * (t - 1 + 2 * Real.sin (Real.pi / M)) + 2 * Real.sin (Real.pi / M) := by
  classical
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l => by
    obtain ⟨t, ht0, -, ht⟩ := h.queen _ (hpt l)
    exact first_hit (h.speed _ (hpt l)) ⟨q, t, ht0, ht⟩
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  have agree_first : ∀ l l', F l ≤ F l' → ∀ i,
      run (pt l) i (F l) = run (pt l') i (F l) := by
    intro l l' hle i
    apply agree_at_limit (h.speed _ (hpt l) i) (h.speed _ (hpt l') i)
      (by linarith [hF1 l])
    intro s hs0 hsF
    apply h.agree _ _ (hpt l) (hpt l') s hs0
    · intro j u hu0 hus hu
      have := hFmin l j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin l' j u hu0 hu
      linarith
  obtain ⟨q₀, hq₀M, hqmax⟩ := Finset.exists_max_image (Finset.range M) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  set R := run (pt q₀) with hR
  have hRstart : ∀ i, R i 0 = 0 := h.start _ (hpt q₀)
  have hRspeed : ∀ i, SpeedBounded 1 (R i) := h.speed _ (hpt q₀)
  -- the time `t`: `tc`, or the first time the queen is at distance `1` from the centre
  have htstar : ∃ t : ℝ, 1 ≤ t ∧ t ≤ tc ∧ (t = tc ∨ 1 ≤ ‖R q t‖) ∧
      ∀ u, 0 ≤ u → u < t → ‖R q u‖ < 1 := by
    by_cases hB : ∃ u, 0 ≤ u ∧ u < tc ∧ 1 ≤ ‖R q u‖
    · obtain ⟨u₀, hu₀, hu₀tc, hu₀1⟩ := hB
      let S : Set ℝ := {u | 0 ≤ u ∧ 1 ≤ ‖R q u‖}
      have hSne : S.Nonempty := ⟨u₀, hu₀, hu₀1⟩
      have hSbdd : BddBelow S := ⟨0, fun u hu => hu.1⟩
      have ht0 : 0 ≤ sInf S := le_csInf hSne (fun u hu => hu.1)
      have htu₀ : sInf S ≤ u₀ := csInf_le hSbdd ⟨hu₀, hu₀1⟩
      have hbefore : ∀ u, 0 ≤ u → u < sInf S → ‖R q u‖ < 1 := by
        intro u hu0 hut
        by_contra hc
        push Not at hc
        have := csInf_le hSbdd ⟨hu0, hc⟩
        linarith
      have hat : 1 ≤ ‖R q (sInf S)‖ := by
        apply le_of_forall_pos_lt_add
        intro ε hε
        obtain ⟨u, ⟨hu0, hu1⟩, hult⟩ :=
          exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
        have htu : sInf S ≤ u := csInf_le hSbdd ⟨hu0, hu1⟩
        have hs := hRspeed q (sInf S) u ht0 htu
        have htri := norm_le_norm_add_norm_sub' (R q u) (R q (sInf S))
        rw [← dist_eq_norm, dist_comm] at htri
        linarith
      have ht1 : 1 ≤ sInf S := by
        have hs := hRspeed q 0 (sInf S) le_rfl ht0
        rw [hRstart, dist_zero_left] at hs
        linarith
      exact ⟨sInf S, ht1, by linarith, Or.inr hat, hbefore⟩
    · push Not at hB
      exact ⟨tc, htc, le_rfl, Or.inl rfl, fun u hu0 hut => hB u hu0 hut⟩
  obtain ⟨t, ht1, httc, hcase, hbefore⟩ := htstar
  let U := (Finset.range M).filter (fun l => t < F l)
  let G := (Finset.range M).filter (fun l => ¬ t < F l)
  have hGU : U.card + G.card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  refine ⟨t, R q t, ht1, httc, hcase, U, ?_, ?_⟩
  · intro l hl
    obtain ⟨hlM, htl⟩ := Finset.mem_filter.mp hl
    refine ⟨Finset.mem_range.mp hlM, ?_⟩
    have hag : run (pt l) q t = R q t := by
      apply h.agree _ _ (hpt l) (hpt q₀) t (by linarith)
      · intro j u hu0 hut hu
        have := hFmin l j u hu0 hu; linarith
      · intro j u hu0 hut hu
        have := hFmin q₀ j u hu0 hu; have := hqmax l hlM; linarith
    obtain ⟨t', ht'0, ht'T, ht'⟩ := h.queen _ (hpt l)
    have hFt' := hFmin l q t' ht'0 ht'
    have hs := h.speed _ (hpt l) q t t' (by linarith) (by linarith)
    rw [hag, ht', one_mul] at hs
    show dist (R q t) (gridPt M l) ≤ T - t
    linarith
  · set d : ℝ := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hdpos : 0 < d := by
      have : Real.pi / (M : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hMpos]
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith [Real.pi_pos]
      have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
      rw [hd]; linarith
    let γ' : Fin n → ℝ → E := fun j => R (q.succAbove j)
    let Gs := G.filter (fun l => ∃ j : Fin n, ∃ u, 0 ≤ u ∧ u ≤ t ∧ γ' j u = pt l)
    let Gq := G.filter (fun l => pt l = R q t)
    have hsub : G ⊆ Gs ∪ Gq := by
      intro l hl
      obtain ⟨hlM, htl⟩ := Finset.mem_filter.mp hl
      push Not at htl
      obtain ⟨i, hi⟩ := hFhit l
      have hag := agree_first l q₀ (hqmax l hlM) i
      rw [hi] at hag
      by_cases hiq : i = q
      · subst hiq
        have hn1 : ‖R i (F l)‖ = 1 := by
          show ‖run (pt q₀) i (F l)‖ = 1
          rw [← hag]; have := hpt l; rw [Metric.mem_sphere, dist_zero_right] at this
          exact this
        have hFt : F l = t := by
          by_contra hne
          have := hbefore (F l) (hF0 l) (lt_of_le_of_ne htl hne)
          linarith
        rw [hFt] at hag
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hag⟩)
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hiq
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, j, F l, hF0 l, htl, ?_⟩)
        show R (q.succAbove j) (F l) = pt l
        rw [hj]; exact hag.symm
    have hGq : Gq.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hne
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have haM := Finset.mem_range.mp (Finset.mem_filter.mp ha'.1).1
      have hbM := Finset.mem_range.mp (Finset.mem_filter.mp hb'.1).1
      have hs := gridPt_sep hM haM hbM hne
      have : pt a = pt b := by rw [ha'.2, hb'.2]
      change gridPt M a = gridPt M b at this
      rw [this, dist_self] at hs
      linarith
    have hGs : (Gs.card : ℝ) * d ≤ (n : ℝ) * (t - 1 + d) := by
      rcases Gs.eq_empty_or_nonempty with hGe | hGne
      · rw [hGe, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg n) (by linarith)
      let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
      let P : Finset Exit := Gs.image toExit
      have hGsM : ∀ l ∈ Gs, l < M := fun l hl =>
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
      have hinj : Set.InjOn toExit Gs := by
        intro a ha b hb hab
        by_contra hne
        have hs := gridPt_sep hM (hGsM a ha) (hGsM b hb) hne
        have : pt a = pt b := congrArg Exit.pos hab
        change gridPt M a = gridPt M b at this
        rw [this, dist_self] at hs
        linarith
      have hPcard : P.card = Gs.card := Finset.card_image_of_injOn hinj
      have hb := counting_bound hn γ' (fun j => hRstart _) (fun j => hRspeed _) P
        (hGne.image _) d hdpos
        (by
          intro e₁ he₁ e₂ he₂ hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
          have hab : a ≠ b := fun h' => hne (by rw [h'])
          exact gridPt_sep hM (hGsM a ha) (hGsM b hb) hab)
        t ht1
        (by
          intro e he
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨j, u, hu0, hut, hu⟩ := (Finset.mem_filter.mp hl).2
          exact ⟨j, u, hu0, hut, hu⟩)
      rw [hPcard] at hb
      exact hb
    have hGcard : G.card ≤ Gs.card + 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hGr : (G.card : ℝ) ≤ Gs.card + 1 := by exact_mod_cast hGcard
    have hMU : (M : ℝ) - U.card = G.card := by
      have : ((U.card + G.card : ℕ) : ℝ) = M := by exact_mod_cast hGU
      push_cast at this; linarith
    rw [hMU]
    nlinarith

/-- `2 arcsin (r/2) ≤ arcsin r` for `0 ≤ r ≤ 1` (convexity of `arcsin`, via `sin 2β ≤ 2 sin β`). -/
theorem two_arcsin_half_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * Real.arcsin (r / 2) ≤ Real.arcsin r := by
  set β := Real.arcsin (r / 2) with hβ
  have hsβ : Real.sin β = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.mpr (by linarith)
  have hβ4 : β ≤ Real.pi / 4 := by
    have h1 : r / 2 ≤ Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have := Real.arcsin_le_arcsin h1
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  have hcβ : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcβ1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hs2 : Real.sin (2 * β) ≤ r := by
    rw [Real.sin_two_mul, hsβ]; nlinarith
  have := Real.arcsin_le_arcsin hs2
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this

/-- The constants of Theorem 5 for `n ≥ 4`: with `a = arccos (-2/n)` and `s = √(1 - 4/n²)`,
`2π - n · (2/n) a = 2 arcsin s`, `0 < s ≤ 1` and `(2/n) a + s < 2`. -/
theorem consts {N : ℝ} (hN : 4 ≤ N) :
    2 * Real.pi - N * (2 / N * Real.arccos (-(2 / N))) =
        2 * Real.arcsin (Real.sqrt (1 - 4 / N ^ 2)) ∧
      0 < Real.sqrt (1 - 4 / N ^ 2) ∧ Real.sqrt (1 - 4 / N ^ 2) ≤ 1 ∧
      2 / N * Real.arccos (-(2 / N)) + Real.sqrt (1 - 4 / N ^ 2) < 2 := by
  have hNpos : 0 < N := by linarith
  have h4N : 4 / N ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h4N0 : 0 < 4 / N ^ 2 := by positivity
  refine ⟨?_, Real.sqrt_pos.mpr (by linarith), Real.sqrt_le_one.mpr (by linarith), ?_⟩
  · have e1 : N * (2 / N * Real.arccos (-(2 / N))) = 2 * Real.arccos (-(2 / N)) := by
      field_simp
    rw [e1, Real.arccos_neg, Real.arccos_eq_arcsin (by positivity),
      show (2 / N) ^ 2 = 4 / N ^ 2 by ring]
    ring
  · set a := Real.arccos (-(2 / N)) with ha
    have ha2 : a ≤ 2 * Real.pi / 3 := by
      by_contra hc
      push Not at hc
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hc
      have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have := EvacuationDisk.WirelessLower.cos_two_pi_third 1 (Or.inl rfl)
        simpa using this
      have h2N : 2 / N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
      rw [Real.cos_arccos (by linarith [h2N, (by positivity : (0:ℝ) ≤ 2 / N)])
        (by linarith [(by positivity : (0:ℝ) ≤ 2 / N)]), h23] at hlt
      linarith
    set s := Real.sqrt (1 - 4 / N ^ 2) with hs
    have hs2 : s ^ 2 = 1 - 4 / N ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsle : s ≤ 1 - 2 / N ^ 2 := by
      have e : (2 / N ^ 2) ^ 2 = 4 / N ^ 2 * (1 / N ^ 2) := by ring
      have h0 : 0 ≤ 2 / N ^ 2 := by positivity
      have h1 : 2 / N ^ 2 ≤ 1 / 8 := by linarith [show 2 / N ^ 2 = (4 / N ^ 2) / 2 by ring]
      by_contra hc
      push Not at hc
      have hpos : 0 ≤ 1 - 2 / N ^ 2 := by linarith
      have hm := mul_self_lt_mul_self hpos hc
      have e2 : 4 / N ^ 2 = 2 * (2 / N ^ 2) := by ring
      nlinarith [sq_nonneg (2 / N ^ 2)]
    have hxa : 2 / N * a ≤ 2 / N * (2 * Real.pi / 3) :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    have hkey : 2 / N * (2 * Real.pi / 3) - 2 / N ^ 2 < 1 := by
      have e : 2 / N * (2 * Real.pi / 3) - 2 / N ^ 2 = (4 * Real.pi * N - 6) / (3 * N ^ 2) := by
        field_simp; ring
      rw [e, div_lt_one (by positivity)]
      nlinarith [Real.pi_lt_d2]
    linarith

/-- The margin `C + K sin ψ - 4ψ` is concave on `[0, π]` for `K ≥ 0`. -/
theorem concave_margin (C K : ℝ) (hK : 0 ≤ K) :
    ConcaveOn ℝ (Set.Icc 0 Real.pi) (fun ψ => C + K * Real.sin ψ - 4 * ψ) := by
  refine ⟨convex_Icc 0 Real.pi, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * (C + K * Real.sin x - 4 * x) + b * (C + K * Real.sin y - 4 * y) =
      (a + b) * C + K * (a * Real.sin x + b * Real.sin y) - 4 * (a * x + b * y) := by ring
  rw [e, hab]
  nlinarith [mul_le_mul_of_nonneg_left h hK]

/-- A grid fine enough: `2π - M d + (N + 2) d < η` for `d = 2 sin (π/M)`. -/
theorem exists_M (N : ℝ) (hN : 0 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ 2 * Real.pi - (M : ℝ) * (2 * Real.sin (Real.pi / M)) +
      (N + 2) * (2 * Real.sin (Real.pi / M)) < η := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (8 * (N + 3) / η)
  refine ⟨m₀ + 4, by omega, ?_⟩
  set m : ℝ := ((m₀ + 4 : ℕ) : ℝ) with hm
  have hm4 : (4 : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
  have hmpos : 0 < m := by linarith
  have hmη : 8 * (N + 3) < m * η := by
    have : 8 * (N + 3) / η < m := by rw [hm]; push_cast; linarith
    rwa [div_lt_iff₀ hη] at this
  set x := Real.pi / m with hx
  have hxpos : 0 < x := div_pos Real.pi_pos hmpos
  have hxm : x * m = Real.pi := by rw [hx]; field_simp
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hmpos]; linarith [Real.pi_le_four]
  have hsin := Real.sin_gt_sub_cube hxpos
  have hsle := Real.sin_le hxpos.le
  have e1 : m * x ^ 3 = Real.pi * x ^ 2 := by rw [← hxm]; ring
  have h1 : 2 * Real.pi - m * (2 * Real.sin x) < m * x ^ 3 / 3 := by
    have := mul_lt_mul_of_pos_left hsin hmpos
    nlinarith [hxm]
  have h2 : m * x ^ 3 / 3 ≤ 2 * x := by
    rw [e1]
    have : x ^ 2 ≤ x := by nlinarith
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h3 : (N + 2) * (2 * Real.sin x) ≤ (N + 2) * (2 * x) := by nlinarith
  have h4 : 2 * (N + 3) * x < η := by
    have : 2 * (N + 3) * x * m < η * m := by
      rw [show 2 * (N + 3) * x * m = 2 * (N + 3) * (x * m) by ring, hxm]
      nlinarith [Real.pi_le_four]
    exact lt_of_mul_lt_mul_right this hmpos.le
  linarith

/-- The final arithmetic of the limit argument. -/
theorem final_arith {Mr d v Uc N y η : ℝ}
    (hcount : (Mr - Uc) * d ≤ N * (y + d) + d) (hUd : Uc * d ≤ (Mr * v + 1) * d)
    (hmargin : η ≤ 2 * Real.pi - 2 * (Real.pi * v) - N * y) (hd_le : Mr * d ≤ 2 * Real.pi)
    (hv0 : 0 ≤ v) (hMη : 2 * Real.pi - Mr * d + (N + 2) * d < η) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd_le) hv0]

/-- Theorem 5 for a team of one queen and `n` servants. -/
theorem main_bound {n : ℕ} (hn : 4 ≤ n) {run : E → Fin (n + 1) → ℝ → E} {q : Fin (n + 1)}
    {T : ℝ} (h : QueenFamily (n + 1) run q T) :
    (1 : ℝ) + (((2 : ℝ) / (n : ℝ)) * Real.arccos ((-((2 : ℝ) / (n : ℝ))))) +
      Real.sqrt (((1 : ℝ) - ((4 : ℝ) / ((n : ℝ) ^ 2)))) ≤ T := by
  set N : ℝ := (n : ℝ) with hN
  have hN4 : (4 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  obtain ⟨hF1, hs0, hs1, hxs2⟩ := consts hN4
  set a := Real.arccos (-(2 / N)) with ha
  set xs := 2 / N * a with hxs
  set s := Real.sqrt (1 - 4 / N ^ 2) with hs
  by_contra hT
  push Not at hT
  have hT1 : 1 ≤ T := by
    have hp := EvacuationDisk.WirelessLower.gridPt_mem 1 0
    obtain ⟨t, ht0, htT, ht⟩ := h.queen _ hp
    have := EvacuationDisk.WirelessLower.one_le_of_hit (h.start _ hp q) (h.speed _ hp q) hp
      ht0 ht
    linarith
  have hxs0 : 0 ≤ xs := mul_nonneg (by positivity) (Real.arccos_nonneg _)
  set tc := 1 + xs with htc
  set c := T - 1 with hc
  set r₀ := T - tc with hr₀
  have hc2 : c < 2 := by linarith
  have hr₀s : r₀ < s := by linarith
  set ηA := 2 * Real.arcsin s - 2 * Real.arcsin (max r₀ 0) with hηAdef
  have hηA : 0 < ηA := by
    have := Real.arcsin_lt_arcsin (x := max r₀ 0) (y := s)
      (by linarith [le_max_right r₀ 0]) (max_lt hr₀s hs0) hs1
    linarith
  set ψ₁ := Real.arcsin (max r₀ 0 / 2) with hψ₁
  set ψ₂ := Real.arcsin (c / 2) with hψ₂
  let Fψ : ℝ → ℝ := fun ψ => (2 * Real.pi - N * c) + (2 * N) * Real.sin ψ - 4 * ψ
  have hFψ₂ : 0 < Fψ ψ₂ := by
    have hsin : Real.sin ψ₂ = c / 2 := Real.sin_arcsin (by linarith) (by linarith)
    have hlt : ψ₂ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
    simp only [Fψ]; rw [hsin]; nlinarith
  have hFψ₁ : 0 < Fψ ψ₁ := by
    rcases le_or_gt 0 r₀ with hr | hr
    · rw [hψ₁, max_eq_left hr]
      have hsin : Real.sin (Real.arcsin (r₀ / 2)) = r₀ / 2 :=
        Real.sin_arcsin (by linarith) (by linarith)
      have hhalf := two_arcsin_half_le hr (by linarith)
      have hlt := Real.arcsin_lt_arcsin (x := r₀) (y := s) (by linarith) hr₀s hs1
      simp only [Fψ]; rw [hsin]
      have : N * c - 2 * N * (r₀ / 2) = N * xs := by
        rw [hc, hr₀, htc]; ring
      nlinarith
    · rw [hψ₁, max_eq_right hr.le, zero_div, Real.arcsin_zero]
      simp only [Fψ, Real.sin_zero, mul_zero, add_zero, mul_zero, sub_zero]
      have : N * c < N * xs := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0.le
      linarith
  set η := min ηA (min (Fψ ψ₁) (Fψ ψ₂)) with hηdef
  have hη : 0 < η := lt_min hηA (lt_min hFψ₁ hFψ₂)
  have hηA' : η ≤ ηA := min_le_left _ _
  have hηF₁ : η ≤ Fψ ψ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηF₂ : η ≤ Fψ ψ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hM2, hMη⟩ := exists_M N (by linarith) hη
  obtain ⟨t, Q, ht1, httc, hcase, U, hU, hcount⟩ :=
    core (by omega) h hM2 (tc := tc) (by linarith)
  have hMpos : 0 < M := by omega
  have hmargin0 : ηA ≤ 2 * Real.pi - N * (t - 1) := by
    have : N * (t - 1) ≤ N * xs := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : 0 ≤ Real.arcsin (max r₀ 0) := Real.arcsin_nonneg.mpr (le_max_right _ _)
    linarith
  have hw : ∃ w : ℝ, 0 ≤ w ∧ (U.card : ℝ) ≤ M * w / Real.pi + 1 ∧
      η ≤ 2 * Real.pi - 2 * w - N * (t - 1) := by
    rcases hcase with hteq | hQ
    · refine ⟨Real.arcsin (max r₀ 0), Real.arcsin_nonneg.mpr (le_max_right _ _), ?_, ?_⟩
      · have hU' : ∀ l ∈ U, l < M ∧ dist Q (EvacuationDisk.WirelessLower.gridPt M l) ≤ r₀ := by
          intro l hl; rw [hr₀, ← hteq]; exact hU l hl
        exact windowA hMpos Q (by linarith) U hU'
      · rw [hteq]
        have : N * (tc - 1) = N * xs := by rw [htc]; ring
        linarith
    · have hr2 : T - t < 2 := by linarith
      refine ⟨2 * Real.arcsin (max (T - t) 0 / 2), ?_, windowB hMpos Q hQ hr2 U hU, ?_⟩
      · have : 0 ≤ Real.arcsin (max (T - t) 0 / 2) :=
          Real.arcsin_nonneg.mpr (by have := le_max_right (T - t) 0; linarith)
        linarith
      · rcases le_or_gt 0 (T - t) with hr | hr
        · rw [max_eq_left hr]
          set ψ := Real.arcsin ((T - t) / 2) with hψ
          have hsψ : Real.sin ψ = (T - t) / 2 := Real.sin_arcsin (by linarith) (by linarith)
          have hψmem : ψ ∈ Set.Icc ψ₁ ψ₂ := by
            refine ⟨Real.arcsin_le_arcsin ?_, Real.arcsin_le_arcsin ?_⟩
            · have : max r₀ 0 ≤ T - t := max_le (by linarith) hr
              linarith
            · linarith
          have hψ₁0 : 0 ≤ ψ₁ := Real.arcsin_nonneg.mpr (by have := le_max_right r₀ 0; linarith)
          have hψ₂π : ψ₂ ≤ Real.pi := (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
          have hconc := concave_margin (2 * Real.pi - N * c) (2 * N) (by linarith)
          have hmin := hconc.min_le_of_mem_Icc ⟨hψ₁0, (hψmem.1.trans hψmem.2).trans hψ₂π⟩
            ⟨hψ₁0.trans (hψmem.1.trans hψmem.2), hψ₂π⟩ hψmem
          have hFeq : Fψ ψ = 2 * Real.pi - 2 * (2 * ψ) - N * (t - 1) := by
            simp only [Fψ]; rw [hsψ, hc]; ring
          have hmin' : min (Fψ ψ₁) (Fψ ψ₂) ≤ Fψ ψ := hmin
          have : η ≤ min (Fψ ψ₁) (Fψ ψ₂) := min_le_right _ _
          linarith
        · rw [max_eq_right hr.le, zero_div, Real.arcsin_zero]
          linarith
  obtain ⟨w, hw0, hUw, hmargin⟩ := hw
  set d := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hd_le : (M : ℝ) * d ≤ 2 * Real.pi := by
    have := Real.sin_le (div_pos Real.pi_pos hMr).le
    have e : (M : ℝ) * (Real.pi / M) = Real.pi := by field_simp
    rw [hd]; nlinarith
  have hdpos : 0 < d := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMr]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMr) this
    rw [hd]; linarith
  set v := w / Real.pi with hv
  have hv0 : 0 ≤ v := div_nonneg hw0 Real.pi_pos.le
  have hwv : w = Real.pi * v := by rw [hv]; field_simp
  have hUw' : (U.card : ℝ) ≤ M * v + 1 := by
    have : (M : ℝ) * w / Real.pi = M * v := by rw [hv]; ring
    linarith
  have hUd : (U.card : ℝ) * d ≤ (M * v + 1) * d := mul_le_mul_of_nonneg_right hUw' hdpos.le
  rw [hwv] at hmargin
  exact final_arith hcount hUd hmargin hd_le hv0 hMη

/-- **[Czyzowicz2018Priority] Theorem 5**, with `n = k - 1` servants, `n ≥ 4`. -/
theorem queen_lower_bound {k : ℕ} (hk : 5 ≤ k) {run : E → Fin k → ℝ → E} {q : Fin k} {T : ℝ}
    (h : QueenFamily k run q T) :
    (1 : ℝ) + (((2 : ℝ) / ((k : ℝ) - (1 : ℝ))) * Real.arccos ((-((2 : ℝ) / ((k : ℝ) - (1 : ℝ)))))) +
      Real.sqrt (((1 : ℝ) - ((4 : ℝ) / (((k : ℝ) - (1 : ℝ)) ^ 2)))) ≤ T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  have hkn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hkn]
  exact main_bound hn h

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Lower
