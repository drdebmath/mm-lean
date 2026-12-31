module

public import MobilityMatters.Variants.Gathering.MidpointSchedules

@[expose] public section

/-!
# Limits of two robots using the midpoint rule under SSYNC

The source context is Flocchini–Santoro–Viglietta–Yamashita (2016), §1.1, which recalls
synchronous and semi-synchronous schedulers. We use the already formalised operational
model of two oblivious robots with rigid motion, a common unit, and fixed linear-isometry
frames. The results below concern convergence of positions, not finite-time gathering.
They are elementary consequences of the midpoint equations and are not attributed as new
results or as a survey-engine claim.

| Target | Lean name | Status |
|---|---|---|
| 1. Midpoint symmetry | `midpoint_symm` | PROVED |
| 2. Half-distance | `dist_midpoint_left` | PROVED |
| 3. Per-robot one-step displacement | `midpoint_step_displacement` | PROVED |
| 4. Round total motion equals gap drop | `midpoint_round_motion_eq_gap_drop` | PROVED |
| 5. Prefix motion telescopes | `totalMotion_eq_gap_drop` | PROVED |
| 6. Prefix motion bound | `totalMotion_le_initial_gap` | PROVED |
| 7. Two-time displacement bound | `position_displacement_le_gap` | PROVED |
| 8. Cauchy trajectories | `runPosition_cauchy` | PROVED |
| 9. Individual limits | `runPosition_tendsto` | PROVED |
| 10. Common limit | `common_limit_exists` | PROVED |
| 11. Limit uniqueness | `runPosition_limit_unique` | PROVED |
| 12. Error bounded by current gap | `common_limit_error_le_gap` | PROVED |
| 13. Geometric error bound | `common_limit_error_geometric` | PROVED |
| 14. One-step segment invariant | `oneStep_in_segment` | PROVED |
| 15. Run segment invariant | `run_in_segment` | PROVED |
| 16. Limit in initial segment | `common_limit_in_segment` | PROVED |
| 17. Simultaneous-round position is the limit | `bothActive_limit_is_position` | PROVED |
| 18. Centroid drift | `centroid_drift` | PROVED |
| 19. Alternating even positions | `alternating_even_position` | PROVED |
| 20. Alternating odd positions | `alternating_odd_position` | PROVED |
| 21. Robot-zero-first limit | `alternating_limit` | PROVED |
| 22. Robot-one-first limit | `reversed_alternating_limit` | PROVED |
| 23. Distinct starting positions give distinct limits | `alternating_limits_distinct` | PROVED |
| 24. Robot zero travel limit | `alternating_robot_zero_travel` | PROVED |
| 25. Robot one travel limit | `alternating_robot_one_travel` | PROVED |

The remaining lemmas are uncounted proof support. All operational statements quantify
about the existing `Theorems.step` and `Theorems.run`, rather than a separately defined
trajectory. Frames may be arbitrary fixed linear isometries, including reflections. The
convergence hypothesis requires every round to be nonempty; it does not require fairness.
Segment invariance and finite-motion bounds also allow empty rounds. The two alternating
schedules are fair and activate exactly one robot each round. The travel sums count the
Euclidean distances of actual moves, including the zero distances of inactive rounds.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) results in their own model**, bearing on no generated row. Context record
`gathering/two-ssync/lower_bound/Flocchini2016Constant` (declaration
`Claims.gathering.obligation_lb_Flocchini2016Constant_two_ssync_0`, discharged in
`Variants/Gathering/TwoSsync.lean` and `Survey/Gathering/Proofs.lean` without this file). What differs:
rigid moves and fixed frames of the `TwoSsync` operational model versus the generated non-rigid engine;
convergence is not a survey goal. No user; the module is unreachable from the library roots (listed
in `scripts/unreachable_allowlist.txt`).
-/

namespace MobilityMatters.Variants.Gathering.MidpointLimits

open MobilityMatters.Schedule Classical Filter
open MobilityMatters.Variants.Gathering.TwoSsync
open MobilityMatters.Variants.Gathering.MidpointSchedules

local notation "P" => Theorems.P

/-- The midpoint is symmetric in its two positions. -/
theorem midpoint_symm (a b : P) : midpoint a b = midpoint b a := by
  unfold TwoSsync.midpoint; module

/-- Each endpoint is at half the distance from the midpoint. -/
theorem dist_midpoint_left (a b : P) : dist a (midpoint a b) = dist a b / 2 := by
  have h : a - midpoint a b = (1 / 2 : ℝ) • (a - b) := by unfold TwoSsync.midpoint; module
  rw [dist_eq_norm, h, norm_smul]
  norm_num [Real.norm_eq_abs, dist_eq_norm]; ring

theorem dist_midpoint_right (a b : P) : dist (midpoint a b) b = dist a b / 2 := by
  rw [dist_comm, midpoint_symm, dist_midpoint_left, dist_comm b a]

private theorem gap_norm (c : Fin 2 → P) : ‖Theorems.gap c‖ = dist (c 0) (c 1) := by
  rw [dist_comm, dist_eq_norm]; rfl

/-- A midpoint step moves each active robot by exactly half the gap, and inactive robots
move zero distance. -/
theorem midpoint_step_displacement (L : Theorems.Frames) (act : Set (Fin 2))
    (c : Fin 2 → P) (i : Fin 2) :
    dist (c i) (Theorems.step midpointAlgo L act c i) =
      if i ∈ act then dist (c 0) (c 1) / 2 else 0 := by
  rw [midpoint_step_position]
  split_ifs with hi
  · fin_cases i <;> simp [Theorems.other, dist_midpoint_left, dist_comm]
  · simp

/-- A midpoint round's total displacement is exactly the gap decrease. -/
theorem midpoint_round_motion_eq_gap_drop (L : Theorems.Frames) (act : Set (Fin 2))
    (c : Fin 2 → P) :
    dist (c 0) (Theorems.step midpointAlgo L act c 0) +
      dist (c 1) (Theorems.step midpointAlgo L act c 1) =
      ‖Theorems.gap c‖ - ‖Theorems.gap (Theorems.step midpointAlgo L act c)‖ := by
  rw [midpoint_step_displacement, midpoint_step_displacement, midpoint_gap_step,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (roundFactor_nonneg _), gap_norm]
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act
  · have hu : act = Set.univ := by ext i; fin_cases i <;> simp_all
    simp [hu, roundFactor]
  · have hb : act ≠ Set.univ := by intro h; simp [h] at h1
    have hn : act.Nonempty := ⟨0, h0⟩
    simp [h0, h1, roundFactor, hb, hn]; ring
  · have hb : act ≠ Set.univ := by intro h; simp [h] at h0
    have hn : act.Nonempty := ⟨1, h1⟩
    simp [h0, h1, roundFactor, hb, hn]; ring
  · have hn : ¬act.Nonempty := by rintro ⟨i, hi⟩; fin_cases i <;> contradiction
    have hb : act ≠ Set.univ := by intro h; simp [h] at h0
    simp [h0, h1, roundFactor, hb, hn]

/-- Sum of both robots' movements through a finite run prefix. -/
noncomputable def totalMotion (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) : ℕ → ℝ
  | 0 => 0
  | t + 1 => totalMotion L σ c₀ t +
      dist (Theorems.run midpointAlgo L σ c₀ t 0)
        (Theorems.run midpointAlgo L σ c₀ (t+1) 0) +
      dist (Theorems.run midpointAlgo L σ c₀ t 1)
        (Theorems.run midpointAlgo L σ c₀ (t+1) 1)

/-- Finite total movement telescopes to the initial gap less the current gap. -/
theorem totalMotion_eq_gap_drop (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) (t : ℕ) :
    totalMotion L σ c₀ t = ‖Theorems.gap c₀‖ -
      ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ := by
  induction t with
  | zero => simp [totalMotion, Theorems.run]
  | succ t ih =>
      have h := midpoint_round_motion_eq_gap_drop L (σ t)
        (Theorems.run midpointAlgo L σ c₀ t)
      change _ = _ at h
      simp only [totalMotion, ih]
      change _ = _ - ‖Theorems.gap (Theorems.step midpointAlgo L (σ t) _)‖
      change _ + dist _ (Theorems.step midpointAlgo L (σ t) _ 0) +
        dist _ (Theorems.step midpointAlgo L (σ t) _ 1) = _
      linarith

/-- Total movement is bounded by the initial separation. -/
theorem totalMotion_le_initial_gap (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) (t : ℕ) :
    totalMotion L σ c₀ t ≤ ‖Theorems.gap c₀‖ := by
  rw [totalMotion_eq_gap_drop]
  linarith [norm_nonneg (Theorems.gap (Theorems.run midpointAlgo L σ c₀ t))]

/-- Finite travel between two times is bounded by the decrease in separation. -/
theorem position_displacement_le_gap_drop (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) (t u : ℕ) (htu : t ≤ u) (i : Fin 2) :
    dist (Theorems.run midpointAlgo L σ c₀ t i) (Theorems.run midpointAlgo L σ c₀ u i) ≤
      ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ -
      ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ u)‖ := by
  induction u, htu using Nat.le_induction with
  | base => simp
  | succ u htu ih =>
    have hd := midpoint_round_motion_eq_gap_drop L (σ u)
      (Theorems.run midpointAlgo L σ c₀ u)
    have hm : dist (Theorems.run midpointAlgo L σ c₀ u i)
        (Theorems.run midpointAlgo L σ c₀ (u+1) i) ≤
        ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ u)‖ -
        ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ (u+1))‖ := by
      change _ ≤ _ - ‖Theorems.gap (Theorems.step midpointAlgo L (σ u) _)‖
      fin_cases i <;> change dist _ (Theorems.step midpointAlgo L (σ u) _ _) ≤ _
      · change dist (Theorems.run midpointAlgo L σ c₀ u 0)
          (Theorems.step midpointAlgo L (σ u) (Theorems.run midpointAlgo L σ c₀ u) 0) ≤ _
        linarith [(dist_nonneg : 0 ≤ dist (Theorems.run midpointAlgo L σ c₀ u 1)
          (Theorems.step midpointAlgo L (σ u) (Theorems.run midpointAlgo L σ c₀ u) 1))]
      · change dist (Theorems.run midpointAlgo L σ c₀ u 1)
          (Theorems.step midpointAlgo L (σ u) (Theorems.run midpointAlgo L σ c₀ u) 1) ≤ _
        linarith [(dist_nonneg : 0 ≤ dist (Theorems.run midpointAlgo L σ c₀ u 0)
          (Theorems.step midpointAlgo L (σ u) (Theorems.run midpointAlgo L σ c₀ u) 0))]
    exact (dist_triangle _ _ _).trans (by linarith)

/-- The distance between a robot's positions at two times is at most the current gap. -/
theorem position_displacement_le_gap (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) (t u : ℕ) (htu : t ≤ u) (i : Fin 2) :
    dist (Theorems.run midpointAlgo L σ c₀ t i) (Theorems.run midpointAlgo L σ c₀ u i) ≤
      ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ := by
  have h := position_displacement_le_gap_drop L σ c₀ t u htu i
  linarith [norm_nonneg (Theorems.gap (Theorems.run midpointAlgo L σ c₀ u))]

/-- Every robot trajectory is Cauchy under a schedule with no empty rounds. -/
theorem runPosition_cauchy {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (hn : ∀ t, (σ t).Nonempty) (i : Fin 2) :
    CauchySeq (fun t => Theorems.run midpointAlgo L σ c₀ t i) := by
  exact cauchySeq_of_le_tendsto_0' _ (fun t u h =>
    position_displacement_le_gap L σ c₀ t u h i) (midpoint_gap_tendsto_zero L σ hn c₀)

/-- Each robot's position converges under a schedule with no empty rounds. -/
theorem runPosition_tendsto {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (hn : ∀ t, (σ t).Nonempty) (i : Fin 2) :
    ∃ p, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p) := by
  exact cauchySeq_tendsto_of_complete (runPosition_cauchy hn i)

/-- Both robots converge to the same point under a schedule with no empty rounds. -/
theorem common_limit_exists {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (hn : ∀ t, (σ t).Nonempty) :
    ∃ p, ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p) := by
  obtain ⟨p, hp⟩ := runPosition_tendsto (L := L) (c₀ := c₀) hn 0
  refine ⟨p, ?_⟩
  intro i; fin_cases i
  · exact hp
  · change Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t 1) atTop (nhds p)
    apply hp.congr_dist
    simpa only [gap_norm] using midpoint_gap_tendsto_zero L σ hn c₀

/-- Limits in the plane are unique. -/
theorem runPosition_limit_unique {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} {p q : P}
    (hp : ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p))
    (hq : ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds q)) : p = q :=
  tendsto_nhds_unique (hp 0) (hq 0)

/-- A limit is within the current gap of every point on either trajectory. -/
theorem common_limit_error_le_gap {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (p : P)
    (hp : ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p))
    (t : ℕ) (i : Fin 2) :
    dist (Theorems.run midpointAlgo L σ c₀ t i) p ≤
      ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ := by
  apply le_of_tendsto (tendsto_const_nhds.dist (hp i))
  filter_upwards [eventually_ge_atTop t] with u hu
  exact position_displacement_le_gap L σ c₀ t u hu i

/-- Geometric error bound from the initial separation after `t` nonempty rounds. -/
theorem common_limit_error_geometric {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (hn : ∀ t, (σ t).Nonempty) (p : P)
    (hp : ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p))
    (t : ℕ) (i : Fin 2) :
    dist (Theorems.run midpointAlgo L σ c₀ t i) p ≤
      (1 / 2 : ℝ)^t * dist (c₀ 0) (c₀ 1) := by
  exact (common_limit_error_le_gap p hp t i).trans
    (by simpa only [gap_norm] using midpoint_gap_norm_bound L σ hn c₀ t)

/-- Membership in any segment is preserved by one midpoint round. -/
theorem oneStep_in_segment (L : Theorems.Frames) (a b : P) (c : Fin 2 → P)
    (hc : ∀ i, c i ∈ segment ℝ a b) (act : Set (Fin 2)) (i : Fin 2) :
    Theorems.step midpointAlgo L act c i ∈ segment ℝ a b := by
  rw [midpoint_step_position]
  split_ifs
  · have hm := (convex_segment (𝕜 := ℝ) a b).midpoint_mem (hc i) (hc (Theorems.other i))
    have he : TwoSsync.midpoint (c i) (c (Theorems.other i)) =
        _root_.midpoint ℝ (c i) (c (Theorems.other i)) := by
      rw [midpoint_eq_smul_add]
      norm_num
      unfold TwoSsync.midpoint
      module
    rw [he]
    exact hm
  · exact hc i

/-- Every finite run position stays in the initial segment. -/
theorem run_in_segment (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → P) (t : ℕ) (i : Fin 2) :
    Theorems.run midpointAlgo L σ c₀ t i ∈ segment ℝ (c₀ 0) (c₀ 1) := by
  induction t generalizing i with
  | zero =>
      fin_cases i
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  | succ t ih => exact oneStep_in_segment L _ _ _ ih (σ t) i

private theorem segment_closed (a b : P) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop : Continuous (fun θ : ℝ => (1-θ) • a + θ • b))).isClosed

/-- The common limit lies in the initial segment. -/
theorem common_limit_in_segment {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} (p : P)
    (hp : ∀ i, Tendsto (fun t => Theorems.run midpointAlgo L σ c₀ t i) atTop (nhds p)) :
    p ∈ segment ℝ (c₀ 0) (c₀ 1) := by
  exact (segment_closed _ _).mem_of_tendsto (hp 0)
    (Eventually.of_forall (fun t => run_in_segment L σ c₀ t 0))

/-- After gathering, the limit is the fixed common position. -/
theorem gathered_limit_is_position {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} {t : ℕ}
    (hg : Theorems.run midpointAlgo L σ c₀ t 0 = Theorems.run midpointAlgo L σ c₀ t 1)
    (p : P) (hp : ∀ i, Tendsto (fun u => Theorems.run midpointAlgo L σ c₀ u i) atTop (nhds p)) :
    p = Theorems.run midpointAlgo L σ c₀ t 0 := by
  have he := common_limit_error_le_gap p hp t 0
  have hz : ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ = 0 := by
    simp [Theorems.gap, hg]
  rw [hz] at he
  exact (dist_eq_zero.mp (le_antisymm he dist_nonneg)).symm

/-- A simultaneous round fixes the common limit at that round's midpoint. -/
theorem bothActive_limit_is_position {L : Theorems.Frames} {σ : RoundSchedule (Fin 2)}
    {c₀ : Fin 2 → P} {t : ℕ} (hb : σ t = Set.univ) (p : P)
    (hp : ∀ i, Tendsto (fun u => Theorems.run midpointAlgo L σ c₀ u i) atTop (nhds p)) :
    p = Theorems.run midpointAlgo L σ c₀ (t+1) 0 := by
  apply gathered_limit_is_position (p := p) (hp := hp)
  change Theorems.step midpointAlgo L (σ t) _ 0 = Theorems.step midpointAlgo L (σ t) _ 1
  rw [hb]
  exact midpoint_fsync_first_round L _

/-- The centroid drifts toward the uniquely active robot's partner; simultaneous motion
preserves it. This identity also includes an empty round. -/
theorem centroid_drift (L : Theorems.Frames) (act : Set (Fin 2)) (c : Fin 2 → P) :
    midpoint (Theorems.step midpointAlgo L act c 0) (Theorems.step midpointAlgo L act c 1) -
      midpoint (c 0) (c 1) =
      ((if (0 : Fin 2) ∈ act then (1/4 : ℝ) else 0) -
        (if (1 : Fin 2) ∈ act then (1/4 : ℝ) else 0)) • Theorems.gap c := by
  rw [midpoint_step_position, midpoint_step_position]
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act <;>
    simp only [h0, h1, ↓reduceIte, TwoSsync.midpoint, Theorems.other, Theorems.gap] <;>
    norm_num <;> module

/-- Alternating singleton activations, with a specified first robot. -/
def alternatingFrom (first : Fin 2) : RoundSchedule (Fin 2) :=
  fun t => if Even t then {first} else {Theorems.other first}

/-- The limiting weighted position when `first` moves first. -/
noncomputable def alternatingLimit (c : Fin 2 → P) (first : Fin 2) : P :=
  (1/3 : ℝ) • c first + (2/3 : ℝ) • c (Theorems.other first)

/-- The configuration after the first singleton round. -/
noncomputable def firstRound (c : Fin 2 → P) (first i : Fin 2) : P :=
  if i = first then midpoint (c i) (c (Theorems.other i)) else c i

private theorem alternating_nonempty (first : Fin 2) (t : ℕ) :
    (alternatingFrom first t).Nonempty := by
  unfold alternatingFrom; split_ifs <;> simp

/-- Exact even-round positions for both choices of the first robot. -/
theorem alternating_even_position (L : Theorems.Frames) (c : Fin 2 → P)
    (first : Fin 2) (m : ℕ) (i : Fin 2) :
    Theorems.run midpointAlgo L (alternatingFrom first) c (2*m) i =
      alternatingLimit c first + (1/4 : ℝ)^m • (c i - alternatingLimit c first) := by
  induction m generalizing i with
  | zero => simp [Theorems.run]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [Theorems.run, midpoint_step_position]
    have he : Even (2*m) := by simp
    have ho : ¬ Even (2*m+1) := by simp
    simp only [alternatingFrom, he, ho, ↓reduceIte]
    simp only [ih]
    fin_cases first <;> fin_cases i <;>
      norm_num [Theorems.other, alternatingLimit, TwoSsync.midpoint, pow_succ] <;> module

/-- Exact odd-round positions: the first robot has moved, the other has not. -/
theorem alternating_odd_position (L : Theorems.Frames) (c : Fin 2 → P)
    (first : Fin 2) (m : ℕ) (i : Fin 2) :
    Theorems.run midpointAlgo L (alternatingFrom first) c (2*m+1) i =
      alternatingLimit c first + (1/4 : ℝ)^m •
        (firstRound c first i - alternatingLimit c first) := by
  rw [Theorems.run, midpoint_step_position]
  simp only [alternatingFrom, even_two_mul, ↓reduceIte, alternating_even_position]
  fin_cases first <;> fin_cases i <;>
    norm_num [Theorems.other, alternatingLimit, TwoSsync.midpoint, firstRound] <;> module

private theorem alternating_tendsto (L : Theorems.Frames) (c : Fin 2 → P)
    (first : Fin 2) (i : Fin 2) :
    Tendsto (fun t => Theorems.run midpointAlgo L (alternatingFrom first) c t i)
      atTop (nhds (alternatingLimit c first)) := by
  obtain ⟨p, hp⟩ := common_limit_exists (L := L) (c₀ := c) (alternating_nonempty first)
  have htwo : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2*m; omega) tendsto_id
  have hp' := (hp i).comp htwo
  have hq : Tendsto (fun m : ℕ => (1/4 : ℝ)^m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun m => Theorems.run midpointAlgo L (alternatingFrom first) c (2*m) i)
      atTop (nhds (alternatingLimit c first)) := by
    simp only [alternating_even_position]
    simpa using tendsto_const_nhds.add (hq.smul_const (c i - alternatingLimit c first))
  have hpeq : p = alternatingLimit c first := tendsto_nhds_unique hp' he
  simpa only [hpeq] using hp i

/-- When robot zero moves first, both trajectories converge to `(a+2b)/3`. -/
theorem alternating_limit (L : Theorems.Frames) (c : Fin 2 → P) (i : Fin 2) :
    Tendsto (fun t => Theorems.run midpointAlgo L (alternatingFrom 0) c t i)
      atTop (nhds ((1/3 : ℝ) • c 0 + (2/3 : ℝ) • c 1)) := by
  simpa [alternatingLimit, Theorems.other] using alternating_tendsto L c 0 i

/-- Reversing which robot moves first changes the weights to `(2a+b)/3`. -/
theorem reversed_alternating_limit (L : Theorems.Frames) (c : Fin 2 → P) (i : Fin 2) :
    Tendsto (fun t => Theorems.run midpointAlgo L (alternatingFrom 1) c t i)
      atTop (nhds ((2/3 : ℝ) • c 0 + (1/3 : ℝ) • c 1)) := by
  simpa [alternatingLimit, Theorems.other, add_comm] using alternating_tendsto L c 1 i

/-- For distinct starting positions the two alternating schedules have different limits. -/
theorem alternating_limits_distinct (c : Fin 2 → P) (hc : c 0 ≠ c 1) :
    alternatingLimit c 0 ≠ alternatingLimit c 1 := by
  intro h
  have hs : (1/3 : ℝ) • (c 1 - c 0) = 0 := by
    have he : alternatingLimit c 0 - alternatingLimit c 1 = (1/3 : ℝ) • (c 1 - c 0) := by
      norm_num [alternatingLimit, Theorems.other]; module
    rw [← he, h, sub_self]
  rcases smul_eq_zero.mp hs with hz | hz
  · norm_num at hz
  · exact hc (sub_eq_zero.mp hz).symm

/-- Total length travelled by one robot before time `t`. -/
noncomputable def robotMotion (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c : Fin 2 → P) (i : Fin 2) : ℕ → ℝ
  | 0 => 0
  | t+1 => robotMotion L σ c i t +
      dist (Theorems.run midpointAlgo L σ c t i) (Theorems.run midpointAlgo L σ c (t+1) i)

private theorem alternating_gap_norm (L : Theorems.Frames) (c : Fin 2 → P) (t : ℕ) :
    dist (Theorems.run midpointAlgo L (alternatingFrom 0) c t 0)
      (Theorems.run midpointAlgo L (alternatingFrom 0) c t 1) =
      (1/2 : ℝ)^t * dist (c 0) (c 1) := by
  have he : alternatingFrom 0 = alternatingSingleton := by
    funext t; simp [alternatingFrom, alternatingSingleton, Theorems.other]
  rw [← gap_norm, he, midpoint_alternating_gap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) t), gap_norm]

private theorem robotMotion_even (L : Theorems.Frames) (c : Fin 2 → P)
    (m : ℕ) (i : Fin 2) :
    robotMotion L (alternatingFrom 0) c i (2*m) =
      (if i = 0 then (2/3 : ℝ) else 1/3) * (1-(1/4 : ℝ)^m) * dist (c 0) (c 1) := by
  induction m with
  | zero => simp [robotMotion]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [robotMotion]
    change _ + dist _ (Theorems.step midpointAlgo L _ _ i) +
      dist _ (Theorems.step midpointAlgo L _ _ i) = _
    rw [midpoint_step_displacement, midpoint_step_displacement,
      alternating_gap_norm, alternating_gap_norm, ih]
    fin_cases i <;> norm_num [alternatingFrom, Theorems.other, pow_succ, pow_mul] <;> ring

private theorem robotMotion_odd (L : Theorems.Frames) (c : Fin 2 → P)
    (m : ℕ) (i : Fin 2) :
    robotMotion L (alternatingFrom 0) c i (2*m+1) =
      (if i = 0 then (2/3 : ℝ) * (1-(1/4 : ℝ)^(m+1))
        else (1/3 : ℝ) * (1-(1/4 : ℝ)^m)) * dist (c 0) (c 1) := by
  rw [robotMotion]
  change _ + dist _ (Theorems.step midpointAlgo L _ _ i) = _
  rw [midpoint_step_displacement, alternating_gap_norm, robotMotion_even]
  fin_cases i <;> norm_num [alternatingFrom, Theorems.other, pow_succ, pow_mul]; ring

private theorem robotMotion_formula (L : Theorems.Frames) (c : Fin 2 → P)
    (t : ℕ) (i : Fin 2) :
    robotMotion L (alternatingFrom 0) c i t =
      (if i = 0 then (2/3 : ℝ) * (1-(1/4 : ℝ)^((t+1)/2))
        else (1/3 : ℝ) * (1-(1/4 : ℝ)^(t/2))) * dist (c 0) (c 1) := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m+m = 2*m by omega, robotMotion_even]
    have h0 : (2*m+1)/2 = m := by omega
    have h1 : 2*m/2 = m := by omega
    simp only [h0, h1]; split_ifs <;> ring
  · rw [robotMotion_odd]
    have h0 : (2*m+1+1)/2 = m+1 := by omega
    have h1 : (2*m+1)/2 = m := by omega
    simp only [h0, h1]

private theorem pow_div_two_tendsto (offset : ℕ) :
    Tendsto (fun t : ℕ => (1/4 : ℝ)^((t+offset)/2)) atTop (nhds 0) := by
  apply (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) < 1)).comp
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨2*b, ?_⟩
  intro a ha; omega

/-- The first robot's finite travel sums converge to two thirds of the initial gap. -/
theorem alternating_robot_zero_travel (L : Theorems.Frames) (c : Fin 2 → P) :
    Tendsto (robotMotion L (alternatingFrom 0) c 0) atTop
      (nhds ((2/3 : ℝ) * dist (c 0) (c 1))) := by
  simp only [show robotMotion L (alternatingFrom 0) c 0 = fun t =>
    (2/3 : ℝ) * (1-(1/4 : ℝ)^((t+1)/2)) * dist (c 0) (c 1) from by
      funext t; simp [robotMotion_formula]]
  simpa using (((pow_div_two_tendsto 1).const_sub (1 : ℝ)).const_mul (2/3 : ℝ)).mul_const
    (dist (c 0) (c 1))

/-- The second robot's finite travel sums converge to one third of the initial gap. -/
theorem alternating_robot_one_travel (L : Theorems.Frames) (c : Fin 2 → P) :
    Tendsto (robotMotion L (alternatingFrom 0) c 1) atTop
      (nhds ((1/3 : ℝ) * dist (c 0) (c 1))) := by
  simp only [show robotMotion L (alternatingFrom 0) c 1 = fun t =>
    (1/3 : ℝ) * (1-(1/4 : ℝ)^(t/2)) * dist (c 0) (c 1) from by
      funext t; simp [robotMotion_formula]]
  simpa using (((pow_div_two_tendsto 0).const_sub (1 : ℝ)).const_mul (1/3 : ℝ)).mul_const
    (dist (c 0) (c 1))

end MobilityMatters.Variants.Gathering.MidpointLimits
