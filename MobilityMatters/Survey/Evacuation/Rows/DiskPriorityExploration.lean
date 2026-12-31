module

public import MobilityMatters.Techniques.Trajectories.ExploreBroadcast
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityCertificate
public import MobilityMatters.Techniques.Geometry.UnitCircle

@[expose] public section

/-!
# Priority evacuation of the disk: the exploration of [Czyzowicz2018Priority] Theorem 1

Hub task 427 (subtask). An exploration (`Broadcast.Explore`) of `k` unit-speed robots that start
at the centre of the unit disk and stay in it, whose motions do not depend on the exit, such that
every point `x` of the unit circle is reached by some robot `j` at a time `τ` at which robot `0`
(the queen) is within `B - τ` of `x`, with `B = 2 + 4(√2 - 1)π/(k - 1)`.

With the wireless broadcast (the finder announces the exit and the queen walks straight to it,
`Broadcast.Explore.wRun_reach_one`, the one-robot form of `Broadcast.Explore.wRun_reach_of`, which
needs the distance bound for every robot while here only the queen has it) this is an algorithm that evacuates the queen by `B`: the upper
bound of [Czyzowicz2018Priority] Theorem 1 (p. 6; Algorithm 2, analysis pp. 5-13) with
`n = k - 1 ≥ 4` servants. Caveat: the paper proves Theorem 1 for even `n` and asymptotically
(Claim 3 replaces a sum by an integral as `n → ∞`; odd `n` only in the limit, PDF pp. 10-13);
the statement asks every `k ≥ 5`.

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2018Priority] Thm 1 (p. 6): exploration meeting `B = 2 + 4(√2 − 1)π/n`, `n = k − 1 ≥ 4`, every `k ≥ 5` | `priority_exploration` | PROVED (from `DiskPriorityCertificate.priority_certificate`, subtask #527; its chain analysis #531 is a finite-n argument, not the paper-faithful asymptotic Claim 3) |
| the queen: idle at the centre until `t₀`, then straight to `(-1, 0)` | `queenWalk`, `queenS_lip`, `queenS_nonneg`, `queenS_le_one`, `queenWalk_lip`, `queenWalk_mem`, `queenWalk_zero`, `dist_queenWalk` | PROVED |
| a servant: radial to the angle `θ j` (time `1`), then along the circle in the direction `σ j = ±1` | `dirWalk`, `dirWalk_join`, `dirWalk_lip`, `dirWalk_mem`, `dirWalk_zero`, `dirWalk_after` | PROVED |
| the exploration record and its two components | `prioBase`, `prioExplore`, `prioExplore_queen`, `prioExplore_servant` | PROVED |

Where the bound comes from: not from a counting argument in this file. A servant is on the
circle at the time `1` and then covers its arc at unit speed, so a point reached at `1 + d` is
within the deadline exactly when `d` is at most the allowance `chainAllow n h` of
`DiskPriorityCount.lean`, where `h` is the queen’s start delay and `R = 1 + 4(√2 - 1)π/n - h` the
time she has left; `DiskPriorityCertificate.priority_certificate` builds the two chains, one per
half of the circle, out of `DiskPriorityCount.allow_chains` at the paper’s `h = 2(2 - √2)π/n`.
That count is a finite-`n` one (the discrete gain of each arc, through the potential `Φ`), not the
paper’s integral approximation; the constant `4(√2 - 1)` is the paper’s Theorem 1 constant.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Broadcast

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every `circlePoint θ` has norm `1` (from `circlePoint_mem_sphere`). -/
theorem prio_norm_circlePoint (θ : ℝ) : ‖MobilityMatters.Techniques.Geometry.UnitCircle.circlePoint θ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (MobilityMatters.Techniques.Geometry.UnitCircle.circlePoint_mem_sphere θ)

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- The queen's motion: at the centre until `t₀`, then towards `(-1, 0)` at unit speed. -/
noncomputable def queenWalk (t₀ : ℝ) (t : ℝ) : E := queenS t₀ t • circlePoint Real.pi

/-- The queen's distance `queenS t₀ t` from the centre is `1`-Lipschitz in time, for every start delay `t₀`: `|queenS t₀ s - queenS t₀ t| ≤ |s - t|`. Proof: `queenS` is a clamp of `t - t₀` to `[0, 1]`, and `max` and `min` with a constant do not increase differences. -/
theorem queenS_lip (t₀ s t : ℝ) : |queenS t₀ s - queenS t₀ t| ≤ |s - t| := by
  unfold queenS
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (s - t₀)) 0 (min 1 (t - t₀))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (s - t₀) 1 (t - t₀)
  simp only [sub_self, abs_zero] at h1 h2
  have h3 : |s - t₀ - (t - t₀)| = |s - t| := by ring_nf
  rw [h3] at h2
  have h4 : max 0 |min 1 (s - t₀) - min 1 (t - t₀)| = |min 1 (s - t₀) - min 1 (t - t₀)| :=
    max_eq_right (abs_nonneg _)
  have h5 : max 0 |s - t| = |s - t| := max_eq_right (abs_nonneg _)
  rw [h4] at h1; rw [h5] at h2
  exact h1.trans h2

/-- The queen's distance from the centre, `queenS t₀ t`, is nonnegative for every `t₀` and `t` (it is a `max` with `0`). -/
theorem queenS_nonneg (t₀ t : ℝ) : 0 ≤ queenS t₀ t := le_max_left _ _

/-- The queen's distance from the centre, `queenS t₀ t`, is at most `1` for every `t₀` and `t`, so she never leaves the unit disk. -/
theorem queenS_le_one (t₀ t : ℝ) : queenS t₀ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The queen's motion `queenWalk t₀` is `Lip1` (unit speed) for every start delay `t₀`: its radial distance `queenS t₀ t` is `1`-Lipschitz by `queenS_lip` and `circlePoint Real.pi` has norm `1`. No sign hypothesis on `t₀` is needed. -/
theorem queenWalk_lip (t₀ : ℝ) : Lip1 (queenWalk t₀) := by
  intro s t _ hst
  unfold queenWalk
  rw [dist_eq_norm, ← sub_smul, norm_smul, prio_norm_circlePoint, mul_one, Real.norm_eq_abs]
  have h1 := queenS_lip t₀ s t
  have h2 : |s - t| = t - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  rw [h2] at h1
  exact h1

/-- The queen stays in the unit disk at every time `t`, for every start delay `t₀`: `queenWalk t₀ t ∈ unitDisk`. Her position is `queenS t₀ t` times a unit vector, and `0 ≤ queenS t₀ t ≤ 1`. -/
theorem queenWalk_mem (t₀ t : ℝ) : queenWalk t₀ t ∈ unitDisk := by
  unfold queenWalk unitDisk
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, prio_norm_circlePoint, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (queenS_nonneg _ _)]
  exact queenS_le_one _ _

/-- If the start delay satisfies `0 ≤ t₀`, the queen is at the centre `0` at time `0`: `queenWalk t₀ 0 = 0`, since `queenS t₀ 0 = 0`. -/
theorem queenWalk_zero {t₀ : ℝ} (h : 0 ≤ t₀) : queenWalk t₀ 0 = 0 := by
  unfold queenWalk queenS
  rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]

open MobilityMatters.Techniques.Geometry.UnitCircle in
/-- Distance from the queen at time `t` to the circle point at angle `φ` is `Real.sqrt (1 + queenS t₀ t ^ 2 + 2 * queenS t₀ t * Real.cos φ)`. The queen sits at `queenS t₀ t • circlePoint Real.pi`, i.e. on the negative real axis at distance `queenS t₀ t` from the centre, so the cosine term comes from the angle between that direction and `circlePoint φ`. -/
theorem dist_queenWalk (t₀ t φ : ℝ) :
    dist (queenWalk t₀ t) (circlePoint φ) =
      Real.sqrt (1 + queenS t₀ t ^ 2 + 2 * queenS t₀ t * Real.cos φ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [queenWalk, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
    Real.cos_pi, Real.sin_pi, Real.dist_eq, sq_abs]
  have := Real.cos_sq_add_sin_sq φ
  ring_nf
  nlinarith [this]

/-! ## A servant: to the angle `θ`, then along the circle in the direction `σ = ±1` -/

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- A servant's motion with starting angle `θ` and direction sign `σ`: `glue 1 (go 0 (circlePoint θ)) (fun s => circlePoint (θ + σ * s))`. It walks radially from the centre `0` to `circlePoint θ` by time `1`, then follows the unit circle at angle `θ + σ * s` for elapsed time `s`, so `σ` selects the direction around the circle. No hypothesis on `σ` is built into the definition. -/
noncomputable def dirWalk (θ σ : ℝ) : ℝ → E :=
  glue 1 (go 0 (circlePoint θ)) (fun s => circlePoint (θ + σ * s))

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- The two pieces of `dirWalk θ σ` meet at time `1`: the circular motion at elapsed time `0`, `circlePoint (θ + σ * 0) = circlePoint θ`, equals the radial motion at time `1`, `go 0 (circlePoint θ) 1`, because `circlePoint θ` is at distance `1` from the centre. This is the join condition used by `glue_after`. -/
theorem dirWalk_join (θ σ : ℝ) :
    (fun s => circlePoint (θ + σ * s)) 0 = go 0 (circlePoint θ) 1 := by
  simp only [mul_zero, add_zero]
  refine (go_reach _ _ ?_).symm
  rw [dist_comm, dist_zero_right, prio_norm_circlePoint]

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- If `σ = 1 ∨ σ = -1`, then `dirWalk θ σ` is `Lip1` (unit speed) for every angle `θ`. The radial piece is unit speed by `go_lip1`; on the circle the angle changes at rate `|σ| = 1`, so `dist_circlePoint_le` gives the unit-speed bound. The disjunction is essential to the proof: it makes the angular difference exactly `t - s`. -/
theorem dirWalk_lip {θ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Lip1 (dirWalk θ σ) := by
  refine glue_lip zero_le_one (go_lip1 _ _) ?_ (dirWalk_join θ σ)
  intro s t _ hst
  have h := dist_circlePoint_le (θ + σ * s) (θ + σ * t)
  have : |θ + σ * s - (θ + σ * t)| = t - s := by
    rcases hσ with rfl | rfl
    · rw [show θ + 1 * s - (θ + 1 * t) = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith)]
    · rw [show θ + -1 * s - (θ + -1 * t) = t - s by ring, abs_of_nonneg (by linarith)]
  linarith

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- A servant stays in the unit disk at every time `t`: `dirWalk θ σ t ∈ unitDisk`, for every `θ`, `σ` and `t`. Before the join the radial piece stays in the convex disk by `go_mem`; afterwards the position is a `circlePoint`, on the sphere of radius `1` and hence in the closed unit disk. No hypothesis on `σ` is needed. -/
theorem dirWalk_mem (θ σ t : ℝ) : dirWalk θ σ t ∈ unitDisk := by
  have hc : ∀ φ, circlePoint φ ∈ unitDisk := fun φ =>
    Metric.sphere_subset_closedBall (circlePoint_mem_sphere φ)
  unfold dirWalk glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) (Metric.mem_closedBall_self zero_le_one) (hc θ) _
  · exact hc _

open MobilityMatters.Survey.EvacuationRows.Split in
/-- A servant starts at the centre: `dirWalk θ σ 0 = 0` for every `θ` and `σ`, since at time `0 ≤ 1` the glued motion is the radial piece and `go 0 _ 0 = 0`. -/
theorem dirWalk_zero (θ σ : ℝ) : dirWalk θ σ 0 = 0 := by
  unfold dirWalk
  rw [glue_before _ _ zero_le_one, go_zero]

open MobilityMatters.Techniques.Geometry.UnitCircle MobilityMatters.Survey.EvacuationRows.Split in
/-- For `0 ≤ d`, at time `1 + d` a servant is at the circle point `circlePoint (θ + σ * d)`: after the join at time `1`, the glued motion follows the circular piece restarted at time `1`, using the join `dirWalk_join`. -/
theorem dirWalk_after (θ σ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    dirWalk θ σ (1 + d) = circlePoint (θ + σ * d) := by
  unfold dirWalk
  rw [glue_after (dirWalk_join θ σ) hd]

/-! ## The exploration -/

/-- Robot `0` is the queen; robot `i + 1` is servant `i`. -/
noncomputable def prioBase (k : ℕ) (t₀ : ℝ) (θ σ : Fin (k - 1) → ℝ) (i : Fin k) : ℝ → E :=
  if h : (i : ℕ) = 0 then queenWalk t₀
  else dirWalk (θ ⟨(i : ℕ) - 1, by omega⟩) (σ ⟨(i : ℕ) - 1, by omega⟩)

/-- The priority exploration record for `k` robots: domain `unitDisk`, common start `c = 0`, and base motion `prioBase k t₀ θ σ`, where robot `0` is the queen with start delay `t₀` and robot `i + 1` is servant `i` with angle `θ i` and direction `σ i`. The hypotheses `ht₀ : 0 ≤ t₀` and `hσ : ∀ j, σ j = 1 ∨ σ j = -1` supply exactly the start-at-centre and unit-speed facts for the queen and servants, respectively, needed for the `Explore` fields `base_zero`, `base_lip` and `base_mem`. -/
noncomputable def prioExplore (k : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (θ σ : Fin (k - 1) → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) : Explore k where
  D := unitDisk
  c := 0
  base := prioBase k t₀ θ σ
  convex := convex_closedBall _ _
  base_zero := fun i => by
    unfold prioBase; split_ifs
    · exact queenWalk_zero ht₀
    · exact dirWalk_zero _ _
  base_lip := fun i => by
    unfold prioBase; split_ifs
    · exact queenWalk_lip t₀
    · exact dirWalk_lip (hσ _)
  base_mem := fun i t => by
    unfold prioBase; split_ifs
    · exact queenWalk_mem t₀ t
    · exact dirWalk_mem _ _ t

/-- In `prioExplore k ht₀ θ σ hσ`, robot `⟨0, h0⟩` (requiring `0 < k`) moves as the queen: its base motion at time `t` is `queenWalk t₀ t`. The hypotheses `ht₀` and `hσ` are those of `prioExplore`; the conclusion is the `i = 0` branch of `prioBase`. -/
theorem prioExplore_queen (k : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (θ σ : Fin (k - 1) → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (h0 : 0 < k) (t : ℝ) :
    (prioExplore k ht₀ θ σ hσ).base ⟨0, h0⟩ t = queenWalk t₀ t := by
  show prioBase k t₀ θ σ ⟨0, h0⟩ t = _
  simp [prioBase]

/-- In `prioExplore k ht₀ θ σ hσ`, robot `⟨(j : ℕ) + 1, _⟩` is servant `j : Fin (k - 1)`, and its base motion at time `t` is `dirWalk (θ j) (σ j) t`. The hypotheses `ht₀` and `hσ` are those of `prioExplore`; the conclusion is the non-zero branch of `prioBase`. -/
theorem prioExplore_servant (k : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (θ σ : Fin (k - 1) → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : Fin (k - 1)) (t : ℝ) :
    (prioExplore k ht₀ θ σ hσ).base ⟨(j : ℕ) + 1, by omega⟩ t = dirWalk (θ j) (σ j) t := by
  show prioBase k t₀ θ σ ⟨(j : ℕ) + 1, by omega⟩ t = _
  simp [prioBase]

/-- **The exploration of [Czyzowicz2018Priority] Theorem 1**, with `n = k - 1 ≥ 4` servants. -/
theorem priority_exploration (k : ℕ) (hk : 5 ≤ k) :
    ∃ X : Explore k, X.c = 0 ∧ X.D = unitDisk ∧
      ∀ x ∈ Metric.sphere (0 : E) 1, ∃ τ : ℝ, 0 ≤ τ ∧ ∃ j : Fin k, X.base j τ = x ∧
        τ + dist (X.base ⟨0, by omega⟩ τ) x ≤
          (2 : ℝ) + ((((4 : ℝ) * (Real.sqrt ((2 : ℝ)) - (1 : ℝ))) * Real.pi) / ((k : ℝ) - (1 : ℝ))) := by
  obtain ⟨t₀, ht₀, θ, σ, hσ, hcov⟩ := priority_certificate (k - 1) (by omega)
  refine ⟨prioExplore k ht₀ θ σ hσ, rfl, rfl, ?_⟩
  intro x hx
  obtain ⟨φ, -, -, hφ⟩ := MobilityMatters.Techniques.Geometry.UnitCircle.exists_angle x hx
  have hφ' : MobilityMatters.Techniques.Geometry.UnitCircle.circlePoint φ = x := hφ
  subst hφ'
  obtain ⟨j, d, hd, hcos, hsin, hle⟩ := hcov φ
  have hn : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  refine ⟨1 + d, by linarith, ⟨(j : ℕ) + 1, by omega⟩, ?_, ?_⟩
  · rw [prioExplore_servant, dirWalk_after _ _ hd]
    unfold MobilityMatters.Techniques.Geometry.UnitCircle.circlePoint
    rw [hcos, hsin]
  · rw [prioExplore_queen, dist_queenWalk]
    rw [hn] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
