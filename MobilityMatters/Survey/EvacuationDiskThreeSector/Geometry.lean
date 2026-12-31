module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.Plan

@[expose] public section

/-! Geometry and exact endpoint witnesses for the three-sector protocol. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector

/-- The angular width `sector` of one scanning arc is strictly positive. -/
theorem sector_pos : 0 < sector := by
  unfold sector
  positivity

/-- The angular width `sector` of one scanning arc is nonnegative (weakening of `sector_pos`). -/
theorem sector_nonneg : 0 ≤ sector := le_of_lt sector_pos

/-- Three scanning arcs of width `sector` together cover the full circle: `3 * sector = 2 * π`. -/
theorem three_mul_sector : 3 * sector = 2 * Real.pi := by
  unfold sector
  ring

/-- The scanning phase ends strictly after time `1`, when the scan starts: `1 < scanEnd`. This follows from `sector_pos`. -/
theorem one_lt_scanEnd : 1 < scanEnd := by
  unfold scanEnd
  linarith [sector_pos]

/-- The scanning phase ends strictly before the rendezvous: `scanEnd < meetingTime`. -/
theorem scanEnd_lt_meetingTime : scanEnd < meetingTime := by
  unfold scanEnd meetingTime
  linarith

theorem meetingTime_lt_bound : meetingTime < bound := by
  unfold meetingTime bound
  linarith

theorem scanEnd_nonneg : 0 ≤ scanEnd := by
  linarith [one_lt_scanEnd]

theorem meetingTime_nonneg : 0 ≤ meetingTime :=
  le_trans scanEnd_nonneg (le_of_lt scanEnd_lt_meetingTime)

theorem bound_nonneg : 0 ≤ bound :=
  le_trans meetingTime_nonneg (le_of_lt meetingTime_lt_bound)

/-- Every actual exit belongs to one of the three closed scanning arcs.
The witnesses include both arc endpoints, including the representative `2π`. -/
theorem sector_coverage (e : Exit) :
    ∃ (i : Fin 3) (u : ℝ),
      0 ≤ u ∧ u ≤ sector ∧ circlePoint (angle i + u) = e.pos := by
  obtain ⟨θ, hθ0, hθ2pi, hθ⟩ := exists_angle e
  by_cases hend : θ = 2 * Real.pi
  · have h2 : ((2 : Fin 3).val : ℝ) = 2 := by simp
    have ha : angle 2 + sector = 2 * Real.pi := by
      unfold angle
      rw [h2]
      linarith [three_mul_sector]
    refine ⟨2, sector, sector_nonneg, le_rfl, ?_⟩
    rw [ha, ← hend]
    exact hθ
  · have hθlt : θ < 2 * Real.pi := (lt_or_eq_of_le hθ2pi).resolve_right hend
    have hs : 0 < sector := sector_pos
    have hq0 : 0 ≤ θ / sector := div_nonneg hθ0 hs.le
    have hqk : θ / sector < 3 := by
      apply (div_lt_iff₀ hs).2
      rw [three_mul_sector]
      exact hθlt
    let j : ℕ := ⌊θ / sector⌋₊
    have hjk : j < 3 := (Nat.floor_lt hq0).2 (by exact_mod_cast hqk)
    let i : Fin 3 := ⟨j, hjk⟩
    have hjlo : (j : ℝ) * sector ≤ θ :=
      (le_div_iff₀ hs).mp (Nat.floor_le hq0)
    have hjhi : θ < ((j : ℝ) + 1) * sector :=
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (θ / sector))
    refine ⟨i, θ - (j : ℝ) * sector, ?_, ?_, ?_⟩
    · linarith
    · nlinarith only [hjhi]
    · have ha : angle i + (θ - (j : ℝ) * sector) = θ := by
        change (j : ℝ) * sector + (θ - (j : ℝ) * sector) = θ
        ring
      rw [ha]
      exact hθ

@[simp] theorem baseline_zero (i : Fin 3) : baseline i 0 = 0 := by
  simp [baseline]

@[simp] theorem baseline_one (i : Fin 3) : baseline i 1 = start i := by
  simp [baseline]

/-- The time `1 + u` uses the first branch when `u = 0`, and the
closed scanning branch when `u = sector`. -/
theorem baseline_scan (i : Fin 3) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ sector) :
    baseline i (1 + u) = circlePoint (angle i + u) := by
  by_cases hfirst : 1 + u ≤ 1
  · have hu : u = 0 := by linarith
    subst u
    simp [baseline, start]
  · have hscan : 1 + u ≤ scanEnd := by
      unfold scanEnd
      linarith
    rw [baseline, ite_eq_right hfirst, ite_eq_left hscan]
    congr 1
    ring

@[simp] theorem baseline_scanEnd (i : Fin 3) : baseline i scanEnd = finish i := by
  change baseline i (1 + sector) = circlePoint (angle i + sector)
  exact baseline_scan i sector_nonneg (le_refl sector)

@[simp] theorem baseline_meetingTime (i : Fin 3) : baseline i meetingTime = 0 := by
  have hfirst : ¬ meetingTime ≤ 1 := by
    linarith [one_lt_scanEnd, scanEnd_lt_meetingTime]
  have hscan : ¬ meetingTime ≤ scanEnd :=
    not_le.mpr scanEnd_lt_meetingTime
  simp [baseline, hfirst, hscan]

/-- Up to and including the rendezvous the path is independent of the exit. -/
theorem path_eq_baseline (w : OneExit) (i : Fin 3) {t : ℝ}
    (ht : t ≤ meetingTime) : path w i t = baseline i t := by
  simp only [path, ite_eq_left ht]

@[simp] theorem path_zero (w : OneExit) (i : Fin 3) : path w i 0 = 0 := by
  rw [path_eq_baseline w i meetingTime_nonneg, baseline_zero]

@[simp] theorem path_one (w : OneExit) (i : Fin 3) : path w i 1 = start i := by
  have ht : (1 : ℝ) ≤ meetingTime := by
    linarith [one_lt_scanEnd, scanEnd_lt_meetingTime]
  rw [path_eq_baseline w i ht, baseline_one]

theorem path_scan (w : OneExit) (i : Fin 3) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ sector) :
    path w i (1 + u) = circlePoint (angle i + u) := by
  have ht : 1 + u ≤ meetingTime := by
    have hscan : 1 + u ≤ scanEnd := by
      unfold scanEnd
      linarith
    exact le_trans hscan (le_of_lt scanEnd_lt_meetingTime)
  rw [path_eq_baseline w i ht]
  exact baseline_scan i hu0 hu1

@[simp] theorem path_scanEnd (w : OneExit) (i : Fin 3) :
    path w i scanEnd = finish i := by
  rw [path_eq_baseline w i (le_of_lt scanEnd_lt_meetingTime), baseline_scanEnd]

@[simp] theorem path_meetingTime (w : OneExit) (i : Fin 3) :
    path w i meetingTime = 0 := by
  rw [path_eq_baseline w i (le_refl meetingTime), baseline_meetingTime]

/-- A discovery witness in the precise closed scanning window `[1, scanEnd]`. -/
theorem path_discovery_window (w : OneExit) :
    ∃ (i : Fin 3) (t : ℝ), 1 ≤ t ∧ t ≤ scanEnd ∧ path w i t = w.exit.pos := by
  obtain ⟨i, u, hu0, hu1, he⟩ := sector_coverage w.exit
  refine ⟨i, 1 + u, ?_, ?_, ?_⟩
  · linarith
  · unfold scanEnd
    linarith
  · rw [path_scan w i hu0 hu1]
    exact he

theorem path_discovery (w : OneExit) :
    ∃ (i : Fin 3) (t : ℝ), 0 ≤ t ∧ t ≤ scanEnd ∧ path w i t = w.exit.pos := by
  obtain ⟨i, t, ht1, htend, he⟩ := path_discovery_window w
  exact ⟨i, t, by linarith, htend, he⟩

/-- The discovery witness can be passed directly to the F2F communication model. -/
theorem path_found_by_scanEnd (w : OneExit) :
    ∃ i : Fin 3, FoundExit path OneExit.exits w i scanEnd := by
  obtain ⟨i, t, ht0, htend, he⟩ := path_discovery w
  exact ⟨i, t, ht0, htend, w.exit, by simp [OneExit.exits], he⟩

/-- The final branch reaches the actual exit and stays there, without rescaling. -/
theorem path_permanent (w : OneExit) (i : Fin 3) {t : ℝ} (ht : bound ≤ t) :
    path w i t = w.exit.pos := by
  have hmeeting : ¬ t ≤ meetingTime := by
    linarith [meetingTime_lt_bound]
  have hstep : 1 ≤ t - meetingTime := by
    unfold bound at ht
    unfold meetingTime
    linarith
  simp only [path, ite_eq_right hmeeting, min_eq_right hstep, one_smul]

@[simp] theorem path_bound (w : OneExit) (i : Fin 3) :
    path w i bound = w.exit.pos :=
  path_permanent w i (le_refl bound)

theorem path_all_at_bound (w : OneExit) :
    ∀ i : Fin 3, path w i bound = w.exit.pos :=
  path_bound w

end MobilityMatters.Survey.EvacuationDisk.ThreeSector
