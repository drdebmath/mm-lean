module

public import MobilityMatters.Survey.EvacuationDiskSector.Plan

@[expose] public section

/-! Geometry and exact endpoint witnesses for the sector protocol with any
positive number of robots. -/
namespace MobilityMatters.Survey.EvacuationDisk.Sector

variable {k : ℕ}

/-- For a positive number of robots `k`, the sector angle `sector k = 2π / k` is strictly positive. -/
theorem sector_pos (hk : 0 < k) : 0 < sector k := by
  unfold sector
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hk)

/-- For a positive number of robots `k`, the sector angle `sector k` is nonnegative (weakening of `sector_pos`). -/
theorem sector_nonneg (hk : 0 < k) : 0 ≤ sector k :=
  le_of_lt (sector_pos hk)

/-- For a positive number of robots `k`, the `k` sectors together cover the full circle: `k * sector k = 2π`. -/
theorem mul_sector (hk : 0 < k) : (k : ℝ) * sector k = 2 * Real.pi := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  unfold sector
  field_simp [hk0]

/-- For a positive number of robots `k`, the scanning phase ends strictly after time `1`, i.e. `1 < scanEnd k`, because `scanEnd k` adds the positive sector angle to `1`. -/
theorem one_lt_scanEnd (hk : 0 < k) : 1 < scanEnd k := by
  unfold scanEnd
  linarith [sector_pos hk]

/-- For every `k`, the end of the scanning phase is strictly before the rendezvous time: `scanEnd k < meetingTime k`. -/
theorem scanEnd_lt_meetingTime (k : ℕ) : scanEnd k < meetingTime k := by
  unfold scanEnd meetingTime
  linarith

theorem meetingTime_lt_bound (k : ℕ) : meetingTime k < bound k := by
  unfold meetingTime bound
  linarith

theorem scanEnd_nonneg (hk : 0 < k) : 0 ≤ scanEnd k := by
  linarith [one_lt_scanEnd hk]

theorem meetingTime_nonneg (hk : 0 < k) : 0 ≤ meetingTime k :=
  le_trans (scanEnd_nonneg hk) (le_of_lt (scanEnd_lt_meetingTime k))

theorem bound_nonneg (hk : 0 < k) : 0 ≤ bound k :=
  le_trans (meetingTime_nonneg hk) (le_of_lt (meetingTime_lt_bound k))

/-- Every exit lies on a closed scanning arc. The representative `2π` is
assigned to the last robot at the end of its arc; every smaller representative
is assigned using the natural floor. This also covers `k = 1` and arc boundaries. -/
theorem sector_coverage (hk : 0 < k) (e : Exit) :
    ∃ (i : Fin k) (u : ℝ),
      0 ≤ u ∧ u ≤ sector k ∧ circlePoint (angle i + u) = e.pos := by
  obtain ⟨θ, hθ0, hθ2pi, hθ⟩ := EvacuationDisk.exists_angle e
  by_cases hend : θ = 2 * Real.pi
  · let i : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    have hlast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hk : k - 1 + 1 = k)
    have ha : angle i + sector k = 2 * Real.pi := by
      change ((k - 1 : ℕ) : ℝ) * sector k + sector k = 2 * Real.pi
      calc
        ((k - 1 : ℕ) : ℝ) * sector k + sector k =
            (((k - 1 : ℕ) : ℝ) + 1) * sector k := by ring
        _ = (k : ℝ) * sector k := by rw [hlast]
        _ = 2 * Real.pi := mul_sector hk
    refine ⟨i, sector k, sector_nonneg hk, le_rfl, ?_⟩
    rw [ha, ← hend]
    exact hθ
  · have hθlt : θ < 2 * Real.pi := (lt_or_eq_of_le hθ2pi).resolve_right hend
    have hs : 0 < sector k := sector_pos hk
    have hq0 : 0 ≤ θ / sector k := div_nonneg hθ0 hs.le
    have hqk : θ / sector k < (k : ℝ) := by
      apply (div_lt_iff₀ hs).2
      rw [mul_sector hk]
      exact hθlt
    let j : ℕ := ⌊θ / sector k⌋₊
    have hjk : j < k := (Nat.floor_lt hq0).2 hqk
    let i : Fin k := ⟨j, hjk⟩
    have hjlo : (j : ℝ) * sector k ≤ θ :=
      (le_div_iff₀ hs).mp (Nat.floor_le hq0)
    have hjhi : θ < ((j : ℝ) + 1) * sector k :=
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (θ / sector k))
    refine ⟨i, θ - (j : ℝ) * sector k, ?_, ?_, ?_⟩
    · linarith
    · nlinarith only [hjhi]
    · have ha : angle i + (θ - (j : ℝ) * sector k) = θ := by
        change (j : ℝ) * sector k + (θ - (j : ℝ) * sector k) = θ
        ring
      rw [ha]
      exact hθ

@[simp] theorem baseline_zero (i : Fin k) : baseline i 0 = 0 := by
  simp [baseline]

@[simp] theorem baseline_one (i : Fin k) : baseline i 1 = start i := by
  simp [baseline]

/-- Both endpoints of the scanning interval are included. At `u = 0` the
radial branch and the scanning arc have the same value. -/
theorem baseline_scan (i : Fin k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ sector k) :
    baseline i (1 + u) = circlePoint (angle i + u) := by
  by_cases hfirst : 1 + u ≤ 1
  · have hu : u = 0 := by linarith
    subst u
    simp [baseline, start]
  · have hscan : 1 + u ≤ scanEnd k := by
      unfold scanEnd
      linarith
    rw [baseline, ite_eq_right hfirst, ite_eq_left hscan]
    congr 1
    ring

@[simp] theorem baseline_scanEnd (hk : 0 < k) (i : Fin k) :
    baseline i (scanEnd k) = finish i := by
  change baseline i (1 + sector k) = circlePoint (angle i + sector k)
  exact baseline_scan i (sector_nonneg hk) (le_refl (sector k))

@[simp] theorem baseline_meetingTime (hk : 0 < k) (i : Fin k) :
    baseline i (meetingTime k) = 0 := by
  have hfirst : ¬ meetingTime k ≤ 1 := by
    linarith [one_lt_scanEnd hk, scanEnd_lt_meetingTime k]
  have hscan : ¬ meetingTime k ≤ scanEnd k :=
    not_le.mpr (scanEnd_lt_meetingTime k)
  simp [baseline, hfirst, hscan]

/-- Through the rendezvous, the path is independent of the exit. -/
theorem path_eq_baseline (w : OneExit) (i : Fin k) {t : ℝ}
    (ht : t ≤ meetingTime k) : path w i t = baseline i t := by
  simp only [path, ite_eq_left ht]

@[simp] theorem path_zero (hk : 0 < k) (w : OneExit) (i : Fin k) :
    path w i 0 = 0 := by
  rw [path_eq_baseline w i (meetingTime_nonneg hk), baseline_zero]

theorem path_origin (hk : 0 < k) (w : OneExit) (i : Fin k) :
    path w i 0 = 0 :=
  path_zero hk w i

@[simp] theorem path_one (hk : 0 < k) (w : OneExit) (i : Fin k) :
    path w i 1 = start i := by
  have ht : (1 : ℝ) ≤ meetingTime k := by
    linarith [one_lt_scanEnd hk, scanEnd_lt_meetingTime k]
  rw [path_eq_baseline w i ht, baseline_one]

theorem path_scan (w : OneExit) (i : Fin k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ sector k) :
    path w i (1 + u) = circlePoint (angle i + u) := by
  have ht : 1 + u ≤ meetingTime k := by
    have hscan : 1 + u ≤ scanEnd k := by
      unfold scanEnd
      linarith
    exact le_trans hscan (le_of_lt (scanEnd_lt_meetingTime k))
  rw [path_eq_baseline w i ht]
  exact baseline_scan i hu0 hu1

@[simp] theorem path_scanEnd (hk : 0 < k) (w : OneExit) (i : Fin k) :
    path w i (scanEnd k) = finish i := by
  rw [path_eq_baseline w i (le_of_lt (scanEnd_lt_meetingTime k)),
    baseline_scanEnd hk]

@[simp] theorem path_meetingTime (hk : 0 < k) (w : OneExit) (i : Fin k) :
    path w i (meetingTime k) = 0 := by
  rw [path_eq_baseline w i (le_refl (meetingTime k)), baseline_meetingTime hk]

/-- A discovery witness in the precise closed scanning window `[1, scanEnd k]`. -/
theorem path_discovery_window (hk : 0 < k) (w : OneExit) :
    ∃ (i : Fin k) (t : ℝ),
      1 ≤ t ∧ t ≤ scanEnd k ∧ path w i t = w.exit.pos := by
  obtain ⟨i, u, hu0, hu1, he⟩ := sector_coverage hk w.exit
  refine ⟨i, 1 + u, ?_, ?_, ?_⟩
  · linarith
  · unfold scanEnd
    linarith
  · rw [path_scan w i hu0 hu1]
    exact he

theorem path_discovery (hk : 0 < k) (w : OneExit) :
    ∃ (i : Fin k) (t : ℝ),
      0 ≤ t ∧ t ≤ scanEnd k ∧ path w i t = w.exit.pos := by
  obtain ⟨i, t, ht1, htend, he⟩ := path_discovery_window hk w
  exact ⟨i, t, by linarith, htend, he⟩

/-- The discovery witness can be used directly by the F2F communication model. -/
theorem path_found_by_scanEnd (hk : 0 < k) (w : OneExit) :
    ∃ i : Fin k, FoundExit (path (k := k)) OneExit.exits w i (scanEnd k) := by
  obtain ⟨i, t, ht0, htend, he⟩ := path_discovery hk w
  exact ⟨i, t, ht0, htend, w.exit, by simp [OneExit.exits], he⟩

/-- The final branch reaches the exit and remains there, without rescaling. -/
theorem path_permanent (w : OneExit) (i : Fin k) {t : ℝ} (ht : bound k ≤ t) :
    path w i t = w.exit.pos := by
  have hmeeting : ¬ t ≤ meetingTime k := by
    linarith [meetingTime_lt_bound k]
  have hstep : 1 ≤ t - meetingTime k := by
    unfold bound at ht
    unfold meetingTime
    linarith
  simp only [path, ite_eq_right hmeeting, min_eq_right hstep, one_smul]

@[simp] theorem path_bound (w : OneExit) (i : Fin k) :
    path w i (bound k) = w.exit.pos :=
  path_permanent w i (le_refl (bound k))

theorem path_all_at_bound (w : OneExit) :
    ∀ i : Fin k, path w i (bound k) = w.exit.pos :=
  path_bound w

end MobilityMatters.Survey.EvacuationDisk.Sector
