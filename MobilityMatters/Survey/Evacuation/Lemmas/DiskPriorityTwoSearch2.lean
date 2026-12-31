module

public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Geometry
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskPriorityTwoSearch2Cost

@[expose] public section

/-!
# Priority evacuation with two servants: the upper bound 3.8328 in the hand-written disk model

Lemma file of hub task 429 (`evacuation` / `disk_priority_two`), split for the upper row
`obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0` (`RClaim … atMost 3.8328`).

Source: [Czyzowicz2018GodSaveQueen] (arXiv 1804.06011, `papers/Czyzowicz2018GodSaveQueen.arxiv.pdf`),
§3.2, Algorithm `SEARCH2(α, ρ)` (PDF p. 12-13), Lemma 3.4 and Theorem 3.3 ("PE2 can be solved in time
3.8327"), with `α = 0.6361`, `ρ = 0.7944`.

The statement: there is a unit-speed, three-robot disk strategy of the hand-written model
(`MobilityMatters.Survey.EvacuationDisk.UnitStrategy`: the robots start at the centre, move at speed at
most `1`, stay in the unit disk, and do not react to the exit before some robot has found it, i.e. the
wireless causal condition `Physical`) whose robot `0` (the queen) is at the exit at time `3.8328`, for
every exit on the unit circle. The row file `Survey/Evacuation/Rows/DiskPriorityTwo.lean` turns it into
the generated row (the queen of the generated instance plays robot `0`).
-/

/-!
## Status

| source ([Czyzowicz2018GodSaveQueen] §3.2) | Lean | status |
|---|---|---|
| Algorithm `SEARCH2(α, ρ)`: queen `C_{π-α} → C_π → K(α/2, ρ) → C_{-α/2}`, servants clockwise from `C_{π-α}` and counter-clockwise from `C_π` | `s2Queen`, `s2Cw`, `s2Ccw`, `s2Path` | DEFINED |
| start at the centre, speed `≤ 1`, inside the disk, wireless causality | `s2Path_physical` | PROVED |
| discovery by an actual robot at `1 + offset` | `s2Path_discovery`, `s2_exit_cases` | PROVED |
| queen's cost while she is on her arc (`s ≤ α`: `≤ 3 + α`) and after she waits at `C_{-α/2}` (`≤ 1 + π - α/2`) | `s2_queen_cost` | PROVED |
| Lemma 3.4: cost on the two queen segments `≤ 3.8328` | `Search2Cost.phase2_cw`, `phase2_ccw`, `phase3_cw`, `phase3_ccw` (subtask 533, `DiskPriorityTwoSearch2Cost.lean`) | PROVED |
| Theorem 3.3: queen at the exit by `3.8328` | `search2_upper` | PROVED |

`K = K(α/2, ρ) = (1 - ρ) C_{π-α/2} + ρ C_{-α/2} = (2ρ - 1) C_{-α/2}` (`C_{π-α/2} = -C_{-α/2}`), so the queen's
last segment is the radius towards `C_{-α/2}`; the deadline is the source's `3.8327` rounded up.
After the discovery every robot walks straight to the exit and stays (`TwoWireless.travel`).
-/

namespace MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk


/-! ## The plan of `SEARCH2(α, ρ)` -/

/-- The queen's path while no exit is reported: to `C_{π-α}`, counter-clockwise arc to
`A = C_π`, segment to `K`, radius to `E = C_{-α/2}` (where she stays). -/
noncomputable def s2Queen (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • circlePoint (Real.pi - Search2Cost.α)
  else if t ≤ 1 + Search2Cost.α then circlePoint (Real.pi - Search2Cost.α + (t - 1))
  else if t ≤ 1 + Search2Cost.α + Search2Cost.AK then
    TwoWireless.travel Search2Cost.A Search2Cost.K (t - (1 + Search2Cost.α))
  else TwoWireless.travel Search2Cost.K Search2Cost.E
    (t - (1 + Search2Cost.α + Search2Cost.AK))

/-- Servant 1: to `C_{π-α}`, then clockwise along the circle. -/
noncomputable def s2Cw (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • circlePoint (Real.pi - Search2Cost.α)
  else circlePoint (Real.pi - Search2Cost.α - (t - 1))

/-- Servant 2: to `C_π`, then counter-clockwise along the circle. -/
noncomputable def s2Ccw (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • circlePoint Real.pi else circlePoint (Real.pi + (t - 1))

/-- The three search paths (robot `0` is the queen). -/
noncomputable def s2Base (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then s2Queen t else if i = 1 then s2Cw t else s2Ccw t

/-- The arc each searcher has covered when the exit is found (`D = 1 + offset`). -/
noncomputable def s2Offset (w : OneExit) : ℝ :=
  if TwoWireless.angle w < Real.pi - Search2Cost.α then
    Real.pi - Search2Cost.α - TwoWireless.angle w
  else if TwoWireless.angle w ≤ Real.pi then TwoWireless.angle w - (Real.pi - Search2Cost.α)
  else if TwoWireless.angle w ≤ 2 * Real.pi - Search2Cost.α / 2 then
    TwoWireless.angle w - Real.pi
  else 3 * Real.pi - Search2Cost.α - TwoWireless.angle w

/-- The robot that finds the exit. -/
noncomputable def s2Finder (w : OneExit) : Fin 3 :=
  if TwoWireless.angle w < Real.pi - Search2Cost.α then 1
  else if TwoWireless.angle w ≤ Real.pi then 0
  else if TwoWireless.angle w ≤ 2 * Real.pi - Search2Cost.α / 2 then 2
  else 1

/-- The discovery time. -/
noncomputable def s2D (w : OneExit) : ℝ := 1 + s2Offset w

/-- The strategy: search paths until the discovery, then straight (clamped) to the exit. -/
noncomputable def s2Path (w : OneExit) (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ s2D w then s2Base i t
  else TwoWireless.travel (s2Base i (s2D w)) w.exit.pos (t - s2D w)

/-! ## Constants -/

/-- The decimal lower bound `3141592 / 1000000` for `Real.pi`, used throughout the `SEARCH2` cost estimates wherever a lower bound on `Real.pi` is needed. -/
theorem s2_pi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6; norm_num at this ⊢; linarith

/-- The decimal upper bound `Real.pi < 3141593 / 1000000`, the companion of `s2_pi_gt` for the `SEARCH2` cost estimates. -/
theorem s2_pi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith

/-- The unfolding of `Search2Cost.α`: the `SEARCH2(α, ρ)` parameter `α` is the decimal `6361 / 10000` (i.e. `0.6361`) from the source. -/
theorem s2_α_eq : Search2Cost.α = 6361 / 10000 := rfl

/-- The unfolding of `Search2Cost.r0`: the radius of the interior point `K = r0 • E` is the decimal `5888 / 10000` (i.e. `0.5888`). -/
theorem s2_r0_eq : Search2Cost.r0 = 5888 / 10000 := rfl

/-- The unfolding of `Search2Cost.bound`: the deadline `38328 / 10000` (i.e. `3.8328`), the source's `3.8327` rounded up. -/
theorem s2_bound_eq : Search2Cost.bound = 38328 / 10000 := rfl

/-- The endpoint `E = circlePoint (-(α / 2))` of the queen's last segment lies on the unit circle, so its norm is `1`. -/
theorem s2_norm_E : ‖Search2Cost.E‖ = 1 := ThreeSector.Motion.norm_circlePoint _

/-- The interior point `K = r0 • E` has norm `r0`, since `E` has norm `1` (`s2_norm_E`) and `r0 ≥ 0`. -/
theorem s2_norm_K : ‖Search2Cost.K‖ = Search2Cost.r0 := by
  rw [Search2Cost.K, norm_smul, s2_norm_E, Real.norm_eq_abs, s2_r0_eq]; norm_num

/-- `AK ≥ 1 - r0 > 0`. -/
theorem s2_AK_ge : 1 - Search2Cost.r0 ≤ Search2Cost.AK := by
  have h := norm_sub_norm_le Search2Cost.A Search2Cost.K
  rw [Search2Cost.AK, dist_eq_norm]
  have hA : ‖Search2Cost.A‖ = 1 := ThreeSector.Motion.norm_circlePoint _
  rw [hA, s2_norm_K] at h
  linarith

/-- The queen's segment `A → K` has length `AK = dist A K` at most `1 + r0`: the triangle inequality for `A` and `K`, whose norms are `1` and `r0` respectively. -/
theorem s2_AK_le : Search2Cost.AK ≤ 1 + Search2Cost.r0 := by
  have h := norm_sub_le Search2Cost.A Search2Cost.K
  rw [Search2Cost.AK, dist_eq_norm]
  have hA : ‖Search2Cost.A‖ = 1 := ThreeSector.Motion.norm_circlePoint _
  rw [hA, s2_norm_K] at h
  exact h

/-- The queen's segment `A → K` is nontrivial: `AK > 0`, from the lower bound `1 - r0 ≤ AK` (`s2_AK_ge`) together with `r0 = 5888 / 10000 < 1`. -/
theorem s2_AK_pos : 0 < Search2Cost.AK := by
  have := s2_AK_ge; rw [s2_r0_eq] at this; linarith

/-- The last queen segment from the interior point `K = r0 • E` to the boundary point `E` has length `1 - r0`, since `K` and `E` lie on the same radius and `‖E‖ = 1`. -/
theorem s2_dist_KE : dist Search2Cost.K Search2Cost.E = 1 - Search2Cost.r0 := by
  have h := ThreeSector.Motion.dist_smul_unit s2_norm_E Search2Cost.r0 1
  rw [one_smul] at h
  rw [Search2Cost.K, h, s2_r0_eq]; norm_num

/-! ## Motion -/

/-- The radial motion `t ↦ t • circlePoint θ` (outward along the fixed radius at angle `θ`) moves at speed at most `1`: the distance between its positions at `s ≤ t` is `t - s`. -/
theorem s2_radial_speed (θ : ℝ) : SpeedBounded 1 (fun t : ℝ => t • circlePoint θ) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit (ThreeSector.Motion.norm_circlePoint θ),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

/-- The counter-clockwise arc motion `t ↦ circlePoint (θ + (t - 1))`, which is at angle `θ` at time `t = 1` and increases the angle at unit rate, moves at speed at most `1`. -/
theorem s2_ccw_speed (θ : ℝ) : SpeedBounded 1 (fun t : ℝ => circlePoint (θ + (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (θ + (s - 1)) (θ + (t - 1))
  have hd : (θ + (s - 1)) - (θ + (t - 1)) = s - t := by ring
  rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [neg_sub, one_mul] using h

/-- The clockwise arc motion `t ↦ circlePoint (θ - (t - 1))`, which is at angle `θ` at time
`t = 1` and decreases the angle at unit rate, moves at speed at most `1`. -/
theorem s2_cw_speed (θ : ℝ) : SpeedBounded 1 (fun t : ℝ => circlePoint (θ - (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (θ - (s - 1)) (θ - (t - 1))
  have hd : (θ - (s - 1)) - (θ - (t - 1)) = t - s := by ring
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  simpa only [one_mul] using h

/-- The queen's search path `s2Queen` moves at speed at most `1`: it is the concatenation of the
radial motion to `C_{π-α}`, the counter-clockwise arc to `A`, the straight segment `A → K`, and
the straight segment `K → E`. No hypothesis is needed; the segment lengths and breakpoints use
`α ≥ 0` and `AK > 0` (`s2_AK_pos`). -/
theorem s2Queen_speed : SpeedBounded 1 s2Queen := by
  have hα : (0 : ℝ) ≤ Search2Cost.α := by rw [s2_α_eq]; norm_num
  have hAK := s2_AK_pos
  have h3 : SpeedBounded 1 (fun t : ℝ =>
      if t ≤ 1 + Search2Cost.α + Search2Cost.AK then
        TwoWireless.travel Search2Cost.A Search2Cost.K (t - (1 + Search2Cost.α))
      else TwoWireless.travel Search2Cost.K Search2Cost.E
        (t - (1 + Search2Cost.α + Search2Cost.AK))) := by
    apply ThreeSector.Motion.speedBounded_concat (by linarith)
      (TwoWireless.Motion.travel_shift_speedBounded _ _ _)
      (TwoWireless.Motion.travel_shift_speedBounded _ _ _)
    rw [sub_self, TwoWireless.Motion.travel_zero]
    exact TwoWireless.Motion.travel_eq_end _ _ (le_of_eq (by rw [Search2Cost.AK]; ring))
  have h2 : SpeedBounded 1 (fun t : ℝ =>
      if t ≤ 1 + Search2Cost.α then circlePoint (Real.pi - Search2Cost.α + (t - 1))
      else if t ≤ 1 + Search2Cost.α + Search2Cost.AK then
        TwoWireless.travel Search2Cost.A Search2Cost.K (t - (1 + Search2Cost.α))
      else TwoWireless.travel Search2Cost.K Search2Cost.E
        (t - (1 + Search2Cost.α + Search2Cost.AK))) := by
    apply ThreeSector.Motion.speedBounded_concat (by linarith) (s2_ccw_speed _) h3
    rw [ite_eq_left (by linarith), sub_self, TwoWireless.Motion.travel_zero, Search2Cost.A]
    congr 1; ring
  unfold s2Queen
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) (s2_radial_speed _) h2
  rw [ite_eq_left (by linarith), one_smul, sub_self, add_zero]

/-- Servant 1's search path `s2Cw` moves at speed at most `1`: the radial motion to
`C_{π-α}` followed by the clockwise arc motion `s2_cw_speed`. -/
theorem s2Cw_speed : SpeedBounded 1 s2Cw := by
  unfold s2Cw
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) (s2_radial_speed _) (s2_cw_speed _)
  simp only [one_smul, sub_self, sub_zero]

/-- Servant 2's search path `s2Ccw` moves at speed at most `1`: the radial motion to `C_π`
followed by the counter-clockwise arc motion `s2_ccw_speed`. -/
theorem s2Ccw_speed : SpeedBounded 1 s2Ccw := by
  unfold s2Ccw
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) (s2_radial_speed _) (s2_ccw_speed _)
  simp only [one_smul, sub_self, add_zero]

/-- Every search path in `s2Base` moves at speed at most `1`: robot `0` by `s2Queen_speed`,
robot `1` by `s2Cw_speed`, and every other index (`2`) by `s2Ccw_speed`. -/
theorem s2Base_speed (i : Fin 3) : SpeedBounded 1 (s2Base i) := by
  unfold s2Base
  split_ifs
  · exact s2Queen_speed
  · exact s2Cw_speed
  · exact s2Ccw_speed

/-- A point whose norm is at most `1` lies in `unitDisk`, the closed ball of radius `1`
centred at the origin. -/
theorem s2_mem_disk_of_norm {p : EuclideanSpace ℝ (Fin 2)} (h : ‖p‖ ≤ 1) : p ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]; exact h

/-- Every point `circlePoint θ` on the unit circle lies in `unitDisk`, since its norm is `1`. -/
theorem s2_circle_mem (θ : ℝ) : circlePoint θ ∈ unitDisk :=
  s2_mem_disk_of_norm (ThreeSector.Motion.norm_circlePoint θ).le

/-- A point on the radius at angle `θ` at distance `t` from the origin, with `0 ≤ t ≤ 1`,
lies in `unitDisk`: its norm is `t`. -/
theorem s2_radial_mem (θ : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • circlePoint θ ∈ unitDisk := by
  apply s2_mem_disk_of_norm
  rw [norm_smul, ThreeSector.Motion.norm_circlePoint, Real.norm_eq_abs, abs_of_nonneg h0, mul_one]; exact h1

/-- The interior point `K = r0 • E` lies in `unitDisk`, since `‖K‖ = r0 = 5888 / 10000 ≤ 1`. -/
theorem s2_K_mem : Search2Cost.K ∈ unitDisk := by
  apply s2_mem_disk_of_norm; rw [s2_norm_K, s2_r0_eq]; norm_num

/-- For every nonnegative time `t`, the queen's position `s2Queen t` lies in `unitDisk`: on the
radial leg by `s2_radial_mem`, on the arc by `s2_circle_mem`, and on the straight legs
`A → K` and `K → E` as a segment between two points of the disk. -/
theorem s2Queen_mem {t : ℝ} (ht : 0 ≤ t) : s2Queen t ∈ unitDisk := by
  unfold s2Queen
  by_cases h1 : t ≤ 1
  · rw [ite_eq_left h1]; exact s2_radial_mem _ ht h1
  rw [ite_eq_right h1]
  by_cases h2 : t ≤ 1 + Search2Cost.α
  · rw [ite_eq_left h2]; exact s2_circle_mem _
  rw [ite_eq_right h2]
  by_cases h3 : t ≤ 1 + Search2Cost.α + Search2Cost.AK
  · rw [ite_eq_left h3]; exact TwoWireless.Motion.travel_mem_unitDisk (s2_circle_mem _) s2_K_mem _
  · rw [ite_eq_right h3]; exact TwoWireless.Motion.travel_mem_unitDisk s2_K_mem (s2_circle_mem _) _

/-- For every nonnegative time `t`, servant 1's position `s2Cw t` lies in `unitDisk`: on the
radial leg by `s2_radial_mem` and on the clockwise arc by `s2_circle_mem`. -/
theorem s2Cw_mem {t : ℝ} (ht : 0 ≤ t) : s2Cw t ∈ unitDisk := by
  unfold s2Cw
  by_cases h1 : t ≤ 1
  · rw [ite_eq_left h1]; exact s2_radial_mem _ ht h1
  · rw [ite_eq_right h1]; exact s2_circle_mem _

/-- For every nonnegative time `t`, servant 2's position `s2Ccw t` lies in `unitDisk`: on the
radial leg by `s2_radial_mem` and on the counter-clockwise arc by `s2_circle_mem`. -/
theorem s2Ccw_mem {t : ℝ} (ht : 0 ≤ t) : s2Ccw t ∈ unitDisk := by
  unfold s2Ccw
  by_cases h1 : t ≤ 1
  · rw [ite_eq_left h1]; exact s2_radial_mem _ ht h1
  · rw [ite_eq_right h1]; exact s2_circle_mem _

theorem s2Base_mem (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) : s2Base i t ∈ unitDisk := by
  unfold s2Base
  split_ifs
  · exact s2Queen_mem ht
  · exact s2Cw_mem ht
  · exact s2Ccw_mem ht

@[simp] theorem s2Base_zero (i : Fin 3) : s2Base i 0 = 0 := by
  simp [s2Base, s2Queen, s2Cw, s2Ccw]

/-! ## Discovery -/

theorem s2Offset_nonneg (w : OneExit) : 0 ≤ s2Offset w := by
  have ha := TwoWireless.angle_spec w
  have hpi := s2_pi_gt
  have hα := s2_α_eq
  unfold s2Offset
  split_ifs <;> linarith

theorem s2Offset_le (w : OneExit) : s2Offset w ≤ Real.pi - Search2Cost.α / 2 := by
  have ha := TwoWireless.angle_spec w
  have hpi := s2_pi_gt
  have hα := s2_α_eq
  unfold s2Offset
  split_ifs <;> linarith

theorem s2_one_le_D (w : OneExit) : 1 ≤ s2D w := by
  unfold s2D; linarith [s2Offset_nonneg w]

theorem s2Cw_scan {s : ℝ} (hs : 0 ≤ s) :
    s2Cw (1 + s) = circlePoint (Real.pi - Search2Cost.α - s) := by
  unfold s2Cw
  by_cases h : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst hz; simp
  · rw [ite_eq_right h]; congr 1; ring

theorem s2Ccw_scan {s : ℝ} (hs : 0 ≤ s) : s2Ccw (1 + s) = circlePoint (Real.pi + s) := by
  unfold s2Ccw
  by_cases h : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst hz; simp
  · rw [ite_eq_right h]; congr 1; ring

theorem s2Queen_arc {s : ℝ} (hs : 0 ≤ s) (hsα : s ≤ Search2Cost.α) :
    s2Queen (1 + s) = circlePoint (Real.pi - Search2Cost.α + s) := by
  unfold s2Queen
  by_cases h : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst hz; simp
  · rw [ite_eq_right h, ite_eq_left (by linarith)]; congr 1; ring

/-- The exit, as seen by the robot that finds it. -/
theorem s2_finder_at (w : OneExit) :
    s2Base (s2Finder w) (s2D w) = w.exit.pos := by
  have ha := TwoWireless.angle_spec w
  have hpi := s2_pi_gt
  have hα := s2_α_eq
  unfold s2D s2Finder s2Offset
  split_ifs with h1 h2 h3
  · change s2Cw _ = _
    rw [s2Cw_scan (by linarith), ← ha.2.2]; congr 1; ring
  · change s2Queen _ = _
    rw [s2Queen_arc (by linarith) (by linarith), ← ha.2.2]; congr 1; ring
  · change s2Ccw _ = _
    rw [s2Ccw_scan (by linarith), ← ha.2.2]; congr 1; ring
  · change s2Cw _ = _
    rw [s2Cw_scan (by linarith), ← ha.2.2, ← TwoWireless.circlePoint_sub_two_pi (TwoWireless.angle w)]; congr 1; ring

theorem s2Path_discovery (w : OneExit) :
    s2Path w (s2Finder w) (s2D w) = w.exit.pos := by
  rw [s2Path, ite_eq_left le_rfl]; exact s2_finder_at w

/-- An exit found by a servant is at `C_{π-α-s}` or `C_{π+s}`, `s` the offset; or the queen
finds it herself while `s ≤ α`. -/
theorem s2_exit_cases (w : OneExit) :
    (s2Offset w ≤ Search2Cost.α ∧ s2Base 0 (s2D w) = w.exit.pos) ∨
    w.exit.pos = circlePoint (Real.pi - Search2Cost.α - s2Offset w) ∨
    w.exit.pos = circlePoint (Real.pi + s2Offset w) := by
  have ha := TwoWireless.angle_spec w
  have hpi := s2_pi_gt
  have hα := s2_α_eq
  have hf := s2_finder_at w
  unfold s2Finder at hf
  split_ifs at hf with h1 h2 h3
  · right; left; rw [← ha.2.2]; unfold s2Offset; rw [ite_eq_left h1]; congr 1; ring
  · left; refine ⟨?_, hf⟩; unfold s2Offset; rw [ite_eq_right h1, ite_eq_left h2]; linarith
  · right; right; rw [← ha.2.2]; unfold s2Offset; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    congr 1; ring
  · right; left; rw [← ha.2.2, ← TwoWireless.circlePoint_sub_two_pi (TwoWireless.angle w)]
    unfold s2Offset; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; congr 1; ring

/-! ## Physicality -/

theorem s2Path_speed (w : OneExit) (i : Fin 3) : SpeedBounded 1 (s2Path w i) := by
  unfold s2Path
  apply ThreeSector.Motion.speedBounded_concat (by linarith [s2_one_le_D w]) (s2Base_speed i)
    (TwoWireless.Motion.travel_shift_speedBounded _ _ _)
  simp only [sub_self, TwoWireless.Motion.travel_zero]

theorem s2Path_mem (w : OneExit) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) : s2Path w i t ∈ unitDisk := by
  unfold s2Path
  split_ifs
  · exact s2Base_mem i ht
  · exact TwoWireless.Motion.travel_mem_unitDisk (s2Base_mem i (by linarith [s2_one_le_D w]))
      (TwoWireless.Motion.exit_mem_unitDisk w) _

theorem s2Path_causal :
    ∀ w w' t, (∀ i, ¬ FoundExit s2Path OneExit.exits w i t) →
      (∀ i, ¬ FoundExit s2Path OneExit.exits w' i t) →
      ∀ i s, s ≤ t → s2Path w i s = s2Path w' i s := by
  intro w w' t hnot hnot' i s hst
  have before (v : OneExit) (hn : ∀ j, ¬ FoundExit s2Path OneExit.exits v j t) : t < s2D v := by
    by_contra h
    have ht : s2D v ≤ t := le_of_not_gt h
    exact hn (s2Finder v) ⟨s2D v, by linarith [s2_one_le_D v], ht,
      v.exit, by simp [OneExit.exits], s2Path_discovery v⟩
  rw [s2Path, ite_eq_left (hst.trans (le_of_lt (before w hnot))), s2Path,
    ite_eq_left (hst.trans (le_of_lt (before w' hnot')))]

theorem s2Path_physical : Physical s2Path OneExit.exits (fun _ _ => 1) :=
  ⟨fun w i => by rw [s2Path, ite_eq_left (by linarith [s2_one_le_D w]), s2Base_zero],
    fun w i => s2Path_speed w i,
    fun w i _ ht => s2Path_mem w i ht, s2Path_causal⟩

/-! ## The queen's cost -/

theorem s2Queen_seg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Search2Cost.AK) :
    s2Queen (1 + Search2Cost.α + u) =
      Search2Cost.A + (u / Search2Cost.AK) • (Search2Cost.K - Search2Cost.A) := by
  have hα : (0 : ℝ) < Search2Cost.α := by rw [s2_α_eq]; norm_num
  by_cases hu : u = 0
  · subst hu
    unfold s2Queen
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith), Search2Cost.A]
    simp only [zero_div, zero_smul, add_zero]
    congr 1; ring
  have hu0 : 0 < u := lt_of_le_of_ne h0 (Ne.symm hu)
  unfold s2Queen
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith),
    show 1 + Search2Cost.α + u - (1 + Search2Cost.α) = u by ring, TwoWireless.travel,
    max_eq_left h0, ← Search2Cost.AK, min_eq_left h1]

theorem s2Queen_rad {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 - Search2Cost.r0) :
    s2Queen (1 + Search2Cost.α + Search2Cost.AK + v) = (Search2Cost.r0 + v) • Search2Cost.E := by
  have hα : (0 : ℝ) < Search2Cost.α := by rw [s2_α_eq]; norm_num
  have hAK := s2_AK_pos
  have hr : (0 : ℝ) < 1 - Search2Cost.r0 := by rw [s2_r0_eq]; norm_num
  by_cases hv : v = 0
  · subst hv
    unfold s2Queen
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith),
      TwoWireless.Motion.travel_eq_end _ _ (le_of_eq (by rw [Search2Cost.AK]; ring)), add_zero,
      Search2Cost.K]
  · have hv0 : 0 < v := lt_of_le_of_ne h0 (Ne.symm hv)
    unfold s2Queen
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      show 1 + Search2Cost.α + Search2Cost.AK + v - (1 + Search2Cost.α + Search2Cost.AK) = v by ring,
      TwoWireless.travel, max_eq_left h0, s2_dist_KE, min_eq_left h1, Search2Cost.K,
      show Search2Cost.E - Search2Cost.r0 • Search2Cost.E = (1 - Search2Cost.r0) • Search2Cost.E by
        rw [sub_smul, one_smul],
      smul_smul, div_mul_cancel₀ _ hr.ne', add_smul]

theorem s2Queen_end {s : ℝ} (hs : Search2Cost.α + Search2Cost.AK + (1 - Search2Cost.r0) ≤ s) :
    s2Queen (1 + s) = Search2Cost.E := by
  have hα : (0 : ℝ) < Search2Cost.α := by rw [s2_α_eq]; norm_num
  have hAK := s2_AK_pos
  have hr : (0 : ℝ) < 1 - Search2Cost.r0 := by rw [s2_r0_eq]; norm_num
  unfold s2Queen
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  exact TwoWireless.Motion.travel_eq_end _ _ (by rw [s2_dist_KE]; linarith)

theorem s2_dist_le_two {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitDisk) (hq : ‖q‖ = 1) :
    dist p q ≤ 2 := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right] at hp
  rw [dist_eq_norm]
  have := norm_sub_le p q
  linarith

/-- The queen reaches the exit by `bound`: discovery time plus the straight walk. -/
theorem s2_queen_cost (w : OneExit) :
    s2D w + dist (s2Base 0 (s2D w)) w.exit.pos ≤ Search2Cost.bound := by
  have hpi := s2_pi_gt
  have hpi' := s2_pi_lt
  have hα := s2_α_eq
  have hr := s2_r0_eq
  have hb := s2_bound_eq
  have hAK := s2_AK_pos
  have hs0 := s2Offset_nonneg w
  have hs1 := s2Offset_le w
  rcases s2_exit_cases w with ⟨hsα, hq⟩ | hex
  · rw [hq, dist_self]; unfold s2D; linarith
  set s := s2Offset w with hs
  have hD : s2D w = 1 + s := rfl
  rw [hD]
  change 1 + s + dist (s2Queen (1 + s)) w.exit.pos ≤ Search2Cost.bound
  by_cases h1 : s ≤ Search2Cost.α
  · have hd := s2_dist_le_two (p := s2Queen (1 + s)) (s2Base_mem 0 (t := 1 + s) (by linarith))
      (ThreeSector.Motion.norm_exit w)
    linarith
  by_cases h2 : s ≤ Search2Cost.α + Search2Cost.AK
  · have hu : s2Queen (1 + s) = s2Queen (1 + Search2Cost.α + (s - Search2Cost.α)) := by
      congr 1; ring
    rw [hu, s2Queen_seg (by linarith) (by linarith)]
    rcases hex with he | he
    · rw [he, show Real.pi - Search2Cost.α - s = Real.pi - 2 * Search2Cost.α - (s - Search2Cost.α)
        by ring]
      have := Search2Cost.phase2_cw (u := s - Search2Cost.α) (by linarith) (by linarith)
      linarith
    · rw [he, show Real.pi + s = Real.pi + Search2Cost.α + (s - Search2Cost.α) by ring]
      have := Search2Cost.phase2_ccw (u := s - Search2Cost.α) (by linarith) (by linarith)
      linarith
  by_cases h3 : s ≤ Search2Cost.α + Search2Cost.AK + (1 - Search2Cost.r0)
  · have hu : s2Queen (1 + s) =
        s2Queen (1 + Search2Cost.α + Search2Cost.AK + (s - Search2Cost.α - Search2Cost.AK)) := by
      congr 1; ring
    rw [hu, s2Queen_rad (by linarith) (by linarith)]
    rcases hex with he | he
    · rw [he, show Real.pi - Search2Cost.α - s = Real.pi - 2 * Search2Cost.α - Search2Cost.AK -
        (s - Search2Cost.α - Search2Cost.AK) by ring]
      have := Search2Cost.phase3_cw (v := s - Search2Cost.α - Search2Cost.AK)
        (by linarith) (by linarith)
      linarith
    · rw [he, show Real.pi + s = Real.pi + Search2Cost.α + Search2Cost.AK +
        (s - Search2Cost.α - Search2Cost.AK) by ring]
      have := Search2Cost.phase3_ccw (v := s - Search2Cost.α - Search2Cost.AK)
        (by linarith) (by linarith)
      linarith
  rw [s2Queen_end (by linarith)]
  have hE : dist Search2Cost.E w.exit.pos ≤ Real.pi - Search2Cost.α / 2 - s := by
    rcases hex with he | he
    · rw [he, Search2Cost.E]
      refine le_trans (dist_circlePoint_le _ _) (le_of_eq ?_)
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [he, Search2Cost.E, ← TwoWireless.circlePoint_two_pi_sub]
      refine le_trans (dist_circlePoint_le _ _) (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith)]; ring
  linarith

theorem s2_arrival (w : OneExit) {t : ℝ}
    (h : s2D w + dist (s2Base 0 (s2D w)) w.exit.pos ≤ t) : s2Path w 0 t = w.exit.pos := by
  by_cases ht : t ≤ s2D w
  · have hn := dist_nonneg (x := s2Base 0 (s2D w)) (y := w.exit.pos)
    have hd0 : dist (s2Base 0 (s2D w)) w.exit.pos = 0 := by linarith
    have htD : t = s2D w := by linarith
    rw [htD, s2Path, ite_eq_left le_rfl]
    exact dist_eq_zero.mp hd0
  · rw [s2Path, ite_eq_right ht]
    exact TwoWireless.Motion.travel_eq_end _ _ (by linarith)

/-- **[Czyzowicz2018GodSaveQueen] Theorem 3.3** (`SEARCH2(0.6361, 0.7944)`): the queen (robot `0`)
of a causal unit-speed three-robot strategy is at the exit by time `3.8328`, for every exit. -/
theorem search2_upper : ∃ S : UnitStrategy 3 OneExit OneExit.exits,
    ∀ w : OneExit, S.γ w 0 ((38328 : ℝ) / 10000) = w.exit.pos := by
  refine ⟨⟨s2Path, (38328 : ℝ) / 10000, s2Path_physical⟩, fun w => ?_⟩
  exact s2_arrival w (by have := s2_queen_cost w; rwa [s2_bound_eq] at this)

end MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo
