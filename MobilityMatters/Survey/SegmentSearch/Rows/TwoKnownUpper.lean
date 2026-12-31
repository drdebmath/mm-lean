module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoKnown
public import MobilityMatters.Survey.SegmentSearch.DiskEvacuationUpper

@[expose] public section

/-!
# Two robots, known distance: the upper bound `1 + √3 + π/6` (task #6822)

[Kranakis2026Segment] §2.1 (pp. 4–6), Algorithm 1 over `modelKnown .all 2 d`. Robot `σ ∈ {-1, 1}`
walks from `O` to `A_σ = (σd/√3, d)`, along the tangent to `B_σ = (σ√3d/2, d/2)`, along the circle to
`C_σ = (σd, 0)`, straight down to `D_σ = (σd, -d)`, and then waits. Robot `0` is `σ = -1` and robot
`1` is `σ = 1`.

The path is written for `d = 1` (`unitPath`) and scaled by `d` in space and time (`knownPath`);
`knownPath_deploy`, `knownPath_tangent`, `knownPath_arc`, `knownPath_down` and `knownPath_wait` are
the paper's formulas (4) for every `d > 0`. The first three phases are those of
[Kranakis2026Disk], Algorithm 1, and are reused from `Survey/SegmentSearch/DiskEvacuationUpper.lean`.

Only the upper half of Theorem 2.1 is proved here. The lower half rests on Theorem 2.4, which the paper
cites from [Dobrev2020Shoreline]; it is not proved in this file, so optimality is not claimed.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Segment] §2.1.1, (4) (p. 5) | `unitPath`, `knownPath`, `knownTraj`, `knownTeam` | DEFINED |
| (4), the four formulas and the wait after `t₄` | `knownPath_deploy`, `knownPath_tangent`, `knownPath_arc`, `knownPath_down`, `knownPath_wait` | PROVED |
| Lemma 2.2 (p. 5), admissibility | `unitPath_lip`, `knownPath_lip`, `knownTraj` | PROVED |
| Prop. 2.3 (pp. 5–6), coverage by time `C₀ d` | `unit_covered`, `knownTeam_covers` | PROVED |
| Prop. 2.3 (p. 6), the target `(0, -d)` is found exactly at `C₀ d` | `knownTeam_detTime_bottom` | PROVED |
| Thm 2.1 (p. 3), upper bound `1 + √3 + π/6` | `Claims.segment_search.obligation_Kranakis2026Segment_two_known_0_discharged` | PROVED |
| Thm 2.1, lower bound (from Thm 2.4, cited from [Dobrev2020Shoreline]) | — | NOT FORMALISED here (row `obligation_lb_Kranakis2026Segment_two_known_0`) |
-/

namespace MobilityMatters.Assemble.SegmentSearch.TwoKnownUpper
open MobilityMatters.Formalization Set Real
noncomputable section

/-- The end `t₃ = √3 + π/6` of the circular phase, for `d = 1`. -/
def arcEnd : ℝ := s3 + π / 6

/-- Phase 4 for `d = 1`: straight down from `(c, 0)`, from time `arcEnd`. -/
def down (c t : ℝ) : P := pt c (-(t - arcEnd))

/-- The path (4) of robot `c ∈ {-1, 1}` for `d = 1`, waiting at `(c, -1)` at the end. -/
def unitPath (c t : ℝ) : P :=
  if t ≤ arcEnd then alg1Path c t else if t ≤ arcEnd + 1 then down c t else pt c (-1)

theorem s3_le_arcEnd : s3 ≤ arcEnd := by unfold arcEnd; linarith [pi_pos]

theorem arc_join (c : ℝ) : alg1Path c arcEnd = down c arcEnd := by
  rw [alg1Path_arc c s3_le_arcEnd]
  simp [arc, down, arcEnd]

theorem down_join (c : ℝ) : down c (arcEnd + 1) = pt c (-1) := by simp [down]

/-- Lemma 2.2 for `d = 1`. -/
theorem unitPath_lip {c : ℝ} (hc : c ^ 2 = 1) : LipschitzWith 1 (unitPath c) :=
  lip_glue (alg1Path_lip hc)
    (lip_glue (lip_of_pt fun s t => by nlinarith) (lip_of_pt fun s t => by nlinarith [sq_nonneg (s - t)])
      (down_join c))
    (by simp only [arc_join, show arcEnd ≤ arcEnd + 1 by linarith, ↓reduceIte])

theorem unitPath_alg1 (c : ℝ) {t : ℝ} (h : t ≤ arcEnd) : unitPath c t = alg1Path c t := by
  simp [unitPath, h]

theorem unitPath_down (c : ℝ) {t : ℝ} (h1 : arcEnd ≤ t) (h2 : t ≤ arcEnd + 1) :
    unitPath c t = down c t := by
  unfold unitPath
  split_ifs with h
  · rw [le_antisymm h h1, arc_join]
  · rfl

/-- The path (4) of robot `c` at distance `d`: the path for `d = 1`, scaled in space and time. -/
def knownPath (d c t : ℝ) : P := d • unitPath c (t / d)

theorem smul_pt (r a b : ℝ) : r • pt a b = pt (r * a) (r * b) := pt_ext (by simp [pt]) (by simp [pt])

/-- (4), first line. -/
theorem knownPath_deploy {d : ℝ} (hd : 0 < d) (c : ℝ) {t : ℝ} (h : t ≤ 2 * d / √3) :
    knownPath d c t = pt (c * t / 2) (√3 * t / 2) := by
  have e : 2 * d / √3 = 2 * s3 / 3 * d := by
    rw [div_eq_iff s3_pos.ne']; linear_combination (-(2 * d / 3)) * s3_sq
  have h' : t / d ≤ 2 * s3 / 3 := by rw [div_le_iff₀ hd, ← e]; exact h
  have h3 := s3_le_arcEnd
  rw [knownPath, unitPath_alg1 c (by linarith [s3_pos]), alg1Path, ite_eq_left h', line1, smul_pt]
  congr 1 <;> field_simp

/-- (4), second line. -/
theorem knownPath_tangent {d : ℝ} (hd : 0 < d) (c : ℝ) {t : ℝ} (h1 : 2 * d / √3 ≤ t)
    (h2 : t ≤ √3 * d) :
    knownPath d c t =
      pt (c * (d / √3 + (t - 2 * d / √3) / 2)) (d - √3 * (t - 2 * d / √3) / 2) := by
  have e : 2 * d / √3 = 2 * s3 / 3 * d := by
    rw [div_eq_iff s3_pos.ne']; linear_combination (-(2 * d / 3)) * s3_sq
  have e' : d / √3 = s3 / 3 * d := by
    rw [div_eq_iff s3_pos.ne']; linear_combination (-(d / 3)) * s3_sq
  rw [e] at h1
  have h1' : 2 * s3 / 3 ≤ t / d := by rw [le_div_iff₀ hd]; exact h1
  have h2' : t / d ≤ s3 := by rw [div_le_iff₀ hd]; exact h2
  rw [knownPath, unitPath_alg1 c (h2'.trans s3_le_arcEnd), alg1Path_line2 c h1' h2', line2,
    smul_pt, e, e']
  congr 1 <;> field_simp

/-- (4), third line, with `θ(t) = π/3 + (t - √3 d)/d`. -/
theorem knownPath_arc {d : ℝ} (hd : 0 < d) (c : ℝ) {t : ℝ} (h1 : √3 * d ≤ t)
    (h2 : t ≤ (√3 + π / 6) * d) :
    knownPath d c t =
      pt (c * d * sin (π / 3 + (t - √3 * d) / d)) (d * cos (π / 3 + (t - √3 * d) / d)) := by
  have h1' : s3 ≤ t / d := by rw [le_div_iff₀ hd]; exact h1
  have h2' : t / d ≤ arcEnd := by rw [div_le_iff₀ hd]; exact h2
  have e : π / 6 - (t / d - s3) = π / 2 - (π / 3 + (t - √3 * d) / d) := by field_simp; ring
  rw [knownPath, unitPath_alg1 c h2', alg1Path_arc c h1', arc, smul_pt, e, cos_pi_div_two_sub,
    sin_pi_div_two_sub]
  congr 1; ring

/-- (4), fourth line. -/
theorem knownPath_down {d : ℝ} (hd : 0 < d) (c : ℝ) {t : ℝ} (h1 : (√3 + π / 6) * d ≤ t)
    (h2 : t ≤ (1 + √3 + π / 6) * d) :
    knownPath d c t = pt (c * d) (-(t - (√3 + π / 6) * d)) := by
  have h1' : arcEnd ≤ t / d := by rw [le_div_iff₀ hd]; exact h1
  have h2' : t / d ≤ arcEnd + 1 := by
    rw [div_le_iff₀ hd]; unfold arcEnd; linarith
  rw [knownPath, unitPath_down c h1' h2', down, smul_pt, arcEnd]
  congr 1
  · ring
  · field_simp

/-- After `t₄` the robots keep their positions (p. 5). -/
theorem knownPath_wait {d : ℝ} (hd : 0 < d) (c : ℝ) {t : ℝ} (h : (1 + √3 + π / 6) * d ≤ t) :
    knownPath d c t = pt (c * d) (-d) := by
  have h' : arcEnd + 1 ≤ t / d := by
    rw [le_div_iff₀ hd]; unfold arcEnd; linarith
  have : unitPath c (t / d) = pt c (-1) := by
    rcases h'.eq_or_lt with e | l
    · rw [← e, unitPath_down c (by linarith) le_rfl, down_join]
    · simp [unitPath, not_le.2 l, not_le.2 (show arcEnd < t / d by linarith)]
  rw [knownPath, this, smul_pt]
  congr 1 <;> ring

/-- **Lemma 2.2** (p. 5): the trajectories (4) are 1-Lipschitz. -/
theorem knownPath_lip {d : ℝ} (hd : 0 < d) {c : ℝ} (hc : c ^ 2 = 1) :
    LipschitzWith 1 (knownPath d c) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h := (unitPath_lip hc).dist_le_mul (s / d) (t / d)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd,
    le_div_iff₀ hd] at h
  rw [knownPath, knownPath, dist_smul₀, Real.norm_eq_abs, abs_of_pos hd, NNReal.coe_one, one_mul,
    Real.dist_eq]
  linarith

/-- Robot `c` of Algorithm 1: it starts at `O` and is 1-Lipschitz (Lemma 2.2). -/
def knownTraj (d : ℝ) (hd : 0 < d) (c : ℝ) (hc : c ^ 2 = 1) : Traj where
  pos := knownPath d c
  start := by
    rw [knownPath_deploy hd c (by positivity)]
    exact pt_ext (by simp) (by simp)
  lip := knownPath_lip hd hc

/-- **Algorithm 1** of [Kranakis2026Segment] (p. 4). -/
def knownTeam (d : ℝ) (hd : 0 < d) : Team 2 :=
  ![knownTraj d hd (-1) (by norm_num), knownTraj d hd 1 (by norm_num)]

/-- The horizontal segment between `(-X, y)` and `(X, y)` contains `(x₁, y)` when `|x₁| ≤ X`. -/
theorem mem_horizontal {X x1 : ℝ} (y : ℝ) (hX : |x1| ≤ X) :
    ∃ a ∈ Icc (0 : ℝ) 1, pt x1 y = (1 - a) • pt (-1 * X) y + a • pt (1 * X) y := by
  obtain ⟨hl, hr⟩ := abs_le.1 hX
  rcases ((abs_nonneg _).trans hX).lt_or_eq with hXp | rfl
  · refine ⟨(x1 + X) / (2 * X), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [smul_pt, smul_pt]
      refine pt_ext ?_ ?_
      · simp [pt]; field_simp; ring
      · simp [pt]; ring
  · have : x1 = 0 := by linarith
    subst this
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, pt_ext (by simp [pt]) (by simp [pt])⟩

/-- **Proposition 2.3** (pp. 5–6), coverage for `d = 1`: every point of the unit circle is on the
connecting segment at some time `t ≤ 1 + √3 + π/6`. -/
theorem unit_covered {x : P} (hx : ‖x‖ = 1) :
    ∃ t, 0 ≤ t ∧ t ≤ arcEnd + 1 ∧
      ∃ a ∈ Icc (0 : ℝ) 1, x = (1 - a) • unitPath (-1) t + a • unitPath 1 t := by
  rw [eq_pt x] at hx ⊢
  set x1 := x 0
  set y := x 1
  rw [norm_pt, Real.sqrt_eq_one] at hx
  have h3 := s3_pos
  have hE := s3_le_arcEnd
  have hy : y ≤ 1 := by nlinarith
  have hy' : -1 ≤ y := by nlinarith
  have key : ∀ t X, 0 ≤ t → t ≤ arcEnd + 1 → (∀ c, unitPath c t = pt (c * X) y) → |x1| ≤ X →
      ∃ t, 0 ≤ t ∧ t ≤ arcEnd + 1 ∧
        ∃ a ∈ Icc (0 : ℝ) 1, pt x1 y = (1 - a) • unitPath (-1) t + a • unitPath 1 t := by
    intro t X h0 h1 hp hX
    refine ⟨t, h0, h1, ?_⟩
    rw [hp, hp]
    exact mem_horizontal y hX
  rcases le_or_gt (1 / 2) y with hA | hB
  · -- upper cap, tangent phase
    have ht : 2 * s3 / 3 * (2 - y) ≤ s3 := by nlinarith
    refine key (2 * s3 / 3 * (2 - y)) (s3 * (2 - y) / 3) (by nlinarith) (by linarith) ?_ ?_
    · intro c
      rw [unitPath_alg1 c (ht.trans hE), alg1Path_line2 c (by nlinarith) ht]
      unfold line2; congr 1
      · ring
      · nlinarith [s3_sq]
    · have : x1 ^ 2 ≤ (s3 * (2 - y) / 3) ^ 2 := by nlinarith [s3_sq, sq_nonneg (2 * y - 1)]
      exact abs_le.2 (abs_le_of_sq_le_sq' this (by nlinarith))
  · rcases le_or_gt 0 y with h0 | hneg
    · -- remaining upper semicircle, circular phase
      have hφ1 : 0 ≤ arcsin y := arcsin_nonneg.2 h0
      have hφ2 : arcsin y ≤ π / 6 := by
        rw [arcsin_le_iff_le_sin ⟨hy', hy⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
          sin_pi_div_six]; exact hB.le
      have hcos : cos (arcsin y) = |x1| := by
        rw [cos_arcsin, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
      refine key (s3 + (π / 6 - arcsin y)) (cos (arcsin y)) (by linarith)
        (by unfold arcEnd; linarith) ?_ hcos.ge
      intro c
      rw [unitPath_alg1 c (by unfold arcEnd; linarith), alg1Path_arc c (by linarith), arc,
        show π / 6 - (s3 + (π / 6 - arcsin y) - s3) = arcsin y by ring, sin_arcsin hy' hy]
    · -- lower semicircle, vertical phase
      refine key (arcEnd - y) 1 (by linarith) (by linarith) ?_
        (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      intro c
      rw [unitPath_down c (by linarith) (by linarith), down]
      congr 1 <;> ring

/-- **Proposition 2.3** (pp. 5–6), coverage: every target at distance `d` is detected at some time
`t ≤ (1 + √3 + π/6) d`. -/
theorem knownTeam_covers {d : ℝ} (hd : 0 < d) {x : P} (hx : ‖x‖ = d) :
    ∃ t ∈ detectionTimes .all (knownTeam d hd) x, t ≤ (1 + √3 + π / 6) * d := by
  have hu : ‖d⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, hx, inv_mul_cancel₀ hd.ne']
  obtain ⟨t, h0, h1, a, ha, h⟩ := unit_covered hu
  refine ⟨t * d, ⟨by positivity, 0, 1, ⟨by decide, Or.inl rfl⟩, a, ha, ?_⟩, ?_⟩
  · have : x = d • (d⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    rw [this, h]
    simp only [knownTeam, knownTraj, knownPath, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel_right₀ t hd.ne', smul_add, smul_smul, mul_comm d]
  · unfold arcEnd at h1
    nlinarith

/-- Before `t₄` both robots are strictly above height `-1` (for `d = 1`). -/
theorem unitPath_height (c : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < arcEnd + 1) :
    -1 < unitPath c t 1 := by
  have h3 := s3_pos
  rcases le_or_gt t arcEnd with h | h
  · rw [unitPath_alg1 c h]
    rcases le_or_gt t s3 with h' | h'
    · rcases le_or_gt t (2 * s3 / 3) with h'' | h''
      · rw [alg1Path, ite_eq_left h'', line1, pt_one]
        have : 0 ≤ t * (s3 / 2) := by positivity
        linarith
      · rw [alg1Path_line2 c h''.le h', line2, pt_one]
        nlinarith [s3_sq]
    · rw [alg1Path_arc c h'.le, arc, pt_one]
      unfold arcEnd at h
      have := sin_nonneg_of_nonneg_of_le_pi (x := π / 6 - (t - s3)) (by linarith)
        (by linarith [pi_pos])
      linarith
  · rw [unitPath_down c h.le h1.le, down, pt_one]; linarith

/-- **Proposition 2.3** (p. 6), exactness: the target `(0, -d)` is first detected at time
`(1 + √3 + π/6) d`. -/
theorem knownTeam_detTime_bottom {d : ℝ} (hd : 0 < d) :
    detTime .all (knownTeam d hd) (pt 0 (-d)) = (1 + √3 + π / 6) * d := by
  have hx : ‖pt 0 (-d)‖ = d := by
    rw [norm_pt]; simp [Real.sqrt_sq hd.le]
  obtain ⟨t, ht, hle⟩ := knownTeam_covers hd hx
  have hl := detTime_isLeast ⟨t, ht⟩
  refine le_antisymm ((hl.2 ht).trans hle) (not_lt.1 fun hlt => ?_)
  obtain ⟨h0, i, j, _, a, ha, h⟩ := hl.1
  set τ := detTime .all (knownTeam d hd) (pt 0 (-d))
  have hh : ∀ i, -d < ((knownTeam d hd) i).pos τ 1 := by
    have : ∀ c, -d < knownPath d c τ 1 := by
      intro c
      have := unitPath_height c (t := τ / d) (by positivity)
        (by rw [div_lt_iff₀ hd]; unfold arcEnd; linarith)
      have e : knownPath d c τ 1 = d * unitPath c (τ / d) 1 := by simp [knownPath]
      rw [e]; nlinarith
    intro i
    fin_cases i
    · exact this (-1)
    · exact this 1
  have h' := congrArg (fun p : P => p 1) h
  simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h'
  have hi := hh i
  have hj := hh j
  rcases ha.1.eq_or_lt with rfl | hpos
  · linarith
  · nlinarith [mul_pos hpos (sub_pos.2 hj), mul_nonneg (sub_nonneg.2 ha.2) (sub_pos.2 hi).le]

/-- **[Kranakis2026Segment] Theorem 2.1** (p. 3), upper bound, for every assumption list. -/
theorem two_known_upper {d : ℝ} (hd : 0 < d) (s : Assumptions) :
    RClaim (modelKnown .all 2 d s) (Bound.exact 2) Bound.finite Bound.finite
      (RBound.atMost (1 + √3 + π / 6)) := by
  refine ⟨knownTeam d hd, fun _ => rfl, trivial, trivial, fun w => ?_,
    ⟨⟨axisPoint d, by simp [axisPoint, abs_of_pos hd]⟩, trivial⟩, fun w _ => ?_⟩
  · obtain ⟨t, ht, hle⟩ := knownTeam_covers hd w.property
    change detTime .all (knownTeam d hd) w.val / d ≤ _
    rw [div_le_iff₀ hd]
    exact ((detTime_isLeast ⟨t, ht⟩).2 ht).trans hle
  · obtain ⟨t, ht, _⟩ := knownTeam_covers hd w.property
    exact ⟨t, ht⟩

end
end MobilityMatters.Assemble.SegmentSearch.TwoKnownUpper

namespace Claims.segment_search

/-- [Kranakis2026Segment] Theorem 2.1 (p. 3), upper bound: for every known `d > 0`, two robots with
segment visibility find every target at distance `d` by time `(1 + √3 + π/6) d`. -/
theorem obligation_Kranakis2026Segment_two_known_0_discharged :
    obligation_Kranakis2026Segment_two_known_0_at_model :=
  fun _ hd => MobilityMatters.Assemble.SegmentSearch.TwoKnownUpper.two_known_upper hd _

end Claims.segment_search
