module

public import MobilityMatters.Assemble.SegmentSearch.DiskEvacuation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Evacuating the unit disk with segment visibility: the upper bound `2√3 + π/3` (task #2976)

[Kranakis2026Disk] Theorem 2.2 (p. 6), the upper bound, over `modelEvac` of
`Assemble/SegmentSearch/DiskEvacuation.lean` (task #351).  Algorithm 1 (§2, "Tangent-and-arc
evacuation with segment detection", with the parameters (5)–(6)): robot `σ ∈ {-1, +1}` walks from `O`
straight to `A_σ = (σ/√3, 1)` (duration `2/√3`), along the tangent to `B_σ = (σ√3/2, 1/2)`
(duration `1/√3`), then along the circle to `Q = (0, -1)` (duration `2π/3`).  Here robot `0` is
`σ = -1` and robot `1` is `σ = +1`; the path of `σ` is `alg1Path σ`, and the trajectory stays on the
arc after `Q` (any 1-Lipschitz continuation would do: every exit is detected by then).

* (A) Trajectories: `line1`, `line2`, `arc`, glued by `lip_glue` at the joins `A_σ` (`line1_join`)
  and `B_σ` (`line2_join`): `alg1Path_lip` (speed one in each phase and across the joins, the
  feasibility part of Lemma 2.1, pp. 5–6).
* (B) Detection (Lemma 2.1): an exit `(x₁, y)` with `y ≥ 1/2` is on the horizontal connecting segment
  at the time `(2/√3)(2 - y)` of Phase II, when the robots stand at `(∓(2 - y)/√3, y)` and
  `x₁² = 1 - y² ≤ (2 - y)²/3`, i.e. `(2y - 1)² ≥ 0` (the tangent line; this includes the top exit,
  reached at the end of Phase I); an exit with `y < 1/2` is `(± cos φ, sin φ)` with `φ = arcsin y`,
  and in Phase III the robots stand at `(∓cos φ, sin φ)` at time `√3 + π/6 - φ`, so it is an endpoint
  of the segment.
* (C) Cost: `evacTime_le_of_mem` bounds the evacuation time through any detection time `t` (the first
  one `τ ≤ t`, and each robot is within `t - τ` of where it is at `t`), so
  `T(E) ≤ t + X + |x₁|` (`alg1_at`), the paper's (10) in the form "detection time plus the trip
  of either robot".  Phase I/II (p. 6: "T(E) ≤ √3 + √3 = 2√3 < C∗"): here
  `T(E) ≤ √3(2 - y) + |x₁| ≤ 3√3/2 + 1 < 2√3 + π/3`.  Phase III (p. 6, (13):
  "T(E) = f(θ) = √3 + θ − π/3 + 2 sin θ", maximal at `θ = 2π/3`): with `φ = π/2 - θ`,
  `T(E) ≤ √3 + π/6 - φ + 2 cos φ ≤ 2√3 + π/3` (`arc_ineq`, equality at `φ = -π/6`, the worst exits
  `(±√3/2, -1/2)`).

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Disk] §2, Algorithm 1, (5)–(6) | `line1`, `line2`, `arc`, `alg1Path`, `alg1Traj`, `alg1` | DEFINED |
| Lemma 2.1 (pp. 5–6), feasibility at speed one | `alg1Path_lip` | PROVED |
| Lemma 2.1 (pp. 5–6), complete detection | `alg1_at`, inside `two_disk_evacuation_upper` | PROVED |
| proof of Thm 2.2, (10) (p. 6), through any detection time | `evacTime_le_of_mem` | PROVED |
| proof of Thm 2.2, Phase III maximisation (p. 6) | `arc_ineq` | PROVED |
| [Kranakis2026Disk] Thm 2.2 (p. 6), upper bound `2√3 + π/3` over `modelEvac` | `two_disk_evacuation_upper` (the shape of `obligation_Kranakis2026Disk_two_disk_evacuation_0`) | PROVED (the row is booked by the coordinator's 2b) |
| Thm 2.2, exactness (the worst exits reach `C∗`) | — | NOT FORMALISED (not part of the obligation) |
| [Kranakis2026Disk] Def 3.1, Thm 3.4 | — | NOT FORMALISED |

Non-vacuity of the model is `modelEvac_nonvacuous` (#351).
-/

namespace MobilityMatters.Assemble.SegmentSearch
open MobilityMatters.Formalization Set Real
noncomputable section

def pt (a b : ℝ) : P := !₂[a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

/-- Extensionality for points of the plane `P`: two points with equal first and second coordinates are equal. Used by `eq_pt`, `pt_sub`, `alg1Traj` (start point) and `alg1_at` (the point on the connecting segment). -/
theorem pt_ext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Every point `x : P` is `pt (x 0) (x 1)`, so any exit can be written in coordinates. Used in `two_disk_evacuation_upper` to rewrite the exit `x` with `‖x‖ = 1`. -/
theorem eq_pt (x : P) : x = pt (x 0) (x 1) := pt_ext rfl rfl

/-- The Euclidean norm of `pt a b` is `√(a ^ 2 + b ^ 2)`. Used in `dist_pt_le`, in `alg1_at` (the trip of each robot to the exit) and in `two_disk_evacuation_upper` (the unit-circle condition and the exit `pt 0 1`). -/
theorem norm_pt (a b : ℝ) : ‖pt a b‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- Subtraction of points is coordinatewise: `pt a b - pt c d = pt (a - c) (b - d)`. Used in `dist_pt_le` and in `alg1_at` to compute the distances from the robots to the exit. -/
theorem pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := pt_ext rfl rfl

/-- If `(a - c) ^ 2 + (b - d) ^ 2 ≤ (s - t) ^ 2` then `dist (pt a b) (pt c d) ≤ dist s t`: a squared-coordinate form of a one-Lipschitz estimate. Used by `lip_of_pt` to prove `line1_lip`, `line2_lip` and `arc_lip`. -/
theorem dist_pt_le {a b c d s t : ℝ} (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ (s - t) ^ 2) :
    dist (pt a b) (pt c d) ≤ dist s t := by
  rw [dist_eq_norm, pt_sub, norm_pt, Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem lip_of_pt {f g : ℝ → ℝ} (h : ∀ s t, (f s - f t) ^ 2 + (g s - g t) ^ 2 ≤ (s - t) ^ 2) :
    LipschitzWith 1 (fun t => pt (f t) (g t)) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    simpa using dist_pt_le (h s t)

theorem lip_glue {g h : ℝ → P} {b : ℝ} (hg : LipschitzWith 1 g) (hh : LipschitzWith 1 h)
    (hb : g b = h b) : LipschitzWith 1 (fun t => if t ≤ b then g t else h t) := by
  have cross : ∀ s t, s ≤ b → b < t → dist (g s) (h t) ≤ dist s t := by
    intro s t hs ht
    calc dist (g s) (h t) ≤ dist (g s) (g b) + dist (h b) (h t) := by
          rw [hb]; exact dist_triangle _ _ _
      _ ≤ dist s b + dist b t := by
          gcongr
          · simpa using hg.dist_le_mul s b
          · simpa using hh.dist_le_mul b t
      _ = dist s t := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  simp only [NNReal.coe_one, one_mul]
  split_ifs with hs ht ht
  · simpa using hg.dist_le_mul s t
  · exact cross s t hs (not_le.1 ht)
  · rw [dist_comm, dist_comm s]; exact cross t s ht (not_le.1 hs)
  · simpa using hh.dist_le_mul s t


/-- `√3`, abbreviated. -/
abbrev s3 : ℝ := √3

theorem s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)
theorem s3_gt : 17 / 10 < s3 := by nlinarith [s3_sq, s3_pos]

/-- Phase 1 of robot `c`: straight from `O` towards `(c/√3, 1)`. -/
def line1 (c : ℝ) (t : ℝ) : P := pt (c * (t / 2)) (t * (s3 / 2))
/-- Phase 2: along the tangent from `(c/√3, 1)` to `(c√3/2, 1/2)`, from time `2/√3`. -/
def line2 (c : ℝ) (t : ℝ) : P :=
  pt (c * (s3 / 3 + (t - 2 * s3 / 3) / 2)) (1 - s3 / 2 * (t - 2 * s3 / 3))
/-- Phase 3: along the unit circle, clockwise for `c = 1`, from `(c√3/2, 1/2)` at time `√3`. -/
def arc (c : ℝ) (t : ℝ) : P := pt (c * cos (π / 6 - (t - s3))) (sin (π / 6 - (t - s3)))

/-- The path of robot `c ∈ {-1, 1}` in Algorithm 1. -/
def alg1Path (c : ℝ) (t : ℝ) : P :=
  if t ≤ 2 * s3 / 3 then line1 c t else if t ≤ s3 then line2 c t else arc c t

theorem line1_lip {c : ℝ} (hc : c ^ 2 = 1) : LipschitzWith 1 (line1 c) :=
  lip_of_pt fun s t => by nlinarith [s3_sq]

theorem line2_lip {c : ℝ} (hc : c ^ 2 = 1) : LipschitzWith 1 (line2 c) :=
  lip_of_pt fun s t => by nlinarith [s3_sq]

theorem arc_lip {c : ℝ} (hc : c ^ 2 = 1) : LipschitzWith 1 (arc c) :=
  lip_of_pt fun s t => by
    have h := one_sub_sq_div_two_le_cos (x := (π / 6 - (s - s3)) - (π / 6 - (t - s3)))
    rw [cos_sub] at h
    have e1 := sin_sq_add_cos_sq (π / 6 - (s - s3))
    have e2 := sin_sq_add_cos_sq (π / 6 - (t - s3))
    have : (π / 6 - (s - s3)) - (π / 6 - (t - s3)) = -(s - t) := by ring
    rw [this, neg_sq] at h
    nlinarith

theorem line1_join (c : ℝ) : line1 c (2 * s3 / 3) = line2 c (2 * s3 / 3) := by
  unfold line1 line2; congr 1
  · ring
  · nlinarith [s3_sq]

theorem line2_join (c : ℝ) : line2 c s3 = arc c s3 := by
  unfold line2 arc
  rw [sub_self, sub_zero, cos_pi_div_six, sin_pi_div_six]
  congr 1
  · ring
  · nlinarith [s3_sq]

theorem alg1Path_lip {c : ℝ} (hc : c ^ 2 = 1) : LipschitzWith 1 (alg1Path c) :=
  lip_glue (line1_lip hc) (lip_glue (line2_lip hc) (arc_lip hc) (line2_join c))
    (by simp only [line1_join, show 2 * s3 / 3 ≤ s3 by linarith [s3_pos], ↓reduceIte])

/-- The trajectory of robot `c` in Algorithm 1. -/
def alg1Traj (c : ℝ) (hc : c ^ 2 = 1) : Traj where
  pos := alg1Path c
  start := by
    have h0 : (0:ℝ) ≤ 2 * s3 / 3 := by positivity
    simp only [alg1Path, h0, ↓reduceIte]
    exact pt_ext (by simp [line1]) (by simp [line1])
  lip := alg1Path_lip hc

/-- **Algorithm 1** of [Kranakis2026Disk] (p. 6): robot `0` is the mirror image of robot `1`. -/
def alg1 : Team 2 := ![alg1Traj (-1) (by norm_num), alg1Traj 1 (by norm_num)]

theorem alg1Path_line2 (c : ℝ) {t : ℝ} (h1 : 2 * s3 / 3 ≤ t) (h2 : t ≤ s3) :
    alg1Path c t = line2 c t := by
  unfold alg1Path
  split_ifs with h
  · rw [le_antisymm h h1, line1_join]
  · rfl

theorem alg1Path_arc (c : ℝ) {t : ℝ} (h : s3 ≤ t) : alg1Path c t = arc c t := by
  unfold alg1Path
  split_ifs with h1 h2
  · linarith [s3_pos]
  · rw [le_antisymm h2 h, line2_join]
  · rfl

/-- Evacuation is bounded through any detection time `t`, not only the first one. -/
theorem evacTime_le_of_mem (T : Team 2) (x : P) {t : ℝ} (ht : t ∈ detectionTimes .all T x) :
    evacTime T x ≤ t + max ‖(T 0).pos t - x‖ ‖(T 1).pos t - x‖ := by
  have hτ : detTime .all T x ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ht
  have key : ∀ σ, ‖(T σ).pos (detTime .all T x) - x‖ ≤
      (t - detTime .all T x) + ‖(T σ).pos t - x‖ := by
    intro σ
    have h1 : dist ((T σ).pos (detTime .all T x)) ((T σ).pos t) ≤ dist (detTime .all T x) t := by
      simpa using (T σ).lip.dist_le_mul _ t
    rw [Real.dist_eq, abs_of_nonpos (by linarith), dist_eq_norm] at h1
    calc _ = ‖((T σ).pos (detTime .all T x) - (T σ).pos t) + ((T σ).pos t - x)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  unfold evacTime
  have := max_le_max (key 0) (key 1)
  rw [max_add_add_left] at this
  linarith

/-- If at time `t ≥ 0` the robots of Algorithm 1 stand at `(∓X, y)` and `|x₁| ≤ X`, the exit
`(x₁, y)` is detected by time `t` and evacuated by time `t + X + |x₁|`. -/
theorem alg1_at {t X y x1 : ℝ} (ht : 0 ≤ t) (hpos : ∀ c, alg1Path c t = pt (c * X) y)
    (hX : |x1| ≤ X) :
    Detects .all alg1 (pt x1 y) ∧ evacTime alg1 (pt x1 y) ≤ t + X + |x1| := by
  have h0 : (alg1 0).pos t = pt (-X) y := by simpa [alg1, alg1Traj] using hpos (-1)
  have h1 : (alg1 1).pos t = pt X y := by simpa [alg1, alg1Traj] using hpos 1
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hX
  have hmem : t ∈ detectionTimes .all alg1 (pt x1 y) := by
    refine ⟨ht, 0, 1, ⟨by decide, Or.inl rfl⟩, ?_⟩
    rw [h0, h1]
    rcases hX0.lt_or_eq with hXp | hXz
    · refine ⟨(x1 + X) / (2 * X), ⟨by apply div_nonneg <;> linarith [neg_abs_le x1], ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith [le_abs_self x1]
      · refine pt_ext ?_ ?_
        · simp [pt]; field_simp; ring
        · simp [pt]; ring
    · subst hXz
      have : x1 = 0 := abs_nonpos_iff.1 hX
      subst this
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, pt_ext (by simp [pt]) (by simp [pt])⟩
  refine ⟨⟨t, hmem⟩, (evacTime_le_of_mem alg1 _ hmem).trans ?_⟩
  rw [h0, h1, pt_sub, pt_sub, norm_pt, norm_pt, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs]
  have : max |-X - x1| |X - x1| ≤ X + |x1| := by
    apply max_le
    · rw [abs_le]; constructor <;> linarith [abs_nonneg x1, le_abs_self x1, neg_abs_le x1]
    · rw [abs_le]; constructor <;> linarith [abs_nonneg x1, le_abs_self x1, neg_abs_le x1]
  linarith

/-- The arc-phase inequality: `2 cos φ - φ ≤ √3 + π/6` for `-π/2 ≤ φ ≤ π/6`, with equality at
`φ = -π/6` (the worst exits `(±√3/2, -1/2)`). -/
theorem arc_ineq {φ : ℝ} (h1 : -(π / 2) ≤ φ) (_h2 : φ ≤ π / 6) :
    2 * cos φ - φ ≤ s3 + π / 6 := by
  set h := φ + π / 6 with hh
  have hφ : φ = h - π / 6 := by ring
  have hc : cos φ = s3 / 2 * cos h + 1 / 2 * sin h := by
    rw [hφ, cos_sub, cos_pi_div_six, sin_pi_div_six]; ring
  rw [hc]
  have hpi := Real.pi_le_four
  rcases le_or_gt 0 h with hpos | hneg
  · nlinarith [cos_le_one h, sin_le hpos, s3_pos]
  · set u := -h with hu
    have hu0 : 0 < u := by linarith
    have hu1 : u < π / 2 := by linarith
    have hcos : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, hu1⟩
    have htan := le_tan hu0.le hu1
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
    have hcu : cos h = cos u := by rw [hu, cos_neg]
    have hsu : sin h = -sin u := by rw [hu, sin_neg, neg_neg]
    rw [hcu, hsu]
    have hus : u ≤ s3 := by nlinarith [s3_gt]
    nlinarith [mul_le_mul_of_nonneg_right hus (sub_nonneg.2 (cos_le_one u))]

/-- **[Kranakis2026Disk] Theorem 2.2** (upper bound, Algorithm 1, p. 6) over `modelEvac`. -/
theorem two_disk_evacuation_upper (a : Assumptions) :
    RClaim (modelEvac a) (Bound.exact 2) Bound.finite Bound.finite
      (RBound.atMost (2 * Real.sqrt 3 + Real.pi / 3)) := by
  have main : ∀ x : P, ‖x‖ = 1 → Detects .all alg1 x ∧ evacTime alg1 x ≤ 2 * s3 + π / 3 := by
    intro x hx
    rw [eq_pt x] at hx ⊢
    set x1 := x 0
    set x2 := x 1
    rw [norm_pt, Real.sqrt_eq_one] at hx
    have hpi := Real.two_le_pi
    rcases le_or_gt (1 / 2) x2 with hA | hB
    · -- tangent phase (including the top exit `(0,1)`)
      have hx2 : x2 ≤ 1 := by nlinarith
      have hXa : |x1| ≤ s3 * (2 - x2) / 3 := by
        have : x1 ^ 2 ≤ (s3 * (2 - x2) / 3) ^ 2 := by nlinarith [s3_sq]
        exact abs_le.2 (abs_le_of_sq_le_sq' this (by nlinarith [s3_pos]))
      obtain ⟨hd, he⟩ := alg1_at (t := 2 * s3 / 3 * (2 - x2)) (X := s3 * (2 - x2) / 3) (y := x2) (x1 := x1)
        (by nlinarith [s3_pos])
        (fun c => by
          rw [alg1Path_line2 c (by nlinarith [s3_pos]) (by nlinarith [s3_pos])]
          unfold line2; congr 1
          · ring
          · nlinarith [s3_sq]) hXa
      refine ⟨hd, he.trans ?_⟩
      have : |x1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      nlinarith [s3_gt]
    · -- arc phase
      have hx2 : -1 ≤ x2 := by nlinarith
      have hx2' : x2 ≤ 1 := by linarith
      set φ := arcsin x2 with hφ
      have hφ1 := neg_pi_div_two_le_arcsin x2
      have hφ2 : φ ≤ π / 6 := by
        rw [hφ, arcsin_le_iff_le_sin ⟨hx2, hx2'⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
          sin_pi_div_six]; exact hB.le
      have hcos : cos φ = |x1| := by
        rw [hφ, cos_arcsin, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
      obtain ⟨hd, he⟩ := alg1_at (t := s3 + (π / 6 - φ)) (X := cos φ) (y := x2) (x1 := x1)
        (by linarith [s3_pos])
        (fun c => by
          rw [alg1Path_arc c (by linarith), arc]
          have : π / 6 - (s3 + (π / 6 - φ) - s3) = φ := by ring
          rw [this, hφ, sin_arcsin hx2 hx2']) hcos.ge
      refine ⟨hd, he.trans ?_⟩
      have := arc_ineq hφ1 hφ2
      rw [← hcos]; linarith
  refine ⟨alg1, fun _ => rfl, trivial, trivial, fun w => (main w.val w.property).2,
    ⟨⟨pt 0 1, by simp [norm_pt]⟩, trivial⟩, fun w _ => (main w.val w.property).1⟩

end
end MobilityMatters.Assemble.SegmentSearch
