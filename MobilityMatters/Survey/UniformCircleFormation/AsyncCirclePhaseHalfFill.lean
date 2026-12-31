module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayProgress
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialExitSector
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHandOffClean
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHfrCrossNeg

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Half-disk rays fill inside SED/3 (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1298
(parent piece `half_disk_freezes`, AsyncCirclePhaseHalfExit), within #1230.

Coordinator restub of 18 Dec 2026 (the #1650 finding of 30 Nov: case B can re-enter case A when a
principal ray holds a single robot). The statement now assumes `RaysTwo` at `t2`; the case of a
ray with one robot is `half_fill_single` (AsyncCirclePhaseHalfSingle). With two robots on every
principal ray, every case-B mover is a robot of the ray (angular distance 0), it moves radially
inward, collinearity and the ray counts never change, and `HalfCaseA` cannot come back.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, t2 to t3, both rays with two robots | `half_fill_rays` | PROVED |
| Lemma 5.3.6 p. 62, the configuration in unit principal coordinates | `hfr_cfg_of`, `HfrCfg` | PROVED (helper) |
| Lemma 5.3.6 p. 62, the case-B destination of each robot | `HfrCfg.dest_move`, `HfrCfg.dest_stay` | PROVED (helper) |
| Lemma 5.3.6 p. 62, legs at `t2` stay off the principal line | `hfr_start` | PROVED (helper) |
| Lemma 5.3.6 p. 62, one event keeps the run invariant | `hfr_step` | PROVED (helper) |
| Lemma 5.3.6 p. 62, fairness fills each case-B ray | `hfr_run` | PROVED (helper) |
| Lemma 5.3.6 p. 62, `HalfFilledAt` at `t3` | `hfr_final` | PROVED (helper) |

The proof fixes a unit principal direction `u` at `t2`. Robots on the principal line stay put
except the case-B mover of each empty ray, which walks radially to its point on `SEC/3`; the
other robots stay on their `EarlyRadial` legs of `t2`, which never reach the line. So the centre,
radius, ray counts and collinearity are kept, and by fairness (`halfShort_relay_reaches`) both
rays meet `SED/3` at some `t3`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Geometry helpers -/

/-- `|dot u v| ≤ ‖v‖` for a unit vector `u`. -/
theorem hfr_dot_le {u v : P} (hu : ‖u‖ = 1) : |dot u v| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm u v
  rw [hsd_inner_dot, hu, one_mul] at h
  exact h

/-- A Half-disk with principal unit direction `u` has robots at both ends `c ± R u` of the
principal line on `SEC`. -/
theorem hfr_end {S : Finset P} {u : P} (hu : ‖u‖ = 1) (hR : 0 < radius S) (hne : S.Nonempty)
    (hp : ∀ z ∈ S, cross u (z - center S) ≤ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    center S + (σ * radius S) • u ∈ S := by
  have hsed := isSED_center hne
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  by_contra hno
  let w : P := WithLp.toLp 2 ![u.ofLp 1, -u.ofLp 0]
  have hw : ∀ z : P, dot w z = -cross u z := by
    intro z
    simp [w, dot, cross]
    ring
  set ε : ℝ := ∑ z ∈ S, (radius S + 1) / |cross u (z - center S)| with hε
  apply rif_move hsed (d := -(σ • u) + ε • w)
  intro e he hde
  have hdot : dot (-(σ • u) + ε • w) (e - center S) =
      -σ * dot u (e - center S) - ε * cross u (e - center S) := by
    have := hw (e - center S)
    simp only [dot, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linear_combination ε * this
  rw [hdot]
  by_cases hcr : cross u (e - center S) = 0
  · have hline := hs_on_line (center S) u e hu hcr
    have hd := hs_dist_line (center S) u (dot u (e - center S)) hu
    rw [← hline, hde] at hd
    rw [hcr, mul_zero, sub_zero]
    have hcase : dot u (e - center S) = σ * radius S ∨ dot u (e - center S) = -(σ * radius S) := by
      rcases (abs_eq hR.le).1 hd.symm with ha | ha <;> rcases hσ with rfl | rfl <;>
        simp only [one_mul, neg_mul, neg_neg] <;> simp [ha]
    rcases hcase with h1 | h1
    · exfalso
      rw [h1] at hline
      exact hno (hline ▸ he)
    · rw [h1]
      have : -σ * -(σ * radius S) = radius S := by
        rw [neg_mul_neg, ← mul_assoc, hσ2, one_mul]
      rw [this]
      exact hR
  · have hneg : cross u (e - center S) < 0 := lt_of_le_of_ne (hp e he) hcr
    have habs : |cross u (e - center S)| = -cross u (e - center S) := abs_of_neg hneg
    have hpos : 0 < |cross u (e - center S)| := abs_pos.2 hcr
    have hεge : (radius S + 1) / |cross u (e - center S)| ≤ ε :=
      Finset.single_le_sum (f := fun z => (radius S + 1) / |cross u (z - center S)|)
        (fun z _ => div_nonneg (by linarith) (abs_nonneg _)) he
    have hεc : radius S + 1 ≤ ε * (-cross u (e - center S)) := by
      rw [← habs]
      have := mul_le_mul_of_nonneg_right hεge hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have hdl : |dot u (e - center S)| ≤ radius S := by
      have := hfr_dot_le (v := e - center S) hu
      rw [← dist_eq_norm, hde] at this
      exact this
    have hσd : -σ * dot u (e - center S) ≥ -radius S := by
      have h1 : |σ * dot u (e - center S)| = |dot u (e - center S)| := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
      have h2 := le_abs_self (σ * dot u (e - center S))
      rw [neg_mul]
      linarith
    nlinarith

/-- `cross` and `dot` give the clockwise angle. -/
theorem hfr_trig (c a b : P) : ∃ K : ℝ, 0 ≤ K ∧
    cross (a - c) (b - c) = -K * Real.sin (cw c a b) ∧
    dot (a - c) (b - c) = K * Real.cos (cw c a b) :=
  dup_trig c a b

/-- If the cross product of the vectors from `c` to `a` and from `c` to `b` is negative, then the clockwise angle `cw c a b` from `a` to `b` about `c` lies strictly between `0` and `Real.pi`. -/
theorem hfr_cross_neg {c a b : P} (h : cross (a - c) (b - c) < 0) :
    0 < cw c a b ∧ cw c a b < Real.pi := dup_cross_neg h

/-- If the cross product of the vectors from `c` to `a` and from `c` to `b` is positive, then the clockwise angle `cw c a b` from `a` to `b` about `c` exceeds `Real.pi`. -/
theorem hfr_cross_pos {c a b : P} (h : 0 < cross (a - c) (b - c)) : Real.pi < cw c a b := dup_cross_pos h

/-- The squared dot and cross products of `X` and `Q` add to the squared product of their norms, for any vectors `X Q : P` and with no further hypotheses. -/
theorem hfr_dc_sq (X Q : P) : dot X Q ^ 2 + cross X Q ^ 2 = (‖X‖ * ‖Q‖) ^ 2 :=
  dup_dc_sq X Q

/-- If `X` is nonzero and `cross X Q = 0`, so `Q` is parallel to `X`, then `Q` is the scalar multiple `(dot X Q / dot X X) • X` of `X`. -/
theorem hfr_par {X Q : P} (hX : X ≠ 0) (h : cross X Q = 0) :
    Q = (dot X Q / dot X X) • X :=
  dup_par hX h

/-- The clockwise angle from `x` to itself about `c` is `0`. -/
theorem hfr_cw_self (c x : P) : cw c x x = 0 :=
  dup_cw_self c x

/-- Along a chord turning clockwise by less than `π`, the clockwise angle from the start grows to
the end and the chord avoids the centre. -/
theorem hfr_cw_seg {c x q y : P} (hx : x ≠ c) (hq : q ≠ c) (hlt : cw c x q < Real.pi)
    (hy : y ∈ segment ℝ x q) : y ≠ c ∧ cw c x y ≤ cw c x q :=
  dup_cw_seg hx hq hlt hy

/-- If `a - c` and `z - c` lie on the same ray from `c` (`SameRay`) and both `a` and `z` differ from `c`, then `a` and `z` have the same angle `argAt c` about `c`. -/
theorem hfr_arg_eq {c a z : P} (h : SameRay ℝ (a - c) (z - c)) (ha : a ≠ c) (hz : z ≠ c) :
    argAt c a = argAt c z :=
  dup_arg_eq h ha hz

/-- From any point, one of two antipodal directions is clockwise within `π`. -/
theorem hfr_half_pi {c e e' : P} (x : P) (hee : e' - c = -(e - c)) (hec : e ≠ c) :
    cw c x e < Real.pi ∨ cw c x e' < Real.pi :=
  dup_half_pi x hee hec

/-- A leg inside its sector (`SameSector` with two antipodal robots `e`, `e'` among the others)
avoids the centre and the rays of all other robots. -/
theorem hfr_clean {c x q e e' : P} {E : Finset P} (hx : x ≠ c) (hq : q ≠ c)
    (hE : ∀ z ∈ E, z ≠ c) (he : e ∈ E) (he' : e' ∈ E) (hee : e' - c = -(e - c)) (hec : e ≠ c)
    (hS : SameSector c E x q) :
    ∀ a ∈ segment ℝ x q, a ≠ c ∧ ∀ z ∈ E, ¬ SameRay ℝ (a - c) (z - c) := dup_clean hx hq hE he he' hee hec hS

/-- A point off the line through `c` along `u` (the cross product never vanishes on a segment)
keeps its side. -/
theorem hfr_cross_seg_neg {c u x q : P} (hx : cross u (x - c) < 0)
    (hne : ∀ a ∈ segment ℝ x q, cross u (a - c) ≠ 0) :
    ∀ a ∈ segment ℝ x q, cross u (a - c) < 0 := by
  have hcomb : ∀ α β : ℝ, α + β = 1 →
      cross u (α • x + β • q - c) = α * cross u (x - c) + β * cross u (q - c) := by
    intro α β hαβ
    have : α • x + β • q - c = α • (x - c) + β • (q - c) := by
      have : α • (x - c) + β • (q - c) = α • x + β • q - (α + β) • c := by
        simp only [smul_sub, add_smul]; abel
      rw [this, hαβ, one_smul]
    rw [this]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hq : cross u (q - c) < 0 := by
    by_contra hq
    push Not at hq
    have hq0 : cross u (q - c) ≠ 0 := hne q (right_mem_segment ℝ x q)
    have hqp : 0 < cross u (q - c) := lt_of_le_of_ne hq (Ne.symm hq0)
    set b := cross u (x - c) / (cross u (x - c) - cross u (q - c)) with hb
    have hden : cross u (x - c) - cross u (q - c) < 0 := by linarith
    have hb0 : 0 < b := div_pos_of_neg_of_neg hx hden
    have hb1 : b < 1 := by
      rw [hb, div_lt_one_of_neg hden]; linarith
    apply hne ((1 - b) • x + b • q) ⟨1 - b, b, by linarith, hb0.le, by ring, rfl⟩
    have hd0 := hden.ne
    rw [hcomb _ _ (by ring), hb]
    field_simp
    ring
  intro a ha
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := ha
  rw [hcomb α β hαβ]
  rcases hα.lt_or_eq with h | h
  · nlinarith
  · have : β = 1 := by linarith
    rw [← h, this]; linarith

/-- A point of the principal line other than the centre is co-radial with one of its ends. -/
theorem hfr_line_coradial {c u a : P} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) (hac : a ≠ c)
    (h : cross u (a - c) = 0) :
    SameRay ℝ (a - c) (c + R • u - c) ∨ SameRay ℝ (a - c) (c - R • u - c) := by
  have hl := hs_on_line c u a hu h
  set μ := dot u (a - c)
  have hae : a - c = μ • u := by rw [hl, add_sub_cancel_left]
  have hμ : μ ≠ 0 := by
    intro h0
    apply hac
    rw [hl]
    show c + μ • u = c
    rw [h0, zero_smul, add_zero]
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · right
    rw [hae, sub_sub_cancel_left]
    exact Or.inr (Or.inr ⟨R, -μ, hR, by linarith, by
      rw [smul_smul, smul_neg, smul_smul, ← neg_smul]; congr 1; ring⟩)
  · left
    rw [hae, add_sub_cancel_left]
    exact Or.inr (Or.inr ⟨R, μ, hR, hpos, by rw [smul_smul, smul_smul, mul_comm]⟩)

/-! ## The configuration during procedure Half-disk, case B -/

/-- `x` is the case-B mover of the principal ray of sign `σ` along `u`: the ray holds no robot in
`SED/3` and `x` is its robot closest to the centre. -/
def HfrMover (S : Finset P) (u x : P) (σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ rayPts S u σ, ¬ InSED3 S z) ∧ ClosestIn S (rayPts S u σ) x

/-- The shape of the configuration between `t2` and `t3`: Half-disk along the unit direction `u`
with both ends `c ± R u` occupied, no robot at the centre, two robots on each principal ray, and
not in case A. -/
structure HfrCfg (S : Finset P) (c u : P) (R : ℝ) : Prop where
  unit : ‖u‖ = 1
  rpos : 0 < R
  center_eq : center S = c
  radius_eq : radius S = R
  card5 : 5 ≤ S.card
  sec_mem : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ∈ S
  side : ∀ z ∈ S, cross u (z - c) ≤ 0
  not_center : c ∉ S
  rays : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 2 ≤ (rayPts S u σ).card
  notA : (∃ z ∈ S, cross u (z - c) ≠ 0) ∨ ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 3 ≤ (rayPts S u σ).card

/-- When `center S = c` and `u` is a unit vector, membership in the principal ray `rayPts S u σ` is equivalent to `z ∈ S` together with a representation `z = c + a • u` for some `a` with `0 < σ * a`, i.e. on the `σ`-signed side of `c` along `u`. -/
theorem hfr_ray_mem {S : Finset P} {c u z : P} (hc : center S = c) (hu : ‖u‖ = 1) (σ : ℝ) :
    z ∈ rayPts S u σ ↔ z ∈ S ∧ ∃ a : ℝ, 0 < σ * a ∧ z = c + a • u := by
  unfold rayPts
  rw [Finset.mem_filter, hc]
  constructor
  · rintro ⟨hz, h0, h1⟩
    exact ⟨hz, dot u (z - c), h1, hs_on_line _ _ _ hu h0⟩
  · rintro ⟨hz, a, ha, rfl⟩
    exact ⟨hz, hst_cross_axis c u a, by rw [hst_dot_axis c u hu]; exact ha⟩

/-- If `σ` and `σ'` are each `1` or `-1` and both `σ * a` and `σ' * a` are positive, then `σ = σ'`: a nonzero real `a` determines the sign. -/
theorem hfr_sign_eq {σ σ' a : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h : 0 < σ * a) (h' : 0 < σ' * a) : σ = σ' := by
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- The `SEC` endpoint `c + (σ * R) • u`, for a unit vector `u`, `0 < R` and `σ = 1` or `σ = -1`, is at distance `R` from `c`. -/
theorem hfr_sec_dist {c u : P} (hu : ‖u‖ = 1) {R σ : ℝ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) :
    dist (c + (σ * R) • u) c = R := by
  rw [hs_dist_line c u _ hu]
  rcases hσ with rfl | rfl <;> simp [abs_of_pos hR]

/-- In an `HfrCfg S c u R` configuration, every `z ∈ S` lies within distance `R` of the centre `c`, using `hC.center_eq` and `hC.radius_eq`. -/
theorem HfrCfg.dist_le {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {z : P}
    (hz : z ∈ S) : dist z c ≤ R := by
  have := (isSED_center ⟨z, hz⟩).1 z hz
  rwa [hC.center_eq, hC.radius_eq] at this

/-- In an `HfrCfg S c u R` configuration, every `z ∈ S` is either on the principal line through `c` in direction `u`, as `z = c + a • u` with `a ≠ 0` and `|a| ≤ R`, or strictly off that line, with `cross u (z - c) < 0`. -/
theorem HfrCfg.point {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {z : P}
    (hz : z ∈ S) : (∃ a : ℝ, a ≠ 0 ∧ z = c + a • u ∧ |a| ≤ R) ∨ cross u (z - c) < 0 := by
  by_cases h : cross u (z - c) = 0
  · left
    have hl := hs_on_line c u z hC.unit h
    refine ⟨dot u (z - c), ?_, hl, ?_⟩
    · intro h0
      apply hC.not_center
      have : z = c := by rw [hl, h0, zero_smul, add_zero]
      exact this ▸ hz
    · have := hs_dist_line c u (dot u (z - c)) hC.unit
      rw [← hl] at this
      rw [← this]
      exact hC.dist_le hz
  · right
    exact lt_of_le_of_ne (hC.side z hz) h

/-- A point of a principal ray other than its end on `SEC` is strictly inside `SED`. -/
theorem HfrCfg.ray_lt {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : P} (hz : z ∈ rayPts S u σ) (hne : z ≠ c + (σ * R) • u) :
    dist z c < R := by
  obtain ⟨hzS, a, ha, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 hz
  have hle := hC.dist_le hzS
  rw [hs_dist_line c u a hC.unit] at hle ⊢
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have : a = σ * R := by
      rcases hσ with rfl | rfl
      · rw [abs_of_pos (by linarith)] at h; linarith
      · rw [abs_of_neg (by linarith)] at h; linarith
    exact hne (by rw [this])

/-- In an `HfrCfg S c u R` configuration, for `σ = 1` or `σ = -1` and `z ∈ S`, the angle `theta S (c + (σ * R) • u) z` from the `SEC` endpoint on the `σ` ray is `0` exactly when `z` lies on that principal ray, i.e. `z ∈ rayPts S u σ`. -/
theorem HfrCfg.theta_zero {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : P} (hz : z ∈ S) :
    theta S (c + (σ * R) • u) z = 0 ↔ z ∈ rayPts S u σ := by
  have hσR : σ * R ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hC.rpos.ne'
  rcases hC.point hz with ⟨a, ha0, rfl, -⟩ | hoff
  · have h := hst_theta_axis (S := S) hC.unit hσR ha0
    rw [hC.center_eq] at h
    rw [h, hfr_ray_mem hC.center_eq hC.unit σ]
    have hiff : 0 < σ * R * a ↔ 0 < σ * a := by
      rw [show σ * R * a = R * (σ * a) by ring]
      exact mul_pos_iff_of_pos_left hC.rpos
    constructor
    · intro h0
      split_ifs at h0 with h1
      · exact ⟨hz, a, hiff.1 h1, rfl⟩
      · exact absurd h0 Real.pi_ne_zero
    · rintro ⟨-, a', ha', heq⟩
      have : a = a' := hsr_coef hC.unit heq
      subst this
      rw [ite_eq_left (hiff.2 ha')]
  · have h := hst_theta_off_axis (S := S) (v := u) hσR (by rw [hC.center_eq]; exact hoff.ne)
    rw [hC.center_eq] at h
    constructor
    · intro h0; linarith [h.1]
    · intro hr
      unfold rayPts at hr
      rw [Finset.mem_filter, hC.center_eq] at hr
      exact absurd hr.2.1 hoff.ne

/-- In an `HfrCfg S c u R` configuration, every principal direction `w` of `S` is a
nonzero scalar multiple of the unit direction `u`. The hypothesis `hw` says `w ≠ 0` and
every point of `S` lies on the non-positive side of the line through `center S` in
direction `w`; the configuration supplies the two `SEC` endpoints `c ± R u` in `S`, whose
positions force `w` to be parallel to `u`, and `hw` excludes the zero multiple. -/
theorem HfrCfg.principal {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {w : P}
    (hw : IsPrincipalDir S w) : ∃ l : ℝ, l ≠ 0 ∧ w = l • u := by
  obtain ⟨hw0, hwle⟩ := hw
  have h1 := hwle _ (hC.sec_mem 1 (Or.inl rfl))
  have h2 := hwle _ (hC.sec_mem (-1) (Or.inr rfl))
  rw [hC.center_eq, add_sub_cancel_left, rif_cross_smul] at h1 h2
  have hR := hC.rpos
  have hdv : cross w u = 0 := by
    rcases lt_trichotomy (cross w u) 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have hvd : cross u w = 0 := by simp only [cross] at hdv ⊢; linarith
  have hdeq : w = dot u w • u := by
    simpa only [sub_zero, zero_add] using
      hs_on_line 0 u w hC.unit (by simpa only [sub_zero] using hvd)
  refine ⟨dot u w, fun h0 => hw0 ?_, hdeq⟩
  rw [hdeq, h0, zero_smul]

/-- Rescaling the direction of a principal ray rescales its sign parameter: for `l ≠ 0`,
the ray of sign `s` along `l • u` is the ray of sign `s * l` along `u`, since the dot
product against `l • u` is `l` times the dot product against `u`. -/
theorem hfr_ray_smul (S : Finset P) (u : P) {l : ℝ} (hl : l ≠ 0) (s : ℝ) :
    rayPts S (l • u) s = rayPts S u (s * l) := by
  unfold rayPts
  apply Finset.filter_congr
  intro z _
  rw [hs_cross_smul_left, hs_dot_smul_left, mul_eq_zero, or_iff_right hl, mul_assoc]

/-- Two sign parameters with the same sign give the same principal ray: if `0 < s * t`
then `rayPts S u s = rayPts S u t`, because both positivity conditions `0 < s * a` and
`0 < t * a` select the same side of the centre along `u`. -/
theorem hfr_ray_scale (S : Finset P) (u : P) {s t : ℝ} (h : 0 < s * t) :
    rayPts S u s = rayPts S u t := by
  unfold rayPts
  apply Finset.filter_congr
  intro z _
  refine and_congr_right fun _ => ?_
  rcases mul_pos_iff.1 h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left ht]
  · constructor <;> intro h' <;> nlinarith

/-- A principal ray along a rescaled direction `l • u` is a principal ray of sign `1`
or `-1` along `u`: given `l ≠ 0` and `s = 1` or `s = -1`, there is `σ = 1` or `σ = -1`
with `rayPts S (l • u) s = rayPts S u σ`, taking `σ = s` when `l > 0` and `σ = -s` when
`l < 0`, so the sign flips exactly when the rescaling reverses the direction. -/
theorem hfr_ray_w (S : Finset P) (u : P) {l : ℝ} (hl : l ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ rayPts S (l • u) s = rayPts S u σ := by
  rw [hfr_ray_smul S u hl]
  rcases lt_or_gt_of_ne hl with h | h
  · refine ⟨-s, by rcases hs with rfl | rfl <;> norm_num, hfr_ray_scale S u ?_⟩
    rcases hs with rfl | rfl <;> nlinarith
  · refine ⟨s, hs, hfr_ray_scale S u ?_⟩
    rcases hs with rfl | rfl <;> nlinarith

/-- The converse direction of `hfr_ray_w`: given `l ≠ 0` and `σ = 1` or `σ = -1`,
there is a sign `s = 1` or `s = -1` with `rayPts S (l • u) s = rayPts S u σ`, taking
`s = σ` when `l > 0` and `s = -σ` when `l < 0`. -/
theorem hfr_ray_w' (S : Finset P) (u : P) {l : ℝ} (hl : l ≠ 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ rayPts S (l • u) s = rayPts S u σ := by
  rcases lt_or_gt_of_ne hl with h | h
  · refine ⟨-σ, by rcases hσ with rfl | rfl <;> norm_num, ?_⟩
    rw [hfr_ray_smul S u hl]
    exact hfr_ray_scale S u (by rcases hσ with rfl | rfl <;> nlinarith)
  · refine ⟨σ, hσ, ?_⟩
    rw [hfr_ray_smul S u hl]
    exact hfr_ray_scale S u (by rcases hσ with rfl | rfl <;> nlinarith)

/-- In an `HfrCfg S c u R` configuration no principal direction `w` is in case A:
`HalfCaseA S w` would require all robots collinear along `w` and some principal ray of
`w` to hold fewer than three robots, whereas `hC.notA` gives either a robot off the
principal line or at least three robots on each ray of `u`, and `hfr_ray_w` transfers
the ray count from `w` back to `u`. -/
theorem HfrCfg.notCaseA {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {w : P}
    (hw : IsPrincipalDir S w) : ¬ HalfCaseA S w := by
  obtain ⟨l, hl, rfl⟩ := hC.principal hw
  rintro ⟨hcol, s, hs, hcard⟩
  rcases hC.notA with ⟨z, hz, hzc⟩ | h3
  · have := hcol z hz
    rw [hs_cross_smul_left, hC.center_eq] at this
    exact hzc ((mul_eq_zero.1 this).resolve_left hl)
  · obtain ⟨σ, hσ, heq⟩ := hfr_ray_w S u hl hs
    rw [heq] at hcard
    exact absurd (h3 σ hσ) (not_le.2 hcard)

/-- In an `HfrCfg S c u R` configuration, case B along a principal direction `w` is the
same, up to rescaling the direction, as case B along the unit direction `u`: `HalfCaseB S w`
holds exactly when some sign `σ = 1` or `σ = -1` has no robot of `rayPts S u σ` in
`SED/3`, transferred between `w` and `u` by `hfr_ray_w` and `hfr_ray_w'` via
`HfrCfg.principal`. -/
theorem HfrCfg.caseB_iff {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {w : P}
    (hw : IsPrincipalDir S w) :
    HalfCaseB S w ↔ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z := by
  obtain ⟨l, hl, rfl⟩ := hC.principal hw
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨σ, hσ, heq⟩ := hfr_ray_w S u hl hs
    rw [heq] at h
    exact ⟨σ, hσ, h⟩
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨s, hs, heq⟩ := hfr_ray_w' S u hl hσ
    refine ⟨s, hs, ?_⟩
    rw [heq]
    exact h

/-- The antipodal foot of a `SEC` endpoint is at one third of the radius on the same
ray: for `σ = 1` or `σ = -1`, `antiFoot S (c + (σ * R) • u) = c + (σ * (R / 3)) • u`,
using `center S = c`, `radius S = R` and `|σ * R| = R`. -/
theorem HfrCfg.antiFoot_sec {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : antiFoot S (c + (σ * R) • u) = c + (σ * (R / 3)) • u := by
  have h := hst_anti_axis (S := S) hC.unit (σ * R)
  rw [hC.center_eq, hC.radius_eq] at h
  rw [h]
  have hR := hC.rpos
  have habs : |σ * R| = R := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hR]
  rw [habs, div_mul_eq_mul_div]
  congr 2
  rw [div_eq_iff hR.ne']
  ring

/-- Under the case-B hypothesis `hB` (some `σ = 1` or `σ = -1` has no robot of
`rayPts S u σ` in `SED/3`), the Half-disk moves for `x ∈ S` along any principal
direction `w` are exactly the points `c + (σ * (R / 3)) • u` for which `x` is the
case-B mover of the `σ`-ray: `HfrMover S u x σ`, i.e. `σ = ±1`, the ray has no robot
in `SED/3`, and `x` is a robot of the ray closest to the centre. The case-A branch is
excluded by `HfrCfg.notCaseA`, and the destination is `antiFoot` of the ray's `SEC`
endpoint by `HfrCfg.antiFoot_sec`. -/
theorem HfrCfg.moves {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    {w x : P} (hw : IsPrincipalDir S w) (hx : x ∈ S) :
    halfDiskMoves S w x = {y | ∃ σ, HfrMover S u x σ ∧ y = c + (σ * (R / 3)) • u} := by
  have hnA := hC.notCaseA hw
  have hBw := (hC.caseB_iff hw).2 hB
  obtain ⟨l, hl, rfl⟩ := hC.principal hw
  have hR := hC.rpos
  unfold halfDiskMoves
  rw [ite_eq_right hnA, ite_eq_left hBw]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, hnone, e, heray, heSEC, hxe, hmin, htie, rfl⟩
    obtain ⟨σ, hσ, heq⟩ := hfr_ray_w S u hl hs
    rw [heq] at hnone heray
    obtain ⟨heS, a, ha, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 heray
    have hea : a = σ * R := by
      have h := heSEC
      unfold OnSEC at h
      rw [hC.center_eq, hC.radius_eq, hs_dist_line c u a hC.unit] at h
      rcases hσ with rfl | rfl
      · rw [abs_of_pos (by linarith)] at h; linarith
      · rw [abs_of_neg (by linarith)] at h; linarith
    subst hea
    obtain ⟨z0, hz0, hz0e⟩ := Finset.exists_mem_ne
      (lt_of_lt_of_le one_lt_two (hC.rays σ hσ)) (c + (σ * R) • u)
    have hz0S : z0 ∈ S := (Finset.mem_filter.1 hz0).1
    have hth0 := (hC.theta_zero hσ hz0S).2 hz0
    have hthx : theta S (c + (σ * R) • u) x = 0 := by
      have h1 := hmin z0 hz0S hz0e
      rw [hth0] at h1
      exact le_antisymm h1 (EuclideanGeometry.angle_nonneg _ _ _)
    have hxray := (hC.theta_zero hσ hx).1 hthx
    refine ⟨σ, ⟨hσ, hnone, hxray, fun z hz => ?_⟩, hC.antiFoot_sec hσ⟩
    have hzS : z ∈ S := (Finset.mem_filter.1 hz).1
    by_cases hze : z = c + (σ * R) • u
    · rw [hze, hC.center_eq, hfr_sec_dist hC.unit hR hσ]
      exact hC.dist_le hx
    · exact htie z hzS hze (by rw [(hC.theta_zero hσ hzS).2 hz, hthx])
  · rintro ⟨σ, ⟨hσ, hnone, hxray, hclose⟩, rfl⟩
    obtain ⟨s, hs, heq⟩ := hfr_ray_w' S u hl hσ
    have heS := hC.sec_mem σ hσ
    have heray : c + (σ * R) • u ∈ rayPts S u σ :=
      (hfr_ray_mem hC.center_eq hC.unit σ).2
        ⟨heS, σ * R, by rcases hσ with rfl | rfl <;> nlinarith, rfl⟩
    obtain ⟨z0, hz0, hz0e⟩ := Finset.exists_mem_ne
      (lt_of_lt_of_le one_lt_two (hC.rays σ hσ)) (c + (σ * R) • u)
    have hd0 := hC.ray_lt hσ hz0 hz0e
    have hxd : dist x c < R := by
      have := hclose z0 hz0
      rw [hC.center_eq] at this
      linarith
    have hthx := (hC.theta_zero hσ hx).2 hxray
    refine ⟨s, hs, by rw [heq]; exact hnone, c + (σ * R) • u, by rw [heq]; exact heray, ?_, ?_,
      ?_, ?_, (hC.antiFoot_sec hσ).symm⟩
    · unfold OnSEC
      rw [hC.center_eq, hC.radius_eq]
      exact hfr_sec_dist hC.unit hR hσ
    · intro h
      rw [h, hfr_sec_dist hC.unit hR hσ] at hxd
      exact lt_irrefl _ hxd
    · intro z _ _
      rw [hthx]
      exact EuclideanGeometry.angle_nonneg _ _ _
    · intro z hz _ hth
      rw [hthx] at hth
      exact hclose z ((hC.theta_zero hσ hz).1 hth)

/-- Under the case-B hypothesis `hB`, the generic step `genStep W Fs Cr S x` for `x ∈ S`
is the same set as `HfrCfg.moves`, independently of the walker, finish and
critical rules `W`, `Fs`, `Cr`: the configuration is not regular and not pre-regular
(at least three robots are collinear on the principal line), is not central, and `u`
is a principal direction, so the step reduces to `halfDiskMoves` along `u`. -/
theorem HfrCfg.genStep_eq {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hx : x ∈ S) :
    genStep W Fs Cr S x = {y | ∃ σ, HfrMover S u x σ ∧ y = c + (σ * (R / 3)) • u} := by
  have hu0 : u ≠ 0 := by
    intro h
    have := hC.unit
    rw [h, norm_zero] at this
    norm_num at this
  have hline : 3 ≤ (S.filter fun z => cross u (z - c) = 0).card := by
    have hsub : insert (c + (-1 * R) • u) (rayPts S u 1) ⊆
        S.filter fun z => cross u (z - c) = 0 := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact Finset.mem_filter.2 ⟨hC.sec_mem (-1) (Or.inr rfl), hst_cross_axis c u _⟩
      · unfold rayPts at hz
        rw [Finset.mem_filter, hC.center_eq] at hz
        exact Finset.mem_filter.2 ⟨hz.1, hz.2.1⟩
    have hnot : c + (-1 * R) • u ∉ rayPts S u 1 := by
      intro h
      obtain ⟨-, a, ha, heq⟩ := (hfr_ray_mem hC.center_eq hC.unit 1).1 h
      have := hsr_coef hC.unit heq
      nlinarith [hC.rpos]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    linarith [hC.rays 1 (Or.inl rfl)]
  obtain ⟨hreg, hpre⟩ := halfShort_collinear_not_polygon hC.card5 hu0 hline
  have hcen : ¬ IsCentral S := by
    unfold IsCentral
    rw [hC.center_eq]
    exact hC.not_center
  have hprin : IsPrincipalDir S u :=
    ⟨hu0, fun z hz => by rw [hC.center_eq]; exact hC.side z hz⟩
  unfold genStep
  rw [ite_eq_right hreg, ite_eq_right hpre, ite_eq_right hcen, ite_eq_left ⟨u, hprin⟩]
  ext y
  unfold halfDiskDest
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hy⟩
    rw [hC.moves hB hw hx] at hy
    exact hy
  · intro hy
    exact ⟨u, hprin, by rw [hC.moves hB hprin hx]; exact hy⟩

/-- The case-B mover sign is unique: if `x` is the case-B mover of both the `σ`-ray
and the `σ'`-ray along `u` (with `center S = c` and `u` unit), then `σ = σ'`, since `x`
lies on both rays, hence has the same scalar coordinate along `u`, and both positivity
conditions `0 < σ * a` and `0 < σ' * a` force the two signs to agree. -/
theorem hfr_mover_unique {S : Finset P} {c u x : P} (hc : center S = c) (hu : ‖u‖ = 1)
    {σ σ' : ℝ} (h : HfrMover S u x σ) (h' : HfrMover S u x σ') : σ = σ' := by
  obtain ⟨-, a, ha, hxa⟩ := (hfr_ray_mem hc hu σ).1 h.2.2.1
  obtain ⟨-, a', ha', hxa'⟩ := (hfr_ray_mem hc hu σ').1 h'.2.2.1
  have : a = a' := hsr_coef hu (hxa.symm.trans hxa')
  subst this
  exact hfr_sign_eq h.1 h'.1 ha ha'

/-- The case-B mover of a ray is sent to the point of the ray on `SEC/3`. -/
theorem HfrCfg.dest_move {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hx : x ∈ S) {σ : ℝ}
    (hm : HfrMover S u x σ) : genDest W Fs Cr S x = {c + (σ * (R / 3)) • u} := by
  have hset : {y | ∃ σ', HfrMover S u x σ' ∧ y = c + (σ' * (R / 3)) • u} =
      ({c + (σ * (R / 3)) • u} : Set P) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ', hm', rfl⟩
      rw [hfr_mover_unique hC.center_eq hC.unit hm' hm]
    · rintro rfl
      exact ⟨σ, hm, rfl⟩
  rw [genDest, hC.genStep_eq hB W Fs Cr hx, hset, orStay, ite_eq_left (Set.singleton_nonempty _)]

/-- Every other robot is told to stay. -/
theorem HfrCfg.dest_stay {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hx : x ∈ S)
    (hm : ∀ σ, ¬ HfrMover S u x σ) : genDest W Fs Cr S x = {x} := by
  have hset : {y | ∃ σ', HfrMover S u x σ' ∧ y = c + (σ' * (R / 3)) • u} = (∅ : Set P) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ', hm', -⟩
    exact hm σ' hm'
  rw [genDest, hC.genStep_eq hB W Fs Cr hx, hset, orStay, ite_eq_right Set.not_nonempty_empty]

/-! ## Rays from the centre -/

/-- For a sign `σ = 1` or `σ = -1`, positivity of `σ * b` means `b` has the sign `σ`
(`b > 0` if `σ = 1`, `b < 0` if `σ = -1`), so `|b| = σ * b`. -/
theorem hfr_abs_sign {σ b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * b) : |b| = σ * b := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at h ⊢
    exact abs_of_pos h
  · rw [abs_of_neg (by linarith)]
    ring

/-- A point `z` of the principal ray `rayPts S u σ`, when `center S = c`, lies on the principal line through `c` in direction `u`: its offset `z - c` has vanishing cross product with `u`. The sign `σ` is not used. -/
theorem hfr_ray_line {S : Finset P} {c u z : P} (hc : center S = c) {σ : ℝ}
    (hz : z ∈ rayPts S u σ) : cross u (z - c) = 0 := by
  unfold rayPts at hz
  rw [Finset.mem_filter, hc] at hz
  exact hz.2.1

/-- In an `HfrCfg S c u R` configuration, a point `z` lying on both principal rays `rayPts S u σ` and `rayPts S u σ'`, with `σ` and `σ'` each `1` or `-1`, determines the sign uniquely: `σ = σ'`. -/
theorem hfr_ray_sign {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {σ σ' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) {z : P} (hz : z ∈ rayPts S u σ)
    (hz' : z ∈ rayPts S u σ') : σ = σ' := by
  obtain ⟨-, a, ha, hza⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 hz
  obtain ⟨-, a', ha', hza'⟩ := (hfr_ray_mem hC.center_eq hC.unit σ').1 hz'
  have : a = a' := hsr_coef hC.unit (hza.symm.trans hza')
  subst this
  exact hfr_sign_eq hσ hσ' ha ha'

/-- In an `HfrCfg S c u R` configuration, points `z` and `w` on the same principal ray `rayPts S u σ` (`σ = 1` or `σ = -1`) at the same distance from the centre `c` coincide: `z = w`. -/
theorem HfrCfg.ray_inj {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z w : P} (hz : z ∈ rayPts S u σ) (hw : w ∈ rayPts S u σ)
    (hd : dist z c = dist w c) : z = w := by
  obtain ⟨-, a, ha, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 hz
  obtain ⟨-, b, hb, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 hw
  rw [hs_dist_line c u a hC.unit, hs_dist_line c u b hC.unit, hfr_abs_sign hσ ha,
    hfr_abs_sign hσ hb] at hd
  have : a = b := by
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  rw [this]

/-- If `a - c` and `z - c` are on the same ray from `c`, with `a ≠ c` and `z ≠ c`, and `z - c` has vanishing cross product with `u`, then so does `a - c`: the same-ray relation transfers collinearity with `u`. -/
theorem hfr_sameRay_line {c u a z : P} (h : SameRay ℝ (a - c) (z - c)) (ha : a ≠ c) (hz : z ≠ c)
    (hzl : cross u (z - c) = 0) : cross u (a - c) = 0 := by
  obtain ⟨r1, r2, h1, h2, heq⟩ := h.exists_pos (sub_ne_zero.2 ha) (sub_ne_zero.2 hz)
  have : cross u (r1 • (a - c)) = cross u (r2 • (z - c)) := by rw [heq]
  rw [rif_cross_smul, rif_cross_smul, hzl, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left h1.ne'

/-- If `a - c` and `y - c` are on the same ray from `c` (`a ≠ c`, `y ≠ c`) and `y - c = l • (x - c)` for a positive scalar `l`, then `a - c` and `x - c` are also on the same ray from `c`: scaling the second vector by a positive factor preserves the ray. -/
theorem hfr_sameRay_mul {c a y x : P} (h : SameRay ℝ (a - c) (y - c)) (ha : a ≠ c) (hy : y ≠ c)
    {l : ℝ} (hl : 0 < l) (hyx : y - c = l • (x - c)) : SameRay ℝ (a - c) (x - c) := by
  obtain ⟨r1, r2, h1, h2, heq⟩ := h.exists_pos (sub_ne_zero.2 ha) (sub_ne_zero.2 hy)
  exact Or.inr (Or.inr ⟨r1, r2 * l, h1, mul_pos h2 hl, by rw [heq, hyx, smul_smul]⟩)

/-- If `x` and `q` lie in the interior of the same main sector of `E` around `c` (`SameSector c E x q`) and `z ∈ E`, then `z` cannot be co-radial with `x`: `argAt c x = argAt c z` is impossible. -/
theorem hfr_not_coradial_sector {c x q z : P} {E : Finset P} (h : SameSector c E x q)
    (hz : z ∈ E) (harg : argAt c x = argAt c z) : False := by
  have hcw : ∀ p, cw c p x = cw c p z := fun p => by unfold cw; rw [harg]
  rcases h with h | h
  · have h1 := h z hz
    have : cw c x z = 0 := by rw [← hcw x, hfr_cw_self]
    rw [this] at h1
    linarith [(ucf_cw_mem c x q).1]
  · have h1 := h z hz
    rw [hcw q] at h1
    exact lt_irrefl _ h1

/-- A point of a leg along its own ray is a positive multiple of the start around the centre. -/
theorem hfr_radial_pos {c x p y : P} (hx : x ≠ c)
    (hp : p = x ∨ (SameRay ℝ (p - c) (x - c) ∧ p ≠ c)) (hy : y ∈ segment ℝ x p) :
    ∃ l : ℝ, 0 < l ∧ y - c = l • (x - c) := by
  rcases hp with rfl | ⟨hsr, hpc⟩
  · rw [segment_same, Set.mem_singleton_iff] at hy
    exact ⟨1, one_pos, by rw [hy, one_smul]⟩
  · obtain ⟨r1, r2, h1, h2, heq⟩ := hsr.exists_pos (sub_ne_zero.2 hpc) (sub_ne_zero.2 hx)
    have hpe : p = c + (r2 / r1) • (x - c) := by
      rw [← sub_eq_iff_eq_add', div_eq_inv_mul, mul_smul, ← heq, smul_smul,
        inv_mul_cancel₀ h1.ne', one_smul]
    rw [hpe] at hy
    obtain ⟨a, b, ha, hb, hab, hyq⟩ := rif_seg_ray hy
    exact ⟨a + b * (r2 / r1), rif_pos_comb ha hb hab (div_pos h2 h1), hyq⟩

/-- A radial pending leg towards a point `q` of a clean chord: the whole chord lies on the ray. -/
theorem hfr_radial_q {c x p q : P} (hx : x ≠ c) (hpx : p ≠ x) (hpq : p ∈ segment ℝ x q)
    (hsr : SameRay ℝ (p - c) (x - c)) (hcl : ∀ a ∈ segment ℝ x q, a ≠ c) :
    ∀ a ∈ segment ℝ x q, ∃ l : ℝ, 0 < l ∧ a - c = l • (x - c) := by
  have hpc : p ≠ c := hcl p hpq
  obtain ⟨r1, r2, h1, h2, heq⟩ := hsr.exists_pos (sub_ne_zero.2 hpc) (sub_ne_zero.2 hx)
  have hpl : p - c = (r2 / r1) • (x - c) := by
    rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  obtain ⟨α, β, hα, hβ, hαβ, hpe⟩ := hpq
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hpx
    rw [← hpe, h0, zero_smul, add_zero, show α = 1 by linarith, one_smul]
  have hcomb : p - c = α • (x - c) + β • (q - c) := by
    rw [← hpe]
    have : α • (x - c) + β • (q - c) = α • x + β • q - (α + β) • c := by
      simp only [smul_sub, add_smul]
      abel
    rw [this, hαβ, one_smul]
  have h1' : β • (q - c) = (r2 / r1 - α) • (x - c) := by
    rw [sub_smul, ← hpl, hcomb]
    abel
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = (r2 / r1 - α) / β := ⟨_, rfl⟩
  have hq : q - c = μ • (x - c) := by
    rw [hμd, div_eq_inv_mul, mul_smul, ← h1', smul_smul, inv_mul_cancel₀ hβ0, one_smul]
  have hμ : 0 < μ := by
    by_contra hμ
    push Not at hμ
    have h1m : 1 - μ ≠ 0 := by linarith
    obtain ⟨t, htd⟩ : ∃ t : ℝ, t = 1 / (1 - μ) := ⟨_, rfl⟩
    have htm : t * (1 - μ) = 1 := by rw [htd, one_div, inv_mul_cancel₀ h1m]
    have ht0 : 0 < t := by rw [htd]; exact div_pos one_pos (by linarith)
    have ht1 : t ≤ 1 := by nlinarith
    apply hcl ((1 - t) • x + t • q) ⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩
    have e1 : (1 - t) • x + t • q - c = (1 - t) • (x - c) + t • (q - c) := by
      have : (1 - t) • (x - c) + t • (q - c) = (1 - t) • x + t • q - ((1 - t) + t) • c := by
        simp only [smul_sub, add_smul]
        abel
      rw [this, show (1 - t) + t = 1 by ring, one_smul]
    have e2 : (1 - t) • x + t • q - c = ((1 - t) + t * μ) • (x - c) := by
      rw [e1, hq, smul_smul, ← add_smul]
    have hz : (1 - t) + t * μ = 0 := by linear_combination (-1 : ℝ) * htm
    rw [hz, zero_smul] at e2
    exact sub_eq_zero.1 e2
  have hqe : q = c + μ • (x - c) := by rw [← sub_eq_iff_eq_add']; exact hq
  intro a ha
  rw [hqe] at ha
  obtain ⟨a', b', ha', hb', hab', hae⟩ := rif_seg_ray ha
  exact ⟨a' + b' * μ, rif_pos_comb ha' hb' hab' hμ, hae⟩

/-! ## The run from `t2` to `t3` -/

/-- The facts at `t2` used by the invariant: the shape of the configuration, robots on the
principal line are frozen, and every pending leg off the line lies on a chord to `SEC/3` that
stays off the line and meets no ray of another robot. -/
structure HfrStart {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t2 : ℕ) (c u : P) (R : ℝ) : Prop where
  cfg : HfrCfg (cfgAt r t2) c u R
  line_frozen : ∀ j, cross u (r.posAt t2 j - c) = 0 → pcPend r t2 j = r.posAt t2 j
  off_track : ∀ j, cross u (r.posAt t2 j - c) ≠ 0 → pcPend r t2 j ≠ r.posAt t2 j →
    ∃ q, OnSEC3 (cfgAt r t2) q ∧ pcPend r t2 j ∈ segment ℝ (r.posAt t2 j) q ∧
      InInt3 (cfgAt r t2) (r.posAt t2 j) ∧
      ∀ a ∈ segment ℝ (r.posAt t2 j) q, a ≠ c ∧ cross u (a - c) < 0 ∧
        ∀ i, i ≠ j → ¬ SameRay ℝ (a - c) (r.posAt t2 i - c)
  turn : OneTurn r t2

/-- The invariant after `t2`: robots off the line stay on their legs of `t2`, each case-B mover
of `t2` moves radially towards its point on `SEC/3`, every other robot of the line stays. -/
abbrev HfrInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t2 : ℕ) (c u : P) (R : ℝ) (k : ℕ) : Prop :=
  (∀ j, cross u (r.posAt t2 j - c) ≠ 0 →
      pcPend r k j = pcPend r t2 j ∧ r.posAt k j ∈ segment ℝ (r.posAt t2 j) (pcPend r t2 j)) ∧
    (∀ j σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ →
      r.posAt k j ∈ segment ℝ (r.posAt t2 j) (c + (σ * (R / 3)) • u) ∧
        pcPend r k j ∈ segment ℝ (r.posAt k j) (c + (σ * (R / 3)) • u)) ∧
    (∀ j, cross u (r.posAt t2 j - c) = 0 → (∀ σ, ¬ HfrMover (cfgAt r t2) u (r.posAt t2 j) σ) →
      r.posAt k j = r.posAt t2 j ∧ pcPend r k j = r.posAt t2 j)

/-- Some principal ray holds no robot in `SED/3` (case B). -/
abbrev HfrCaseB {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (u : P) (k : ℕ) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts (cfgAt r k) u σ, ¬ InSED3 (cfgAt r k) z

/-- At the starting time `t2` itself, the invariant `HfrInv r t2 c u R t2` holds for every `HfrStart r t2 c u R`: positions and pending destinations are still the `t2` ones, and line robots stay by `line_frozen`. -/
theorem hfr_inv_start {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) : HfrInv r t2 c u R t2 := by
  refine ⟨fun j _ => ⟨rfl, left_mem_segment ℝ _ _⟩, fun j σ hm => ⟨left_mem_segment ℝ _ _, ?_⟩,
    fun j hj _ => ⟨rfl, H.line_frozen j hj⟩⟩
  rw [H.line_frozen j (hfr_ray_line H.cfg.center_eq hm.2.2.1)]
  exact left_mem_segment ℝ _ _

/-- For a robot `j` off the principal line at `t2` (`cross u (r.posAt t2 j - c) ≠ 0`) in an `HfrStart` run, every point `a` of its pending segment from `r.posAt t2 j` to `pcPend r t2 j` stays strictly on the negative side of the line (`cross u (a - c) < 0`) and within distance `R` of the centre `c`. -/
theorem hfr_off_seg {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) {j : Fin n}
    (hj : cross u (r.posAt t2 j - c) ≠ 0) :
    ∀ a ∈ segment ℝ (r.posAt t2 j) (pcPend r t2 j), cross u (a - c) < 0 ∧ dist a c ≤ R := by
  have hx2 : r.posAt t2 j ∈ cfgAt r t2 := rif_mem r t2 j
  by_cases hp : pcPend r t2 j = r.posAt t2 j
  · intro a ha
    rw [hp, segment_same, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨lt_of_le_of_ne (H.cfg.side _ hx2) hj, H.cfg.dist_le hx2⟩
  · obtain ⟨q, hq, hpq, -, htr⟩ := H.off_track j hj hp
    have hsub : segment ℝ (r.posAt t2 j) (pcPend r t2 j) ⊆ segment ℝ (r.posAt t2 j) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpq
    intro a ha
    refine ⟨(htr a (hsub ha)).2.1, ?_⟩
    have hqd : dist q c ≤ R := by
      have : dist q c = R / 3 := by
        have h := hq
        unfold OnSEC3 at h
        rwa [H.cfg.center_eq, H.cfg.radius_eq] at h
      linarith [H.cfg.rpos]
    exact rif_seg_le (H.cfg.dist_le hx2) hqd (hsub ha)

/-- The destination point `c + (σ * (R / 3)) • u`, for a unit vector `u`, `σ = 1` or `σ = -1` and `0 < R`, is at distance `R / 3` from the centre `c`. -/
theorem hfr_D_dist {c u : P} (hu : ‖u‖ = 1) {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) :
    dist (c + (σ * (R / 3)) • u) c = R / 3 := by
  rw [hs_dist_line c u _ hu, abs_mul,
    show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_of_pos (by linarith)]

/-- A case-B mover `z` of sign `σ` in an `HfrCfg S c u R` configuration lies on the principal line as `z = c + a • u` with its signed coordinate strictly between the destination and the end: `R / 3 < σ * a` and `σ * a < R`. -/
theorem hfr_mover2 {S : Finset P} {c u : P} {R : ℝ} (hC : HfrCfg S c u R) {z : P} {σ : ℝ}
    (hm : HfrMover S u z σ) : ∃ a : ℝ, z = c + a • u ∧ R / 3 < σ * a ∧ σ * a < R := by
  obtain ⟨hσ, hnone, hzr, hcl⟩ := hm
  obtain ⟨-, a, ha, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 hzr
  refine ⟨a, rfl, ?_, ?_⟩
  · have h := hnone _ hzr
    unfold InSED3 at h
    rw [hC.center_eq, hC.radius_eq, hs_dist_line c u a hC.unit, hfr_abs_sign hσ ha] at h
    exact not_le.1 h
  · obtain ⟨z0, hz0, hz0e⟩ := Finset.exists_mem_ne
      (lt_of_lt_of_le one_lt_two (hC.rays σ hσ)) (c + (σ * R) • u)
    have h1 := hC.ray_lt hσ hz0 hz0e
    have h2 := hcl z0 hz0
    rw [hC.center_eq, hs_dist_line c u a hC.unit, hfr_abs_sign hσ ha] at h2
    linarith

/-- A point `z` on the segment from `c + a • u` to the destination `c + (σ * (R / 3)) • u`, with `σ = 1` or `σ = -1` and `R / 3 < σ * a`, has a coordinate `z = c + b • u` with `R / 3 ≤ σ * b ≤ σ * a`; and if `σ * b = R / 3` then `z` is exactly the destination. -/
theorem hfr_coord_seg {c u z : P} {a σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : R / 3 < σ * a)
    (hz : z ∈ segment ℝ (c + a • u) (c + (σ * (R / 3)) • u)) :
    ∃ b : ℝ, z = c + b • u ∧ R / 3 ≤ σ * b ∧ σ * b ≤ σ * a ∧
      (σ * b = R / 3 → z = c + (σ * (R / 3)) • u) := by
  obtain ⟨α, β, hα, hβ, hαβ, hzeq⟩ := hsr_seg_line hz
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hb : σ * (α * a + β * (σ * (R / 3))) = α * (σ * a) + β * (R / 3) := by
    have : σ * (α * a + β * (σ * (R / 3))) = α * (σ * a) + β * (σ * σ) * (R / 3) := by ring
    rw [this, hσ2, mul_one]
  have hβ' : β = 1 - α := by linarith
  refine ⟨α * a + β * (σ * (R / 3)), hzeq, ?_, ?_, ?_⟩
  · rw [hb, hβ']
    nlinarith [mul_nonneg hα (sub_nonneg.2 ha.le)]
  · rw [hb, hβ']
    rw [hβ'] at hβ
    nlinarith [mul_nonneg hβ (sub_nonneg.2 ha.le)]
  · intro h
    have e : α * a + β * (σ * (R / 3)) = σ * (R / 3) := by
      linear_combination σ * h - (α * a + β * (σ * (R / 3))) * hσ2
    rw [hzeq, e]

/-- Under `HfrInv` at time `k`, a case-B mover `j` of sign `σ` at `t2` keeps a coordinate description at both times: `r.posAt t2 j = c + a • u` and `r.posAt k j = c + b • u`, with `R / 3 < σ * a < R`, `R / 3 ≤ σ * b ≤ σ * a`, and `σ * b = R / 3` forcing `r.posAt k j` to be the destination `c + (σ * (R / 3)) • u`. -/
theorem hfr_mover_coord {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t2 : ℕ} {c u : P} {R : ℝ}
    (H : HfrStart r t2 c u R) {k : ℕ} (hinv : HfrInv r t2 c u R k) {j : Fin n} {σ : ℝ}
    (hm : HfrMover (cfgAt r t2) u (r.posAt t2 j) σ) :
    ∃ a b : ℝ, r.posAt t2 j = c + a • u ∧ r.posAt k j = c + b • u ∧ R / 3 < σ * a ∧
      σ * a < R ∧ R / 3 ≤ σ * b ∧ σ * b ≤ σ * a ∧
      (σ * b = R / 3 → r.posAt k j = c + (σ * (R / 3)) • u) := by
  obtain ⟨a, ha, h1, h2⟩ := hfr_mover2 H.cfg hm
  have hpos := (hinv.2.1 j σ hm).1
  rw [ha] at hpos
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := hfr_coord_seg hm.1 h1 hpos
  exact ⟨a, b, ha, hb, h1, h2, hb1, hb2, hb3⟩

theorem hfr_robot_at {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t2 : ℕ} {c u : P} {R : ℝ}
    (H : HfrStart r t2 c u R) {k : ℕ} (hinv : HfrInv r t2 c u R k) (j : Fin n) :
    dist (r.posAt k j) c ≤ R ∧
    (cross u (r.posAt t2 j - c) ≠ 0 → cross u (r.posAt k j - c) < 0) ∧
    (cross u (r.posAt t2 j - c) = 0 → ∃ a b : ℝ, r.posAt t2 j = c + a • u ∧
      r.posAt k j = c + b • u ∧ 0 < a * b) := by
  have hx2 : r.posAt t2 j ∈ cfgAt r t2 := rif_mem r t2 j
  have hR := H.cfg.rpos
  by_cases hj : cross u (r.posAt t2 j - c) = 0
  · by_cases hm : ∃ σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ
    · obtain ⟨σ, hσm⟩ := hm
      obtain ⟨a, b, ha, hb, h1, h2, hb1, hb2, -⟩ := hfr_mover_coord H hinv hσm
      have hσ := hσm.1
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨?_, fun h => absurd hj h, fun _ => ⟨a, b, ha, hb, ?_⟩⟩
      · rw [hb, hs_dist_line c u b H.cfg.unit, hfr_abs_sign hσ (by linarith)]
        linarith
      · have : a * b = (σ * a) * (σ * b) := by
          rw [show (σ * a) * (σ * b) = (σ * σ) * (a * b) by ring, hσ2, one_mul]
        rw [this]
        exact mul_pos (by linarith) (by linarith)
    · push Not at hm
      obtain ⟨hp, -⟩ := hinv.2.2 j hj hm
      rw [hp]
      refine ⟨H.cfg.dist_le hx2, fun h => absurd hj h, fun _ => ?_⟩
      rcases H.cfg.point hx2 with ⟨a, ha0, ha, -⟩ | hoff
      · exact ⟨a, a, ha, ha, mul_self_pos.2 ha0⟩
      · exact absurd hj hoff.ne
  · obtain ⟨-, hpos⟩ := hinv.1 j hj
    have := hfr_off_seg H hj _ hpos
    exact ⟨this.2, fun _ => this.1, fun h => absurd h hj⟩

theorem hfr_card_eq {n : ℕ} {x y : Fin n → P} (hx : Function.Injective x)
    (hy : Function.Injective y) {A B : Finset P} (hA : A ⊆ Finset.univ.image x)
    (hB : B ⊆ Finset.univ.image y) (h : ∀ j, x j ∈ A ↔ y j ∈ B) : A.card = B.card := by
  have eA : A = (Finset.univ.filter fun j => x j ∈ A).image x := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hA hz)
      exact ⟨j, hz, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  have eB : B = (Finset.univ.filter fun j => y j ∈ B).image y := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hB hz)
      exact ⟨j, hz, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  rw [eA, eB, Finset.card_image_of_injective _ hx, Finset.card_image_of_injective _ hy]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h j

/-- The shape of the configuration is kept by the invariant, and each robot stays on its
principal ray. -/
theorem hfr_cfg_at {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) {k : ℕ}
    (hinv : HfrInv r t2 c u R k) :
    HfrCfg (cfgAt r k) c u R ∧
      ∀ j σ, (r.posAt k j ∈ rayPts (cfgAt r k) u σ ↔
        r.posAt t2 j ∈ rayPts (cfgAt r t2) u σ) := by
  have hC := H.cfg
  have hR := hC.rpos
  have hne : (cfgAt r t2).Nonempty := ⟨_, rif_mem r t2 ⟨0, by omega⟩⟩
  have hsecfix : ∀ j, dist (r.posAt t2 j) c = R → r.posAt k j = r.posAt t2 j := by
    intro j hd
    by_cases hj : cross u (r.posAt t2 j - c) = 0
    · by_cases hm : ∃ σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ
      · obtain ⟨σ, hσm⟩ := hm
        obtain ⟨a, ha, h1, h2⟩ := hfr_mover2 hC hσm
        exfalso
        rw [ha, hs_dist_line c u a hC.unit, hfr_abs_sign hσm.1 (by linarith)] at hd
        linarith
      · push Not at hm
        exact (hinv.2.2 j hj hm).1
    · have hp : pcPend r t2 j = r.posAt t2 j := by
        by_contra hp
        obtain ⟨q, -, -, hint, -⟩ := H.off_track j hj hp
        unfold InInt3 at hint
        rw [hC.center_eq, hC.radius_eq, hd] at hint
        linarith
      have := (hinv.1 j hj).2
      rw [hp, segment_same, Set.mem_singleton_iff] at this
      exact this
  have hsed : center (cfgAt r k) = c ∧ radius (cfgAt r k) = R := by
    have h := rif_sed_keep (S := cfgAt r t2) (T := cfgAt r k) hne ?_ ?_
    · rw [hC.center_eq, hC.radius_eq] at h
      exact h
    · intro y hy
      obtain ⟨j, rfl⟩ := rif_cfg r k hy
      rw [hC.center_eq, hC.radius_eq]
      exact (hfr_robot_at H hinv j).1
    · intro y hy hsec
      obtain ⟨j, rfl⟩ := rif_cfg r t2 hy
      unfold OnSEC at hsec
      rw [hC.center_eq, hC.radius_eq] at hsec
      rw [← hsecfix j hsec]
      exact rif_mem r k j
  have hray : ∀ j σ, (r.posAt k j ∈ rayPts (cfgAt r k) u σ ↔
      r.posAt t2 j ∈ rayPts (cfgAt r t2) u σ) := by
    intro j σ
    rw [hfr_ray_mem hsed.1 hC.unit, hfr_ray_mem hC.center_eq hC.unit]
    obtain ⟨-, hoff, hline⟩ := hfr_robot_at H hinv j
    by_cases hj : cross u (r.posAt t2 j - c) = 0
    · obtain ⟨a, b, ha, hb, hab⟩ := hline hj
      constructor
      · rintro ⟨-, b', hb', heq⟩
        have hbb : b = b' := hsr_coef hC.unit (hb.symm.trans heq)
        subst hbb
        exact ⟨rif_mem r t2 j, a, by nlinarith [mul_pos hb' hab, sq_nonneg b], ha⟩
      · rintro ⟨-, a', ha', heq⟩
        have haa : a = a' := hsr_coef hC.unit (ha.symm.trans heq)
        subst haa
        exact ⟨rif_mem r k j, b, by nlinarith [mul_pos ha' hab, sq_nonneg a], hb⟩
    · constructor
      · rintro ⟨-, b', -, heq⟩
        exfalso
        have := hoff hj
        rw [heq, hst_cross_axis] at this
        exact lt_irrefl _ this
      · rintro ⟨-, a', -, heq⟩
        exfalso
        apply hj
        rw [heq, hst_cross_axis]
  have hcard : ∀ σ, (rayPts (cfgAt r k) u σ).card = (rayPts (cfgAt r t2) u σ).card := fun σ =>
    hfr_card_eq (hI k) (hI t2) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun j => hray j σ)
  refine ⟨⟨hC.unit, hR, hsed.1, hsed.2, ?_, ?_, ?_, ?_, ?_, ?_⟩, hray⟩
  · rw [rif_card r (hI k)]
    exact hn
  · intro σ hσ
    obtain ⟨j, hj⟩ := rif_cfg r t2 (hC.sec_mem σ hσ)
    rw [← hj, ← hsecfix j (by rw [hj]; exact hfr_sec_dist hC.unit hR hσ)]
    exact rif_mem r k j
  · intro z hz
    obtain ⟨j, rfl⟩ := rif_cfg r k hz
    obtain ⟨-, hoff, hline⟩ := hfr_robot_at H hinv j
    by_cases hj : cross u (r.posAt t2 j - c) = 0
    · obtain ⟨a, b, -, hb, -⟩ := hline hj
      rw [hb, hst_cross_axis]
    · exact (hoff hj).le
  · intro hcz
    obtain ⟨j, hj⟩ := rif_cfg r k hcz
    obtain ⟨-, hoff, hline⟩ := hfr_robot_at H hinv j
    by_cases hj2 : cross u (r.posAt t2 j - c) = 0
    · obtain ⟨a, b, -, hb, hab⟩ := hline hj2
      have hb0 : b = 0 := by
        have h0 : c + b • u = c + (0 : ℝ) • u := by rw [← hb, hj, zero_smul, add_zero]
        exact hsr_coef hC.unit h0
      rw [hb0, mul_zero] at hab
      exact lt_irrefl _ hab
    · have := hoff hj2
      rw [hj, sub_self] at this
      simp [cross] at this
  · intro σ hσ
    rw [hcard]
    exact hC.rays σ hσ
  · rcases hC.notA with ⟨z, hz, hzc⟩ | h3
    · obtain ⟨j, rfl⟩ := rif_cfg r t2 hz
      exact Or.inl ⟨r.posAt k j, rif_mem r k j, ((hfr_robot_at H hinv j).2.1 hzc).ne⟩
    · exact Or.inr fun σ hσ => by rw [hcard]; exact h3 σ hσ

theorem hfr_other_fixed {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} (hC : HfrCfg (cfgAt r t2) c u R) {i j : Fin n} {σ : ℝ}
    (hm : HfrMover (cfgAt r t2) u (r.posAt t2 j) σ)
    (hi : r.posAt t2 i ∈ rayPts (cfgAt r t2) u σ) (hij : i ≠ j) :
    cross u (r.posAt t2 i - c) = 0 ∧ ∀ σ', ¬ HfrMover (cfgAt r t2) u (r.posAt t2 i) σ' := by
  refine ⟨hfr_ray_line hC.center_eq hi, fun σ' hm' => hij ?_⟩
  have hσ : σ' = σ := hfr_ray_sign hC hm'.1 hm.1 hm'.2.2.1 hi
  rw [hσ] at hm'
  apply hI t2
  apply hC.ray_inj hm.1 hm'.2.2.1 hm.2.2.1
  have h1 := hm'.2.2.2 _ hm.2.2.1
  have h2 := hm.2.2.2 _ hm'.2.2.1
  rw [hC.center_eq] at h1 h2
  linarith

theorem hfr_mover_at {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) {k : ℕ} (hinv : HfrInv r t2 c u R k)
    (hCk : HfrCfg (cfgAt r k) c u R)
    (hray : ∀ j σ, (r.posAt k j ∈ rayPts (cfgAt r k) u σ ↔
      r.posAt t2 j ∈ rayPts (cfgAt r t2) u σ)) (j : Fin n) :
    (∀ σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ → r.posAt k j ≠ c + (σ * (R / 3)) • u →
      HfrMover (cfgAt r k) u (r.posAt k j) σ) ∧
    (∀ σ, HfrMover (cfgAt r k) u (r.posAt k j) σ →
      HfrMover (cfgAt r t2) u (r.posAt t2 j) σ ∧ r.posAt k j ≠ c + (σ * (R / 3)) • u) := by
  have hC := H.cfg
  have hR := hC.rpos
  constructor
  · intro σ hm hne
    obtain ⟨a, b, ha, hb, h1, h2, hb1, hb2, hb3⟩ := hfr_mover_coord H hinv hm
    have hσb : R / 3 < σ * b := lt_of_le_of_ne hb1 (fun h => hne (hb3 h.symm))
    have hdk : dist (r.posAt k j) c = σ * b := by
      rw [hb, hs_dist_line c u b hC.unit, hfr_abs_sign hm.1 (by linarith)]
    refine ⟨hm.1, ?_, (hray j σ).2 hm.2.2.1, fun w hw => ?_⟩
    · intro z hz hzs
      obtain ⟨i, rfl⟩ := rif_cfg r k (Finset.mem_filter.1 hz).1
      have hi2 := (hray i σ).1 hz
      unfold InSED3 at hzs
      rw [hCk.center_eq, hCk.radius_eq] at hzs
      by_cases hij : i = j
      · subst hij
        rw [hdk] at hzs
        linarith
      · obtain ⟨hl, hnm⟩ := hfr_other_fixed hI hC hm hi2 hij
        rw [(hinv.2.2 i hl hnm).1] at hzs
        apply hm.2.1 _ hi2
        unfold InSED3
        rw [hC.center_eq, hC.radius_eq]
        exact hzs
    · obtain ⟨i, rfl⟩ := rif_cfg r k (Finset.mem_filter.1 hw).1
      have hi2 := (hray i σ).1 hw
      rw [hCk.center_eq]
      by_cases hij : i = j
      · subst hij
        exact le_rfl
      · obtain ⟨hl, hnm⟩ := hfr_other_fixed hI hC hm hi2 hij
        rw [(hinv.2.2 i hl hnm).1]
        have h3 := hm.2.2.2 _ hi2
        rw [hC.center_eq, ha, hs_dist_line c u a hC.unit, hfr_abs_sign hm.1 (by linarith)] at h3
        linarith
  · intro σ hmk
    have hx2ray := (hray j σ).1 hmk.2.2.1
    have hl : cross u (r.posAt t2 j - c) = 0 := hfr_ray_line hC.center_eq hx2ray
    by_cases hm : ∃ σ', HfrMover (cfgAt r t2) u (r.posAt t2 j) σ'
    · obtain ⟨σ', hm'⟩ := hm
      have hσ : σ' = σ := hfr_ray_sign hC hm'.1 hmk.1 hm'.2.2.1 hx2ray
      rw [hσ] at hm'
      refine ⟨hm', fun hD => ?_⟩
      apply hmk.2.1 _ hmk.2.2.1
      unfold InSED3
      rw [hCk.center_eq, hCk.radius_eq, hD, hfr_D_dist hC.unit hmk.1 hR]
    · push Not at hm
      exfalso
      have hfix := (hinv.2.2 j hl hm).1
      by_cases hsed : ∃ z ∈ rayPts (cfgAt r t2) u σ, InSED3 (cfgAt r t2) z
      · obtain ⟨z, hz, hzs⟩ := hsed
        obtain ⟨i, rfl⟩ := rif_cfg r t2 (Finset.mem_filter.1 hz).1
        have hli := hfr_ray_line hC.center_eq hz
        have hnm : ∀ σ', ¬ HfrMover (cfgAt r t2) u (r.posAt t2 i) σ' := by
          intro σ' hm'
          have hσ : σ' = σ := hfr_ray_sign hC hm'.1 hmk.1 hm'.2.2.1 hz
          rw [hσ] at hm'
          exact hm'.2.1 _ hz hzs
        have hfi := (hinv.2.2 i hli hnm).1
        apply hmk.2.1 (r.posAt k i) ((hray i σ).2 hz)
        rw [hfi]
        unfold InSED3 at hzs ⊢
        rw [hCk.center_eq, hCk.radius_eq]
        rw [hC.center_eq, hC.radius_eq] at hzs
        exact hzs
      · push Not at hsed
        obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (rayPts (cfgAt r t2) u σ)
          (fun z => dist z (center (cfgAt r t2))) ⟨_, hx2ray⟩
        obtain ⟨i, rfl⟩ := rif_cfg r t2 (Finset.mem_filter.1 hz).1
        have hmi : HfrMover (cfgAt r t2) u (r.posAt t2 i) σ := ⟨hmk.1, hsed, hz, hmin⟩
        have hij : i ≠ j := fun h => hm σ (by rw [← h]; exact hmi)
        obtain ⟨a, b, ha, hb, h1, h2, hb1, hb2, -⟩ := hfr_mover_coord H hinv hmi
        have hk := hmk.2.2.2 _ ((hray i σ).2 hz)
        rw [hCk.center_eq, hfix, hb, hs_dist_line c u b hC.unit,
          hfr_abs_sign hmk.1 (by linarith)] at hk
        have h3 := hmin _ hx2ray
        rw [hC.center_eq, ha, hs_dist_line c u a hC.unit, hfr_abs_sign hmk.1 (by linarith)] at h3
        apply hij (hI t2 (hC.ray_inj hmk.1 hz hx2ray ?_))
        rw [ha, hs_dist_line c u a hC.unit, hfr_abs_sign hmk.1 (by linarith)]
        linarith

theorem hfr_dest_at {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    (hI : ∀ t, Function.Injective (r.posAt t)) {t2 : ℕ} {c u : P} {R : ℝ}
    (H : HfrStart r t2 c u R) {k : ℕ} (hinv : HfrInv r t2 c u R k) (hB : HfrCaseB r u k)
    (j : Fin n) :
    (∀ σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ →
      genDest W Fs Cr (cfgAt r k) (r.posAt k j) = {c + (σ * (R / 3)) • u}) ∧
    ((∀ σ, ¬ HfrMover (cfgAt r t2) u (r.posAt t2 j) σ) →
      genDest W Fs Cr (cfgAt r k) (r.posAt k j) = {r.posAt k j}) := by
  obtain ⟨hCk, hray⟩ := hfr_cfg_at hn hI H hinv
  have hmem := rif_mem r k j
  obtain ⟨hp1, hp2⟩ := hfr_mover_at hI H hinv hCk hray j
  refine ⟨fun σ hm => ?_, fun hm => hCk.dest_stay hB W Fs Cr hmem fun σ h => hm σ (hp2 σ h).1⟩
  by_cases hD : r.posAt k j = c + (σ * (R / 3)) • u
  · have hst : ∀ σ', ¬ HfrMover (cfgAt r k) u (r.posAt k j) σ' := by
      intro σ' h
      obtain ⟨hm', hne⟩ := hp2 σ' h
      rw [hfr_mover_unique H.cfg.center_eq H.cfg.unit hm' hm] at hne
      exact hne hD
    rw [hCk.dest_stay hB W Fs Cr hmem hst, hD]
  · exact hCk.dest_move hB W Fs Cr hmem (hp1 σ hm hD)

/-- One event for one robot whose commanded destination is `G`. -/
theorem hfr_event {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (k : ℕ) (j : Fin n) {G : P}
    (hG : genDest W Fs Cr (cfgAt r k) (r.posAt k j) = {G}) :
    (r.posAt (k + 1) j = r.posAt k j ∧ pcPend r k j = r.posAt k j ∧
        pcPend r (k + 1) j ∈ segment ℝ (r.posAt k j) G) ∨
      (pcPend r (k + 1) j = pcPend r k j ∧
        r.posAt (k + 1) j ∈ segment ℝ (r.posAt k j) (pcPend r k j)) := by
  by_cases h : r.ev k = .look j ∧ (r.state k).phase j = .idle
  · obtain ⟨h1, -, D, hD, τ, hτ⟩ := pc_look hT r k j h.2 h.1
    rw [hG, Set.mem_singleton_iff] at hD
    subst hD
    left
    exact ⟨h1, hsdep_idle_pend r k j h.2, by rw [hτ]; exact (relay_stop _ _ τ).1⟩
  · right
    exact pc_other r k j h

theorem hfr_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t2 : ℕ} {c u : P} {R : ℝ}
    (H : HfrStart r t2 c u R) {k : ℕ} (hinv : HfrInv r t2 c u R k) (hB : HfrCaseB r u k) :
    HfrInv r t2 c u R (k + 1) := by
  have hdest := hfr_dest_at (W := W) (Fs := Fs) (Cr := Cr) hn hI H hinv hB
  refine ⟨fun j hj => ?_, fun j σ hm => ?_, fun j hj hnm => ?_⟩
  · have hnm : ∀ σ, ¬ HfrMover (cfgAt r t2) u (r.posAt t2 j) σ :=
      fun σ hm => hj (hfr_ray_line H.cfg.center_eq hm.2.2.1)
    obtain ⟨hpend, hpos⟩ := hinv.1 j hj
    rcases hfr_event hT r k j ((hdest j).2 hnm) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [segment_same, Set.mem_singleton_iff] at h3
      exact ⟨by rw [h3, ← h2, hpend], by rw [h1]; exact hpos⟩
    · refine ⟨by rw [h1, hpend], ?_⟩
      rw [hpend] at h2
      exact (convex_segment _ _).segment_subset hpos (right_mem_segment ℝ _ _) h2
  · obtain ⟨hpos, hpend⟩ := hinv.2.1 j σ hm
    rcases hfr_event hT r k j ((hdest j).1 σ hm) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1]; exact hpos, by rw [h1]; exact h3⟩
    · have hsub : segment ℝ (r.posAt k j) (pcPend r k j) ⊆
          segment ℝ (r.posAt t2 j) (c + (σ * (R / 3)) • u) :=
        (convex_segment _ _).segment_subset hpos
          ((convex_segment _ _).segment_subset hpos (right_mem_segment ℝ _ _) hpend)
      exact ⟨hsub h2, by rw [h1]; exact hsrs_ordered hpend h2⟩
  · obtain ⟨hpos, hpend⟩ := hinv.2.2 j hj hnm
    rcases hfr_event hT r k j ((hdest j).2 hnm) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [segment_same, Set.mem_singleton_iff] at h3
      exact ⟨by rw [h1, hpos], by rw [h3, hpos]⟩
    · rw [hpos, hpend, segment_same, Set.mem_singleton_iff] at h2
      exact ⟨h2, by rw [h1, hpend]⟩

theorem hfr_stay_arrived {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ}
    (hinv : HfrInv r t2 c u R k) {j : Fin n} {σ : ℝ}
    (hm : HfrMover (cfgAt r t2) u (r.posAt t2 j) σ)
    (hD : r.posAt k j = c + (σ * (R / 3)) • u) :
    r.posAt (k + 1) j = c + (σ * (R / 3)) • u := by
  by_cases h : r.ev k = .look j ∧ (r.state k).phase j = .idle
  · rw [(pc_look hT r k j h.2 h.1).1, hD]
  · obtain ⟨-, h2⟩ := pc_other r k j h
    have hp := (hinv.2.1 j σ hm).2
    rw [hD, segment_same, Set.mem_singleton_iff] at hp
    rw [hp, hD, segment_same, Set.mem_singleton_iff] at h2
    exact h2

/-- From `t2` the run reaches a time `t3` where no principal ray is in case B, with the
invariant kept on the way (fairness moves every case-B mover to its point on `SEC/3`). -/
theorem hfr_run {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ} {c u : P} {R : ℝ}
    (H : HfrStart r t2 c u R) :
    ∃ t3, t2 ≤ t3 ∧ HfrInv r t2 c u R t3 ∧ ¬ HfrCaseB r u t3 := by
  classical
  have hC := H.cfg
  have hR := hC.rpos
  have hex : ∃ k, t2 ≤ k ∧ ¬ HfrCaseB r u k := by
    by_contra hno
    push Not at hno
    have hall : ∀ k, t2 ≤ k → HfrInv r t2 c u R k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hfr_inv_start H
      | succ k hk ih => exact hfr_step hn hT r hI H ih (hno k hk)
    have hfill : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ K, ∀ k, K ≤ k → t2 ≤ k →
        ∃ z ∈ rayPts (cfgAt r k) u σ, InSED3 (cfgAt r k) z := by
      intro σ hσ
      by_cases hsed : ∃ z ∈ rayPts (cfgAt r t2) u σ, InSED3 (cfgAt r t2) z
      · obtain ⟨z, hz, hzs⟩ := hsed
        obtain ⟨i, rfl⟩ := rif_cfg r t2 (Finset.mem_filter.1 hz).1
        have hli := hfr_ray_line hC.center_eq hz
        have hnm : ∀ σ', ¬ HfrMover (cfgAt r t2) u (r.posAt t2 i) σ' := by
          intro σ' hm'
          have hσ' : σ' = σ := hfr_ray_sign hC hm'.1 hσ hm'.2.2.1 hz
          rw [hσ'] at hm'
          exact hm'.2.1 _ hz hzs
        refine ⟨t2, fun k _ hk => ⟨r.posAt k i, ?_, ?_⟩⟩
        · exact ((hfr_cfg_at hn hI H (hall k hk)).2 i σ).2 hz
        · obtain ⟨hCk, -⟩ := hfr_cfg_at hn hI H (hall k hk)
          rw [((hall k hk).2.2 i hli hnm).1]
          unfold InSED3 at hzs ⊢
          rw [hCk.center_eq, hCk.radius_eq]
          rw [hC.center_eq, hC.radius_eq] at hzs
          exact hzs
      · push Not at hsed
        have hne : (rayPts (cfgAt r t2) u σ).Nonempty :=
          Finset.card_pos.1 (by linarith [hC.rays σ hσ])
        obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _
          (fun z => dist z (center (cfgAt r t2))) hne
        obtain ⟨m, rfl⟩ := rif_cfg r t2 (Finset.mem_filter.1 hz).1
        have hm : HfrMover (cfgAt r t2) u (r.posAt t2 m) σ := ⟨hσ, hsed, hz, hmin⟩
        obtain ⟨U, hU, hUD, -⟩ := halfShort_relay_reaches hT r hF m (c + (σ * (R / 3)) • u)
          (fun k => t2 ≤ k) (le_refl t2)
          (fun k _ hk _ => ⟨by omega, (hfr_dest_at hn hI H (hall k hk) (hno k hk) m).1 σ hm⟩)
        have hstay : ∀ k, U ≤ k → r.posAt k m = c + (σ * (R / 3)) • u := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hUD
          | succ k hk ih => exact hfr_stay_arrived hT r (hall k (by omega)) hm ih
        refine ⟨U, fun k hk hk2 => ⟨r.posAt k m, ?_, ?_⟩⟩
        · exact ((hfr_cfg_at hn hI H (hall k hk2)).2 m σ).2 hz
        · obtain ⟨hCk, -⟩ := hfr_cfg_at hn hI H (hall k hk2)
          unfold InSED3
          rw [hCk.center_eq, hCk.radius_eq, hstay k hk, hfr_D_dist hC.unit hσ hR]
    obtain ⟨K1, hK1⟩ := hfill 1 (Or.inl rfl)
    obtain ⟨K2, hK2⟩ := hfill (-1) (Or.inr rfl)
    obtain ⟨σ, hσ, hnone⟩ := hno (t2 + K1 + K2) (by omega)
    rcases hσ with rfl | rfl
    · obtain ⟨z, hz, hzs⟩ := hK1 (t2 + K1 + K2) (by omega) (by omega)
      exact hnone z hz hzs
    · obtain ⟨z, hz, hzs⟩ := hK2 (t2 + K1 + K2) (by omega) (by omega)
      exact hnone z hz hzs
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  have key : ∀ k, t2 ≤ k → k ≤ Nat.find hex → HfrInv r t2 c u R k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => hfr_inv_start H
    | succ k hk ih =>
      intro hle
      have hlt : k < Nat.find hex := by omega
      have hB : HfrCaseB r u k := by
        have := Nat.find_min hex hlt
        push Not at this
        exact this hk
      exact hfr_step hn hT r hI H (ih (by omega)) hB
  exact key _ (Nat.find_spec hex).1 le_rfl

theorem hfr_arrived {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) {k : ℕ}
    (hinv : HfrInv r t2 c u R k) (hnB : ¬ HfrCaseB r u k) {j : Fin n} {σ : ℝ}
    (hm : HfrMover (cfgAt r t2) u (r.posAt t2 j) σ) : pcPend r k j = r.posAt k j := by
  obtain ⟨hCk, hray⟩ := hfr_cfg_at hn hI H hinv
  have hR := H.cfg.rpos
  obtain ⟨a, b, ha, hb, h1, h2, hb1, hb2, hb3⟩ := hfr_mover_coord H hinv hm
  have hfill : ∃ z ∈ rayPts (cfgAt r k) u σ, InSED3 (cfgAt r k) z := by
    by_contra hno
    push Not at hno
    exact hnB ⟨σ, hm.1, hno⟩
  obtain ⟨z, hz, hzs⟩ := hfill
  obtain ⟨i, rfl⟩ := rif_cfg r k (Finset.mem_filter.1 hz).1
  have hi2 := (hray i σ).1 hz
  unfold InSED3 at hzs
  rw [hCk.center_eq, hCk.radius_eq] at hzs
  have hij : i = j := by
    by_contra hij
    obtain ⟨hl, hnm⟩ := hfr_other_fixed hI H.cfg hm hi2 hij
    rw [(hinv.2.2 i hl hnm).1] at hzs
    apply hm.2.1 _ hi2
    unfold InSED3
    rw [H.cfg.center_eq, H.cfg.radius_eq]
    exact hzs
  subst hij
  rw [hb, hs_dist_line c u b H.cfg.unit, hfr_abs_sign hm.1 (by linarith)] at hzs
  have hD := hb3 (le_antisymm hzs hb1)
  have hp := (hinv.2.1 i σ hm).2
  rw [hD, segment_same, Set.mem_singleton_iff] at hp
  rw [hp, hD]

/-- At `t3` the configuration satisfies `HalfFilledAt`. -/
theorem hfr_final {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} (H : HfrStart r t2 c u R) {k : ℕ}
    (hinv : HfrInv r t2 c u R k) (hnB : ¬ HfrCaseB r u k) : HalfFilledAt r k := by
  obtain ⟨hCk, -⟩ := hfr_cfg_at hn hI H hinv
  have hC := H.cfg
  have hR := hC.rpos
  have hu0 : u ≠ 0 := by
    intro h
    have := hC.unit
    rw [h, norm_zero] at this
    norm_num at this
  have hpend_off : ∀ j, pcPend r k j ≠ r.posAt k j →
      cross u (r.posAt t2 j - c) ≠ 0 ∧ pcPend r t2 j ≠ r.posAt t2 j := by
    intro j hpj
    by_cases hj : cross u (r.posAt t2 j - c) = 0
    · exfalso
      by_cases hm : ∃ σ, HfrMover (cfgAt r t2) u (r.posAt t2 j) σ
      · obtain ⟨σ, hm⟩ := hm
        exact hpj (hfr_arrived hn hI H hinv hnB hm)
      · push Not at hm
        obtain ⟨h1, h2⟩ := hinv.2.2 j hj hm
        exact hpj (by rw [h1, h2])
    · refine ⟨hj, fun hp2 => hpj ?_⟩
      obtain ⟨h1, h2⟩ := hinv.1 j hj
      rw [hp2, segment_same, Set.mem_singleton_iff] at h2
      rw [h1, hp2, h2]
  have hxc : ∀ t i, r.posAt t i ∈ cfgAt r t := fun t i => rif_mem r t i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsCentral
    rw [hCk.center_eq]
    exact hCk.not_center
  · exact ⟨u, hu0, fun z hz => by rw [hCk.center_eq]; exact hCk.side z hz⟩
  · rintro ⟨w, hw, hA⟩
    exact hCk.notCaseA hw hA
  · intro w hw hB
    exact hnB ((hCk.caseB_iff hw).1 hB)
  · intro j
    by_cases hpj : pcPend r k j = r.posAt k j
    · exact Or.inl hpj
    right
    obtain ⟨hj, hp2⟩ := hpend_off j hpj
    obtain ⟨hpk, hposk⟩ := hinv.1 j hj
    obtain ⟨q, hq3, hpq, hint, htr⟩ := H.off_track j hj hp2
    rw [hpk]
    have hx2q : segment ℝ (r.posAt t2 j) (pcPend r t2 j) ⊆ segment ℝ (r.posAt t2 j) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpq
    have hxq : r.posAt k j ∈ segment ℝ (r.posAt t2 j) q := hx2q hposk
    have hseg : segment ℝ (r.posAt k j) q ⊆ segment ℝ (r.posAt t2 j) q :=
      (convex_segment _ _).segment_subset hxq (right_mem_segment ℝ _ _)
    have hne3 : r.posAt k j ≠ pcPend r t2 j := by
      rw [← hpk]
      exact Ne.symm hpj
    have hq3' : dist q c = R / 3 := by
      have h := hq3
      unfold OnSEC3 at h
      rwa [hC.center_eq, hC.radius_eq] at h
    have hint' : dist (r.posAt t2 j) c < R / 3 := by
      have h := hint
      unfold InInt3 at h
      rwa [hC.center_eq, hC.radius_eq] at h
    have hpd : dist (pcPend r t2 j) c ≤ R / 3 := rif_seg_le hint'.le hq3'.le hpq
    refine ⟨?_, ?_, q, ?_, ?_, ?_⟩
    · rw [hCk.center_eq]
      exact (htr _ hxq).1
    · unfold InInt3
      rw [hCk.center_eq, hCk.radius_eq]
      exact rif_seg_lt hint' hpd hposk hne3
    · unfold OnSEC3
      rw [hCk.center_eq, hCk.radius_eq]
      exact hq3'
    · exact hsrs_ordered hpq hposk
    · rw [hCk.center_eq]
      apply coRadialExit_sameSector_of_segment (fun a ha => (htr a (hseg ha)).1)
      intro z hz a ha hsr
      obtain ⟨hzne, hzS⟩ := Finset.mem_erase.1 hz
      obtain ⟨i, rfl⟩ := rif_cfg r k hzS
      have hij : i ≠ j := fun h => hzne (by rw [h])
      obtain ⟨hac, hacr, hanr⟩ := htr a (hseg ha)
      have hzc : r.posAt k i ≠ c := fun h => hCk.not_center (h ▸ hxc k i)
      obtain ⟨-, -, hlinei⟩ := hfr_robot_at H hinv i
      by_cases hli : cross u (r.posAt t2 i - c) = 0
      · obtain ⟨a', b', -, hb', -⟩ := hlinei hli
        have hzl : cross u (r.posAt k i - c) = 0 := by rw [hb', hst_cross_axis]
        exact hacr.ne (hfr_sameRay_line hsr hac hzc hzl)
      · have hx2i : r.posAt t2 i ≠ c := fun h => hC.not_center (h ▸ hxc t2 i)
        obtain ⟨-, hposki⟩ := hinv.1 i hli
        by_cases hrad : pcPend r t2 i = r.posAt t2 i ∨
            (SameRay ℝ (pcPend r t2 i - c) (r.posAt t2 i - c) ∧ pcPend r t2 i ≠ c)
        · obtain ⟨l, hl, hle⟩ := hfr_radial_pos hx2i hrad hposki
          exact hanr i hij (hfr_sameRay_mul hsr hac hzc hl hle)
        · push Not at hrad
          obtain ⟨hp2i, hnr⟩ := hrad
          obtain ⟨qi, -, hpqi, -, htri⟩ := H.off_track i hli hp2i
          have hpic : pcPend r t2 i ≠ c := (htri _ hpqi).1
          have hnri : ¬ SameRay ℝ (pcPend r t2 i - c) (r.posAt t2 i - c) :=
            fun h => hpic (hnr h)
          have hturn := H.turn i j hij hp2i hp2
          rw [hC.center_eq] at hturn
          have hradj : SameRay ℝ (pcPend r t2 j - c) (r.posAt t2 j - c) :=
            hturn.resolve_left hnri
          have hx2j : r.posAt t2 j ≠ c := fun h => hC.not_center (h ▸ hxc t2 j)
          obtain ⟨l, hl, hle⟩ := hfr_radial_q hx2j hp2 hpq hradj (fun a ha => (htr a ha).1) a
            (hseg ha)
          have hsr' : SameRay ℝ (r.posAt k i - c) (r.posAt t2 j - c) :=
            hfr_sameRay_mul hsr.symm hzc hac hl hle
          have hx3i : r.posAt k i ∈ segment ℝ (r.posAt t2 i) qi :=
            (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpqi hposki
          exact (htri _ hx3i).2.2 j (Ne.symm hij) hsr'
  · intro i j hij hpi hpj
    rw [hCk.center_eq]
    obtain ⟨hi, hp2i⟩ := hpend_off i hpi
    obtain ⟨hj, hp2j⟩ := hpend_off j hpj
    have hturn := H.turn i j hij hp2i hp2j
    rw [hC.center_eq] at hturn
    have hrad : ∀ m, cross u (r.posAt t2 m - c) ≠ 0 → pcPend r t2 m ≠ r.posAt t2 m →
        SameRay ℝ (pcPend r t2 m - c) (r.posAt t2 m - c) →
        SameRay ℝ (pcPend r k m - c) (r.posAt k m - c) := by
      intro m hm hpm hsr
      obtain ⟨hpk, hposk⟩ := hinv.1 m hm
      obtain ⟨q, -, hpq, -, htr⟩ := H.off_track m hm hpm
      have hpc : pcPend r t2 m ≠ c := (htr _ hpq).1
      have hx2 : r.posAt t2 m ≠ c := fun h => hC.not_center (h ▸ hxc t2 m)
      obtain ⟨l, hl, hle⟩ := hfr_radial_pos hx2 (Or.inr ⟨hsr, hpc⟩) hposk
      rw [hpk, hle]
      exact hsr.pos_smul_right hl
    rcases hturn with h | h
    · exact Or.inl (hrad i hi hp2i h)
    · exact Or.inr (hrad j hj hp2j h)

/-! ## The start at `t2` -/

theorem hfr_cross_smul_left (v w : P) (l : ℝ) : cross (l • v) w = l * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The shape of a Half-disk configuration of `t2` in the coordinates of a unit principal
direction. -/
theorem hfr_cfg_of {S : Finset P} (h5 : 5 ≤ S.card) (hc : ¬ IsCentral S) {v : P}
    (hv : IsPrincipalDir S v) (hA : ¬ ∃ v, IsPrincipalDir S v ∧ HalfCaseA S v)
    (hray : RaysTwo S) : HfrCfg S (center S) (‖v‖⁻¹ • v) (radius S) := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.1
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  have hside : ∀ z ∈ S, cross (‖v‖⁻¹ • v) (z - center S) ≤ 0 := by
    intro z hz
    rw [hfr_cross_smul_left]
    have h1 := hv.2 z hz
    have h0 : 0 ≤ ‖v‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    nlinarith
  have hpu : IsPrincipalDir S (‖v‖⁻¹ • v) := ⟨fun h => by
    rw [h, norm_zero] at hu
    norm_num at hu, hside⟩
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  have hR : 0 < radius S := radius_pos ha hb hab
  refine ⟨hu, hR, rfl, rfl, h5, fun σ hσ => hfr_end hu hR hne hside hσ, hside, hc,
    fun σ hσ => hray _ hpu σ hσ, ?_⟩
  by_cases h : ∃ z ∈ S, cross (‖v‖⁻¹ • v) (z - center S) ≠ 0
  · exact Or.inl h
  · right
    push Not at h
    intro σ hσ
    by_contra hlt
    push Not at hlt
    exact hA ⟨_, hpu, h, σ, hσ, hlt⟩

theorem hfr_start {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    (hI : ∀ t, Function.Injective (r.posAt t)) {t2 : ℕ} {c u : P} {R : ℝ}
    (hC : HfrCfg (cfgAt r t2) c u R)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) : HfrStart r t2 c u R := by
  have hR := hC.rpos
  have hne : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ≠ c := by
    intro σ hσ h
    have := hfr_sec_dist (c := c) hC.unit hR hσ
    rw [h, dist_self] at this
    linarith
  have hmemE : ∀ x, dist x c < R / 3 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c + (σ * R) • u ∈ (cfgAt r t2).erase x := by
    intro x hx σ hσ
    refine Finset.mem_erase.2 ⟨fun h => ?_, hC.sec_mem σ hσ⟩
    have := hfr_sec_dist (c := c) hC.unit hR hσ
    rw [h] at this
    linarith
  have e1 : ∀ a : P, SameRay ℝ (a - c) (c + R • u - c) →
      SameRay ℝ (a - c) (c + ((1 : ℝ) * R) • u - c) := by
    intro a h
    rw [one_mul]
    exact h
  have e2 : ∀ a : P, SameRay ℝ (a - c) (c - R • u - c) →
      SameRay ℝ (a - c) (c + ((-1 : ℝ) * R) • u - c) := by
    intro a h
    rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]
    exact h
  refine ⟨hC, ?_, ?_, hturn⟩
  · intro j hj
    rcases htraj j with h | ⟨hxc, hint, q, -, -, hS⟩
    · exact h
    exfalso
    rw [hC.center_eq] at hxc hS
    unfold InInt3 at hint
    rw [hC.center_eq, hC.radius_eq] at hint
    rcases hfr_line_coradial hC.unit hR hxc hj with h | h
    · exact hfr_not_coradial_sector hS (hmemE _ hint 1 (Or.inl rfl))
        (hfr_arg_eq (e1 _ h) hxc (hne 1 (Or.inl rfl)))
    · exact hfr_not_coradial_sector hS (hmemE _ hint (-1) (Or.inr rfl))
        (hfr_arg_eq (e2 _ h) hxc (hne (-1) (Or.inr rfl)))
  · intro j hj hp
    obtain ⟨hxc, hint, q, hq3, hdq, hS⟩ := (htraj j).resolve_left hp
    refine ⟨q, hq3, hdq, hint, ?_⟩
    rw [hC.center_eq] at hxc hS
    have hint' := hint
    unfold InInt3 at hint'
    rw [hC.center_eq, hC.radius_eq] at hint'
    have hq' := hq3
    unfold OnSEC3 at hq'
    rw [hC.center_eq, hC.radius_eq] at hq'
    have hqc : q ≠ c := fun h => by
      rw [h, dist_self] at hq'
      linarith
    have hee : c + ((-1 : ℝ) * R) • u - c = -(c + ((1 : ℝ) * R) • u - c) := by
      rw [add_sub_cancel_left, add_sub_cancel_left, neg_one_mul, one_mul, neg_smul]
    have hcl := hfr_clean hxc hqc
      (fun z hz h => hC.not_center (h ▸ (Finset.mem_erase.1 hz).2))
      (hmemE _ hint' 1 (Or.inl rfl)) (hmemE _ hint' (-1) (Or.inr rfl)) hee
      (hne 1 (Or.inl rfl)) hS
    have hneg := hfr_cross_seg_neg (lt_of_le_of_ne (hC.side _ (rif_mem r t2 j)) hj)
      (q := q) (fun a ha h0 => by
        rcases hfr_line_coradial hC.unit hR (hcl a ha).1 h0 with h | h
        · exact (hcl a ha).2 _ (hmemE _ hint' 1 (Or.inl rfl)) (e1 _ h)
        · exact (hcl a ha).2 _ (hmemE _ hint' (-1) (Or.inr rfl)) (e2 _ h))
    intro a ha
    exact ⟨(hcl a ha).1, hneg a ha, fun i hij =>
      (hcl a ha).2 _ (Finset.mem_erase.2 ⟨fun h => hij (hI t2 h), rif_mem r t2 i⟩)⟩

/-- Lemma 5.3.6 from `t2` to `t3` (p. 62, "If a principal ray has no robots in SED/3 ..."):
procedure Half-disk, case B, fills every principal ray inside `SED/3`. The run freezes in a final
class, leaves Half-disk at a hand-off time `t4`, or reaches a time `t3` with `HalfFilledAt`. -/
theorem half_fill_rays {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t2)) (hh : IsHalfDisk (cfgAt r t2))
    (hA : ¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) (hray : RaysTwo (cfgAt r t2)) :
    (∃ t, t2 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t))) ∨
    (∃ t4, t2 ≤ t4 ∧ HalfExitAt r t4) ∨
    ∃ t3, t2 ≤ t3 ∧ HalfFilledAt r t3 := by
  clear hR hC
  obtain ⟨v, hv⟩ := hh
  have hCfg := hfr_cfg_of (by rw [rif_card r (hI t2)]; exact hn) hc hv hA hray
  have H := hfr_start hI hCfg htraj hturn
  obtain ⟨t3, h23, hinv, hnB⟩ := hfr_run hn hT r hI hF H
  exact Or.inr (Or.inr ⟨t3, h23, hfr_final hn hI H hinv hnB⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
