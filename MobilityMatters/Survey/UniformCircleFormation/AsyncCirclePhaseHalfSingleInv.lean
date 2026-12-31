module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CentralhalfEngineRobot
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfFill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPreRegular
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfChord

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the run invariant of a principal ray with one robot

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-62, and procedure Half-disk
(p. 36). Piece of hub #4854 (`hfs_run`, coordinator request of 18 Dec 2026: split into the
one-step preservation of a time-indexed mover invariant and the fair arrival from it).

The proved helpers (case-B destinations `HfsCfg.*`, Regular exclusion, the collinear case-A bridge)
were moved here from `AsyncCirclePhaseHalfSingle.lean` so that both pieces can use them.

Invariant `HfsInv r t2 c u R k` (the centre `c`, unit principal direction `u` and radius `R` of
`t2` stay fixed):
* `HfsShape`: a non-collinear Half-disk along `u` (`HfsCfg`), or the collinear case-A stretch in
  which one ray holds exactly two robots, its end and the point `c + σ (R/3) u` of `SEC/3`;
* every robot is frozen, still on its leg of `t2` (`HfsOrig`, an `EarlyRadial` leg), or a case-B
  mover of the current configuration (`HfsMover`, time-indexed) on its way to `c + σ (R/3) u`
  (`HfsMoverLeg`);
* at most one of the legs of `t2` still pending is not radial (`OneTurn` at `t2`);
* every point of every other leg is angularly farther from the ray's end than the mover (closer
  to the centre on ties), so the mover stays the case-B mover until it arrives (p. 62: "s does not
  become co-radial until it actually reaches the ray").
`HfsGoal r T` is the conclusion of `hfs_run` at `T`.

| Source | Lean name | Status |
| --- | --- | --- |
| procedure Half-disk p. 36, case B in a non-collinear Half-disk | `HfsCfg`, `HfsMover`, `HfsCfg.moves`, `HfsCfg.genStep_eq` | PROVED (helper) |
| procedure Half-disk p. 36, case-B destinations | `HfsCfg.dest_move`, `HfsCfg.dest_stay` | PROVED (helper) |
| §4.1 p. 19, a Regular set is never this Half-disk shape | `HfsCfg.not_regular` | PROVED (helper) |
| Lemma 5.3.6 p. 62, collinear case-A stretch: destinations | `hfs_caseA_bridge` | PROVED (helper) |
| Lemma 5.3.6 p. 62, case A again: every robot frozen | `hfs_caseA_frozen` | PROVED (helper) |
| Lemma 5.3.6 p. 62, the run invariant | `HfsShape`, `HfsOrig`, `HfsMoverLeg`, `HfsInv`, `HfsGoal` | DEFINITION |
| Lemma 5.3.6 p. 62, the invariant at `t2` | `hfs_inv_start` | PROVED |
| Lemma 5.3.6 p. 62, one event keeps the invariant | `hfs_inv_step` | PROVED |
| Lemma 5.3.6 p. 62, the mover stays first in angular order (from the leg classes) | `hfs_I4`, `hfs_ER_above`, `hfs_chord`, `hfs_movers_opp` | PROVED (helper) |
| Lemma 5.3.6 p. 62, both rays meet `SED/3`: the conclusion holds | `hfs_goal` | PROVED (helper) |
| procedure Half-disk p. 36, destinations in both shapes | `hfs_dest` | PROVED (helper) |
| Lemma 5.3.6 p. 62, the shape after a moving event | `hfs_shape_step`, `hfs_base_step` | PROVED (helper) |
| Lemma 5.3.6 p. 62, legs of `t2` and mover legs after a moving event | `hfs_orig_step`, `hfs_mover_step`, `hfs_orig_back` | PROVED (helper) |
-/
namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly


/-- A robot on an `EarlyRadial` leg is co-radial with no other robot off the centre (its main
sector of `S \ {x}` contains its own ray). -/
theorem hfs_earlyRadial_alone {S : Finset P} {x d z : P} (h : EarlyRadial S x d) (hz : z ∈ S)
    (hzx : z ≠ x) (hzc : z ≠ center S) : ¬ SameRay ℝ (x - center S) (z - center S) := by
  intro hsr
  obtain ⟨hxc, -, q, -, -, hsec⟩ := h
  set c := center S
  have harg : argAt c x = argAt c z := by
    obtain ⟨r1, r2, h1, h2, heq⟩ := hsr.exists_pos (sub_ne_zero.2 hxc) (sub_ne_zero.2 hzc)
    have : x - c = (r2 / r1) • (z - c) := by
      rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    exact hs_arg_pos (div_pos h2 h1) this
  have hzE : z ∈ S.erase x := Finset.mem_erase.2 ⟨hzx, hz⟩
  have hcw : ∀ p, cw c p x = cw c p z := fun p => by unfold cw; rw [harg]
  rcases hsec with h | h
  · have h1 := h z hzE
    have : cw c x z = 0 := by
      rw [← hcw x]; unfold cw; rw [sub_self]; exact ucf_tm_zero
    rw [this] at h1
    linarith [(ucf_cw_mem c x q).1]
  · have h1 := h z hzE
    rw [hcw q] at h1
    exact lt_irrefl _ h1

/-- Two vectors on the line of `v`, on the same side, point the same way. -/
theorem hfs_line_sameRay {v a b : P} {s : ℝ} (ha : cross v a = 0) (hb : cross v b = 0)
    (hsa : 0 < s * dot v a) (hsb : 0 < s * dot v b) : SameRay ℝ a b := by
  refine Or.inr (Or.inr ⟨s * dot v b, s * dot v a, hsb, hsa, ?_⟩)
  unfold cross at ha hb
  unfold dot
  ext k
  fin_cases k
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    linear_combination s * (-(b.ofLp 1)) * ha + s * a.ofLp 1 * hb
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    linear_combination s * b.ofLp 0 * ha - s * a.ofLp 0 * hb

/-- A point off the centre on the line of `v ≠ 0` has `dot v (x - c) ≠ 0`. -/
theorem hfs_dot_ne {v w : P} (hv : v ≠ 0) (hw : w ≠ 0) (h : cross v w = 0) : dot v w ≠ 0 := by
  intro h0
  have hdc : dot v w ^ 2 + cross v w ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, ← hs_dot_self v, ← hs_dot_self w]
    unfold dot cross
    ring
  rw [h0, h] at hdc
  have hp : ‖v‖ * ‖w‖ = 0 := by nlinarith [norm_nonneg v, norm_nonneg w, hdc]
  rcases mul_eq_zero.1 hp with h1 | h1
  · exact hv (norm_eq_zero.1 h1)
  · exact hw (norm_eq_zero.1 h1)

/-- In a collinear configuration (procedure Half-disk, case A) whose principal rays hold two
robots each, every robot off the centre is co-radial with another, so none is on an
`EarlyRadial` leg: every robot is frozen. -/
theorem hfs_caseA_frozen {S : Finset P} {v : P} (hv : IsPrincipalDir S v) (hA : HalfCaseA S v)
    (hrays : RaysTwo S) {x d : P} (hx : x ∈ S) (hc : center S ∉ S) : ¬ EarlyRadial S x d := by
  classical
  intro h
  have hxc : x ≠ center S := h.1
  have hcr : cross v (x - center S) = 0 := hA.1 x hx
  have hd : dot v (x - center S) ≠ 0 := hfs_dot_ne hv.1 (sub_ne_zero.2 hxc) hcr
  set s : ℝ := if 0 < dot v (x - center S) then 1 else -1 with hs
  have hs1 : s = 1 ∨ s = -1 := by rw [hs]; split_ifs <;> simp
  have hsx : 0 < s * dot v (x - center S) := by
    rw [hs]; split_ifs with h0
    · linarith
    · have : dot v (x - center S) < 0 := lt_of_le_of_ne (not_lt.1 h0) hd
      linarith
  have hxr : x ∈ rayPts S v s := by
    unfold rayPts; exact Finset.mem_filter.2 ⟨hx, hcr, hsx⟩
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two (hrays v hv s hs1)) x
  unfold rayPts at hz
  obtain ⟨hzS, hzc, hzs⟩ := Finset.mem_filter.1 hz
  have hz0 : z ≠ center S := fun he => hc (he ▸ hzS)
  exact hfs_earlyRadial_alone h hzS hzx hz0 (hfs_line_sameRay hcr hzc hsx hzs)

/-- A non-collinear Half-disk along the unit direction `u` with both ends `c ± R u` occupied and
no robot at the centre (the shape of the configuration in procedure Half-disk, case B, p. 36). -/
structure HfsCfg (S : Finset P) (c u : P) (R : ℝ) : Prop where
  unit : ‖u‖ = 1
  rpos : 0 < R
  center_eq : center S = c
  radius_eq : radius S = R
  sec_mem : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ∈ S
  side : ∀ z ∈ S, cross u (z - c) ≤ 0
  not_center : c ∉ S
  off : ∃ z ∈ S, cross u (z - c) ≠ 0

/-- In a non-collinear Half-disk every principal direction is a positive multiple of `u`. -/
theorem HfsCfg.principal {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) {w : P}
    (hw : IsPrincipalDir S w) : ∃ l : ℝ, 0 < l ∧ w = l • u := by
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
  refine ⟨dot u w, ?_, hdeq⟩
  obtain ⟨z, hz, hzc⟩ := hC.off
  have hz0 : cross u (z - c) < 0 := lt_of_le_of_ne (hC.side z hz) hzc
  have hwz := hwle z hz
  rw [hC.center_eq, hdeq, hs_cross_smul_left] at hwz
  rcases lt_trichotomy (dot u w) 0 with h | h | h
  · nlinarith
  · exfalso; apply hw0; rw [hdeq, h, zero_smul]
  · exact h

/-- For a configuration `hC : HfsCfg S c u R`, the unit direction `u` itself is a principal direction of `S`: it is nonzero, and every robot `z ∈ S` lies on the closed right side of the line through `c` in direction `u`, i.e. `cross u (z - c) ≤ 0`. -/
theorem HfsCfg.principal_u {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) :
    IsPrincipalDir S u := by
  refine ⟨fun h => ?_, fun z hz => by rw [hC.center_eq]; exact hC.side z hz⟩
  have := hC.unit
  rw [h, norm_zero] at this
  norm_num at this

/-- A configuration `hC : HfsCfg S c u R` is a Half-disk: `u` witnesses `IsHalfDisk S`, since `u` is a principal direction of `S` by `HfsCfg.principal_u`. -/
theorem HfsCfg.halfDisk {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) : IsHalfDisk S :=
  ⟨u, hC.principal_u⟩

/-- A configuration `hC : HfsCfg S c u R` is not central: `IsCentral S` would mean `center S ∈ S`, but `center S = c` and `c ∉ S` by `HfsCfg.not_center`. -/
theorem HfsCfg.not_central {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) :
    ¬ IsCentral S := by
  unfold IsCentral; rw [hC.center_eq]; exact hC.not_center

/-- The shape `HfsCfg` (a principal end `c + R u` with every robot on the right of `u`) is never a
Regular polygon: the vertex after `c + R u` lies strictly on the left. -/
theorem HfsCfg.not_regular {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R)
    (h5 : 5 ≤ S.card) : ¬ IsRegular S := by
  rintro ⟨o, ρ, φ, hρ, hS⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
  rw [hn] at hS h5
  have hc := acc_poly_center o hρ φ (n := n) (by omega)
  rw [← hS, hC.center_eq, hC.radius_eq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hR := hC.rpos
  have hm : c + (1 * R) • u ∈ S := hC.sec_mem 1 (Or.inl rfl)
  rw [hS] at hm
  obtain ⟨i, hi, hpv⟩ := Finset.mem_image.1 hm
  rw [Finset.mem_range] at hi
  set θ := φ + 2 * Real.pi * i / n with hθ
  have h0 := congrArg (fun p : P => p.ofLp 0) hpv
  have h1 := congrArg (fun p : P => p.ofLp 1) hpv
  simp only [polyVertex, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, one_mul] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hu0 : u.ofLp 0 = Real.cos θ := by
    have : R * u.ofLp 0 = R * Real.cos θ := by linarith
    exact mul_left_cancel₀ hR.ne' this
  have hu1 : u.ofLp 1 = Real.sin θ := by
    have : R * u.ofLp 1 = R * Real.sin θ := by linarith
    exact mul_left_cancel₀ hR.ne' this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  clear_value θ
  -- the next vertex
  obtain ⟨j, hj, hjθ⟩ : ∃ j, j < n ∧ Real.cos (φ + 2 * Real.pi * j / n) =
      Real.cos (θ + 2 * Real.pi / n) ∧ Real.sin (φ + 2 * Real.pi * j / n) =
      Real.sin (θ + 2 * Real.pi / n) := by
    by_cases hlt : i + 1 < n
    · refine ⟨i + 1, hlt, ?_, ?_⟩ <;> · congr 1; rw [hθ]; push_cast; ring
    · have hin : i + 1 = n := by omega
      have he : θ + 2 * Real.pi / n = φ + 2 * Real.pi := by
        rw [hθ]
        have : ((i : ℝ) + 1) = n := by exact_mod_cast hin
        field_simp
        linear_combination (2 * Real.pi) * this
      refine ⟨0, by omega, ?_, ?_⟩
      · rw [he, Real.cos_add_two_pi]; simp
      · rw [he, Real.sin_add_two_pi]; simp
  have hzS : polyVertex c R φ n j ∈ S := by
    rw [hS]; exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
  have hside := hC.side _ hzS
  have hcr : cross u (polyVertex c R φ n j - c) = R * Real.sin (2 * Real.pi / n) := by
    simp only [cross, polyVertex, add_sub_cancel_left, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hu0, hu1, hjθ.1, hjθ.2, Real.sin_add, Real.cos_add]
    linear_combination R * Real.sin (2 * Real.pi / ↑n) * Real.sin_sq_add_cos_sq θ
  have hsin : 0 < Real.sin (2 * Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hnpos]
    have : (5 : ℝ) ≤ n := by exact_mod_cast h5
    nlinarith [Real.pi_pos]
  rw [hcr] at hside
  nlinarith

/-- The end of the principal ray of sign `σ`. -/
theorem hfs_end_ray {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : c + (σ * R) • u ∈ rayPts S u σ :=
  (hfr_ray_mem hC.center_eq hC.unit σ).2
    ⟨hC.sec_mem σ hσ, σ * R, by rcases hσ with rfl | rfl <;> nlinarith [hC.rpos], rfl⟩

/-- The only robot of `SEC` on the principal ray of sign `σ` is its end. -/
theorem hfs_end_unique {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {e : P} (he : e ∈ rayPts S u σ) (hsec : OnSEC S e) :
    e = c + (σ * R) • u := by
  obtain ⟨-, a, ha, rfl⟩ := (hfr_ray_mem hC.center_eq hC.unit σ).1 he
  unfold OnSEC at hsec
  rw [hC.center_eq, hC.radius_eq, hs_dist_line c u a hC.unit, hfr_abs_sign hσ ha] at hsec
  have : a = σ * R := by
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  rw [this]

/-- The anti-footprint of the end `c + (σ * R) • u` of the principal ray of sign `σ = 1 ∨ σ = -1` in a configuration `hC : HfsCfg S c u R` is the point `c + (σ * (R / 3)) • u` on `SEC/3(S)` on the same ray: the anti-footprint scales the end's displacement from `c` by `(radius S / 3) / dist`, and `dist` is `R`. -/
theorem hfs_antiFoot_end {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : antiFoot S (c + (σ * R) • u) = c + (σ * (R / 3)) • u := by
  have h := hst_anti_axis (S := S) hC.unit (σ * R)
  rw [hC.center_eq, hC.radius_eq] at h
  rw [h]
  have hR := hC.rpos
  have habs : |σ * R| = R := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hR]
  rw [habs]
  congr 2
  field_simp

/-- `x` is the case-B mover of the principal ray of sign `σ` (procedure Half-disk, case B, p. 36):
the ray meets `SED/3` in no robot and `x` is the robot other than the ray's end `e = c + σ R u`
of smallest angular distance from `e`, closest to the centre among ties. -/
def HfsMover (S : Finset P) (c u : P) (R : ℝ) (x : P) (σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ rayPts S u σ, ¬ InSED3 S z) ∧ x ≠ c + (σ * R) • u ∧
    (∀ z ∈ S, z ≠ c + (σ * R) • u →
      theta S (c + (σ * R) • u) x ≤ theta S (c + (σ * R) • u) z) ∧
    (∀ z ∈ S, z ≠ c + (σ * R) • u →
      theta S (c + (σ * R) • u) z = theta S (c + (σ * R) • u) x → dist x c ≤ dist z c)

/-- Rescaling the direction by a positive factor `l` (`hl : 0 < l`) does not change the principal ray of sign `s = 1 ∨ s = -1`: `rayPts S (l • u) s = rayPts S u s`. -/
theorem hfs_ray_pos (S : Finset P) (u : P) {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    rayPts S (l • u) s = rayPts S u s := by
  rw [hfr_ray_smul S u hl.ne']
  exact hfr_ray_scale S u (by rcases hs with rfl | rfl <;> nlinarith)

/-- Procedure Half-disk, case B, in a non-collinear Half-disk: the moves of `x` for any principal
direction. -/
theorem HfsCfg.moves {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    {w x : P} (hw : IsPrincipalDir S w) :
    halfDiskMoves S w x = {y | ∃ σ, HfsMover S c u R x σ ∧ y = c + (σ * (R / 3)) • u} := by
  obtain ⟨l, hl, rfl⟩ := hC.principal hw
  have hnA : ¬ HalfCaseA S (l • u) := by
    rintro ⟨hcol, -⟩
    obtain ⟨z, hz, hzc⟩ := hC.off
    have := hcol z hz
    rw [hs_cross_smul_left, hC.center_eq] at this
    exact hzc ((mul_eq_zero.1 this).resolve_left hl.ne')
  have hBw : HalfCaseB S (l • u) := by
    obtain ⟨σ, hσ, h⟩ := hB
    exact ⟨σ, hσ, by rw [hfs_ray_pos S u hl hσ]; exact h⟩
  unfold halfDiskMoves
  rw [ite_eq_right hnA, ite_eq_left hBw]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, hnone, e, heray, heSEC, hxe, hmin, htie, rfl⟩
    rw [hfs_ray_pos S u hl hs] at hnone heray
    have he := hfs_end_unique hC hs heray heSEC
    subst he
    refine ⟨s, ⟨hs, hnone, hxe, hmin, fun z hz hze hth => ?_⟩, hfs_antiFoot_end hC hs⟩
    have := htie z hz hze hth
    rwa [hC.center_eq] at this
  · rintro ⟨σ, ⟨hσ, hnone, hxe, hmin, htie⟩, rfl⟩
    refine ⟨σ, hσ, by rw [hfs_ray_pos S u hl hσ]; exact hnone, c + (σ * R) • u,
      by rw [hfs_ray_pos S u hl hσ]; exact hfs_end_ray hC hσ, ?_, hxe, hmin, ?_,
      (hfs_antiFoot_end hC hσ).symm⟩
    · unfold OnSEC
      rw [hC.center_eq, hC.radius_eq]
      exact hfr_sec_dist hC.unit hC.rpos hσ
    · intro z hz hze hth
      rw [hC.center_eq]
      exact htie z hz hze hth

/-- Algorithm UCF in a non-Regular, non-collinear Half-disk in case B (p. 36): `genStep` is the
set of case-B moves. -/
theorem HfsCfg.genStep_eq {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R)
    (h5 : 5 ≤ S.card)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (x : P) :
    genStep W Fs Cr S x = {y | ∃ σ, HfsMover S c u R x σ ∧ y = c + (σ * (R / 3)) • u} := by
  have hpre : ¬ IsPreRegular S := halfDisk_outer_not_preRegular h5 hC.halfDisk
  have hreg : ¬ IsRegular S := hC.not_regular h5
  unfold genStep
  rw [ite_eq_right hreg, ite_eq_right hpre, ite_eq_right hC.not_central,
    ite_eq_left hC.halfDisk]
  ext y
  unfold halfDiskDest
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hy⟩
    rw [hC.moves hB hw] at hy
    exact hy
  · intro hy
    exact ⟨u, hC.principal_u, by rw [hC.moves hB hC.principal_u]; exact hy⟩

/-- The case-B mover of exactly one ray is sent to the point of that ray on `SEC/3`. -/
theorem HfsCfg.dest_move {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R)
    (h5 : 5 ≤ S.card)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} {σ : ℝ}
    (hm : HfsMover S c u R x σ) (hone : ∀ σ', HfsMover S c u R x σ' → σ' = σ) :
    genDest W Fs Cr S x = {c + (σ * (R / 3)) • u} := by
  have hset : {y | ∃ σ', HfsMover S c u R x σ' ∧ y = c + (σ' * (R / 3)) • u} =
      ({c + (σ * (R / 3)) • u} : Set P) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ', hm', rfl⟩
      rw [hone σ' hm']
    · rintro rfl
      exact ⟨σ, hm, rfl⟩
  rw [genDest, hC.genStep_eq h5 hB W Fs Cr x, hset, orStay,
    ite_eq_left (Set.singleton_nonempty _)]

/-- Every robot that is the case-B mover of no ray is told to stay. -/
theorem HfsCfg.dest_stay {S : Finset P} {c u : P} {R : ℝ} (hC : HfsCfg S c u R)
    (h5 : 5 ≤ S.card)
    (hB : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P}
    (hm : ∀ σ, ¬ HfsMover S c u R x σ) : genDest W Fs Cr S x = {x} := by
  have hset : {y | ∃ σ', HfsMover S c u R x σ' ∧ y = c + (σ' * (R / 3)) • u} = (∅ : Set P) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ', hm', -⟩
    exact hm σ' hm'
  rw [genDest, hC.genStep_eq h5 hB W Fs Cr x, hset, orStay,
    ite_eq_right Set.not_nonempty_empty]

open Classical in
/-- The collinear case-A stretch of Lemma 5.3.6 (p. 62): the swarm lies on the principal line
along the unit `u`, both ends `c ± R u` are robots, and the ray of sign `σ` holds exactly two
robots. Procedure Half-disk (case A) moves only the robot of the other ray closest to the centre:
outside `SED/3` to the point `c - σ (R/3) u` of its ray on `SEC/3`, inside `SED/3` by a turn; every
other robot stays. -/
theorem hfs_caseA_bridge {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hcS : center S = c) (hrS : radius S = R) (h5 : 5 ≤ S.card) (hσ : σ = 1 ∨ σ = -1)
    (hend : ∀ σ' : ℝ, (σ' = 1 ∨ σ' = -1) → c + (σ' * R) • u ∈ S)
    (hcol : ∀ z ∈ S, cross u (z - c) = 0) (hnc : c ∉ S) (h2 : (rayPts S u σ).card = 2)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hx : x ∈ S) :
    genDest W Fs Cr S x =
      if ClosestIn S (rayPts S u (-σ)) x then
        if InSED3 S x then turnPts S x (Real.pi / 3) else {c + (-σ * (R / 3)) • u}
      else {x} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hl0 : -σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hL : HalfShortLine S ((-σ) • u) 2 :=
    { unit_axis := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        rcases hσ with rfl | rfl <;> norm_num
      radius_pos := by rw [hrS]; exact hR
      left_mem := by
        rw [hcS, hrS, smul_smul, sub_eq_add_neg, ← neg_smul]
        have := hend σ hσ
        convert this using 3; ring
      right_mem := by
        rw [hcS, hrS, smul_smul]
        have := hend (-σ) (by rcases hσ with rfl | rfl <;> norm_num)
        convert this using 3; ring
      on_line := by
        intro z hz
        refine ⟨-σ * dot u (z - c), ?_⟩
        rw [hcS, smul_smul, show -σ * dot u (z - c) * -σ = dot u (z - c) by
          linear_combination (dot u (z - c)) * hσ2]
        exact hs_on_line c u z hu (hcol z hz)
      not_central := by unfold IsCentral; rw [hcS]; exact hnc
      short_card := by
        rw [hfr_ray_smul S u hl0, show (-1 : ℝ) * -σ = σ by ring, h2]
      short_size := Or.inr rfl }
  rw [halfShort_line_dest h5 hL W Fs Cr hx, hfr_ray_smul S u hl0, one_mul]
  by_cases hcl : ClosestIn S (rayPts S u (-σ)) x
  · simp only [hcl, ↓reduceIte]
    by_cases h3 : InSED3 S x
    · simp only [h3, ↓reduceIte]
    · simp only [h3, ↓reduceIte]
      obtain ⟨-, a, ha, hxa⟩ := (hfr_ray_mem hcS hu (-σ)).1 hcl.1
      have h := hst_anti_axis (S := S) hu a
      rw [hcS, hrS, ← hxa] at h
      rw [h, hfr_abs_sign (by rcases hσ with rfl | rfl <;> norm_num) ha]
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      congr 2
      rcases hσ with rfl | rfl <;> field_simp
  · simp only [hcl, ↓reduceIte]

/-- The shape of the configuration between `t2` and the arrival of the case-B movers: a
non-collinear Half-disk along `u`, or the collinear case-A stretch (Lemma 5.3.6 p. 62, the
five-robot run of #1650) in which one principal ray holds exactly its end and the point of `SEC/3`
reached by its mover. -/
def HfsShape (S : Finset P) (c u : P) (R : ℝ) : Prop :=
  HfsCfg S c u R ∨
    (‖u‖ = 1 ∧ 0 < R ∧ center S = c ∧ radius S = R ∧
      (∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ∈ S) ∧ c ∉ S ∧
      (∀ z ∈ S, cross u (z - c) = 0) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (rayPts S u σ).card = 2 ∧ c + (σ * (R / 3)) • u ∈ S)

/-- Robot `i` is still on its pending leg of `t2`, an `EarlyRadial` leg in the configuration after
`k` events. -/
def HfsOrig {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t2 k : ℕ) (i : Fin n) : Prop :=
  pcPend r k i ≠ r.posAt k i ∧ pcPend r k i = pcPend r t2 i ∧
    EarlyRadial (cfgAt r k) (r.posAt k i) (pcPend r k i)

/-- Robot `i` is the case-B mover of the ray of sign `σ` in the configuration after `k` events
(time-indexed) and its pending leg goes towards the point `c + σ (R/3) u` of that ray on `SEC/3`. -/
def HfsMoverLeg {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (k : ℕ) (c u : P) (R : ℝ) (i : Fin n) (σ : ℝ) : Prop :=
  pcPend r k i ≠ r.posAt k i ∧ HfsMover (cfgAt r k) c u R (r.posAt k i) σ ∧
    pcPend r k i ∈ segment ℝ (r.posAt k i) (c + (σ * (R / 3)) • u)

/-- The run invariant of Lemma 5.3.6 after `t2` (p. 62), with the case-B movers chosen in the
current configuration. -/
def HfsInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t2 : ℕ) (c u : P) (R : ℝ) (k : ℕ) : Prop :=
  HfsShape (cfgAt r k) c u R ∧
    (∀ i, pcPend r k i = r.posAt k i ∨ HfsOrig r t2 k i ∨ ∃ σ, HfsMoverLeg r k c u R i σ) ∧
    (∀ i j, i ≠ j → HfsOrig r t2 k i → HfsOrig r t2 k j →
      SameRay ℝ (pcPend r k i - c) (r.posAt k i - c) ∨
        SameRay ℝ (pcPend r k j - c) (r.posAt k j - c)) ∧
    (∀ i σ, HfsMoverLeg r k c u R i σ → ∀ j, j ≠ i → r.posAt k j ≠ c + (σ * R) • u →
      ∀ y ∈ segment ℝ (r.posAt k j) (pcPend r k j),
        theta (cfgAt r k) (c + (σ * R) • u) (r.posAt k i) <
            theta (cfgAt r k) (c + (σ * R) • u) y ∨
          (theta (cfgAt r k) (c + (σ * R) • u) (r.posAt k i) =
              theta (cfgAt r k) (c + (σ * R) • u) y ∧
            dist (r.posAt k i) c < dist y c))

/-- The conclusion of `hfs_run` at time `T`. -/
def HfsGoal {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (T : ℕ) : Prop :=
  ¬ IsCentral (cfgAt r T) ∧ IsHalfDisk (cfgAt r T) ∧
    (∀ i, pcPend r T i = r.posAt T i ∨
      EarlyRadial (cfgAt r T) (r.posAt T i) (pcPend r T i)) ∧
    OneTurn r T ∧ RaysTwo (cfgAt r T)

/-! ## Helpers of the invariant (hub #5005): angles around the centre -/

/-- `theta S a b`, the angular distance from `a` to `b` around the centre of `SED(S)`, is the inner-product angle between the displacement vectors `a - center S` and `b - center S`. -/
theorem hfs_th (S : Finset P) (a b : P) :
    theta S a b = InnerProductGeometry.angle (a - center S) (b - center S) := by
  unfold theta EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub]

/-- A point `y` on the segment from `p` to `q` is a convex combination of the displacements from `c`: there is `t` with `0 ≤ t ≤ 1` such that `y - c = (1 - t) • (p - c) + t • (q - c)` (`t = 0` gives `p`, `t = 1` gives `q`). -/
theorem hfs_seg_comb {p q y : P} (c : P) (hy : y ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y - c = (1 - t) • (p - c) + t • (q - c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  refine ⟨b, hb, by linarith, ?_⟩
  have : a = 1 - b := by linarith
  subst this
  module

/-- The cross product `cross u _` is linear in its second argument: `cross u (s • X + t • Y) = s * cross u X + t * cross u Y` for scalars `s t`. -/
theorem hfs_cross_comb (u X Y : P) (s t : ℝ) :
    cross u (s • X + t • Y) = s * cross u X + t * cross u Y := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The dot product `dot u _` is linear in its second argument: `dot u (s • X + t • Y) = s * dot u X + t * dot u Y` for scalars `s t`. -/
theorem hfs_dot_comb (u X Y : P) (s t : ℝ) :
    dot u (s • X + t • Y) = s * dot u X + t * dot u Y := by
  simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scaling the second argument of `cross u _` by `s` scales the cross product by `s`. -/
theorem hfs_cross_sm (u X : P) (s : ℝ) : cross u (s • X) = s * cross u X := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scaling the second argument of `dot u _` by `s` scales the dot product by `s`. -/
theorem hfs_dot_sm (u X : P) (s : ℝ) : dot u (s • X) = s * dot u X := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

/-- The cross product `cross w _` turns a difference of vectors into a difference of cross products: `cross w (a - b) = cross w a - cross w b`. -/
theorem hfs_cross_sub (w a b : P) : cross w (a - b) = cross w a - cross w b := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The dot product `dot w _` turns a difference of vectors into a difference of dot products: `dot w (a - b) = dot w a - dot w b` for all vectors `w a b`. -/
theorem hfs_dot_sub (w a b : P) : dot w (a - b) = dot w a - dot w b := by
  simp only [dot, PiLp.sub_apply]; ring

/-- A vector has zero cross product with itself: `cross u u = 0`. -/
theorem hfs_cross_self (u : P) : cross u u = 0 := by simp only [cross]; ring

/-- For a unit vector `u` (hypothesis `hu : ‖u‖ = 1`), the dot product of `u` with itself is `1`. -/
theorem hfs_dot_self1 {u : P} (hu : ‖u‖ = 1) : dot u u = 1 := by
  rw [hs_dot_self, hu]; norm_num

/-- A vector off the line of `w` makes an angle strictly between `0` and `π` with `w`. -/
theorem hfs_ang_off {w v : P} (hc : cross w v ≠ 0) :
    0 < InnerProductGeometry.angle w v ∧ InnerProductGeometry.angle w v < Real.pi := by
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg w v) (fun h => hc ?_),
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi w v) (fun h => hc ?_)⟩
  · obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h.symm
    rw [hr, hfs_cross_sm, hfs_cross_self, mul_zero]
  · obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 h
    rw [hr, hfs_cross_sm, hfs_cross_self, mul_zero]

/-- A non-zero vector on the line of `w` makes the angle `0` or `π` with it. -/
theorem hfs_ang_on {w v : P} (hw : w ≠ 0) (hv : v ≠ 0) (hc : cross w v = 0) :
    InnerProductGeometry.angle w v = 0 ∨ InnerProductGeometry.angle w v = Real.pi := by
  have hW := ucf_chord_dot_pos hw
  have hv' : v = (dot w v / dot w w) • w := by
    have h0 : v - (dot w v / dot w w) • w = 0 := by
      apply chg_zero_of hw
      · rw [hfs_cross_sub, hfs_cross_sm, hfs_cross_self, hc]; ring
      · rw [hfs_dot_sub, hfs_dot_sm, div_mul_cancel₀ _ hW.ne', sub_self]
    exact sub_eq_zero.1 h0
  set k := dot w v / dot w w
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right
    rw [hv', InnerProductGeometry.angle_smul_right_of_neg _ _ hk,
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hw, sub_zero]
  · exfalso; apply hv; rw [hv', hk, zero_smul]
  · left
    rw [hv', InnerProductGeometry.angle_smul_right_of_pos _ _ hk,
      InnerProductGeometry.angle_self hw]

/-- If the nonzero vectors `v` and `v'` lie on the same ray (`h : SameRay ℝ v v'`, so one is a positive multiple of the other), then they make the same inner-product angle with any vector `w`: the angle depends only on the ray, not on the chosen representative. -/
theorem hfs_angle_sameRay {w v v' : P} (h : SameRay ℝ v v') (hv : v ≠ 0) (hv' : v' ≠ 0) :
    InnerProductGeometry.angle w v = InnerProductGeometry.angle w v' := by
  obtain ⟨k, hk, he⟩ := h.exists_pos_left hv hv'
  rw [← he, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]

/-- Two vectors strictly on one side of the line of `w`, at equal angle from `w`, are on one
ray (the argument of `hdo_eq_of_angle`, AsyncCircleLookHalfDiskOuterPaths, outside this
closure). -/
theorem hfs_eq_of_angle {w p q : P} (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : 0 < cross w p * cross w q)
    (h : InnerProductGeometry.angle w p = InnerProductGeometry.angle w q) :
    SameRay ℝ p q := by
  have hc := congrArg Real.cos h
  rw [ucf_chord_cos, ucf_chord_cos] at hc
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [div_eq_div_iff (by positivity) (by positivity)] at hc
  have hd : dot w p * ‖q‖ = dot w q * ‖p‖ := by
    have h2 : ‖w‖ * (dot w p * ‖q‖ - dot w q * ‖p‖) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 h2 with h0 | h0
    · linarith
    · linarith
  have e1 : dot w (‖q‖ • p) = dot w (‖p‖ • q) := by
    rw [hfs_dot_sm, hfs_dot_sm]; linarith
  have e2 : dot (‖q‖ • p) (‖q‖ • p) = dot (‖p‖ • q) (‖p‖ • q) := by
    rw [← ucf_norm_sq, ← ucf_norm_sq, norm_smul, norm_smul, Real.norm_of_nonneg hnq.le,
      Real.norm_of_nonneg hnp.le]; ring
  have e3 : cross w (‖q‖ • p) = cross w (‖p‖ • q) := by
    have i1 := ucf_chord_id w (‖q‖ • p)
    have i2 := ucf_chord_id w (‖p‖ • q)
    rw [e1, e2] at i1
    have hsq : cross w (‖q‖ • p) ^ 2 = cross w (‖p‖ • q) ^ 2 := by linarith
    have hpos : 0 < cross w (‖q‖ • p) * cross w (‖p‖ • q) := by
      rw [hfs_cross_sm, hfs_cross_sm]
      have h3 : ‖q‖ * cross w p * (‖p‖ * cross w q) = (‖q‖ * ‖p‖) * (cross w p * cross w q) := by
        ring
      rw [h3]; exact mul_pos (mul_pos hnq hnp) hs
    have h4 : (cross w (‖q‖ • p) - cross w (‖p‖ • q)) * (cross w (‖q‖ • p) + cross w (‖p‖ • q))
        = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exfalso
      have h6 : cross w (‖q‖ • p) = -cross w (‖p‖ • q) := by linarith
      rw [h6] at hpos
      nlinarith [sq_nonneg (cross w (‖p‖ • q))]
  have h0 : ‖q‖ • p - ‖p‖ • q = 0 := by
    apply chg_zero_of hw
    · rw [hfs_cross_sub, e3, sub_self]
    · rw [hfs_dot_sub, e1, sub_self]
  exact Or.inr (Or.inr ⟨‖q‖, ‖p‖, hnq, hnp, sub_eq_zero.1 h0⟩)

/-- Two vectors in one closed side of the line of `w`, at equal angle from `w`, are on one ray. -/
theorem hfs_sameRay_of_angle {w p q : P} (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : 0 ≤ cross w p * cross w q)
    (h : InnerProductGeometry.angle w p = InnerProductGeometry.angle w q) :
    SameRay ℝ p q := by
  by_cases hcp : cross w p = 0
  · have hcq : cross w q = 0 := by
      by_contra hcq
      have := hfs_ang_off hcq
      rcases hfs_ang_on hw hp hcp with h1 | h1 <;> rw [h1] at h <;> linarith [this.1, this.2]
    rcases hfs_ang_on hw hp hcp with h1 | h1
    · obtain ⟨-, r1, hr1, e1⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h1
      obtain ⟨-, r2, hr2, e2⟩ := InnerProductGeometry.angle_eq_zero_iff.1 (h ▸ h1)
      refine Or.inr (Or.inr ⟨r2, r1, hr2, hr1, ?_⟩)
      rw [e1, e2, smul_smul, smul_smul, mul_comm]
    · obtain ⟨-, r1, hr1, e1⟩ := InnerProductGeometry.angle_eq_pi_iff.1 h1
      obtain ⟨-, r2, hr2, e2⟩ := InnerProductGeometry.angle_eq_pi_iff.1 (h ▸ h1)
      refine Or.inr (Or.inr ⟨-r2, -r1, by linarith, by linarith, ?_⟩)
      rw [e1, e2, smul_smul, smul_smul]; ring_nf
  · have hcq : cross w q ≠ 0 := by
      intro hcq
      have := hfs_ang_off hcp
      rcases hfs_ang_on hw hq hcq with h1 | h1 <;> rw [← h] at h1 <;> rw [h1] at this <;>
        linarith [this.1, this.2]
    exact hfs_eq_of_angle hw hp hq (lt_of_le_of_ne hs (fun h0 =>
      (mul_ne_zero hcp hcq) h0.symm)) h

/-- The angle from `w` decreases weakly, and stays positive where it was, along a segment towards
a point. Intermediate values: a continuous angle on a segment that never equals `θ0` and starts
above `θ0` stays above `θ0`. -/
theorem hfs_ivt {c e a b : P} {θ0 : ℝ} (he : e ≠ c)
    (hc : ∀ y ∈ segment ℝ a b, y ≠ c)
    (hne : ∀ y ∈ segment ℝ a b, EuclideanGeometry.angle e c y ≠ θ0)
    (ha : θ0 < EuclideanGeometry.angle e c a) :
    ∀ y ∈ segment ℝ a b, θ0 < EuclideanGeometry.angle e c y := by
  intro y hy
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun z => EuclideanGeometry.angle e c z) (segment ℝ a b) := by
    intro z hz
    have h := EuclideanGeometry.continuousAt_angle (x := (e, c, z)) he (hc z hz)
    have h2 : ContinuousAt (fun z : P => ((e, c, z) : P × P × P)) z := by fun_prop
    exact (ContinuousAt.comp (f := fun z : P => ((e, c, z) : P × P × P)) h h2).continuousWithinAt
  have hpre : IsPreconnected (segment ℝ a b) := (convex_segment a b).isPreconnected
  obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hy (left_mem_segment ℝ a b) hcont
    ⟨hle, ha.le⟩
  exact hne z hz hz0

/-! ## Helpers: the two shapes, angles from the ends, case-B movers -/

/-- The facts shared by both shapes of `HfsShape`. -/
structure HfsBase (S : Finset P) (c u : P) (R : ℝ) : Prop where
  unit : ‖u‖ = 1
  rpos : 0 < R
  center_eq : center S = c
  radius_eq : radius S = R
  sec_mem : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ∈ S
  side : ∀ z ∈ S, cross u (z - c) ≤ 0
  not_center : c ∉ S

/-- Either branch of `HfsShape S c u R` — a non-collinear `HfsCfg` or the collinear case-A stretch — supplies the shared facts packaged as `HfsBase S c u R`: `u` is unit, `R` is positive, `c` is the centre and `R` the radius of `S`, both ends `c ± R • u` belong to `S`, every robot lies on the closed right side of `u` (in the collinear branch `cross u (z - c) = 0`, hence `≤ 0`), and `c ∉ S`. -/
theorem hfs_shape_base {S : Finset P} {c u : P} {R : ℝ} (h : HfsShape S c u R) :
    HfsBase S c u R := by
  rcases h with h | ⟨hu, hR, hc, hr, hsec, hnc, hcol, -⟩
  · exact ⟨h.unit, h.rpos, h.center_eq, h.radius_eq, h.sec_mem, h.side, h.not_center⟩
  · exact ⟨hu, hR, hc, hr, hsec, fun z hz => (hcol z hz).le, hnc⟩

/-- Under a base shape `hB : HfsBase S c u R`, no robot `z ∈ S` is the centre: `z ≠ c`, since `hB.not_center` says `c ∉ S`. -/
theorem HfsBase.ne_c {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {z : P}
    (hz : z ∈ S) : z ≠ c := fun h => hB.not_center (h ▸ hz)

/-- Under a base shape `hB : HfsBase S c u R`, every robot `z ∈ S` lies within the radius: `dist z c ≤ R`, because `S` is contained in the disc of radius `radius S = R` about its centre `center S = c`. -/
theorem HfsBase.dist_le {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {z : P}
    (hz : z ∈ S) : dist z c ≤ R := by
  have h := (isSED_center ⟨z, hz⟩).1 z hz
  rwa [hB.center_eq, hB.radius_eq] at h

/-- A sign `σ` with `σ = 1 ∨ σ = -1` squares to `1`: `σ * σ = 1`. -/
theorem hfs_sig_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The displacement `(σ * R) • u` along a unit vector `u` is nonzero when `R > 0` and `σ = 1 ∨ σ = -1`: its norm is `|σ| * R = R > 0`. -/
theorem hfs_w_ne {u : P} (hu : ‖u‖ = 1) {R σ : ℝ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) :
    (σ * R) • u ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_smul, hu, mul_one, norm_zero, Real.norm_eq_abs] at this
  rcases hσ with rfl | rfl <;> simp at this <;> linarith

/-- The end `c + (σ * R) • u` of a unit direction `u` with `R > 0` and `σ = 1 ∨ σ = -1` differs from the centre `c`, since the displacement `(σ * R) • u` is nonzero by `hfs_w_ne`. -/
theorem hfs_e_ne {c u : P} (hu : ‖u‖ = 1) {R σ : ℝ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) :
    c + (σ * R) • u ≠ c := by
  intro h
  apply hfs_w_ne hu hR hσ
  have : c + (σ * R) • u - c = 0 := by rw [h, sub_self]
  rwa [add_sub_cancel_left] at this

/-- When `hc : center S = c`, the angle `theta S (c + s • u) y` from the point `c + s • u` on the ray of direction `u` to `y` is the inner-product angle between the displacements `s • u` and `y - c` from `c`. -/
theorem hfs_th_e {S : Finset P} {c u : P} (hc : center S = c) (s : ℝ) (y : P) :
    theta S (c + s • u) y = InnerProductGeometry.angle (s • u) (y - c) := by
  rw [hfs_th, hc, add_sub_cancel_left]

/-- When `hc : center S = c`, the angle from the opposite end `c + (-σ * R) • u` to `y` is the supplement of the angle from `c + (σ * R) • u` to `y`: `theta S (c + (-σ * R) • u) y = Real.pi - theta S (c + (σ * R) • u) y`, since negation of the first displacement negates its angle. -/
theorem hfs_th_neg {S : Finset P} {c u : P} (hc : center S = c) (R σ : ℝ) (y : P) :
    theta S (c + (-σ * R) • u) y = Real.pi - theta S (c + (σ * R) • u) y := by
  rw [hfs_th_e hc, hfs_th_e hc, neg_mul, neg_smul, InnerProductGeometry.angle_neg_left]

/-- The angle `theta S a b` at `center S` from `a` to `b` is at most `Real.pi`: it is an
`InnerProductGeometry.angle` once unfolded through `hfs_th`. No hypotheses on `S`, `a` or `b`
are needed. -/
theorem hfs_th_le_pi (S : Finset P) (a b : P) : theta S a b ≤ Real.pi := by
  rw [hfs_th]; exact InnerProductGeometry.angle_le_pi _ _

/-- The angle `theta S a b` at `center S` from `a` to `b` is nonnegative: it is an
`InnerProductGeometry.angle` once unfolded through `hfs_th`. No hypotheses on `S`, `a` or `b`
are needed. -/
theorem hfs_th_nonneg (S : Finset P) (a b : P) : 0 ≤ theta S a b := by
  rw [hfs_th]; exact InnerProductGeometry.angle_nonneg _ _

/-- A point off the centre makes the angle `0` with the end of the ray of sign `σ` exactly when it
lies on that ray. -/
theorem hfs_th_zero {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {y : P} (_hy : y ≠ c) :
    theta S (c + (σ * R) • u) y = 0 ↔ (cross u (y - c) = 0 ∧ 0 < σ * dot u (y - c)) := by
  have hσ2 := hfs_sig_sq hσ
  rw [hfs_th_e hc]
  constructor
  · intro h
    obtain ⟨-, r, hr, e⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
    rw [e, smul_smul, hfs_cross_sm, hfs_cross_self, hfs_dot_sm, hfs_dot_self1 hu]
    refine ⟨by ring, ?_⟩
    have : σ * (r * (σ * R) * 1) = (σ * σ) * (r * R) := by ring
    rw [this, hσ2, one_mul]; positivity
  · rintro ⟨h0, hpos⟩
    have hl := hs_on_line c u y hu h0
    have hyc : y - c = (σ * dot u (y - c) / R) • ((σ * R) • u) := by
      conv_lhs => rw [hl, add_sub_cancel_left]
      rw [smul_smul]; congr 1
      calc dot u (y - c) = (σ * σ) * dot u (y - c) * (R / R) := by
            rw [hσ2, div_self hR.ne']; ring
        _ = σ * dot u (y - c) / R * (σ * R) := by ring
    rw [hyc, InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hpos hR),
      InnerProductGeometry.angle_self (hfs_w_ne hu hR hσ)]

/-- The angle from the end `c + (σ * R) • u` of the principal ray of sign `σ` to `y` lies
strictly between `0` and `Real.pi`. The hypotheses fix the centre (`hc : center S = c`), the
radius scale (`hR : 0 < R`) and the sign (`hσ : σ = 1 ∨ σ = -1`), and `hy` says `y` is off
the principal line through `c` in direction `u`, so the angle is neither `0` (same ray) nor
`Real.pi` (opposite ray). -/
theorem hfs_th_off {S : Finset P} {c u : P} {R σ : ℝ} (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {y : P} (hy : cross u (y - c) ≠ 0) :
    0 < theta S (c + (σ * R) • u) y ∧ theta S (c + (σ * R) • u) y < Real.pi := by
  rw [hfs_th_e hc]
  apply hfs_ang_off
  rw [hs_cross_smul_left]
  exact mul_ne_zero (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hR.ne') hy

/-- On the principal line, the angle from the end `c + (σ * R) • u` of the ray of sign `σ`
to `y` is `0` or `Real.pi`: `y` lies on the same ray as the end or on the opposite ray.
The hypotheses are `hu : ‖u‖ = 1`, `hR : 0 < R`, `hσ : σ = 1 ∨ σ = -1`,
`hc : center S = c`, `hy : y ≠ c` (so `y - c` is a nonzero displacement from the centre),
and `h0 : cross u (y - c) = 0`, putting `y` on the principal line. -/
theorem hfs_th_line {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {y : P} (hy : y ≠ c)
    (h0 : cross u (y - c) = 0) :
    theta S (c + (σ * R) • u) y = 0 ∨ theta S (c + (σ * R) • u) y = Real.pi := by
  rw [hfs_th_e hc]
  apply hfs_ang_on (hfs_w_ne hu hR hσ) (sub_ne_zero.2 hy)
  rw [hs_cross_smul_left, h0, mul_zero]

/-- Equal angles from an end, in the closed half-plane `cross u ≤ 0`: one ray from the centre. -/
theorem hfs_th_sameRay {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {y z : P} (hy : y ≠ c) (hz : z ≠ c)
    (hyl : cross u (y - c) ≤ 0) (hzl : cross u (z - c) ≤ 0)
    (h : theta S (c + (σ * R) • u) y = theta S (c + (σ * R) • u) z) :
    SameRay ℝ (y - c) (z - c) := by
  rw [hfs_th_e hc, hfs_th_e hc] at h
  refine hfs_sameRay_of_angle (hfs_w_ne hu hR hσ) (sub_ne_zero.2 hy) (sub_ne_zero.2 hz) ?_ h
  rw [hs_cross_smul_left, hs_cross_smul_left]
  have : σ * R * cross u (y - c) * (σ * R * cross u (z - c)) =
      (σ * R) ^ 2 * (cross u (y - c) * cross u (z - c)) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos hyl hzl)

/-- In the closed half-plane `cross u ≤ 0`, two points at the same angle from the end
`c + (σ * R) • u` and at the same distance from the centre `c` coincide. The hypotheses are
`hu : ‖u‖ = 1`, `hR : 0 < R`, `hσ : σ = 1 ∨ σ = -1`, `hc : center S = c`,
`hy : y ≠ c` and `hz : z ≠ c`, the half-plane bounds `hyl` and `hzl` (which exclude the
mirror image on the other side of the principal line), the equal angles `h`, and the equal
distances `hd` from `c`. -/
theorem hfs_eq_of_th {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {y z : P} (hy : y ≠ c) (hz : z ≠ c)
    (hyl : cross u (y - c) ≤ 0) (hzl : cross u (z - c) ≤ 0)
    (h : theta S (c + (σ * R) • u) y = theta S (c + (σ * R) • u) z)
    (hd : dist y c = dist z c) : y = z := by
  have hsr := hfs_th_sameRay hu hR hσ hc hy hz hyl hzl h
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact sub_left_inj.1 (hsr.eq_of_norm_eq hd)

/-- Points on the same ray from the centre `c` make the same angle with any point
`c + s • u` on the line through `c` in direction `u`: the angle depends only on the ray of
`y - c` and `z - c` from `c`, not on their lengths. The hypotheses are `hc : center S = c`,
`hy : y ≠ c`, `hz : z ≠ c`, and `h : SameRay ℝ (y - c) (z - c)`; no sign, unit or positivity
condition on `s`, `u` or the rays is needed. -/
theorem hfs_th_of_sameRay {S : Finset P} {c u : P} (hc : center S = c) (s : ℝ) {y z : P}
    (hy : y ≠ c) (hz : z ≠ c) (h : SameRay ℝ (y - c) (z - c)) :
    theta S (c + s • u) y = theta S (c + s • u) z := by
  rw [hfs_th_e hc, hfs_th_e hc]
  exact hfs_angle_sameRay h (sub_ne_zero.2 hy) (sub_ne_zero.2 hz)

/-- The angle from the end `c + (σ * R) • u` of the principal ray of sign `σ` to the
opposite end `c + (-σ * R) • u` is `Real.pi`: the two displacements from the centre `c` are
negatives of each other. The hypotheses are `hu : ‖u‖ = 1`, `hR : 0 < R`,
`hσ : σ = 1 ∨ σ = -1` and `hc : center S = c`. -/
theorem hfs_th_end_opp {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) :
    theta S (c + (σ * R) • u) (c + (-σ * R) • u) = Real.pi := by
  rw [hfs_th_e hc, add_sub_cancel_left, neg_mul, neg_smul, InnerProductGeometry.angle_neg_right,
    InnerProductGeometry.angle_self (hfs_w_ne hu hR hσ), sub_zero]

/-- The point of the ray of sign `σ` on `SEC/3`, `c + (σ * (R / 3)) • u`, belongs to the
principal ray `rayPts S u σ` whenever it is a robot of `S` (`hA`). The other hypotheses are
`hu : ‖u‖ = 1`, `hR : 0 < R`, `hσ : σ = 1 ∨ σ = -1` and `hc : center S = c`; they give
`cross u` vanishing on the ray and `0 < σ * dot u ((σ * (R / 3)) • u)` since
`σ * σ = 1` and `R / 3 > 0`, which is what `rayPts` requires. -/
theorem hfs_A_ray {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) (hA : c + (σ * (R / 3)) • u ∈ S) :
    c + (σ * (R / 3)) • u ∈ rayPts S u σ :=
  (hfr_ray_mem hc hu σ).2 ⟨hA, σ * (R / 3), by
    have := hfs_sig_sq hσ
    nlinarith, rfl⟩

/-- The point of the ray of sign `σ` on `SEC/3`, `c + (σ * (R / 3)) • u`, is in `SED/3`:
`InSED3 S` means `dist x (center S) ≤ radius S / 3`, and with `hc : center S = c`,
`hr : radius S = R`, `hu : ‖u‖ = 1`, `hσ : σ = 1 ∨ σ = -1` and `hR : 0 < R` its distance
from `c` is exactly `R / 3`. -/
theorem hfs_A_sed3 {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) (hr : radius S = R) :
    InSED3 S (c + (σ * (R / 3)) • u) := by
  unfold InSED3; rw [hc, hr, hfr_D_dist hu hσ hR]

/-- In both shapes, a case-B mover is not on the opposite principal ray. -/
theorem hfs_mover_lt_pi {S : Finset P} {c u : P} {R : ℝ} (hS : HfsShape S c u R)
    (h5 : 5 ≤ S.card) {x : P} {σ : ℝ} (hm : HfsMover S c u R x σ) :
    theta S (c + (σ * R) • u) x < Real.pi := by
  obtain ⟨hσ, hnone, -, hmin, -⟩ := hm
  rcases hS with hC | ⟨hu, hR, hc, hr, hsec, hnc, hcol, σ0, hσ0, h2, hA⟩
  · obtain ⟨z, hz, hzc⟩ := hC.off
    have hze : z ≠ c + (σ * R) • u := by
      rintro rfl
      apply hzc
      rw [add_sub_cancel_left, hfs_cross_sm, hfs_cross_self, mul_zero]
    exact lt_of_le_of_lt (hmin z hz hze) (hfs_th_off hC.rpos hσ hC.center_eq hzc).2
  · by_cases hs : σ = σ0
    · subst hs
      exact absurd (hfs_A_sed3 hu hR hσ hc hr) (hnone _ (hfs_A_ray hu hR hσ hc hA))
    have hσn : σ = -σ0 := by
      rcases hσ with rfl | rfl <;> rcases hσ0 with rfl | rfl <;>
        first | (exfalso; exact hs rfl) | norm_num
    have hsub : S ⊆ rayPts S u σ0 ∪ rayPts S u σ := by
      intro z hz
      have hzc : z ≠ c := fun h => hnc (h ▸ hz)
      have hd := hfs_dot_ne (v := u) (w := z - c) (by rintro rfl; simp at hu)
        (sub_ne_zero.2 hzc) (hcol z hz)
      rw [Finset.mem_union]
      unfold rayPts
      rw [Finset.mem_filter, Finset.mem_filter, hc]
      rcases lt_or_gt_of_ne hd with h | h
      · rcases hσ0 with rfl | rfl
        · right; exact ⟨hz, hcol z hz, by rw [hσn]; linarith⟩
        · left; exact ⟨hz, hcol z hz, by linarith⟩
      · rcases hσ0 with rfl | rfl
        · left; exact ⟨hz, hcol z hz, by linarith⟩
        · right; exact ⟨hz, hcol z hz, by rw [hσn]; linarith⟩
    have hc3 : 2 ≤ (rayPts S u σ).card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨z, hz, hze⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two hc3)
      (c + (σ * R) • u)
    have hzS : z ∈ S := (Finset.mem_filter.1 hz).1
    have hzc : z ≠ c := fun h => hnc (h ▸ hzS)
    have hz0 : theta S (c + (σ * R) • u) z = 0 := by
      have := (Finset.mem_filter.1 hz).2
      rw [hc] at this
      exact (hfs_th_zero hu hR hσ hc hzc).2 this
    have := hmin z hzS hze
    rw [hz0] at this
    linarith [Real.pi_pos]

/-- A case-B mover `x` of the ray of sign `σ` lying on the principal line through `c` in
direction `u` lies on the `σ`-side of `c`, strictly beyond the `SEC/3` point: `R / 3 < dist x c`
and `0 < σ * dot u (x - c)`. The hypotheses are the shape `hS : HfsShape S c u R` (a
non-collinear Half-disk or the collinear case-A stretch), `h5 : 5 ≤ S.card`,
`hm : HfsMover S c u R x σ` and `hx : x ∈ S`; the conclusion is conditional on
`cross u (x - c) = 0`. -/
theorem hfs_mover_line {S : Finset P} {c u : P} {R : ℝ} (hS : HfsShape S c u R)
    (h5 : 5 ≤ S.card) {x : P} {σ : ℝ} (hm : HfsMover S c u R x σ) (hx : x ∈ S) :
    cross u (x - c) = 0 → R / 3 < dist x c ∧ 0 < σ * dot u (x - c) := by
  intro h0
  have hB := hfs_shape_base hS
  have hlt := hfs_mover_lt_pi hS h5 hm
  have hxc := hB.ne_c hx
  rcases hfs_th_line hB.unit hB.rpos hm.1 hB.center_eq hxc h0 with h | h
  · have hr := (hfs_th_zero hB.unit hB.rpos hm.1 hB.center_eq hxc).1 h
    have hray : x ∈ rayPts S u σ := by
      unfold rayPts; rw [Finset.mem_filter, hB.center_eq]; exact ⟨hx, hr⟩
    have := hm.2.1 x hray
    unfold InSED3 at this
    rw [hB.center_eq, hB.radius_eq] at this
    exact ⟨not_le.1 this, hr.2⟩
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)

/-- A case-B mover `x` of the ray of sign `σ` is not the opposite end
`c + (-σ * R) • u`: the angle from the `σ`-end to the opposite end is `Real.pi`
(`hfs_th_end_opp`), while a mover's angle from its own ray's end is strictly below
`Real.pi` by minimality (`hfs_mover_lt_pi`). The hypotheses are the shape
`hS : HfsShape S c u R`, `h5 : 5 ≤ S.card` and `hm : HfsMover S c u R x σ`. -/
theorem hfs_mover_ne_end {S : Finset P} {c u : P} {R : ℝ} (hS : HfsShape S c u R)
    (h5 : 5 ≤ S.card) {x : P} {σ : ℝ} (hm : HfsMover S c u R x σ) :
    x ≠ c + (-σ * R) • u := by
  rintro rfl
  have hB := hfs_shape_base hS
  have := hfs_mover_lt_pi hS h5 hm
  rw [hfs_th_end_opp hB.unit hB.rpos hm.1 hB.center_eq] at this
  exact lt_irrefl _ this

/-- Two case-B movers of the same ray are the same robot. -/
theorem hfs_mover_unique {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {x y : P}
    {σ : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hmx : HfsMover S c u R x σ)
    (hmy : HfsMover S c u R y σ) : x = y := by
  have h1 := hmx.2.2.2.1 y hy hmy.2.2.1
  have h2 := hmy.2.2.2.1 x hx hmx.2.2.1
  have hth : theta S (c + (σ * R) • u) x = theta S (c + (σ * R) • u) y := le_antisymm h1 h2
  have d1 := hmx.2.2.2.2 y hy hmy.2.2.1 hth.symm
  have d2 := hmy.2.2.2.2 x hx hmx.2.2.1 hth
  exact hfs_eq_of_th hB.unit hB.rpos hmx.1 hB.center_eq (hB.ne_c hx) (hB.ne_c hy)
    (hB.side x hx) (hB.side y hy) hth (le_antisymm d1 d2)

/-- Movers of the two rays at the same angle are the same robot. -/
theorem hfs_movers_opp {S : Finset P} {c u : P} {R : ℝ} (hS : HfsShape S c u R)
    (h5 : 5 ≤ S.card) {x y : P} {σ : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hmx : HfsMover S c u R x σ) (hmy : HfsMover S c u R y (-σ))
    (hth : theta S (c + (σ * R) • u) x = theta S (c + (σ * R) • u) y) : x = y := by
  have hB := hfs_shape_base hS
  have hyne : y ≠ c + (σ * R) • u := by
    have := hfs_mover_ne_end hS h5 hmy
    rwa [neg_neg] at this
  have hxne : x ≠ c + (-σ * R) • u := hfs_mover_ne_end hS h5 hmx
  have d1 := hmx.2.2.2.2 y hy hyne hth.symm
  have hth' : theta S (c + (-σ * R) • u) x = theta S (c + (-σ * R) • u) y := by
    rw [hfs_th_neg hB.center_eq, hfs_th_neg hB.center_eq, hth]
  have d2 := hmy.2.2.2.2 x hx hxne hth'
  exact hfs_eq_of_th hB.unit hB.rpos hmx.1 hB.center_eq (hB.ne_c hx) (hB.ne_c hy)
    (hB.side x hx) (hB.side y hy) hth (le_antisymm d1 d2)

/-! ## Helpers: chords towards `SEC/3`, legs in an open sector -/

/-- A point `y` of the segment from `p` to the `SEC/3` point `c + (σ * (R / 3)) • u` of
the ray of sign `σ` is a convex combination of the two endpoints, expressed relative to
`c`: for some `t` with `0 ≤ t ≤ 1`,
`y - c = (1 - t) • (p - c) + (t * (σ * (R / 3))) • u`. The only hypothesis is
`hy : y ∈ segment ℝ p (c + (σ * (R / 3)) • u)`; no condition on `σ`, `R` or `u` is
needed. -/
theorem hfs_chord_comb {c u p y : P} {R σ : ℝ}
    (hy : y ∈ segment ℝ p (c + (σ * (R / 3)) • u)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y - c = (1 - t) • (p - c) + (t * (σ * (R / 3))) • u := by
  obtain ⟨t, h0, h1, h⟩ := hfs_seg_comb c hy
  exact ⟨t, h0, h1, by rw [h, add_sub_cancel_left, smul_smul]⟩

/-- Coordinates of a point of a chord towards the point of the ray of sign `σ` on `SEC/3`. -/
theorem hfs_chord_pt {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hσ : σ = 1 ∨ σ = -1) {p y : P}
    (hy : y ∈ segment ℝ p (c + (σ * (R / 3)) • u)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ cross u (y - c) = (1 - t) * cross u (p - c) ∧
      σ * dot u (y - c) = (1 - t) * (σ * dot u (p - c)) + t * (R / 3) ∧
      (t = 1 → y = c + (σ * (R / 3)) • u) := by
  obtain ⟨t, h0, h1, h⟩ := hfs_chord_comb hy
  have hσ2 := hfs_sig_sq hσ
  refine ⟨t, h0, h1, ?_, ?_, ?_⟩
  · rw [h, hfs_cross_comb, hfs_cross_self]; ring
  · rw [h, hfs_dot_comb, hfs_dot_self1 hu]
    linear_combination (t * (R / 3)) * hσ2
  · rintro rfl
    have : y - c = (σ * (R / 3)) • u := by rw [h]; simp
    rw [← this, add_sub_cancel]

theorem hfs_dist_line {c u y : P} (hu : ‖u‖ = 1) (h0 : cross u (y - c) = 0) :
    dist y c = |dot u (y - c)| := by
  have hl := hs_on_line c u y hu h0
  rw [hl, hs_dist_line c u _ hu, ← hl]

/-- Along a chord towards the point of the ray of sign `σ` on `SEC/3`, the angle from the end of
that ray does not increase, and where it stays equal the distance to the centre does not increase
(the start is off the principal line, or on that ray outside `SED/3`). -/
theorem hfs_chord {S : Finset P} {c u : P} {R σ : ℝ} (hu : ‖u‖ = 1) (hR : 0 < R)
    (hσ : σ = 1 ∨ σ = -1) (hc : center S = c) {p y : P} (hp : p ≠ c)
    (hline : cross u (p - c) = 0 → R / 3 < dist p c ∧ 0 < σ * dot u (p - c))
    (hy : y ∈ segment ℝ p (c + (σ * (R / 3)) • u)) :
    theta S (c + (σ * R) • u) y ≤ theta S (c + (σ * R) • u) p ∧
    (theta S (c + (σ * R) • u) y = theta S (c + (σ * R) • u) p → dist y c ≤ dist p c) := by
  have hσ2 := hfs_sig_sq hσ
  by_cases h0 : cross u (p - c) = 0
  · obtain ⟨hd, hpos⟩ := hline h0
    obtain ⟨t, ht0, ht1, hcr, hdt, -⟩ := hfs_chord_pt hu hσ hy
    rw [h0, mul_zero] at hcr
    have hb : 0 < σ * dot u (y - c) := by
      rw [hdt]
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hR, mul_nonneg (sub_nonneg.2 ht1) hpos.le]
    have hyc : y ≠ c := by
      rintro rfl
      rw [sub_self] at hb
      simp [dot] at hb
    have hty := (hfs_th_zero (S := S) hu hR hσ hc hyc).2 ⟨hcr, hb⟩
    have htp := (hfs_th_zero (S := S) hu hR hσ hc hp).2 ⟨h0, hpos⟩
    rw [hty, htp]
    refine ⟨le_rfl, fun _ => ?_⟩
    rw [hfs_dist_line hu hcr, hfs_dist_line hu h0, hfr_abs_sign hσ hb, hfr_abs_sign hσ hpos]
    rw [hfs_dist_line hu h0, hfr_abs_sign hσ hpos] at hd
    nlinarith
  · have hw := hfs_w_ne hu hR hσ
    have hA : c + (σ * (R / 3)) • u - c = (1 / 3 : ℝ) • ((σ * R) • u) := by
      rw [add_sub_cancel_left, smul_smul]; congr 1; ring
    have hpw : cross ((σ * R) • u) (p - c) ≠ 0 := by
      rw [hs_cross_smul_left]
      exact mul_ne_zero (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hR.ne') h0
    have hp0 := (hfs_th_off (S := S) hR hσ hc h0).1
    rcases ucf_chord hw (by norm_num : (0 : ℝ) < 1 / 3) hA hpw hy with h | h | ⟨-, h⟩
    · subst h; exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hth : theta S (c + (σ * R) • u) y = 0 := by
        rw [h, hfs_th_e hc, hA, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num),
          InnerProductGeometry.angle_self hw]
      refine ⟨by rw [hth]; exact hp0.le, fun he => ?_⟩
      rw [hth] at he
      exact absurd he.symm hp0.ne'
    · rw [hfs_th_e hc, hfs_th_e hc]
      exact ⟨h.le, fun he => absurd he h.ne⟩

/-- A robot on its `EarlyRadial` leg is never on a leg towards the point of a principal ray on
`SEC/3` (that point is co-radial with the end of the ray, so it is in no open main sector). -/
theorem hfs_noER {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {x d : P} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hE : EarlyRadial S x d) (hdx : d ≠ x)
    (hd : d ∈ segment ℝ x (c + (σ * (R / 3)) • u)) : False := by
  obtain ⟨hxc, hint, q, hq3, hdq, hsec⟩ := hE
  unfold InInt3 at hint
  unfold OnSEC3 at hq3
  rw [hB.center_eq, hB.radius_eq] at hint hq3
  rw [hB.center_eq] at hxc hsec
  have hR := hB.rpos
  set A := c + (σ * (R / 3)) • u with hAdef
  have hA3 : dist A c = R / 3 := hfr_D_dist hB.unit hσ hR
  have hqA : q = A := by
    obtain ⟨a1, b1, ha1, hb1, hab1, e1⟩ := hdq
    obtain ⟨a2, b2, ha2, hb2, hab2, e2⟩ := hd
    have hb1p : b1 ≠ 0 := by
      rintro rfl
      apply hdx; rw [← e1, zero_smul, add_zero, show a1 = 1 by linarith, one_smul]
    have hb2p : b2 ≠ 0 := by
      rintro rfl
      apply hdx; rw [← e2, zero_smul, add_zero, show a2 = 1 by linarith, one_smul]
    have hl : 0 < b2 / b1 := div_pos (lt_of_le_of_ne hb2 (Ne.symm hb2p))
      (lt_of_le_of_ne hb1 (Ne.symm hb1p))
    have hq : q = x + (b2 / b1) • (A - x) := by
      have h1 : b1 • (q - x) = b2 • (A - x) := by
        have ea1 : a1 = 1 - b1 := by linarith
        have ea2 : a2 = 1 - b2 := by linarith
        subst ea1 ea2
        have : (1 - b1) • x + b1 • q = (1 - b2) • x + b2 • A := by rw [e1, e2]
        rw [smul_sub, smul_sub]
        linear_combination (norm := module) this
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hb1p, one_smul,
        add_sub_cancel]
    set l := b2 / b1
    have k1 := ucf_dist_sq_add_smul c x (A - x) 1
    have k2 := ucf_dist_sq_add_smul c x (A - x) l
    rw [one_smul, add_sub_cancel, dist_comm, hA3] at k1
    rw [← hq, dist_comm, hq3] at k2
    have hW : 0 ≤ dot (A - x) (A - x) := by rw [← ucf_norm_sq]; positivity
    have hg : 0 < (R / 3) ^ 2 - dist c x ^ 2 := by
      rw [dist_comm]; nlinarith [dist_nonneg (x := x) (y := c)]
    have hfac : (l - 1) * (((R / 3) ^ 2 - dist c x ^ 2) + l * dot (A - x) (A - x)) = 0 := by
      linear_combination l * k1 - k2
    rcases mul_eq_zero.1 hfac with h | h
    · rw [hq, show l = 1 by linarith, one_smul, add_sub_cancel]
    · nlinarith [mul_nonneg hl.le hW]
  have heS : c + (σ * R) • u ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hB.sec_mem σ hσ⟩
    rw [← h, hfr_sec_dist hB.unit hR hσ] at hint
    linarith
  have he'S : c + (-σ * R) • u ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hB.sec_mem (-σ) (by rcases hσ with rfl | rfl <;> norm_num)⟩
    rw [← h, hfr_sec_dist hB.unit hR (by rcases hσ with rfl | rfl <;> norm_num)] at hint
    linarith
  have hqc : q ≠ c := by
    rw [hqA]; intro h; rw [h, dist_self] at hA3; linarith
  have hcl := hfr_clean hxc hqc
    (fun z hz => hB.ne_c (Finset.mem_of_mem_erase hz)) heS he'S
    (by rw [add_sub_cancel_left, add_sub_cancel_left, neg_mul, neg_smul])
    (hfs_e_ne hB.unit hR hσ) hsec
  apply (hcl q (right_mem_segment ℝ x q)).2 _ heS
  rw [hqA, hAdef, add_sub_cancel_left, add_sub_cancel_left]
  have : (σ * R) • u = (3 : ℝ) • ((σ * (R / 3)) • u) := by rw [smul_smul]; congr 1; ring
  rw [this]
  exact SameRay.sameRay_pos_smul_right _ (by norm_num)

/-- A robot on the principal line is not on an `EarlyRadial` leg (it is co-radial with an end). -/
theorem hfs_line_notER {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {x d : P}
    (hx : x ∈ S) (h0 : cross u (x - c) = 0) : ¬ EarlyRadial S x d := by
  intro hE
  have hint := hE.2.1
  unfold InInt3 at hint
  rw [hB.center_eq, hB.radius_eq] at hint
  have hR := hB.rpos
  have hxc := hB.ne_c hx
  have hp : c + R • u ∈ S := by have := hB.sec_mem 1 (Or.inl rfl); rwa [one_mul] at this
  have hm : c - R • u ∈ S := by
    have := hB.sec_mem (-1) (Or.inr rfl); rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
  have dp : dist (c + R • u) c = R := by
    rw [hs_dist_line c u R hB.unit, abs_of_pos hR]
  have dm : dist (c - R • u) c = R := by
    rw [hs_dist_sub c u R hB.unit, abs_of_pos hR]
  rcases hfr_line_coradial hB.unit hR hxc h0 with h | h
  · have hzx : c + R • u ≠ x := by intro he; rw [he] at dp; linarith
    have hzc : c + R • u ≠ center S := by
      rw [hB.center_eq]; intro he; rw [he, dist_self] at dp; linarith
    exact hfs_earlyRadial_alone hE hp hzx hzc (by rw [hB.center_eq]; exact h)
  · have hzx : c - R • u ≠ x := by intro he; rw [he] at dm; linarith
    have hzc : c - R • u ≠ center S := by
      rw [hB.center_eq]; intro he; rw [he, dist_self] at dm; linarith
    exact hfs_earlyRadial_alone hE hm hzx hzc (by rw [hB.center_eq]; exact h)

/-- An `EarlyRadial` leg: its commanded segment avoids the centre, stays strictly on the side of
the principal line, and no point of it is co-radial with another robot (`hfr_clean`). -/
theorem hfs_ER_clean {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {x d : P}
    (hx : x ∈ S) (hE : EarlyRadial S x d) :
    dist x c < R / 3 ∧ ∃ q, dist q c = R / 3 ∧ d ∈ segment ℝ x q ∧
      ∀ a ∈ segment ℝ x q, a ≠ c ∧ cross u (a - c) < 0 ∧
        ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (a - c) (z - c) := by
  obtain ⟨hxc, hint, q, hq3, hdq, hsec⟩ := hE
  unfold InInt3 at hint
  unfold OnSEC3 at hq3
  rw [hB.center_eq, hB.radius_eq] at hint hq3
  rw [hB.center_eq] at hxc hsec
  have hR := hB.rpos
  have hσ1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have heS : c + (1 * R) • u ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hB.sec_mem 1 hσ1⟩
    rw [← h, hfr_sec_dist hB.unit hR hσ1] at hint
    linarith
  have he'S : c + (-1 * R) • u ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hB.sec_mem (-1) (Or.inr rfl)⟩
    rw [← h, hfr_sec_dist hB.unit hR (Or.inr rfl)] at hint
    linarith
  have hcl := hfr_clean hxc (fun h => by rw [h, dist_self] at hq3; linarith)
    (fun z hz => hB.ne_c (Finset.mem_of_mem_erase hz)) heS he'S
    (by rw [add_sub_cancel_left, add_sub_cancel_left, neg_mul, neg_smul])
    (hfs_e_ne hB.unit hR hσ1) hsec
  have hne : ∀ a ∈ segment ℝ x q, cross u (a - c) ≠ 0 := by
    intro a ha h0
    obtain ⟨hac, hz⟩ := hcl a ha
    rcases hfr_line_coradial hB.unit hR hac h0 with h | h
    · apply hz _ heS; rwa [one_mul]
    · apply hz _ he'S; rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg]
  have hx0 : cross u (x - c) < 0 :=
    lt_of_le_of_ne (hB.side x hx) (hne x (left_mem_segment ℝ x q))
  have hneg := hfr_cross_seg_neg hx0 hne
  exact ⟨hint, q, hq3, hdq, fun a ha => ⟨(hcl a ha).1, hneg a ha,
    fun z hz hzx => (hcl a ha).2 z (Finset.mem_erase.2 ⟨hzx, hz⟩)⟩⟩

/-- The legs of `EarlyRadial` robots are angularly beyond every case-B mover (intermediate
values along the commanded segment, which is co-radial with no other robot). -/
theorem hfs_ER_above {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {x q m : P}
    {σ : ℝ} (hxS : x ∈ S) (hxR : dist x c < R / 3) (hm : HfsMover S c u R m σ) (hmS : m ∈ S)
    (hmx : m ≠ x)
    (hcl : ∀ a ∈ segment ℝ x q, a ≠ c ∧ cross u (a - c) < 0 ∧
      ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (a - c) (z - c)) :
    ∀ a ∈ segment ℝ x q, theta S (c + (σ * R) • u) m < theta S (c + (σ * R) • u) a := by
  have hσ := hm.1
  have hR := hB.rpos
  have hne : ∀ a ∈ segment ℝ x q,
      theta S (c + (σ * R) • u) a ≠ theta S (c + (σ * R) • u) m := by
    intro a ha he
    obtain ⟨hac, hal, hz⟩ := hcl a ha
    exact hz m hmS hmx (hfs_th_sameRay hB.unit hR hσ hB.center_eq hac (hB.ne_c hmS) hal.le
      (hB.side m hmS) he)
  have hxe : x ≠ c + (σ * R) • u := by
    rintro rfl; rw [hfr_sec_dist hB.unit hR hσ] at hxR; linarith
  have hle := hm.2.2.2.1 x hxS hxe
  have hlt : theta S (c + (σ * R) • u) m < theta S (c + (σ * R) • u) x :=
    lt_of_le_of_ne hle (fun h => hne x (left_mem_segment ℝ x q) h.symm)
  have hth : ∀ y, theta S (c + (σ * R) • u) y = EuclideanGeometry.angle (c + (σ * R) • u) c y :=
    fun y => by unfold theta; rw [hB.center_eq]
  have key := hfs_ivt (c := c) (e := c + (σ * R) • u) (a := x) (b := q)
    (θ0 := EuclideanGeometry.angle (c + (σ * R) • u) c m) (hfs_e_ne hB.unit hR hσ)
    (fun a ha => (hcl a ha).1)
    (by intro a ha; have := hne a ha; rwa [hth, hth] at this)
    (by rwa [hth, hth] at hlt)
  intro a ha
  rw [hth, hth]; exact key a ha

/-! ## Helpers: one event of the engine -/

/-- One event, seen from robot `i` (thin application of the shared `centralHalf_engine_robot`): `i` keeps its position, or the event is a *progress* or *arrive* event of `i`
and its new position lies on the segment to the point it moves to. -/
theorem hfs_engine_robot {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨
      ∃ y : P, (r.state w).phase i = .moving y ∧
        r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y ∧
        ((∃ q, r.ev w = .progress i q) ∨ r.ev w = .arrive i) :=
  centralHalf_engine_robot r w i


/-- One event moves at most one robot, and a *Look* moves nobody. -/
theorem hfs_step_engine {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) :
    (∀ i j, i ≠ j → r.posAt (s + 1) i ≠ r.posAt s i → r.posAt (s + 1) j = r.posAt s j) ∧
    (∀ k i, r.ev s = .look k → r.posAt (s + 1) i = r.posAt s i) := by
  refine ⟨?_, ?_⟩
  · intro i j hij hi
    rcases hfs_engine_robot r s j with hj | ⟨_, _, _, hej⟩
    · exact hj
    rcases hfs_engine_robot r s i with h | ⟨_, _, _, hei⟩
    · exact absurd h hi
    exfalso
    apply hij
    rcases hei with ⟨q, hq⟩ | hq <;> rcases hej with ⟨q', hq'⟩ | hq' <;> rw [hq] at hq' <;>
      cases hq' <;> rfl
  · intro k i hk
    rcases hfs_engine_robot r s i with h | ⟨_, _, _, he⟩
    · exact h
    rcases he with ⟨q, hq⟩ | hq <;> rw [hk] at hq <;> cases hq

theorem hfs_idle {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) (h : (r.state t).phase i = .idle) : pcPend r t i = r.posAt t i := by
  simp only [pcPend, pcPendS, h]; rfl

/-! ## Helpers: the legs of the invariant -/

/-- Every robot at an end of the principal line is frozen. -/
theorem hfs_end_frozen {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k) {i : Fin n} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (he : r.posAt k i = c + (σ * R) • u) :
    pcPend r k i = r.posAt k i := by
  obtain ⟨hsh, hI2, -, -⟩ := hinv
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  rcases hI2 i with h | ⟨-, -, hE⟩ | ⟨σ', -, hm, -⟩
  · exact h
  · have := (hfs_ER_clean hB (rif_mem r k i) hE).1
    rw [he, hfr_sec_dist hB.unit hB.rpos hσ] at this
    linarith [hB.rpos]
  · exfalso
    have h1 := hm.2.2.1
    have h2 := hfs_mover_ne_end hsh h5 hm
    rcases hm.1 with rfl | rfl <;> rcases hσ with rfl | rfl
    · exact h1 he
    · exact h2 (by rw [he]; try norm_num)
    · exact h2 (by rw [he]; try norm_num)
    · exact h1 he

/-- The legs of the invariant avoid the centre and stay in the closed half-disk. -/
theorem hfs_legs {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k) (i : Fin n) :
    ∀ y ∈ segment ℝ (r.posAt k i) (pcPend r k i),
      y ≠ c ∧ dist y c ≤ R ∧ cross u (y - c) ≤ 0 := by
  obtain ⟨hsh, hI2, -, -⟩ := hinv
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hxS := rif_mem r k i
  have hR := hB.rpos
  rcases hI2 i with h | ⟨-, -, hE⟩ | ⟨σ, -, hm, hseg⟩
  · intro y hy
    rw [h, segment_same, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hB.ne_c hxS, hB.dist_le hxS, hB.side _ hxS⟩
  · obtain ⟨hxR, q, hq3, hdq, hcl⟩ := hfs_ER_clean hB hxS hE
    intro y hy
    have hyq : y ∈ segment ℝ (r.posAt k i) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq hy
    obtain ⟨hyc, hyl, -⟩ := hcl y hyq
    refine ⟨hyc, ?_, hyl.le⟩
    have hb : y ∈ Metric.closedBall c (R / 3) :=
      (convex_closedBall c (R / 3)).segment_subset (Metric.mem_closedBall.2 hxR.le)
        (Metric.mem_closedBall.2 hq3.le) hyq
    have := Metric.mem_closedBall.1 hb
    linarith
  · intro y hy
    have hσ := hm.1
    have hyA : y ∈ segment ℝ (r.posAt k i) (c + (σ * (R / 3)) • u) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg hy
    obtain ⟨t, ht0, ht1, hcr, hdt, hA⟩ := hfs_chord_pt hB.unit hσ hyA
    have hline := hfs_mover_line hsh h5 hm hxS
    refine ⟨?_, ?_, ?_⟩
    · intro hyc
      rw [hyc, sub_self, ucf_cross_zero] at hcr
      rw [hyc, sub_self, show dot u 0 = 0 by simp [dot], mul_zero] at hdt
      by_cases h0 : cross u (r.posAt k i - c) = 0
      · have := (hline h0).2
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) this.le, mul_nonneg ht0 hR.le,
          mul_pos (show (0:ℝ) < 1 by norm_num) this]
      · have h1t : 1 - t = 0 := by
          rcases mul_eq_zero.1 hcr.symm with h | h
          · exact h
          · exact absurd h h0
        have ht : t = 1 := by linarith
        rw [ht] at hdt
        linarith
    · have hb : y ∈ Metric.closedBall c R :=
        (convex_closedBall c R).segment_subset (Metric.mem_closedBall.2 (hB.dist_le hxS))
          (Metric.mem_closedBall.2 (by rw [hfr_D_dist hB.unit hσ hR]; linarith)) hyA
      exact Metric.mem_closedBall.1 hb
    · rw [hcr]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hB.side _ hxS)

/-- The base of the shape after an event that keeps every pending end. -/
theorem hfs_base_step {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i)) :
    HfsBase (cfgAt r (k + 1)) c u R := by
  have hB := hfs_shape_base hinv.1
  have hR := hB.rpos
  have hpt : ∀ z ∈ cfgAt r (k + 1), z ≠ c ∧ dist z c ≤ R ∧ cross u (z - c) ≤ 0 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hfs_legs hn hI hinv i _ (hM i).2
  have hend : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → c + (σ * R) • u ∈ cfgAt r (k + 1) := by
    intro σ hσ
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hB.sec_mem σ hσ)
    have hf := hfs_end_frozen hn hI hinv hσ hi
    have := (hM i).2
    rw [hf, segment_same, Set.mem_singleton_iff] at this
    rw [← hi, ← this]
    exact rif_mem r (k + 1) i
  have hp : c + R • u ∈ cfgAt r (k + 1) := by
    have := hend 1 (Or.inl rfl); rwa [one_mul] at this
  have hm : c - R • u ∈ cfgAt r (k + 1) := by
    have := hend (-1) (Or.inr rfl); rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
  obtain ⟨hc, hr⟩ := halfShort_disk_of_diameter hB.unit hR hm hp (fun z hz => (hpt z hz).2.1)
  exact ⟨hB.unit, hR, hc, hr, hend, fun z hz => (hpt z hz).2.2,
    fun h => (hpt c h).1 rfl⟩

/-! ## Helpers: one event that keeps every pending end -/

/-- A robot of a moving case-B mover leg stays in the configuration's closed half-disk, and an
unmoved robot keeps its point. -/
theorem hfs_moved_mover {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ}
    (hinv : HfsInv r t2 c u R k)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i))
    {m : Fin n} (hmv : r.posAt (k + 1) m ≠ r.posAt k m) :
    HfsOrig r t2 k m ∨ ∃ σ, HfsMoverLeg r k c u R m σ := by
  rcases hinv.2.1 m with h | h | h
  · exfalso; apply hmv
    have := (hM m).2
    rw [h, segment_same, Set.mem_singleton_iff] at this
    exact this
  · exact Or.inl h
  · exact Or.inr h

/-- An `EarlyRadial` robot keeps its `EarlyRadial` leg through an event that keeps every pending
end (Lemma 5.3.6 p. 62: its leg stays in its open sector). -/
theorem hfs_orig_step {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hB' : HfsBase (cfgAt r (k + 1)) c u R)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i))
    (_h1 : ∀ i j, i ≠ j → r.posAt (k + 1) i ≠ r.posAt k i → r.posAt (k + 1) j = r.posAt k j)
    {i : Fin n} (hi : HfsOrig r t2 k i) (hfz : pcPend r (k + 1) i ≠ r.posAt (k + 1) i) :
    HfsOrig r t2 (k + 1) i := by
  have hinv' := hinv
  obtain ⟨hsh, hI2, hI3, hI4⟩ := hinv
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hR := hB.rpos
  obtain ⟨hne, hpt2, hE⟩ := hi
  obtain ⟨hM1, hM2⟩ := hM i
  unfold HfsOrig
  rw [hM1] at hfz ⊢
  refine ⟨hfz, hpt2, ?_⟩
  have hxS := rif_mem r k i
  obtain ⟨hxR, q, hq3, hdq, hcl⟩ := hfs_ER_clean hB hxS hE
  have hx'q : r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) q :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq hM2
  have hdq' : pcPend r k i ∈ segment ℝ (r.posAt (k + 1) i) q := hsrs_ordered hdq hM2
  have hsub : segment ℝ (r.posAt (k + 1) i) q ⊆ segment ℝ (r.posAt k i) q :=
    (convex_segment _ _).segment_subset hx'q (right_mem_segment ℝ _ _)
  have hx'ne : r.posAt (k + 1) i ≠ q := by
    intro h
    rw [h, segment_same, Set.mem_singleton_iff] at hdq'
    exact hfz (hdq'.trans h.symm)
  refine ⟨?_, ?_, q, ?_, hdq', ?_⟩
  · rw [hB'.center_eq]; exact (hcl _ hx'q).1
  · unfold InInt3
    rw [hB'.center_eq, hB'.radius_eq]
    obtain ⟨t, ht0, ht1, hyc⟩ := hfs_seg_comb c hx'q
    have ht : t < 1 := by
      rcases lt_or_eq_of_le ht1 with h | h
      · exact h
      · exfalso; apply hx'ne
        rw [h] at hyc
        have : r.posAt (k + 1) i - c = q - c := by rw [hyc]; simp
        exact sub_left_inj.1 this
    rw [dist_eq_norm, hyc]
    calc ‖(1 - t) • (r.posAt k i - c) + t • (q - c)‖
        ≤ ‖(1 - t) • (r.posAt k i - c)‖ + ‖t • (q - c)‖ := norm_add_le _ _
      _ = (1 - t) * dist (r.posAt k i) c + t * dist q c := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0,
            dist_eq_norm, dist_eq_norm]
      _ < R / 3 := by rw [hq3]; nlinarith
  · unfold OnSEC3; rw [hB'.center_eq, hB'.radius_eq]; exact hq3
  · rw [hB'.center_eq]
    apply coRadialExit_sameSector_of_segment
    · intro a ha; exact (hcl a (hsub ha)).1
    · intro z hz a ha
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.1 hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hzS
      have hmi : m ≠ i := fun h => hzx (h ▸ rfl)
      have haq := hsub ha
      have hac := (hcl a haq).1
      by_cases hmv : r.posAt (k + 1) m = r.posAt k m
      · rw [hmv]
        exact (hcl a haq).2.2 _ (rif_mem r k m) (fun h => hmi (hI k h))
      · have hm'c : r.posAt (k + 1) m ≠ c := hB'.ne_c (rif_mem r (k + 1) m)
        rcases hfs_moved_mover hinv' hM hmv with hom | ⟨σ, hml⟩
        · obtain ⟨hnem, -, hEm⟩ := id hom
          obtain ⟨-, qm, -, hdqm, hclm⟩ := hfs_ER_clean hB (rif_mem r k m) hEm
          have hm'q : r.posAt (k + 1) m ∈ segment ℝ (r.posAt k m) qm :=
            (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdqm (hM m).2
          rcases hI3 i m (Ne.symm hmi) ⟨hne, hpt2, hE⟩ hom with hri | hrm
          · obtain ⟨l, hl, hal⟩ := hfr_radial_q (hB.ne_c hxS) hne hdq hri
              (fun a' ha' => (hcl a' ha').1) a haq
            intro hsr
            rw [hal] at hsr
            have h2 : SameRay ℝ (r.posAt k i - c) (r.posAt (k + 1) m - c) := by
              have := hsr.pos_smul_left (inv_pos.2 hl)
              rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at this
            exact (hclm _ hm'q).2.2 _ hxS (fun h => hmi (hI k h).symm) h2.symm
          · have hdmc : pcPend r k m ≠ c := (hclm _ hdqm).1
            obtain ⟨l, hl, hml'⟩ := hfr_radial_pos (hB.ne_c (rif_mem r k m))
              (Or.inr ⟨hrm, hdmc⟩) (hM m).2
            intro hsr
            rw [hml'] at hsr
            have h2 : SameRay ℝ (a - c) (r.posAt k m - c) := by
              have := hsr.pos_smul_right (inv_pos.2 hl)
              rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at this
            exact (hcl a haq).2.2 _ (rif_mem r k m) (fun h => hmi (hI k h)) h2
        · obtain ⟨-, hmov, hseg⟩ := hml
          have hσ := hmov.1
          have habove := hfs_ER_above hB hxS hxR hmov (rif_mem r k m)
            (fun h => hmi (hI k h)) hcl a haq
          have hm'A : r.posAt (k + 1) m ∈ segment ℝ (r.posAt k m) (c + (σ * (R / 3)) • u) :=
            (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg (hM m).2
          have hch := (hfs_chord hB.unit hR hσ hB.center_eq (hB.ne_c (rif_mem r k m))
            (hfs_mover_line hsh h5 hmov (rif_mem r k m)) hm'A).1
          intro hsr
          have := hfs_th_of_sameRay (u := u) hB.center_eq (σ * R) hac hm'c hsr
          linarith

/-- A case-B mover that has not arrived stays the case-B mover of its ray through an event that
keeps every pending end (p. 62: "s does not become co-radial until it actually reaches the
ray"). -/
theorem hfs_mover_step {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hB' : HfsBase (cfgAt r (k + 1)) c u R)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i))
    (h1 : ∀ i j, i ≠ j → r.posAt (k + 1) i ≠ r.posAt k i → r.posAt (k + 1) j = r.posAt k j)
    {i : Fin n} {σ : ℝ} (hml : HfsMoverLeg r k c u R i σ)
    (hfz : pcPend r (k + 1) i ≠ r.posAt (k + 1) i) :
    HfsMoverLeg r (k + 1) c u R i σ := by
  have hinv' := hinv
  obtain ⟨hsh, hI2, hI3, hI4⟩ := hinv
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hR := hB.rpos
  obtain ⟨hdx, hmov, hseg⟩ := hml
  have hσ := hmov.1
  obtain ⟨hM1, hM2⟩ := hM i
  unfold HfsMoverLeg
  rw [hM1] at hfz ⊢
  have hxS := rif_mem r k i
  set x := r.posAt k i with hxdef
  set x' := r.posAt (k + 1) i with hx'def
  set A := c + (σ * (R / 3)) • u with hAdef
  set e := c + (σ * R) • u with hedef
  have hx'A : x' ∈ segment ℝ x A :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg hM2
  have hdA : pcPend r k i ∈ segment ℝ x' A := hsrs_ordered hseg hM2
  have hx'neA : x' ≠ A := by
    intro h
    rw [h, segment_same, Set.mem_singleton_iff] at hdA
    exact hfz (hdA.trans h.symm)
  have hline := hfs_mover_line hsh h5 hmov hxS
  obtain ⟨t, ht0, ht1, hcr, hdt, htA⟩ := hfs_chord_pt hB.unit hσ hx'A
  have ht : t < 1 := lt_of_le_of_ne ht1 (fun h => hx'neA (htA h))
  have hch := hfs_chord hB.unit hR hσ hB.center_eq (hB.ne_c hxS) hline hx'A
  have hσ2 := hfs_sig_sq hσ
  refine ⟨hfz, ⟨hσ, ?_, ?_, ?_, ?_⟩, hdA⟩
  · -- the ray holds no robot of `SED/3`
    intro z hz hz3
    unfold rayPts at hz
    rw [Finset.mem_filter, hB'.center_eq] at hz
    obtain ⟨hzS, hzl, hzp⟩ := hz
    unfold InSED3 at hz3
    rw [hB'.center_eq, hB'.radius_eq] at hz3
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hzS
    by_cases hmi : m = i
    · rw [hmi, ← hx'def] at hzl hzp hz3
      have h0 : cross u (x - c) = 0 := by
        have h' := hzl
        rw [hcr] at h'
        rcases mul_eq_zero.1 h' with h | h
        · exact absurd h (by linarith)
        · exact h
      obtain ⟨hdx3, hpos⟩ := hline h0
      rw [hfs_dist_line hB.unit hzl, hfr_abs_sign hσ hzp, hdt] at hz3
      rw [hfs_dist_line hB.unit h0, hfr_abs_sign hσ hpos] at hdx3
      nlinarith
    · by_cases hmv : r.posAt (k + 1) m = r.posAt k m
      · rw [hmv] at hzl hzp hz3
        apply hmov.2.1 (r.posAt k m)
        · unfold rayPts; rw [Finset.mem_filter, hB.center_eq]; exact ⟨rif_mem r k m, hzl, hzp⟩
        · unfold InSED3; rw [hB.center_eq, hB.radius_eq]; exact hz3
      · have hmne : r.posAt k m ≠ e := by
          intro he
          exact hmv (by
            have hf := hfs_end_frozen hn hI hinv' hσ he
            have := (hM m).2
            rw [hf, segment_same, Set.mem_singleton_iff] at this
            exact this)
        have hzc := hB'.ne_c (rif_mem r (k + 1) m)
        have hz0 := (hfs_th_zero (S := cfgAt r k) hB.unit hR hσ hB.center_eq hzc).2 ⟨hzl, hzp⟩
        rcases hI4 i σ ⟨hdx, hmov, hseg⟩ m hmi hmne _ (hM m).2 with h | ⟨h, hd⟩
        · rw [hz0] at h; linarith [hfs_th_nonneg (cfgAt r k) e x]
        · rw [hz0] at h
          have hxr := (hfs_th_zero (S := cfgAt r k) hB.unit hR hσ hB.center_eq (hB.ne_c hxS)).1 h
          have hxn := hmov.2.1 x (by
            unfold rayPts; rw [Finset.mem_filter, hB.center_eq]; exact ⟨hxS, hxr⟩)
          unfold InSED3 at hxn
          rw [hB.center_eq, hB.radius_eq] at hxn
          linarith
  · -- not the end of the ray
    intro he
    have hx'e : dist x' c = R := by rw [he, hfr_sec_dist hB.unit hR hσ]
    obtain ⟨t', ht0', ht1', hyc⟩ := hfs_seg_comb c hx'A
    have hle : dist x' c ≤ (1 - t') * R + t' * (R / 3) := by
      rw [dist_eq_norm, hyc]
      calc ‖(1 - t') • (x - c) + t' • (A - c)‖ ≤ ‖(1 - t') • (x - c)‖ + ‖t' • (A - c)‖ :=
            norm_add_le _ _
        _ = (1 - t') * dist x c + t' * dist A c := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0',
              dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - t') * R + t' * (R / 3) := by
            rw [hfr_D_dist hB.unit hσ hR]
            nlinarith [hB.dist_le hxS]
    have ht'0 : t' = 0 := by nlinarith
    rw [ht'0] at hyc
    have : x' = x := by
      have h2 : x' - c = x - c := by rw [hyc]; simp
      exact sub_left_inj.1 h2
    exact hmov.2.2.1 (this ▸ he)
  · -- smallest angle
    intro z hz hze
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
    by_cases hmi : m = i
    · subst hmi; exact le_rfl
    by_cases hmv : r.posAt (k + 1) m = r.posAt k m
    · rw [hmv] at hze ⊢
      rw [show theta (cfgAt r (k + 1)) e x' = theta (cfgAt r k) e x' by
        unfold theta; rw [hB'.center_eq, hB.center_eq]]
      rw [show theta (cfgAt r (k + 1)) e (r.posAt k m) = theta (cfgAt r k) e (r.posAt k m) by
        unfold theta; rw [hB'.center_eq, hB.center_eq]]
      exact hch.1.trans (hmov.2.2.2.1 _ (rif_mem r k m) hze)
    · have hix : x' = x := h1 m i hmi hmv
      have hmne : r.posAt k m ≠ e := by
        intro he
        exact hmv (by
          have hf := hfs_end_frozen hn hI hinv' hσ he
          have := (hM m).2
          rw [hf, segment_same, Set.mem_singleton_iff] at this
          exact this)
      rw [show theta (cfgAt r (k + 1)) e x' = theta (cfgAt r k) e x' by
        unfold theta; rw [hB'.center_eq, hB.center_eq]]
      rw [show theta (cfgAt r (k + 1)) e (r.posAt (k + 1) m) =
          theta (cfgAt r k) e (r.posAt (k + 1) m) by
        unfold theta; rw [hB'.center_eq, hB.center_eq]]
      rw [hix]
      rcases hI4 i σ ⟨hdx, hmov, hseg⟩ m hmi hmne _ (hM m).2 with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  · -- ties
    intro z hz hze hth
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
    by_cases hmi : m = i
    · subst hmi; exact le_rfl
    rw [show theta (cfgAt r (k + 1)) e x' = theta (cfgAt r k) e x' by
      unfold theta; rw [hB'.center_eq, hB.center_eq]] at hth
    rw [show theta (cfgAt r (k + 1)) e (r.posAt (k + 1) m) =
        theta (cfgAt r k) e (r.posAt (k + 1) m) by
      unfold theta; rw [hB'.center_eq, hB.center_eq]] at hth
    by_cases hmv : r.posAt (k + 1) m = r.posAt k m
    · rw [hmv] at hze hth ⊢
      have hle := hmov.2.2.2.1 _ (rif_mem r k m) hze
      have heq : theta (cfgAt r k) e x' = theta (cfgAt r k) e x := by
        apply le_antisymm hch.1; rw [← hth]; exact hle
      have h2 := hmov.2.2.2.2 _ (rif_mem r k m) hze (by rw [hth, heq])
      exact (hch.2 heq).trans h2
    · have hix : x' = x := h1 m i hmi hmv
      have hmne : r.posAt k m ≠ e := by
        intro he
        exact hmv (by
          have hf := hfs_end_frozen hn hI hinv' hσ he
          have := (hM m).2
          rw [hf, segment_same, Set.mem_singleton_iff] at this
          exact this)
      rw [hix] at hth ⊢
      rcases hI4 i σ ⟨hdx, hmov, hseg⟩ m hmi hmne _ (hM m).2 with h | ⟨-, h⟩
      · rw [hth] at h; exact absurd h (lt_irrefl _)
      · exact h.le

/-- Principal directions of an `HfsBase` configuration are nonzero multiples of `u`. -/
theorem hfs_principal_base {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {v : P}
    (hv : IsPrincipalDir S v) : ∃ l : ℝ, l ≠ 0 ∧ v = l • u := by
  obtain ⟨hv0, hvle⟩ := hv
  have h1 := hvle _ (hB.sec_mem 1 (Or.inl rfl))
  have h2 := hvle _ (hB.sec_mem (-1) (Or.inr rfl))
  rw [hB.center_eq, add_sub_cancel_left, rif_cross_smul] at h1 h2
  have hR := hB.rpos
  have hdv : cross v u = 0 := by
    rcases lt_trichotomy (cross v u) 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have hvd : cross u v = 0 := by simp only [cross] at hdv ⊢; linarith
  have hdeq : v = dot u v • u := by
    simpa only [sub_zero, zero_add] using
      hs_on_line 0 u v hB.unit (by simpa only [sub_zero] using hvd)
  refine ⟨dot u v, fun h => hv0 ?_, hdeq⟩
  rw [hdeq, h, zero_smul]

theorem hfs_ray_sign (S : Finset P) (u : P) {l s : ℝ} (hl : l ≠ 0) (hs : s = 1 ∨ s = -1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ rayPts S (l • u) s = rayPts S u σ := by
  rw [hfr_ray_smul S u hl]
  rcases lt_or_gt_of_ne hl with h | h
  · refine ⟨-s, by rcases hs with rfl | rfl <;> norm_num, hfr_ray_scale S u ?_⟩
    rcases hs with rfl | rfl <;> nlinarith
  · refine ⟨s, hs, hfr_ray_scale S u ?_⟩
    rcases hs with rfl | rfl <;> nlinarith

theorem hfs_end_mem_ray {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : c + (σ * R) • u ∈ rayPts S u σ :=
  (hfr_ray_mem hB.center_eq hB.unit σ).2
    ⟨hB.sec_mem σ hσ, σ * R, by rcases hσ with rfl | rfl <;> nlinarith [hB.rpos], rfl⟩

theorem hfs_ray_two {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : P} (hz : z ∈ rayPts S u σ) (h3 : InSED3 S z) :
    2 ≤ (rayPts S u σ).card := by
  have he := hfs_end_mem_ray hB hσ
  refine Finset.one_lt_card.2 ⟨_, he, z, hz, fun h => ?_⟩
  unfold InSED3 at h3
  rw [← h, hB.center_eq, hB.radius_eq, hfr_sec_dist hB.unit hB.rpos hσ] at h3
  linarith [hB.rpos]

/-- If both principal rays meet `SED/3`, there is no case-B mover and the conclusion holds. -/
theorem hfs_goal {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hall : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ z ∈ rayPts (cfgAt r k) u σ, InSED3 (cfgAt r k) z) :
    HfsGoal r k := by
  obtain ⟨hsh, hI2, hI3, -⟩ := hinv
  have hB := hfs_shape_base hsh
  have hnm : ∀ i σ, ¬ HfsMoverLeg r k c u R i σ := by
    rintro i σ ⟨-, hm, -⟩
    obtain ⟨z, hz, h3⟩ := hall σ hm.1
    exact hm.2.1 z hz h3
  have go : ∀ i, pcPend r k i ≠ r.posAt k i → HfsOrig r t2 k i := fun i hi => by
    rcases hI2 i with h | h | ⟨σ, h⟩
    · exact absurd h hi
    · exact h
    · exact absurd h (hnm i σ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsCentral; rw [hB.center_eq]; exact hB.not_center
  · refine ⟨u, fun h => ?_, fun z hz => by rw [hB.center_eq]; exact hB.side z hz⟩
    have := hB.unit; rw [h, norm_zero] at this; norm_num at this
  · intro i
    by_cases hi : pcPend r k i = r.posAt k i
    · exact Or.inl hi
    · exact Or.inr (go i hi).2.2
  · intro i j hij hi hj
    rw [hB.center_eq]
    exact hI3 i j hij (go i hi) (go j hj)
  · intro v hv s hs
    obtain ⟨l, hl, rfl⟩ := hfs_principal_base hB hv
    obtain ⟨σ, hσ, he⟩ := hfs_ray_sign _ u hl hs
    rw [he]
    obtain ⟨z, hz, h3⟩ := hall σ hσ
    exact hfs_ray_two hB hσ hz h3

/-- The mover-order clause of the invariant follows from the shape and the leg classes. -/
theorem hfs_I4 {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hsh : HfsShape (cfgAt r k) c u R)
    (hI2 : ∀ i, pcPend r k i = r.posAt k i ∨ HfsOrig r t2 k i ∨
      ∃ σ, HfsMoverLeg r k c u R i σ) :
    ∀ i σ, HfsMoverLeg r k c u R i σ → ∀ j, j ≠ i → r.posAt k j ≠ c + (σ * R) • u →
      ∀ y ∈ segment ℝ (r.posAt k j) (pcPend r k j),
        theta (cfgAt r k) (c + (σ * R) • u) (r.posAt k i) <
            theta (cfgAt r k) (c + (σ * R) • u) y ∨
          (theta (cfgAt r k) (c + (σ * R) • u) (r.posAt k i) =
              theta (cfgAt r k) (c + (σ * R) • u) y ∧
            dist (r.posAt k i) c < dist y c) := by
  intro i σ hml j hji hje y hy
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hmov := hml.2.1
  have hσ := hmov.1
  have hij : r.posAt k i ≠ r.posAt k j := fun h => hji (hI k h).symm
  rcases hI2 j with hfj | hoj | ⟨σ', hmj⟩
  · rw [hfj, segment_same, Set.mem_singleton_iff] at hy
    subst hy
    rcases (hmov.2.2.2.1 _ (rif_mem r k j) hje).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, lt_of_le_of_ne (hmov.2.2.2.2 _ (rif_mem r k j) hje h.symm)
        fun hd => hij ?_⟩
      exact hfs_eq_of_th hB.unit hB.rpos hσ hB.center_eq (hB.ne_c (rif_mem r k i))
        (hB.ne_c (rif_mem r k j)) (hB.side _ (rif_mem r k i)) (hB.side _ (rif_mem r k j)) h hd
  · obtain ⟨-, -, hE⟩ := hoj
    obtain ⟨hxR, q, -, hdq, hcl⟩ := hfs_ER_clean hB (rif_mem r k j) hE
    left
    exact hfs_ER_above hB (rif_mem r k j) hxR hmov (rif_mem r k i) hij hcl y
      ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq hy)
  · obtain ⟨-, hmj', hseg⟩ := hmj
    have hσ' := hmj'.1
    by_cases hss : σ' = σ
    · subst hss
      exact absurd (hfs_mover_unique hB (rif_mem r k i) (rif_mem r k j) hmov hmj') hij
    have hneg : σ = -σ' := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | exact absurd rfl hss | norm_num
    subst hneg
    have hyA : y ∈ segment ℝ (r.posAt k j) (c + (σ' * (R / 3)) • u) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg hy
    have hch := (hfs_chord hB.unit hB.rpos hσ' hB.center_eq (hB.ne_c (rif_mem r k j))
      (hfs_mover_line hsh h5 hmj' (rif_mem r k j)) hyA).1
    have hmin := hmov.2.2.2.1 _ (rif_mem r k j) hje
    have hlt : theta (cfgAt r k) (c + (-σ' * R) • u) (r.posAt k i) <
        theta (cfgAt r k) (c + (-σ' * R) • u) (r.posAt k j) := by
      refine lt_of_le_of_ne hmin fun h => hij ?_
      refine hfs_movers_opp hsh h5 (rif_mem r k i) (rif_mem r k j) hmov ?_ h
      rw [neg_neg]; exact hmj'
    left
    simp only [hfs_th_neg hB.center_eq] at hlt ⊢
    linarith

theorem hfs_col_split {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R)
    (hcol : ∀ z ∈ S, cross u (z - c) = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    S ⊆ rayPts S u σ ∪ rayPts S u (-σ) := by
  intro z hz
  have hzc := hB.ne_c hz
  have hu0 : u ≠ 0 := fun h => by
    have := hB.unit; rw [h, norm_zero] at this; norm_num at this
  have hd := hfs_dot_ne hu0 (sub_ne_zero.2 hzc) (hcol z hz)
  rw [Finset.mem_union]
  unfold rayPts
  simp only [Finset.mem_filter, hB.center_eq]
  rcases lt_or_gt_of_ne hd with h | h <;> rcases hσ with rfl | rfl
  · right; exact ⟨hz, hcol z hz, by linarith⟩
  · left; exact ⟨hz, hcol z hz, by linarith⟩
  · left; exact ⟨hz, hcol z hz, by linarith⟩
  · right; exact ⟨hz, hcol z hz, by linarith⟩

theorem hfs_ray_far {S : Finset P} {c u : P} {R : ℝ} (hB : HfsBase S c u R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {w : P} (hw : w ∈ rayPts S u σ) (hd : R ≤ dist w c) :
    w = c + (σ * R) • u := by
  obtain ⟨hwS, a, ha, rfl⟩ := (hfr_ray_mem hB.center_eq hB.unit σ).1 hw
  have h1 := hB.dist_le hwS
  rw [hs_dist_line c u a hB.unit, hfr_abs_sign hσ ha] at h1 hd
  have : a = σ * R := by
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  rw [this]

/-- The destinations of Algorithm UCF in the invariant's shapes when some ray misses `SED/3`. -/
theorem hfs_dest {S : Finset P} {c u : P} {R : ℝ} (hsh : HfsShape S c u R) (h5 : 5 ≤ S.card)
    (hBc : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x D : P} (hx : x ∈ S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ ∃ σ, HfsMover S c u R x σ ∧ D = c + (σ * (R / 3)) • u := by
  have hB := hfs_shape_base hsh
  rcases hsh with hC | ⟨hu, hR, hcS, hrS, hend, hnc, hcol, σ0, hσ0, h2, hA⟩
  · rw [genDest, hC.genStep_eq h5 hBc W Fs Cr x, orStay] at hD
    split_ifs at hD with hne
    · exact Or.inr hD
    · exact Or.inl (Set.mem_singleton_iff.1 hD)
  · have hno : ∀ z ∈ rayPts S u (-σ0), ¬ InSED3 S z := by
      obtain ⟨σ, hσ, hno⟩ := hBc
      by_cases h : σ = σ0
      · subst h
        exact absurd (hfs_A_sed3 hu hR hσ hcS hrS) (hno _ (hfs_A_ray hu hR hσ hcS hA))
      · have : σ = -σ0 := by
          rcases hσ with rfl | rfl <;> rcases hσ0 with rfl | rfl <;> first | exact absurd rfl h | norm_num
        rw [← this]; exact hno
    rw [hfs_caseA_bridge hu hR hcS hrS h5 hσ0 hend hcol hnc h2 W Fs Cr hx] at hD
    split_ifs at hD with hcl h3
    · exact absurd h3 (hno x hcl.1)
    · have hσ' : -σ0 = 1 ∨ -σ0 = -1 := by rcases hσ0 with rfl | rfl <;> norm_num
      have hxe : x ≠ c + (-σ0 * R) • u := by
        intro hxe
        have hsub : rayPts S u (-σ0) ⊆ {c + (-σ0 * R) • u} := by
          intro w hw
          rw [Finset.mem_singleton]
          refine hfs_ray_far hB hσ' hw ?_
          have := hcl.2 w hw
          rw [hxe, hcS, hfr_sec_dist hu hR hσ'] at this
          exact this
        have hc1 := Finset.card_le_card (hfs_col_split hB hcol hσ0)
        have hc2 := Finset.card_union_le (rayPts S u σ0) (rayPts S u (-σ0))
        have hc3 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hc3
        omega
      have hxr := hcl.1
      unfold rayPts at hxr
      have hxl : cross u (x - c) = 0 ∧ 0 < -σ0 * dot u (x - c) := by
        have := (Finset.mem_filter.1 hxr).2; rw [hcS] at this; exact this
      have hth0 : theta S (c + (-σ0 * R) • u) x = 0 :=
        (hfs_th_zero hu hR hσ' hcS (hB.ne_c hx)).2 hxl
      right
      refine ⟨-σ0, ⟨hσ', hno, hxe, fun z _ _ => ?_, fun z hz _ hth => ?_⟩,
        Set.mem_singleton_iff.1 hD⟩
      · rw [hth0]; exact hfs_th_nonneg _ _ _
      · rw [hth0] at hth
        have hzr : z ∈ rayPts S u (-σ0) := by
          unfold rayPts; rw [Finset.mem_filter, hcS]
          exact ⟨hz, (hfs_th_zero hu hR hσ' hcS (hB.ne_c hz)).1 hth⟩
        have := hcl.2 z hzr
        rwa [hcS] at this
    · exact Or.inl (Set.mem_singleton_iff.1 hD)

theorem hfs_orig_not_mover {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t2 : ℕ} {c u : P} {R : ℝ} {t : ℕ}
    (hB : HfsBase (cfgAt r t) c u R) {i : Fin n} {σ : ℝ}
    (ho : HfsOrig r t2 t i) (hm : HfsMoverLeg r t c u R i σ) : False :=
  hfs_noER hB hm.2.1.1 ho.2.2 hm.1 hm.2.2

theorem hfs_orig_back {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ}
    (hinv : HfsInv r t2 c u R k) (hB' : HfsBase (cfgAt r (k + 1)) c u R)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i))
    {i : Fin n} (hi : HfsOrig r t2 (k + 1) i) : HfsOrig r t2 k i := by
  obtain ⟨hne, -, hE⟩ := hi
  rw [(hM i).1] at hne hE
  rcases hinv.2.1 i with hf | ho | ⟨σ, hml⟩
  · exfalso
    have h2 := (hM i).2
    rw [hf, segment_same, Set.mem_singleton_iff] at h2
    exact hne (by rw [h2, hf])
  · exact ho
  · exact (hfs_noER hB' hml.2.1.1 hE hne (hsrs_ordered hml.2.2 (hM i).2)).elim

/-- The shape after an event that keeps every pending end. -/
theorem hfs_shape_step {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hB' : HfsBase (cfgAt r (k + 1)) c u R)
    (hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
      r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i))
    (h1 : ∀ i j, i ≠ j → r.posAt (k + 1) i ≠ r.posAt k i → r.posAt (k + 1) j = r.posAt k j) :
    HfsShape (cfgAt r (k + 1)) c u R := by
  have hsh := hinv.1
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hmovpt : ∀ m σ, HfsMoverLeg r k c u R m σ → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      cross u (r.posAt (k + 1) m - c) = (1 - t) * cross u (r.posAt k m - c) ∧
      σ * dot u (r.posAt (k + 1) m - c) =
        (1 - t) * (σ * dot u (r.posAt k m - c)) + t * (R / 3) ∧
      (t = 1 → r.posAt (k + 1) m = c + (σ * (R / 3)) • u) := fun m σ hml =>
    hfs_chord_pt hB.unit hml.2.1.1
      ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hml.2.2 (hM m).2)
  rcases id hsh with hC | ⟨hu, hR, hcS, hrS, hend, hnc, hcol, σ0, hσ0, h2, hA⟩
  · by_cases hoff : ∃ z ∈ cfgAt r (k + 1), cross u (z - c) ≠ 0
    · exact Or.inl ⟨hB'.unit, hB'.rpos, hB'.center_eq, hB'.radius_eq, hB'.sec_mem, hB'.side,
        hB'.not_center, hoff⟩
    push Not at hoff
    obtain ⟨z, hz, hzc⟩ := hC.off
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
    have hmv : r.posAt (k + 1) m ≠ r.posAt k m := fun h =>
      hzc (by rw [← h]; exact hoff _ (rif_mem r (k + 1) m))
    rcases hfs_moved_mover hinv hM hmv with hom | ⟨σ, hml⟩
    · exfalso
      obtain ⟨-, q, -, hdq, hcl⟩ := hfs_ER_clean hB (rif_mem r k m) hom.2.2
      have := (hcl _ ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq
        (hM m).2)).2.1
      rw [hoff _ (rif_mem r (k + 1) m)] at this
      exact lt_irrefl _ this
    obtain ⟨t, -, -, hcr, -, ht1⟩ := hmovpt m σ hml
    have hσ := hml.2.1.1
    have hmA : r.posAt (k + 1) m = c + (σ * (R / 3)) • u := by
      apply ht1
      rw [hoff _ (rif_mem r (k + 1) m)] at hcr
      rcases mul_eq_zero.1 hcr.symm with h | h
      · linarith
      · exact absurd h hzc
    have hAS : c + (σ * (R / 3)) • u ∈ cfgAt r (k + 1) := by
      rw [← hmA]; exact rif_mem r (k + 1) m
    right
    refine ⟨hB'.unit, hB'.rpos, hB'.center_eq, hB'.radius_eq, hB'.sec_mem, hB'.not_center,
      hoff, σ, hσ, ?_, hAS⟩
    rw [Finset.card_eq_two]
    refine ⟨c + (σ * R) • u, c + (σ * (R / 3)) • u, ?_, ?_⟩
    · intro h
      have h3 := hfs_A_sed3 hB.unit hB.rpos hσ hB.center_eq hB.radius_eq
      unfold InSED3 at h3
      rw [← h, hB.center_eq, hB.radius_eq, hfr_sec_dist hB.unit hB.rpos hσ] at h3
      linarith [hB.rpos]
    · ext w
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        unfold rayPts at hw
        obtain ⟨hwS, hw'⟩ := Finset.mem_filter.1 hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hwS
        by_cases hjm : j = m
        · subst hjm; exact Or.inr hmA
        · left
          have hpj := h1 m j (Ne.symm hjm) hmv
          rw [hB'.center_eq, hpj] at hw'
          by_contra hne
          have hth0 : theta (cfgAt r k) (c + (σ * R) • u) (r.posAt k j) = 0 :=
            (hfs_th_zero hB.unit hB.rpos hσ hB.center_eq (hB.ne_c (rif_mem r k j))).2 hw'
          have hle := hml.2.1.2.2.2.1 _ (rif_mem r k j) (by rw [← hpj]; exact hne)
          rw [hth0] at hle
          have h0 := (hfs_th_zero hB.unit hB.rpos hσ hB.center_eq
            (hB.ne_c (rif_mem r k m))).1 (le_antisymm hle (hfs_th_nonneg _ _ _))
          exact hzc h0.1
      · rintro (rfl | rfl)
        · exact hfs_end_mem_ray hB' hσ
        · exact hfs_A_ray hB'.unit hB'.rpos hσ hB'.center_eq hAS
  · have hσA : ∀ x σ, HfsMover (cfgAt r k) c u R x σ → σ = -σ0 := by
      intro x σ hm
      by_cases h : σ = σ0
      · subst h
        exact absurd (hfs_A_sed3 hu hR hm.1 hcS hrS) (hm.2.1 _ (hfs_A_ray hu hR hm.1 hcS hA))
      · rcases hm.1 with rfl | rfl <;> rcases hσ0 with rfl | rfl <;> first | exact absurd rfl h | norm_num
    have hmoved : ∀ m, r.posAt (k + 1) m ≠ r.posAt k m →
        cross u (r.posAt (k + 1) m - c) = 0 ∧ 0 < -σ0 * dot u (r.posAt (k + 1) m - c) ∧
          0 < -σ0 * dot u (r.posAt k m - c) := by
      intro m hmv
      rcases hfs_moved_mover hinv hM hmv with hom | ⟨σ, hml⟩
      · exact (hfs_line_notER hB (rif_mem r k m) (hcol _ (rif_mem r k m)) hom.2.2).elim
      · have hs := hσA _ _ hml.2.1
        subst hs
        obtain ⟨t, ht0, ht1, hcr, hdt, -⟩ := hmovpt m _ hml
        have hl := (hfs_mover_line hsh h5 hml.2.1 (rif_mem r k m) (hcol _ (rif_mem r k m))).2
        refine ⟨by rw [hcr, hcol _ (rif_mem r k m), mul_zero], ?_, hl⟩
        rw [hdt]
        rcases ht0.lt_or_eq with h | h
        · nlinarith [mul_pos h hR, mul_nonneg (sub_nonneg.2 ht1) hl.le]
        · rw [← h]; nlinarith
    have hcol' : ∀ z ∈ cfgAt r (k + 1), cross u (z - c) = 0 := by
      intro z hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
      by_cases hmv : r.posAt (k + 1) m = r.posAt k m
      · rw [hmv]; exact hcol _ (rif_mem r k m)
      · exact (hmoved m hmv).1
    have hsubA : ∀ t, rayPts (cfgAt r t) u σ0 ⊆ Finset.univ.image (r.posAt t) := by
      intro t z hz
      unfold rayPts at hz
      exact (Finset.mem_filter.1 hz).1
    have hcard := hfr_card_eq (hI k) (hI (k + 1)) (hsubA k) (hsubA (k + 1)) (fun j => by
      unfold rayPts
      rw [Finset.mem_filter, Finset.mem_filter, hcS, hB'.center_eq]
      by_cases hmv : r.posAt (k + 1) j = r.posAt k j
      · have hm1 : r.posAt k j ∈ cfgAt r (k + 1) := by rw [← hmv]; exact rif_mem r (k + 1) j
        rw [hmv]
        exact ⟨fun h => ⟨hm1, h.2⟩, fun h => ⟨rif_mem r k j, h.2⟩⟩
      · obtain ⟨-, hd1, hd0⟩ := hmoved j hmv
        constructor
        · rintro ⟨-, -, h⟩; nlinarith
        · rintro ⟨-, -, h⟩; nlinarith)
    have hA' : c + (σ0 * (R / 3)) • u ∈ cfgAt r (k + 1) := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hA
      by_cases hmv : r.posAt (k + 1) j = r.posAt k j
      · rw [← hj, ← hmv]; exact rif_mem r (k + 1) j
      · exfalso
        have hd0 := (hmoved j hmv).2.2
        have hr := hfs_A_ray hu hR hσ0 hcS hA
        unfold rayPts at hr
        have hr2 := (Finset.mem_filter.1 hr).2.2
        rw [hcS, ← hj] at hr2
        nlinarith
    right
    exact ⟨hB'.unit, hB'.rpos, hB'.center_eq, hB'.radius_eq, hB'.sec_mem, hB'.not_center,
      hcol', σ0, hσ0, by rw [← hcard, h2], hA'⟩

/-- The invariant at `t2` (p. 62): from the hypotheses of `half_fill_single` (the swarm is not
collinear, since a collinear swarm with a ray of fewer than two robots is in case A). -/
theorem hfs_inv_start {n : ℕ} (hn : 5 ≤ n) {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t2 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t2)) (hh : IsHalfDisk (cfgAt r t2))
    (hA : ¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) (hone : ¬ RaysTwo (cfgAt r t2)) :
    ∃ c u : P, ∃ R : ℝ, HfsInv r t2 c u R t2 := by
  classical
  obtain ⟨v, hv⟩ := hh
  have h5 : 5 ≤ (cfgAt r t2).card := by rw [rif_card r (hI t2)]; exact hn
  have hne : (cfgAt r t2).Nonempty := Finset.card_pos.1 (by omega)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv.1
  obtain ⟨u, hu, hvu⟩ : ∃ u : P, ‖u‖ = 1 ∧ v = ‖v‖ • u :=
    ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne'],
      by rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]⟩
  have hside : ∀ z ∈ cfgAt r t2, cross u (z - center (cfgAt r t2)) ≤ 0 := by
    intro z hz
    have := hv.2 z hz
    rw [hvu, hs_cross_smul_left] at this
    nlinarith
  have hR : 0 < radius (cfgAt r t2) := by
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.1 (by omega : 1 < (cfgAt r t2).card)
    by_contra hR0
    have hsed := isSED_center hne
    have e1 : p1 = center (cfgAt r t2) :=
      dist_le_zero.1 ((hsed.1 p1 hp1).trans (not_lt.1 hR0))
    have e2 : p2 = center (cfgAt r t2) :=
      dist_le_zero.1 ((hsed.1 p2 hp2).trans (not_lt.1 hR0))
    exact hp12 (e1.trans e2.symm)
  have hBS : HfsBase (cfgAt r t2) (center (cfgAt r t2)) u (radius (cfgAt r t2)) :=
    ⟨hu, hR, rfl, rfl, fun σ hσ => hfr_end hu hR hne hside hσ, hside, hc⟩
  have hoff : ∃ z ∈ cfgAt r t2, cross u (z - center (cfgAt r t2)) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hA
    refine ⟨u, ⟨fun h => by rw [h, norm_zero] at hu; norm_num at hu, hside⟩, hno, ?_⟩
    unfold RaysTwo at hone
    push Not at hone
    obtain ⟨w, hw, s, hs, hlt⟩ := hone
    obtain ⟨l, hl, rfl⟩ := hfs_principal_base hBS hw
    obtain ⟨σ, hσ, he⟩ := hfs_ray_sign (cfgAt r t2) u hl hs
    rw [he] at hlt
    exact ⟨σ, hσ, by omega⟩
  have hsh : HfsShape (cfgAt r t2) (center (cfgAt r t2)) u (radius (cfgAt r t2)) :=
    Or.inl ⟨hu, hR, rfl, rfl, fun σ hσ => hfr_end hu hR hne hside hσ, hside, hc, hoff⟩
  have hI2 : ∀ i, pcPend r t2 i = r.posAt t2 i ∨ HfsOrig r t2 t2 i ∨
      ∃ σ, HfsMoverLeg r t2 (center (cfgAt r t2)) u (radius (cfgAt r t2)) i σ := by
    intro i
    by_cases hf : pcPend r t2 i = r.posAt t2 i
    · exact Or.inl hf
    · exact Or.inr (Or.inl ⟨hf, rfl, (htraj i).resolve_left hf⟩)
  refine ⟨center (cfgAt r t2), u, radius (cfgAt r t2), hsh, hI2, ?_, hfs_I4 hn hI hsh hI2⟩
  intro i j hij hi hj
  exact hturn i j hij hi.1 hj.1

/-- One event keeps the invariant while the conclusion of `hfs_run` fails (p. 62): non-movers are
told to stay, the case-B mover of a ray stays the mover until it reaches the ray, and when the
last robot off the line reaches it the swarm is in the collinear case-A stretch. -/
theorem hfs_inv_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ}
    (hinv : HfsInv r t2 c u R k) (hng : ¬ HfsGoal r k) : HfsInv r t2 c u R (k + 1) := by
  classical
  have hsh := hinv.1
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  by_cases hL : ∃ j, r.ev k = .look j ∧ (r.state k).phase j = .idle
  · obtain ⟨j, hev, hidle⟩ := hL
    have hpos : ∀ i, r.posAt (k + 1) i = r.posAt k i := fun i =>
      (hfs_step_engine r k).2 j i hev
    have hfun : r.posAt (k + 1) = r.posAt k := funext hpos
    have hcfg : cfgAt r (k + 1) = cfgAt r k := by unfold cfgAt; rw [hfun]
    have hoth : ∀ i, i ≠ j → pcPend r (k + 1) i = pcPend r k i := by
      intro i hij
      refine (pc_other r k i ?_).1
      rintro ⟨h, -⟩
      rw [hev] at h
      cases h
      exact hij rfl
    have hBc : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ z ∈ rayPts (cfgAt r k) u σ, ¬ InSED3 (cfgAt r k) z := by
      by_contra hno
      push Not at hno
      exact hng (hfs_goal hinv hno)
    have hj2 : pcPend r (k + 1) j = r.posAt (k + 1) j ∨
        ∃ σ, HfsMoverLeg r (k + 1) c u R j σ := by
      rcases hsrs_event hT r k j with ⟨-, D, hD, hpj⟩ | ⟨hpj, -⟩
      · rcases hfs_dest hsh h5 hBc W Fs Cr (rif_mem r k j) hD with rfl | ⟨σ, hmv, rfl⟩
        · left
          rw [segment_same, Set.mem_singleton_iff] at hpj
          rw [hpj, hpos]
        · by_cases hfz : pcPend r (k + 1) j = r.posAt (k + 1) j
          · exact Or.inl hfz
          · refine Or.inr ⟨σ, hfz, ?_, ?_⟩
            · rw [hcfg, hpos]; exact hmv
            · rw [hpos]; exact hpj
      · left
        rw [hpj, hfs_idle r k j hidle, hpos]
    have hB1 : HfsBase (cfgAt r (k + 1)) c u R := by rw [hcfg]; exact hB
    have hsh1 : HfsShape (cfgAt r (k + 1)) c u R := by rw [hcfg]; exact hsh
    have hI2 : ∀ i, pcPend r (k + 1) i = r.posAt (k + 1) i ∨ HfsOrig r t2 (k + 1) i ∨
        ∃ σ, HfsMoverLeg r (k + 1) c u R i σ := by
      intro i
      by_cases hij : i = j
      · subst hij
        exact hj2.elim Or.inl fun h => Or.inr (Or.inr h)
      · have hp := hoth i hij
        rcases hinv.2.1 i with h | h | ⟨σ, h⟩
        · left; rw [hp, hpos]; exact h
        · right; left
          unfold HfsOrig at h ⊢
          rw [hp, hpos, hcfg]; exact h
        · right; right
          refine ⟨σ, ?_⟩
          unfold HfsMoverLeg at h ⊢
          rw [hp, hpos, hcfg]; exact h
    have hnj : ¬ HfsOrig r t2 (k + 1) j := by
      intro ho
      rcases hj2 with h | ⟨σ, h⟩
      · exact ho.1 h
      · exact hfs_orig_not_mover hB1 ho h
    refine ⟨hsh1, hI2, ?_, hfs_I4 hn hI hsh1 hI2⟩
    intro i i' hii hi hi'
    have hij : i ≠ j := fun h => hnj (h ▸ hi)
    have hi'j : i' ≠ j := fun h => hnj (h ▸ hi')
    have back : ∀ i, i ≠ j → HfsOrig r t2 (k + 1) i → HfsOrig r t2 k i := by
      intro i hij h
      unfold HfsOrig at h ⊢
      rw [hoth i hij, hpos, hcfg] at h; exact h
    rw [hoth i hij, hoth i' hi'j, hpos, hpos]
    exact hinv.2.2.1 i i' hii (back i hij hi) (back i' hi'j hi')
  · have hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
        r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i) :=
      fun i => pc_other r k i fun h => hL ⟨i, h⟩
    have h1 := (hfs_step_engine r k).1
    have hB' := hfs_base_step hn hI hinv hM
    have hsh1 := hfs_shape_step hn hI hinv hB' hM h1
    have hI2 : ∀ i, pcPend r (k + 1) i = r.posAt (k + 1) i ∨ HfsOrig r t2 (k + 1) i ∨
        ∃ σ, HfsMoverLeg r (k + 1) c u R i σ := by
      intro i
      by_cases hfz : pcPend r (k + 1) i = r.posAt (k + 1) i
      · exact Or.inl hfz
      rcases hinv.2.1 i with hf | ho | ⟨σ, hml⟩
      · exfalso
        have h2 := (hM i).2
        rw [hf, segment_same, Set.mem_singleton_iff] at h2
        exact hfz (by rw [(hM i).1, h2, hf])
      · exact Or.inr (Or.inl (hfs_orig_step hn hI hinv hB' hM h1 ho hfz))
      · exact Or.inr (Or.inr ⟨σ, hfs_mover_step hn hI hinv hB' hM h1 hml hfz⟩)
    refine ⟨hsh1, hI2, ?_, hfs_I4 hn hI hsh1 hI2⟩
    intro i j hij hi hj
    have hi0 := hfs_orig_back hinv hB' hM hi
    have hj0 := hfs_orig_back hinv hB' hM hj
    have key : ∀ i, SameRay ℝ (pcPend r k i - c) (r.posAt k i - c) →
        SameRay ℝ (pcPend r (k + 1) i - c) (r.posAt (k + 1) i - c) := by
      intro i hsr
      rw [(hM i).1]
      have hpc : pcPend r k i ≠ c := (hfs_legs hn hI hinv i _ (right_mem_segment ℝ _ _)).1
      obtain ⟨l, hl, hy⟩ :=
        hfr_radial_pos (hB.ne_c (rif_mem r k i)) (Or.inr ⟨hsr, hpc⟩) (hM i).2
      rw [hy]
      exact hsr.pos_smul_right hl
    rcases hinv.2.2.1 i j hij hi0 hj0 with h | h
    · exact Or.inl (key i h)
    · exact Or.inr (key j h)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
