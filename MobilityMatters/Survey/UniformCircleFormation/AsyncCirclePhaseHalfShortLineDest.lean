module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHsdEdge

@[expose] public section

/-!
# Destination of the closest robot on the long ray

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_collinear_not_polygon`, `halfShort_turn_nonempty`, `halfShort_line_dest` | PROVED |

Proof. `halfShort_collinear_not_polygon`: three distinct points of `S` on one line are
`c + tᵢ u` with `u` a unit vector and distinct `tᵢ`. Regular: every point lies on the circle of
the polygon, a quadratic in `t` with leading coefficient one, which has at most two roots
(`hsd_three_reg`). Pre-regular: `|S|` is even, so at least six; by counting every point lies on a
marked edge and inside every marked edge line (`hsd_edge`, shared with `bce_edge` as
`dup_hsd_edge`). The middle point lies on the line of a marked edge `k`; the support function
of edge `k` is affine along the line, at most the apothem at both outer points and equal to it in
the middle, so it is constant and all three points lie on edge `k`, which holds exactly two points
of `S` (`hsd_three_pre`). `halfShort_turn_nonempty`: rotating `x - c` by 60 degrees and scaling to
`SEC/3` gives a point at angle `arccos (1/2) = π/3`. `halfShort_line_dest`: the line is not Regular,
Pre-regular or Central and is Half-disk; every principal direction is a nonzero multiple of `v`
(both endpoints `c ± R v` are robots), so it is in the first case of Half-disk and its only principal
ray with fewer than three robots is the short ray (the long ray holds at least `5 - 2` robots);
procedure Half-disk moves exactly the closest robot of the long ray, to a turning point or to its
anti-footprint, and `genDest` keeps every other robot in place.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers -/

/-- The Euclidean inner product `inner ℝ u v` of two plane points equals the library's coordinate dot product `dot u v`, for all `u v : P`. -/
theorem hsd_inner_dot (u v : P) : inner ℝ u v = dot u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- For any radius `ρ` and angle `θ`, the point `(ρ cos θ, ρ sin θ)` has dot product with itself equal to `ρ ^ 2`, i.e. it lies at squared distance `ρ ^ 2` from the origin (from `cos² + sin² = 1`). -/
theorem hsd_circ_dot (ρ θ : ℝ) :
    dot (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P) (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P) =
      ρ ^ 2 := by
  have h := Real.cos_sq_add_sin_sq θ
  simp [dot]
  linear_combination ρ ^ 2 * h

/-- Every vertex `polyVertex o ρ φ n i` of the polygon with centre `o`, circumradius `ρ`, phase `φ` and `n` vertices is at squared distance `ρ ^ 2` from the centre: `dot (vertex - o) (vertex - o) = ρ ^ 2`, for all `n` and `i`. -/
theorem hsd_pv_dot (o : P) (ρ φ : ℝ) (n i : ℕ) :
    dot (polyVertex o ρ φ n i - o) (polyVertex o ρ φ n i - o) = ρ ^ 2 := by
  unfold polyVertex
  rw [add_sub_cancel_left]
  exact hsd_circ_dot ρ _

/-- On a line `c + t • u` with direction `u ≠ 0`, distinct parameters `a ≠ b` give distinct points `c + a • u ≠ c + b • u`. -/
theorem hsd_ne {c u : P} (hu : u ≠ 0) {a b : ℝ} (h : a ≠ b) : c + a • u ≠ c + b • u :=
  fun e => h (smul_left_injective ℝ hu (add_left_cancel e))

/-- Every point of a marked supporting polygon lies inside every marked edge line, on some
marked edge line, and on the segment of a marked edge whose line holds it (thin application of
`dup_hsd_edge`). -/
theorem hsd_edge {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (h6 : 6 ≤ T.card)
    (hT : IsMarkedSupporting T o ρ φ p) :
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card) →
      x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * k + p))
        (polyVertex o ρ φ T.card (2 * k + p + 1))) :=
  dup_hsd_edge h6 hT

/-- Three distinct points of a line do not lie on one circle. -/
theorem hsd_three_reg {S : Finset P} (hreg : IsRegular S) {c u : P} (hu : ‖u‖ = 1)
    {t1 t2 t3 : ℝ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (h1 : c + t1 • u ∈ S) (h2 : c + t2 • u ∈ S) (h3 : c + t3 • u ∈ S) : False := by
  obtain ⟨o, ρ, φ, -, hS⟩ := hreg
  have hon : ∀ z ∈ S, dot (z - o) (z - o) = ρ ^ 2 := by
    intro z hz
    rw [hS] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hsd_pv_dot o ρ φ _ i
  have huu : dot u u = 1 := by rw [hs_dot_self, hu]; norm_num
  have e : ∀ t : ℝ, dot (c + t • u - o) (c + t • u - o) =
      dot (c - o) (c - o) + 2 * t * dot (c - o) u + t ^ 2 * dot u u := by
    intro t
    simp only [dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have q1 := hon _ h1
  have q2 := hon _ h2
  have q3 := hon _ h3
  rw [e, huu] at q1 q2 q3
  have a : (t1 - t2) * (t1 + t2 + 2 * dot (c - o) u) = 0 := by linear_combination q1 - q2
  have b : (t1 - t3) * (t1 + t3 + 2 * dot (c - o) u) = 0 := by linear_combination q1 - q3
  rcases mul_eq_zero.1 a with a | a
  · exact h12 (by linarith)
  rcases mul_eq_zero.1 b with b | b
  · exact h13 (by linarith)
  exact h23 (by linarith)

/-- Three points of a line, in order, are not all on the boundary of a marked supporting
polygon: the middle one would put all three on one marked edge. -/
theorem hsd_three_pre {S : Finset P} (h6 : 6 ≤ S.card) {o : P} {ρ φ : ℝ} {p : ℕ}
    (hT : IsMarkedSupporting S o ρ φ p) {c u : P} (hu : u ≠ 0) {t1 t2 t3 : ℝ}
    (h12 : t1 < t2) (h23 : t2 < t3)
    (h1 : c + t1 • u ∈ S) (h2 : c + t2 • u ∈ S) (h3 : c + t3 • u ∈ S) : False := by
  classical
  obtain ⟨hle, hon, hseg⟩ := hsd_edge h6 hT
  obtain ⟨k, hk⟩ := hon _ h2
  have e : ∀ t : ℝ, inner ℝ (c + t • u - o) (polyEdgesNormal φ S.card (2 * k + p)) =
      inner ℝ (c - o) (polyEdgesNormal φ S.card (2 * k + p)) +
        t * inner ℝ u (polyEdgesNormal φ S.card (2 * k + p)) := by
    intro t
    rw [show c + t • u - o = (c - o) + t • u by abel, inner_add_left, real_inner_smul_left]
  have a1 := hle _ h1 k
  have a3 := hle _ h3 k
  rw [e] at a1 a3 hk
  have hJ : inner ℝ u (polyEdgesNormal φ S.card (2 * k + p)) = 0 := by
    rcases lt_trichotomy (inner ℝ u (polyEdgesNormal φ S.card (2 * k + p))) 0 with hJ | hJ | hJ
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h12) hJ]
    · exact hJ
    · nlinarith [mul_pos (sub_pos.2 h23) hJ]
  rw [hJ, mul_zero, add_zero] at hk
  rw [hJ, mul_zero, add_zero] at a1 a3
  have s1 := hseg _ h1 k (by rw [e, hJ, mul_zero, add_zero]; exact hk)
  have s2 := hseg _ h2 k (by rw [e, hJ, mul_zero, add_zero]; exact hk)
  have s3 := hseg _ h3 k (by rw [e, hJ, mul_zero, add_zero]; exact hk)
  obtain ⟨F, hF, hFm⟩ : ∃ F : Finset P, F.card = 2 ∧ ∀ y, y ∈ F ↔ y ∈ S ∧
      y ∈ segment ℝ (polyVertex o ρ φ S.card (2 * k + p))
        (polyVertex o ρ φ S.card (2 * k + p + 1)) :=
    ⟨_, (hT.2.2 k).1, fun y => Finset.mem_filter⟩
  have h3F : 2 < F.card := Finset.two_lt_card_iff.mpr
    ⟨_, _, _, (hFm _).2 ⟨h1, s1⟩, (hFm _).2 ⟨h2, s2⟩, (hFm _).2 ⟨h3, s3⟩,
      hsd_ne hu h12.ne, hsd_ne hu (h12.trans h23).ne, hsd_ne hu h23.ne⟩
  omega

/-! ## The three statements -/

/-- Lemma 5.3.6 (Flocchini2017Uniform), geometric part: if the configuration `S` has at least five robots and at least three of them lie on a line through `c` with direction `v ≠ 0` (those `x` with `cross v (x - c) = 0`), then `S` is neither Regular nor Pre-regular. Three collinear points cannot lie on one circle, and cannot lie on the boundary of a marked supporting polygon with two robots per edge. -/
theorem halfShort_collinear_not_polygon {S : Finset P} (hn : 5 ≤ S.card) {c v : P}
    (hv : v ≠ 0) (hline : 3 ≤ (S.filter fun x => cross v (x - c) = 0).card) :
    ¬ IsRegular S ∧ ¬ IsPreRegular S := by
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    Finset.two_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) hline)
  rw [Finset.mem_filter] at ha hb hd
  have hn0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u : P := ‖v‖⁻¹ • v with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hl : ∀ z, cross v (z - c) = 0 → z = c + dot u (z - c) • u := fun z hz =>
    hs_on_line c u z hu (by rw [hudef, hs_cross_smul_left, hz, mul_zero])
  have m1 : c + dot u (a - c) • u ∈ S := by rw [← hl a ha.2]; exact ha.1
  have m2 : c + dot u (b - c) • u ∈ S := by rw [← hl b hb.2]; exact hb.1
  have m3 : c + dot u (d - c) • u ∈ S := by rw [← hl d hd.2]; exact hd.1
  have n12 : dot u (a - c) ≠ dot u (b - c) := fun h => hab (by rw [hl a ha.2, hl b hb.2, h])
  have n13 : dot u (a - c) ≠ dot u (d - c) := fun h => had (by rw [hl a ha.2, hl d hd.2, h])
  have n23 : dot u (b - c) ≠ dot u (d - c) := fun h => hbd (by rw [hl b hb.2, hl d hd.2, h])
  constructor
  · intro hreg
    exact hsd_three_reg hreg hu n12 n13 n23 m1 m2 m3
  · rintro ⟨-, o, ρ, φ, p, hT⟩
    have h6 : 6 ≤ S.card := by
      obtain ⟨r, hr⟩ := hT.2.1
      omega
    have key : ∀ {s1 s2 s3 : ℝ}, s1 < s2 → s2 < s3 → c + s1 • u ∈ S → c + s2 • u ∈ S →
        c + s3 • u ∈ S → False := fun h12 h23 h1 h2 h3 =>
      hsd_three_pre h6 hT hu0 h12 h23 h1 h2 h3
    rcases lt_or_gt_of_ne n12 with x12 | x12 <;> rcases lt_or_gt_of_ne n13 with x13 | x13 <;>
      rcases lt_or_gt_of_ne n23 with x23 | x23
    all_goals first
      | linarith
      | exact key (by assumption) (by assumption) m1 m2 m3
      | exact key (by assumption) (by assumption) m1 m3 m2
      | exact key (by assumption) (by assumption) m2 m1 m3
      | exact key (by assumption) (by assumption) m2 m3 m1
      | exact key (by assumption) (by assumption) m3 m1 m2
      | exact key (by assumption) (by assumption) m3 m2 m1

theorem halfShort_turn_nonempty {S : Finset P} {x : P} (hr : 0 < radius S)
    (hx : x ≠ center S) : (turnPts S x (Real.pi / 3)).Nonempty := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * s = 3 := ⟨Real.sqrt 3, Real.mul_self_sqrt (by norm_num)⟩
  set w : P := x - center S with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set q : P := !₂[w.ofLp 0 / 2 - s / 2 * w.ofLp 1, s / 2 * w.ofLp 0 + w.ofLp 1 / 2] with hq
  have hqq : dot q q = dot w w := by
    rw [hq]
    simp [dot]
    linear_combination ((w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) / 4) * hs
  have hwq : dot w q = dot w w / 2 := by
    rw [hq]
    simp [dot]
    ring
  have hqn : ‖q‖ = ‖w‖ := by
    have h : ‖q‖ ^ 2 = ‖w‖ ^ 2 := by rw [← hs_dot_self, ← hs_dot_self, hqq]
    rw [← Real.sqrt_sq (norm_nonneg q), h, Real.sqrt_sq (norm_nonneg w)]
  have hk : 0 < radius S / 3 / ‖w‖ := div_pos (div_pos hr (by norm_num)) hw0
  refine ⟨center S + (radius S / 3 / ‖w‖) • q, ?_⟩
  show OnSEC3 S _ ∧ theta S x _ = Real.pi / 3
  constructor
  · unfold OnSEC3
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hqn,
      div_mul_cancel₀ _ hw0.ne']
  · unfold theta EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, ← hw,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk]
    unfold InnerProductGeometry.angle
    rw [hsd_inner_dot, hwq, hqn, hs_dot_self]
    have e : ‖w‖ ^ 2 / 2 / (‖w‖ * ‖w‖) = 1 / 2 := by
      rw [div_eq_iff (by positivity)]
      ring
    rw [e, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

open Classical in
theorem halfShort_line_dest {S : Finset P} (hn : 5 ≤ S.card) {v : P} {k : ℕ}
    (hline : HalfShortLine S v k) (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule)
    {x : P} (hx : x ∈ S) :
    genDest W Fs Cr S x =
      if ClosestIn S (rayPts S v 1) x then
        if InSED3 S x then turnPts S x (Real.pi / 3) else {antiFoot S x}
      else {x} := by
  have hvu := hline.unit_axis
  have hR := hline.radius_pos
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvu
    norm_num at hvu
  have hcross : ∀ z ∈ S, cross v (z - center S) = 0 := by
    intro z hz
    obtain ⟨a, ha⟩ := hline.on_line z hz
    rw [ha, add_sub_cancel_left, rif_cross_smul]
    simp only [cross]
    ring
  have hnot := halfShort_collinear_not_polygon (c := center S) hn hv0
    (by rw [Finset.filter_true_of_mem hcross]; omega)
  have hxc : x ≠ center S := fun h => hline.not_central (by unfold IsCentral; rw [← h]; exact hx)
  have hP : IsPrincipalDir S v := ⟨hv0, fun z hz => (hcross z hz).le⟩
  have hdot : ∀ z ∈ S, ∃ a : ℝ, a ≠ 0 ∧ dot v (z - center S) = a := by
    intro z hz
    obtain ⟨a, ha⟩ := hline.on_line z hz
    refine ⟨a, ?_, by rw [ha, add_sub_cancel_left, hs_dot_smul_right, hs_dot_self, hvu]; ring⟩
    rintro rfl
    apply hline.not_central
    rw [ha, zero_smul, add_zero] at hz
    exact hz
  have hsub : S ⊆ rayPts S v 1 ∪ rayPts S v (-1) := by
    intro z hz
    obtain ⟨a, ha0, hda⟩ := hdot z hz
    rw [Finset.mem_union]
    unfold rayPts
    simp only [Finset.mem_filter]
    rcases lt_or_gt_of_ne ha0 with h | h
    · right
      exact ⟨hz, hcross z hz, by rw [hda]; linarith⟩
    · left
      exact ⟨hz, hcross z hz, by rw [hda]; linarith⟩
  have hB : (rayPts S v (-1)).card ≤ 2 := by
    rw [hline.short_card]
    rcases hline.short_size with h | h <;> omega
  have hA : 3 ≤ (rayPts S v 1).card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hpos : ∀ μ : ℝ, 0 < μ → rayPts S v μ = rayPts S v 1 := by
    intro μ hμ
    unfold rayPts
    apply Finset.filter_congr
    intro z _
    exact and_congr_right fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hneg : ∀ μ : ℝ, μ < 0 → rayPts S v μ = rayPts S v (-1) := by
    intro μ hμ
    unfold rayPts
    apply Finset.filter_congr
    intro z _
    exact and_congr_right fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hkey : ∀ v', IsPrincipalDir S v' → ∀ y, y ∈ halfDiskMoves S v' x ↔
      (ClosestIn S (rayPts S v 1) x ∧
        if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x) := by
    rintro v' ⟨hv'0, hv'le⟩ y
    have hcv : cross v' v = 0 := by
      have h1 := hv'le _ hline.right_mem
      have h2 := hv'le _ hline.left_mem
      rw [add_sub_cancel_left, rif_cross_smul] at h1
      rw [sub_sub_cancel_left, ← neg_smul, rif_cross_smul] at h2
      rcases lt_trichotomy (cross v' v) 0 with h | h | h
      · nlinarith [mul_neg_of_pos_of_neg hR h]
      · exact h
      · nlinarith [mul_pos hR h]
    have hvv' : cross v v' = 0 := by
      simp only [cross] at hcv ⊢
      linarith
    have hv'eq : v' = dot v v' • v := by
      have := hs_on_line 0 v v' hvu (by rw [sub_zero]; exact hvv')
      rwa [sub_zero, zero_add] at this
    obtain ⟨l, rfl⟩ : ∃ l : ℝ, v' = l • v := ⟨_, hv'eq⟩
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hv'0 (zero_smul ℝ v)
    have hray : ∀ s : ℝ, rayPts S (l • v) s = rayPts S v (s * l) := by
      intro s
      unfold rayPts
      apply Finset.filter_congr
      intro z _
      rw [hs_cross_smul_left, hs_dot_smul_left, mul_eq_zero, or_iff_right hl0, mul_assoc]
    obtain ⟨σ, hσ, hσB, hσA⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        rayPts S (l • v) σ = rayPts S v (-1) ∧ rayPts S (l • v) (-σ) = rayPts S v 1 := by
      rcases lt_or_gt_of_ne hl0 with h | h
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩
        · rw [hray, hneg _ (by linarith)]
        · rw [hray, hpos _ (by linarith)]
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
        · rw [hray, hneg _ (by linarith)]
        · rw [hray, hpos _ (by linarith)]
    have hCA : HalfCaseA S (l • v) :=
      ⟨fun z hz => by rw [hs_cross_smul_left, hcross z hz, mul_zero], σ, hσ,
        by rw [hσB]; omega⟩
    unfold halfDiskMoves
    rw [if_pos hCA]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, hcard, hcl, hy⟩
      have hsσ : s = σ := by
        by_contra hne
        have hs' : s = -σ := by
          rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
            first | exact absurd rfl hne | norm_num
        rw [hs', hσA] at hcard
        omega
      subst hsσ
      rw [hσA] at hcl
      exact ⟨hcl, hy⟩
    · rintro ⟨hcl, hy⟩
      exact ⟨σ, hσ, by rw [hσB]; omega, by rw [hσA]; exact hcl, hy⟩
  have hdest : halfDiskDest S x = {y | ClosestIn S (rayPts S v 1) x ∧
      if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x} := by
    ext y
    simp only [halfDiskDest, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v', hv', hy⟩
      exact (hkey v' hv' y).1 hy
    · intro hy
      exact ⟨v, hP, (hkey v hP y).2 hy⟩
  unfold genDest genStep
  rw [if_neg hnot.1, if_neg hnot.2, if_neg hline.not_central,
    if_pos (show IsHalfDisk S from ⟨v, hP⟩), hdest]
  unfold orStay
  by_cases hC : ClosestIn S (rayPts S v 1) x
  · rw [if_pos hC]
    by_cases h3 : InSED3 S x
    · have e : {y | ClosestIn S (rayPts S v 1) x ∧
          if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x} =
          turnPts S x (Real.pi / 3) := by
        ext y
        simp only [Set.mem_setOf_eq, if_pos h3]
        exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
      rw [if_pos h3, e, if_pos (halfShort_turn_nonempty hR hxc)]
    · have e : {y | ClosestIn S (rayPts S v 1) x ∧
          if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x} =
          {antiFoot S x} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, if_neg h3]
        exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
      rw [if_neg h3, e, if_pos (Set.singleton_nonempty _)]
  · have e : {y | ClosestIn S (rayPts S v 1) x ∧
        if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hC h.1
    rw [if_neg hC, e, if_neg Set.not_nonempty_empty]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
