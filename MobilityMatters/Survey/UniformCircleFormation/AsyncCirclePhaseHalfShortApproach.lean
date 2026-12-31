module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLineDest
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Cs1Disk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHsaFraction

@[expose] public section

/-!
# Fair radial approach to the first turning Look

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_first_turn` | PROVED (collinear short-ray case through the first turning Look) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point belongs to the configuration `cfgAt r s` exactly when some robot is at it at
event `s`. Used throughout to pass between robots and points of the configuration. -/
theorem hsa_mem_cfg {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) {x : P} :
    x ∈ cfgAt r s ↔ ∃ j, r.posAt s j = x := by
  classical
  simp only [cfgAt, Finset.mem_image, Finset.mem_univ, true_and]

/-- With pairwise distinct robot positions at event `s`, the configuration has exactly `n` points.
Gives the robot count `5 ≤ (cfgAt r s).card` needed by `halfShort_line_dest`. -/
theorem hsa_card_cfg {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ)
    (hi : Function.Injective (r.posAt s)) : (cfgAt r s).card = n := by
  classical
  rw [cfgAt, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- Every point of `S` lies in its smallest enclosing disk, provided the radius is positive (so
the disk exists). Bounds the coordinates of robots on the line by the radius. An application of
the shared `ucf_mem_sed_disk`. -/
theorem hsa_disk_bound {S : Finset P} (hr : 0 < radius S) :
    ∀ x ∈ S, dist x (center S) ≤ radius S :=
  ucf_mem_sed_disk hr

/-- For a unit vector `v`, the point `c + b • v` has signed coordinate `b` along `v` from `c`. -/
theorem hsa_line_dot (c v : P) (b : ℝ) (hv : ‖v‖ = 1) :
    dot v (c + b • v - c) = b := by
  rw [add_sub_cancel_left, hs_dot_smul_right, hs_dot_self, hv]
  ring

/-- The point `c + b • v` lies on the line through `c` with direction `v` (zero cross product). -/
theorem hsa_line_cross (c v : P) (b : ℝ) :
    cross v (c + b • v - c) = 0 := by
  rw [add_sub_cancel_left, rif_cross_smul]
  simp only [cross]
  ring

/-- On the line through the centre `c` with unit direction `v`, the point `c + b • v` is on the ray
of sign `σ` exactly when it is in `S` and `σ * b > 0`. Reduces ray membership to the sign of a
coordinate. -/
theorem hsa_ray_iff {S : Finset P} {c v : P} (hc : center S = c)
    (hv : ‖v‖ = 1) (b σ : ℝ) :
    c + b • v ∈ rayPts S v σ ↔ c + b • v ∈ S ∧ 0 < σ * b := by
  simp only [rayPts, Finset.mem_filter, hc, hsa_line_cross, hsa_line_dot c v b hv, true_and]

/-- Points of a ray of `S` are points of `S`. -/
theorem hsa_ray_subset {S : Finset P} {v x : P} {σ : ℝ}
    (hx : x ∈ rayPts S v σ) : x ∈ S := by
  unfold rayPts at hx
  exact (Finset.mem_filter.mp hx).1

/-- Set-up of the radial approach: on a `HalfShortLine` with `n ≥ 5` distinct robots, every robot
is at `center + a j • v`, and some robot `i` is the closest robot of the long ray (`σ = 1`), with
`0 < a i < radius`. The strict upper bound holds because the long ray has at least three
robots, so one other than the endpoint `center + radius • v` lies no closer to the centre than `i`. -/
theorem hsa_initial_choice {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (hn : 5 ≤ n)
    (hi : Function.Injective (r.posAt s)) {v : P} {k : ℕ}
    (hl : HalfShortLine (cfgAt r s) v k) :
    ∃ (a : Fin n → ℝ) (i : Fin n),
      (∀ j, r.posAt s j = center (cfgAt r s) + a j • v) ∧
      0 < a i ∧ a i < radius (cfgAt r s) ∧
      ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) (r.posAt s i) := by
  classical
  have hmem (j : Fin n) : r.posAt s j ∈ cfgAt r s :=
    (hsa_mem_cfg r s).2 ⟨j, rfl⟩
  have hcoord (j : Fin n) : ∃ b : ℝ, r.posAt s j = center (cfgAt r s) + b • v :=
    hl.on_line _ (hmem j)
  choose a ha using hcoord
  have hray (j : Fin n) (σ : ℝ) :
      r.posAt s j ∈ rayPts (cfgAt r s) v σ ↔ 0 < σ * a j := by
    have h := hsa_ray_iff (S := cfgAt r s) rfl hl.unit_axis (a j) σ
    rw [← ha j] at h
    simpa only [hmem j, true_and] using h
  have hzero (j : Fin n) : a j ≠ 0 := by
    intro hj
    have h := hmem j
    rw [ha j, hj, zero_smul, add_zero] at h
    exact hl.not_central (show IsCentral (cfgAt r s) from h)
  have hsub : cfgAt r s ⊆ rayPts (cfgAt r s) v 1 ∪ rayPts (cfgAt r s) v (-1) := by
    intro x hx
    obtain ⟨j, rfl⟩ := (hsa_mem_cfg r s).1 hx
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne (hzero j) with h | h
    · exact Or.inr ((hray j (-1)).2 (by linarith))
    · exact Or.inl ((hray j 1).2 (by simpa only [one_mul] using h))
  have hshort : (rayPts (cfgAt r s) v (-1)).card ≤ 2 := by
    rw [hl.short_card]
    rcases hl.short_size with h | h <;> omega
  have hlong : 2 < (rayPts (cfgAt r s) v 1).card := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hsa_card_cfg r s hi] at h
    omega
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp hlong
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (rayPts (cfgAt r s) v 1)
    (fun y => dist y (center (cfgAt r s))) ⟨x₁, hx₁⟩
  obtain ⟨i, hix⟩ := (hsa_mem_cfg r s).1 (hsa_ray_subset hx)
  have hxi : r.posAt s i ∈ rayPts (cfgAt r s) v 1 := hix.symm ▸ hx
  have hai : 0 < a i := by simpa only [one_mul] using (hray i 1).1 hxi
  refine ⟨a, i, ha, hai, ?_, ?_⟩
  · obtain ⟨y, hy, hyne⟩ : ∃ y ∈ rayPts (cfgAt r s) v 1,
        y ≠ center (cfgAt r s) + radius (cfgAt r s) • v := by
      by_cases h : x₁ = center (cfgAt r s) + radius (cfgAt r s) • v
      · exact ⟨x₂, hx₂, fun h' => h₁₂ (h.trans h'.symm)⟩
      · exact ⟨x₁, hx₁, h⟩
    have hyS := hsa_ray_subset hy
    obtain ⟨b, hb⟩ := hl.on_line y hyS
    have hb0 : 0 < b := by
      rw [hb] at hy
      have h := ((hsa_ray_iff (S := cfgAt r s) rfl hl.unit_axis b 1).1 hy).2
      simpa only [one_mul] using h
    have hbR : b ≤ radius (cfgAt r s) := by
      have h := hsa_disk_bound hl.radius_pos y hyS
      rwa [hb, hs_dist_line _ _ _ hl.unit_axis, abs_of_pos hb0] at h
    have hbne : b ≠ radius (cfgAt r s) := by
      intro h
      exact hyne (by simpa only [h] using hb)
    have hab : a i ≤ b := by
      have h := hmin y hy
      rw [← hix, ha i, hb, hs_dist_line _ _ (a i) hl.unit_axis,
        hs_dist_line _ _ b hl.unit_axis, abs_of_pos hai, abs_of_pos hb0] at h
      exact h
    exact hab.trans_lt (lt_of_le_of_ne hbR hbne)
  · rw [hix]
    exact ⟨hx, hmin⟩

/-- Moving the closest robot of the long ray from `c + a • v` inward to `c + b • v`, `0 < b ≤ a`,
keeps the enclosing disk (the two endpoints `c ± R v` stay), keeps the `HalfShortLine` shape with
the same short ray, and leaves the moved robot as the unique closest point of the long ray. This is
the shape invariant of the approach in `halfShort_first_turn`. -/
theorem hsa_replace {S T : Finset P} {c v : P} {R a b : ℝ} {k : ℕ}
    (hl : HalfShortLine S v k) (hc : center S = c) (hr : radius S = R)
    (hcl : ClosestIn S (rayPts S v 1) (c + a • v))
    (ha : 0 < a) (haR : a < R) (hb : 0 < b) (hba : b ≤ a)
    (hmem : ∀ x, x ∈ T ↔ x = c + b • v ∨ x ∈ S ∧ x ≠ c + a • v) :
    center T = c ∧ radius T = R ∧ HalfShortLine T v k ∧
      ∀ x, ClosestIn T (rayPts T v 1) x ↔ x = c + b • v := by
  classical
  have hv := hl.unit_axis
  have hR : 0 < R := hr ▸ hl.radius_pos
  have hda : dist (c + a • v) c = a := (hs_dist_line c v a hv).trans (abs_of_pos ha)
  have hdb : dist (c + b • v) c = b := (hs_dist_line c v b hv).trans (abs_of_pos hb)
  have hleft : c - R • v ∈ T := by
    refine (hmem _).2 (Or.inr ⟨by simpa only [hc, hr] using hl.left_mem, ?_⟩)
    intro h
    have hd := (hs_dist_sub c v R hv).trans (abs_of_pos hR)
    rw [h, hda] at hd
    exact haR.ne hd
  have hright : c + R • v ∈ T := by
    refine (hmem _).2 (Or.inr ⟨by simpa only [hc, hr] using hl.right_mem, ?_⟩)
    intro h
    have hd := (hs_dist_line c v R hv).trans (abs_of_pos hR)
    rw [h, hda] at hd
    exact haR.ne hd
  have hdisk : ∀ x ∈ T, dist x c ≤ R := by
    intro x hx
    rcases (hmem x).1 hx with rfl | ⟨hx, -⟩
    · rw [hdb]
      exact hba.trans haR.le
    · simpa only [hc, hr] using hsa_disk_bound hl.radius_pos x hx
  obtain ⟨hcT, hrT⟩ := halfShort_disk_of_diameter hv hR hleft hright hdisk
  have hneg : rayPts T v (-1) = rayPts S v (-1) := by
    ext x
    simp only [rayPts, Finset.mem_filter, hcT, hc]
    constructor
    · rintro ⟨hx, hxv, hsign⟩
      rcases (hmem x).1 hx with he | ⟨hxS, -⟩
      · rw [he, hsa_line_dot c v b hv] at hsign
        linarith
      · exact ⟨hxS, hxv, hsign⟩
    · rintro ⟨hx, hxv, hsign⟩
      refine ⟨(hmem x).2 (Or.inr ⟨hx, ?_⟩), hxv, hsign⟩
      intro he
      rw [he, hsa_line_dot c v a hv] at hsign
      linarith
  have hlineT : HalfShortLine T v k := by
    refine ⟨hv, hrT.symm ▸ hR, hcT.symm ▸ hrT.symm ▸ hleft,
      hcT.symm ▸ hrT.symm ▸ hright, ?_, ?_, hneg.symm ▸ hl.short_card, hl.short_size⟩
    · intro x hx
      rw [hcT]
      rcases (hmem x).1 hx with he | ⟨hxS, -⟩
      · exact ⟨b, he⟩
      · simpa only [hc] using hl.on_line x hxS
    · unfold IsCentral
      rw [hcT]
      intro hx
      rcases (hmem c).1 hx with he | ⟨hxS, -⟩
      · rw [← he, dist_self] at hdb
        exact hb.ne' hdb.symm
      · exact hl.not_central (show center S ∈ S from hc.symm ▸ hxS)
  have hbray : c + b • v ∈ rayPts T v 1 :=
    (hsa_ray_iff hcT hv b 1).2 ⟨(hmem _).2 (Or.inl rfl), by simpa only [one_mul] using hb⟩
  have hsep (x : P) (hx : x ∈ rayPts T v 1) :
      x = c + b • v ∨ b < dist x c := by
    rcases (hmem x).1 (hsa_ray_subset hx) with he | ⟨hxS, hne⟩
    · exact Or.inl he
    · obtain ⟨d, hd⟩ := hl.on_line x hxS
      rw [hc] at hd
      subst x
      have hsign := ((hsa_ray_iff hcT hv d 1).1 hx).2
      have hd0 : 0 < d := by simpa only [one_mul] using hsign
      have hdd := (hs_dist_line c v d hv).trans (abs_of_pos hd0)
      have had := hcl.2 _ ((hsa_ray_iff hc hv d 1).2 ⟨hxS, hsign⟩)
      rw [hc, hda, hdd] at had
      have hne' : a ≠ d := by
        intro h
        exact hne (by rw [h])
      exact Or.inr (by rw [hdd]; exact hba.trans_lt (lt_of_le_of_ne had hne'))
  refine ⟨hcT, hrT, hlineT, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    rcases hsep x hx.1 with h | h
    · exact h
    · have hle := hx.2 _ hbray
      rw [hcT, hdb] at hle
      exact (not_lt_of_ge hle h).elim
  · rintro rfl
    refine ⟨hbray, fun y hy => ?_⟩
    rw [hcT, hdb]
    rcases hsep y hy with rfl | h
    · rw [hdb]
    · exact h.le

/-- A point of the segment from `c + a • v` to `c + b • v`, `b ≤ a`, is `c + d • v` with
`b ≤ d ≤ a`. Keeps the moving robot and its pending endpoint on the line between known coordinates. -/
theorem hsa_segment_coeff {c v x : P} {a b : ℝ} (hba : b ≤ a)
    (hx : x ∈ segment ℝ (c + a • v) (c + b • v)) :
    ∃ d : ℝ, b ≤ d ∧ d ≤ a ∧ x = c + d • v := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := hx
  have ha : (s + t) * a = a := by rw [hst, one_mul]
  have hb : (s + t) * b = b := by rw [hst, one_mul]
  refine ⟨s * a + t * b, ?_, ?_, ?_⟩
  · nlinarith only [hb, mul_nonneg hs (sub_nonneg.mpr hba)]
  · nlinarith only [ha, mul_nonneg ht (sub_nonneg.mpr hba)]
  · calc
      x = s • (c + a • v) + t • (c + b • v) := he.symm
      _ = (s + t) • c + (s * a + t * b) • v := by
        simp only [smul_add, smul_smul, add_smul]
        abel
      _ = c + (s * a + t * b) • v := by rw [hst, one_smul]

/-- For a unit vector `v`, the distance between `c + a • v` and `c + b • v` is `|a - b|`. -/
theorem hsa_dist_coeff (c v : P) (a b : ℝ) (hv : ‖v‖ = 1) :
    dist (c + a • v) (c + b • v) = |a - b| := by
  rw [dist_eq_norm, show c + a • v - (c + b • v) = (a - b) • v by
    rw [sub_smul]
    abel, norm_smul, Real.norm_eq_abs, hv, mul_one]

/-- The point at fraction `s ∈ [0, 1]` from `p` towards `D` lies on the segment `[p, D]` at
distance `s * dist p D` from `p`. Thin application of the shared `dup_hsa_fraction`. -/
theorem hsa_fraction (p D : P) {s : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ 1) :
    p + s • (D - p) ∈ segment ℝ p D ∧
      dist p (p + s • (D - p)) = s * dist p D :=
  dup_hsa_fraction p D hs h₁

/-- The stop point of a move from `p` towards `D` (with the minimum move length `1`) lies on the
segment `[p, D]` and is at distance at least `min 1 (dist p D)` from `p`. This is the progress
per completed move used in the fairness argument of `halfShort_first_turn`. Thin application of
the shared `dup_hsa_stop`. -/
theorem hsa_stop (p D : P) (τ : ℝ) :
    stopPoint p D τ 1 ∈ segment ℝ p D ∧
      min 1 (dist p D) ≤ dist p (stopPoint p D τ 1) :=
  dup_hsa_stop p D τ

/-- The degenerate segment `[p, p]` holds only `p`. Used for robots whose destination is their
own position, which therefore do not move. -/
theorem hsa_same_segment {p x : P} (hx : x ∈ segment ℝ p p) : x = p := by
  obtain ⟨a, b, -, -, hab, he⟩ := hx
  rw [← add_smul, hab, one_smul] at he
  exact he.symm

/-- If event `s` is a Look of robot `i`, it is not an idle Look of any other robot `j`. -/
theorem hsa_other_look {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {s : ℕ} {i j : Fin n}
    (he : r.ev s = .look i) (hji : j ≠ i) :
    ¬ (r.ev s = .look j ∧ (r.state s).phase j = .idle) := by
  rintro ⟨h, -⟩
  rw [he] at h
  injection h with hij
  exact hji hij.symm

/-- A robot whose pending endpoint is its own position and whose destination in the current
configuration is its own position stays put through event `s` and keeps a trivial pending move.
Applied to every robot other than the closest robot of the long ray. -/
theorem hsa_stay_step {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (j : Fin n)
    (hp : pcPend r s j = r.posAt s j)
    (hd : genDest W Fs Cr (cfgAt r s) (r.posAt s j) = {r.posAt s j}) :
    r.posAt (s + 1) j = r.posAt s j ∧ pcPend r (s + 1) j = r.posAt (s + 1) j := by
  by_cases h : r.ev s = .look j ∧ (r.state s).phase j = .idle
  · obtain ⟨hpos, -, D, hD, τ, hτ⟩ := pc_look hT r s j h.2 h.1
    rw [hd, Set.mem_singleton_iff] at hD
    subst D
    refine ⟨hpos, ?_⟩
    rw [hpos, hτ]
    exact hsa_same_segment (hsa_stop _ _ _).1
  · obtain ⟨hpend, hseg⟩ := pc_other r s j h
    rw [hp] at hseg
    have hpos := hsa_same_segment hseg
    exact ⟨hpos, hpend.trans (hp.trans hpos.symm)⟩

/-- A turning point at angle `π/3` from `x` (with `x` off the centre) differs from `x`, since
the angle of `x` with itself is `0`. Shows that a turning move is not trivial. -/
theorem hsa_turn_ne {S : Finset P} {x q : P} (hx : x ≠ center S)
    (hq : q ∈ turnPts S x (Real.pi / 3)) : q ≠ x := by
  intro hqx
  subst q
  have ht : theta S x x = Real.pi / 3 := hq.2
  have hn : ‖x - center S‖ ≠ 0 := (norm_pos_iff.2 (sub_ne_zero.2 hx)).ne'
  have hz : theta S x x = 0 := by
    unfold theta EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub, hsd_inner_dot, hs_dot_self, pow_two,
      div_self (mul_ne_zero hn hn), Real.arccos_one]
  linarith [Real.pi_pos]

/-- An idle Look of the closest robot `i` of the long ray, at `c + b • v` with all other robots
stationary, either starts the first turn (a `HalfShortTurn` holds at `s + 1`; robot `i` is in
`SED/3`), or, if `i` is outside `SED/3` (`R / 3 < b`), keeps robot `i` in place and
not idle, with its pending endpoint a stop point of the radial move towards its anti-footprint
`c + (R / 3) • v`. -/
theorem hsa_look_cases {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {s : ℕ} {i : Fin n}
    {c v : P} {R b : ℝ} {k : ℕ} (hn : 5 ≤ (cfgAt r s).card)
    (hl : HalfShortLine (cfgAt r s) v k) (hc : center (cfgAt r s) = c)
    (hR : radius (cfgAt r s) = R) (hb : 0 < b) (hp : r.posAt s i = c + b • v)
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) (r.posAt s i))
    (hstay : ∀ j, j ≠ i → pcPend r s j = r.posAt s j)
    (he : r.ev s = .look i) (hid : (r.state s).phase i = .idle) :
    (∃ D, HalfShortTurn r (s + 1) v k i D) ∨
      (R / 3 < b ∧ r.posAt (s + 1) i = r.posAt s i ∧
        (r.state (s + 1)).phase i ≠ .idle ∧
        ∃ τ : ℝ, pcPend r (s + 1) i = stopPoint (r.posAt s i) (c + (R / 3) • v) τ 1) := by
  classical
  have hx : r.posAt s i ∈ cfgAt r s := (hsa_mem_cfg r s).2 ⟨i, rfl⟩
  obtain ⟨hpos, hph, D, hD, τ, hτ⟩ := pc_look hT r s i hid he
  rw [halfShort_line_dest hn hl W Fs Cr hx, ite_eq_left hcl] at hD
  by_cases h : InSED3 (cfgAt r s) (r.posAt s i)
  · rw [ite_eq_left h] at hD
    have hsame : r.posAt (s + 1) = r.posAt s := by
      funext j
      by_cases hji : j = i
      · subst j
        exact hpos
      · have hs := (pc_other r s j (hsa_other_look r he hji)).2
        rw [hstay j hji] at hs
        exact hsa_same_segment hs
    have hcfg : cfgAt r (s + 1) = cfgAt r s := by simp only [cfgAt, hsame]
    left
    refine ⟨D, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rwa [hcfg]
    · rwa [hcfg, hpos]
    · rwa [hcfg, hpos]
    · rwa [hcfg, hpos]
    · rw [hpos, hτ]
      exact (hsa_stop _ _ _).1
    · rw [hpos, hτ]
      intro heq
      have hxc : r.posAt s i ≠ center (cfgAt r s) := by
        intro hec
        exact hl.not_central (show center (cfgAt r s) ∈ cfgAt r s from hec ▸ hx)
      have hDn := hsa_turn_ne hxc hD
      have hδ : 0 < min 1 (dist (r.posAt s i) D) :=
        lt_min zero_lt_one (dist_pos.mpr hDn.symm)
      have hle := (hsa_stop (r.posAt s i) D τ).2
      rw [heq, dist_self] at hle
      exact (not_lt_of_ge hle) hδ
    · intro j hji
      rw [congrFun hsame j, (pc_other r s j (hsa_other_look r he hji)).1]
      exact hstay j hji
  · rw [ite_eq_right h, Set.mem_singleton_iff] at hD
    have hd : dist (r.posAt s i) c = b := by
      rw [hp, hs_dist_line c v b hl.unit_axis, abs_of_pos hb]
    unfold InSED3 at h
    rw [hc, hR, hd] at h
    have ha : antiFoot (cfgAt r s) (r.posAt s i) = c + (R / 3) • v := by
      rw [antiFoot, hc, hR, hd, hp, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb.ne']
    exact Or.inr ⟨lt_of_not_ge h, hpos, hph, τ, by simpa only [hD, ha] using hτ⟩

/-- Lemma 5.3.6 (Flocchini2017Uniform, pp. 61–62), collinear short-ray case: from a frozen
`HalfShortLine` configuration with `n ≥ 5` distinct robots, every fair run reaches a time with a
pending first turn (`HalfShortTurn`). Proof by contradiction: while no turn occurs, only the
closest robot of the long ray moves, radially inward and never below `R / 3`; it stays outside `SED/3`, so by
fairness each new Look and completed move removes distance at least `1`, and its distance to
the centre would fall below `0`. -/
theorem halfShort_first_turn {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t : ℕ} {v : P} {k : ℕ}
    (hfrozen : FrozenAt r t) (hline : HalfShortLine (cfgAt r t) v k) :
    ∃ u, t ≤ u ∧ ∃ i q, HalfShortTurn r u v k i q := by
  classical
  by_contra hbad
  obtain ⟨a, i, ha, hai, haiR, hcli⟩ := hsa_initial_choice r t hn (hI t) hline
  let c := center (cfgAt r t)
  let R := radius (cfgAt r t)
  let m := min (a i) (R / 3)
  let rad := fun s : ℕ => dist (r.posAt s i) c
  have hR : 0 < R := hline.radius_pos
  have hm : 0 < m := lt_min hai (div_pos hR (by norm_num))
  have hv := hline.unit_axis
  have hcount (s : ℕ) : 5 ≤ (cfgAt r s).card := by
    rw [hsa_card_cfg r s (hI s)]
    exact hn
  have hmem (s : ℕ) (j : Fin n) : r.posAt s j ∈ cfgAt r s :=
    (hsa_mem_cfg r s).2 ⟨j, rfl⟩
  have hshape (s : ℕ) {b : ℝ} (hb : 0 < b) (hba : b ≤ a i)
      (hp : r.posAt s i = c + b • v)
      (hstay : ∀ j, j ≠ i → r.posAt s j = r.posAt t j) :
      center (cfgAt r s) = c ∧ radius (cfgAt r s) = R ∧ HalfShortLine (cfgAt r s) v k ∧
        ∀ x, ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) x ↔ x = c + b • v := by
    have hcl : ClosestIn (cfgAt r t) (rayPts (cfgAt r t) v 1) (c + a i • v) := by
      rw [← ha i]
      exact hcli
    refine hsa_replace hline rfl rfl hcl hai haiR hb hba ?_
    intro x
    rw [hsa_mem_cfg r s]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst j
        exact Or.inl (hj.symm.trans hp)
      · have he := (hstay j hji).symm.trans hj
        exact Or.inr ⟨(hsa_mem_cfg r t).2 ⟨j, he⟩,
          fun hx => hji (hI t (he.trans (hx.trans (ha i).symm)))⟩
    · rintro (hx | ⟨hx, hne⟩)
      · exact ⟨i, hp.trans hx.symm⟩
      · obtain ⟨j, hj⟩ := (hsa_mem_cfg r t).1 hx
        have hji : j ≠ i := by
          intro he
          subst j
          exact hne (hj.symm.trans (ha i))
        exact ⟨j, (hstay j hji).trans hj⟩
  let Inv : ℕ → Prop := fun s =>
    m ≤ rad s ∧ rad s ≤ a i ∧ r.posAt s i = c + rad s • v ∧
      (∃ d : ℝ, m ≤ d ∧ d ≤ rad s ∧ pcPend r s i = c + d • v) ∧
      ∀ j, j ≠ i → r.posAt s j = r.posAt t j ∧ pcPend r s j = r.posAt s j
  have hlook (s : ℕ) (hst : t ≤ s) (hs : Inv s)
      (he : r.ev s = .look i) (hid : (r.state s).phase i = .idle) :
      R / 3 < rad s ∧ r.posAt (s + 1) i = r.posAt s i ∧
        (r.state (s + 1)).phase i ≠ .idle ∧
        ∃ τ : ℝ, pcPend r (s + 1) i = stopPoint (r.posAt s i) (c + (R / 3) • v) τ 1 := by
    obtain ⟨hlo, hhi, hp, -, hstay⟩ := hs
    obtain ⟨hc, hr, hl, hcl⟩ :=
      hshape s (hm.trans_le hlo) hhi hp (fun j hj => (hstay j hj).1)
    rcases hsa_look_cases hT r (hcount s) hl hc hr (hm.trans_le hlo) hp
        ((hcl _).2 hp) (fun j hj => (hstay j hj).2) he hid with ⟨D, hD⟩ | hrad
    · exact (hbad ⟨s + 1, by omega, i, D, hD⟩).elim
    · exact hrad
  have hstep (s : ℕ) (hst : t ≤ s) (hs : Inv s) : Inv (s + 1) ∧ rad (s + 1) ≤ rad s := by
    have hs' := hs
    obtain ⟨hlo, hhi, hp, ⟨d, hdlo, hdhi, hd⟩, hstay⟩ := hs'
    obtain ⟨hc, hr, hl, hcl⟩ :=
      hshape s (hm.trans_le hlo) hhi hp (fun j hj => (hstay j hj).1)
    have hstay' (j : Fin n) (hj : j ≠ i) :
        r.posAt (s + 1) j = r.posAt t j ∧ pcPend r (s + 1) j = r.posAt (s + 1) j := by
      have hncl : ¬ ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v 1) (r.posAt s j) :=
        fun h => hj (hI s (((hcl _).1 h).trans hp.symm))
      have hdest := halfShort_line_dest (hcount s) hl W Fs Cr (hmem s j)
      rw [ite_eq_right hncl] at hdest
      obtain ⟨hjpos, hjpend⟩ := hsa_stay_step hT r s j (hstay j hj).2 hdest
      exact ⟨hjpos.trans (hstay j hj).1, hjpend⟩
    have hmove : ∃ b e : ℝ, m ≤ e ∧ e ≤ b ∧ b ≤ rad s ∧
        r.posAt (s + 1) i = c + b • v ∧ pcPend r (s + 1) i = c + e • v := by
      by_cases hL : r.ev s = .look i ∧ (r.state s).phase i = .idle
      · obtain ⟨hout, hpos, -, τ, hτ⟩ := hlook s hst hs hL.1 hL.2
        have hseg := (hsa_stop (r.posAt s i) (c + (R / 3) • v) τ).1
        rw [← hτ, hp] at hseg
        obtain ⟨e, helo, hehi, he⟩ := hsa_segment_coeff hout.le hseg
        exact ⟨rad s, e, (min_le_right _ _).trans helo, hehi, le_rfl, hpos.trans hp, he⟩
      · obtain ⟨hpend, hseg⟩ := pc_other r s i hL
        rw [hp, hd] at hseg
        obtain ⟨b, hdb, hbs, hb⟩ := hsa_segment_coeff hdhi hseg
        exact ⟨b, d, hdlo, hdb, hbs, hb, hpend.trans hd⟩
    obtain ⟨b, e, helo, heb, hbs, hb, he⟩ := hmove
    have hrad : rad (s + 1) = b := by
      change dist (r.posAt (s + 1) i) c = b
      rw [hb, hs_dist_line c v b hv, abs_of_pos (hm.trans_le (helo.trans heb))]
    refine ⟨?_, hrad.symm ▸ hbs⟩
    dsimp only [Inv]
    rw [hrad]
    exact ⟨helo.trans heb, hbs.trans hhi, hb, ⟨e, helo, heb, he⟩, hstay'⟩
  have hf := (pc_frozen_iff r t).mp hfrozen
  have ht : rad t = a i := by
    change dist (r.posAt t i) c = a i
    rw [ha i, hs_dist_line c v (a i) hv, abs_of_pos hai]
  have hinit : Inv t := by
    dsimp only [Inv]
    rw [ht]
    exact ⟨min_le_left _ _, le_rfl, ha i,
      ⟨a i, min_le_left _ _, le_rfl, (hf i).trans (ha i)⟩, fun j _ => ⟨rfl, hf j⟩⟩
  have hinv (s : ℕ) (hs : t ≤ s) : Inv s := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    clear hs
    induction d with
    | zero => exact hinit
    | succ d ih => exact (hstep (t + d) (by omega) ih).1
  have hmono (s u : ℕ) (hs : t ≤ s) (hu : s ≤ u) : rad u ≤ rad s := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
    clear hu
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hsd : t ≤ s + d := by omega
      exact (hstep (s + d) hsd (hinv _ hsd)).2.trans ih
  have houtside (s : ℕ) (hs : t ≤ s) : R / 3 < rad s := by
    obtain ⟨u, hu, he, hid⟩ := pc_look_after r hF i s
    exact (hlook u (hs.trans hu) (hinv u (hs.trans hu)) he hid).1.trans_le (hmono s u hs hu)
  have hprogress (s : ℕ) (hs : t ≤ s) : ∃ z, s ≤ z ∧ rad z + 1 ≤ rad s := by
    obtain ⟨u, hu, he, hid⟩ := pc_look_after r hF i s
    have hut := hs.trans hu
    obtain ⟨hou, -, hph, τ, hτ⟩ := hlook u hut (hinv u hut) he hid
    obtain ⟨w, hw, harr⟩ := pc_arrives r hF u i hph
    have huw : u ≤ w + 1 := by omega
    have hwt := hut.trans huw
    have hpu : r.posAt u i = c + rad u • v := (hinv u hut).2.2.1
    have hpw : r.posAt (w + 1) i = c + rad (w + 1) • v := (hinv _ hwt).2.2.1
    have hdistD : dist (r.posAt u i) (c + (R / 3) • v) = rad u - R / 3 := by
      rw [hpu, hsa_dist_coeff c v _ _ hv, abs_of_pos (sub_pos.mpr hou)]
    have hdistStop : dist (r.posAt u i) (r.posAt (w + 1) i) = rad u - rad (w + 1) := by
      rw [hpu, hpw, hsa_dist_coeff c v _ _ hv, abs_of_nonneg (sub_nonneg.mpr (hmono u _ hut huw))]
    have hδ := (hsa_stop (r.posAt u i) (c + (R / 3) • v) τ).2
    rw [← hτ, ← harr, hdistD, hdistStop] at hδ
    refine ⟨w + 1, hu.trans huw, ?_⟩
    by_cases h : (1 : ℝ) ≤ rad u - R / 3
    · rw [min_eq_left h] at hδ
      linarith only [hδ, hmono s u hs hu]
    · rw [min_eq_right (lt_of_not_ge h).le] at hδ
      linarith only [hδ, houtside (w + 1) hwt]
  have hiter (l : ℕ) : ∃ s, t ≤ s ∧ rad s + (l : ℝ) ≤ a i := by
    induction l with
    | zero => exact ⟨t, le_rfl, by simp only [ht, Nat.cast_zero, add_zero, le_refl]⟩
    | succ l ih =>
      obtain ⟨s, hs, hb⟩ := ih
      obtain ⟨z, hz, hdec⟩ := hprogress s hs
      refine ⟨z, hs.trans hz, ?_⟩
      rw [Nat.cast_succ]
      linarith only [hb, hdec]
  obtain ⟨l, hl⟩ := exists_nat_gt (a i)
  obtain ⟨s, -, hb⟩ := hiter l
  have hnonneg : 0 ≤ rad s := dist_nonneg
  linarith only [hl, hb, hnonneg]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
