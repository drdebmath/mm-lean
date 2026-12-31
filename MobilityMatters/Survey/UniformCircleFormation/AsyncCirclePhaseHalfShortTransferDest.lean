module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLineDest

@[expose] public section

/-!
# Half-disk destinations during the one-robot transfer

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_transfer_dest` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- After the first turn from a singleton short ray, the only off-line robot is in SED/3. -/
structure HalfShortTransferShape (S : Finset P) (v x : P) : Prop where
  unit_axis : ‖v‖ = 1
  radius_pos : 0 < radius S
  left_mem : center S - radius S • v ∈ S
  right_mem : center S + radius S • v ∈ S
  mover_mem : x ∈ S
  mover_off : cross v (x - center S) ≠ 0
  mover_inside : InSED3 S x
  on_line : ∀ y ∈ S, y ≠ x → ∃ a : ℝ, y = center S + a • v
  not_central : ¬ IsCentral S
  short_only : rayPts S v (-1) = {center S - radius S • v}

/-- The vector `c + a • v - c` is the scalar multiple `a • v` of `v`, so its cross product with `v` is `0`: a point on the line through `c` in direction `v` lies on the axis `v`. No hypothesis on `v` or `a` is needed. -/
theorem hst_cross_axis (c v : P) (a : ℝ) : cross v (c + a • v - c) = 0 := by
  rw [add_sub_cancel_left, rif_cross_smul]
  simp only [cross]
  ring

/-- For a unit vector `v` (`hv : ‖v‖ = 1`), the dot product of `v` with the displacement `c + a • v - c = a • v` from `c` recovers the coordinate `a` along `v`. -/
theorem hst_dot_axis (c v : P) (hv : ‖v‖ = 1) (a : ℝ) :
    dot v (c + a • v - c) = a := by
  rw [add_sub_cancel_left, hs_dot_smul_right, hs_dot_self, hv]
  ring

/-- For a unit vector `v`, membership in the positive ray `rayPts S v 1` is exactly membership in `S` together with a positive coordinate `a` along `v` from `center S`, i.e. `z = center S + a • v` with `0 < a`. The forward direction uses that `z` lies on the `v`-line and reads off `a` as `dot v (z - center S)`. -/
theorem hst_pos_ray {S : Finset P} {v z : P} (hv : ‖v‖ = 1) :
    z ∈ rayPts S v 1 ↔ z ∈ S ∧ ∃ a : ℝ, 0 < a ∧ z = center S + a • v := by
  unfold rayPts
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hz, hz₀, hz₁⟩
    exact ⟨hz, dot v (z - center S), by simpa only [one_mul] using hz₁,
      hs_on_line _ _ _ hv hz₀⟩
  · rintro ⟨hz, a, ha, rfl⟩
    exact ⟨hz, hst_cross_axis _ _ _, by rw [hst_dot_axis _ _ hv, one_mul]; exact ha⟩

/-- If `u` and `w` are not collinear, witnessed by `cross u w ≠ 0`, then the angle between them is strictly between `0` and `Real.pi`: the strict Cauchy--Schwarz inequality `|dot u w| < ‖u‖ * ‖w‖` keeps the cosine strictly inside `(-1, 1)`. No nonvanishing hypothesis on `u` or `w` is needed separately, since `cross u w ≠ 0` already forces both to be nonzero. -/
theorem hst_angle_strict {u w : P} (h : cross u w ≠ 0) :
    0 < InnerProductGeometry.angle u w ∧ InnerProductGeometry.angle u w < Real.pi := by
  have hsq : dot u w ^ 2 + cross u w ^ 2 = (‖u‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, ← hs_dot_self u, ← hs_dot_self w]
    unfold dot cross
    ring
  have hn : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : |dot u w| < ‖u‖ * ‖w‖ := by
    by_contra! hge
    have hm := mul_nonneg (sub_nonneg.mpr hge) (add_nonneg (abs_nonneg (dot u w)) hn)
    nlinarith only [hsq, hm, sq_abs (dot u w), sq_pos_of_ne_zero h]
  have hn' : 0 < ‖u‖ * ‖w‖ := (abs_nonneg _).trans_lt hd
  let q : ℝ := dot u w / (‖u‖ * ‖w‖)
  have hlo : -1 < q := by
    change -1 < dot u w / (‖u‖ * ‖w‖)
    rw [lt_div_iff₀ hn', neg_one_mul]
    exact (abs_lt.mp hd).1
  have hhi : q < 1 := by
    change dot u w / (‖u‖ * ‖w‖) < 1
    rw [div_lt_iff₀ hn', one_mul]
    exact (abs_lt.mp hd).2
  unfold InnerProductGeometry.angle
  rw [hsd_inner_dot]
  change 0 < Real.arccos q ∧ Real.arccos q < Real.pi
  have hc := Real.cos_arccos hlo.le hhi.le
  constructor
  · refine lt_of_le_of_ne (Real.arccos_nonneg q) ?_
    intro he
    rw [← he, Real.cos_zero] at hc
    exact hhi.ne hc.symm
  · refine lt_of_le_of_ne (Real.arccos_le_pi q) ?_
    intro he
    rw [he, Real.cos_pi] at hc
    exact hlo.ne hc

/-- When the second point `x` is off the `v`-axis (`cross v (x - center S) ≠ 0`) and the first point `center S + a • v` is on the axis at a nonzero coordinate `a`, the angle `theta S` at `center S` between them is strictly between `0` and `Real.pi`, by `hst_angle_strict` applied to `a • v` and `x - center S`. -/
theorem hst_theta_off_axis {S : Finset P} {v x : P} {a : ℝ} (ha : a ≠ 0)
    (hx : cross v (x - center S) ≠ 0) :
    0 < theta S (center S + a • v) x ∧ theta S (center S + a • v) x < Real.pi := by
  have h : cross (a • v) (x - center S) ≠ 0 := by
    rw [hs_cross_smul_left]
    exact mul_ne_zero ha hx
  simpa only [theta, EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left] using
    hst_angle_strict h

open Classical in
/-- For two points on the `v`-axis at nonzero coordinates `a` and `b` (with `v` a unit vector), the angle `theta S` at `center S` is `0` when the coordinates have the same sign (`0 < a * b`) and `Real.pi` when they have opposite signs: two points on the same side of the centre subtend no angle, and two on opposite sides subtend a straight angle. -/
theorem hst_theta_axis {S : Finset P} {v : P} (hv : ‖v‖ = 1) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    theta S (center S + a • v) (center S + b • v) =
      if 0 < a * b then 0 else Real.pi := by
  have hdot : dot (a • v) (b • v) = a * b := by
    rw [hs_dot_smul_left, hs_dot_smul_right, hs_dot_self, hv]
    ring
  unfold theta EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub, add_sub_cancel_left, hsd_inner_dot, hdot,
    norm_smul, Real.norm_eq_abs, hv, mul_one]
  rw [← abs_mul]
  by_cases hab : 0 < a * b
  · rw [if_pos hab, abs_of_pos hab, div_self hab.ne']
    simpa only [Real.cos_zero] using
      (Real.arccos_cos (le_rfl : (0 : ℝ) ≤ 0) Real.pi_pos.le)
  · have hn : a * b < 0 := lt_of_le_of_ne (le_of_not_gt hab) (mul_ne_zero ha hb)
    have he : a * b / -(a * b) = -1 := by
      apply (div_eq_iff (show -(a * b) ≠ 0 by linarith)).2
      ring
    rw [if_neg hab, abs_of_neg hn, he]
    simpa only [Real.cos_pi] using
      (Real.arccos_cos Real.pi_pos.le (le_rfl : Real.pi ≤ Real.pi))

/-- The anti-footprint `antiFoot S` of an axis point `center S + a • v` (with `v` a unit vector) is the co-radial point of `SEC/3(S)` on the same side of the centre: `center S + ((radius S / 3 / |a|) * a) • v`. Its coordinate along `v` has absolute value `radius S / 3` and the sign of `a`. -/
theorem hst_anti_axis {S : Finset P} {v : P} (hv : ‖v‖ = 1) (a : ℝ) :
    antiFoot S (center S + a • v) =
      center S + ((radius S / 3 / |a|) * a) • v := by
  unfold antiFoot
  rw [hs_dist_line _ _ _ hv, add_sub_cancel_left, smul_smul]

open Classical in
/-- Under a `HalfShortTransferShape S v x`, when every point of `S` is `x`, the left endpoint `center S - radius S • v`, or on the positive ray `rayPts S v 1`, and the right endpoint `center S + radius S • v` lies on that ray, every point of `rayPts S v 1` is within `radius S` of `center S`. The proof takes a farthest point `m` of the positive ray, covers `S` by the disk of diameter from the left endpoint to `m`, and concludes from `halfShort_disk_of_diameter` that the farthest distance is at most `radius S`. -/
theorem hst_pos_ray_bound {S : Finset P} {v x : P} (hshape : HalfShortTransferShape S v x)
    (hpartition : ∀ z ∈ S, z = x ∨ z = center S - radius S • v ∨ z ∈ rayPts S v 1)
    (hRmem : center S + radius S • v ∈ rayPts S v 1) :
    ∀ z ∈ rayPts S v 1, dist z (center S) ≤ radius S := by
  have hv := hshape.unit_axis
  have hR := hshape.radius_pos
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_max_image (rayPts S v 1) (fun z => dist z (center S)) ⟨_, hRmem⟩
  obtain ⟨hmS, a, ha, hma⟩ := (hst_pos_ray hv).mp hm
  have hRa : radius S ≤ a := by
    have h := hmax _ hRmem
    rw [hma, hs_dist_line _ _ _ hv, hs_dist_line _ _ _ hv, abs_of_pos hR, abs_of_pos ha] at h
    exact h
  let b : ℝ := (a - radius S) / 2
  let ρ : ℝ := (a + radius S) / 2
  let o : P := center S + b • v
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hRa]
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [ha, hR]
  have hshift (t : ℝ) : o + t • v = center S + (b + t) • v := by
    change center S + b • v + t • v = _
    rw [add_smul, add_assoc]
  have hleft : o - ρ • v = center S - radius S • v := by
    rw [sub_eq_add_neg, ← neg_smul, hshift,
      show b + -ρ = -radius S by dsimp [b, ρ]; ring, neg_smul, sub_eq_add_neg]
  have hright : o + ρ • v = m := by
    rw [hshift, hma, show b + ρ = a by dsimp [b, ρ]; ring]
  have hcenter : dist (center S) o = b := by
    rw [dist_comm]
    exact (hs_dist_line _ _ _ hv).trans (abs_of_nonneg hb)
  have hcover : ∀ z ∈ S, dist z o ≤ ρ := by
    intro z hz
    rcases hpartition z hz with he | he | hp
    · rw [he]
      have ht := dist_triangle x (center S) o
      have hx : dist x (center S) ≤ radius S / 3 := hshape.mover_inside
      rw [hcenter] at ht
      dsimp only [b] at ht
      dsimp only [ρ]
      linarith only [ht, hx, hR]
    · have hd : dist z o = ρ := by
        rw [he, ← hleft, hs_dist_sub _ _ _ hv, abs_of_pos hρ]
      exact hd.le
    · obtain ⟨_, t, ht, hzt⟩ := (hst_pos_ray hv).mp hp
      have hta := hmax z hp
      rw [hzt, hma, hs_dist_line _ _ _ hv, hs_dist_line _ _ _ hv,
        abs_of_pos ht, abs_of_pos ha] at hta
      have hzshift : z = o + (t - b) • v := by
        rw [hzt, hshift, show b + (t - b) = t by ring]
      rw [hzshift, hs_dist_line _ _ _ hv]
      apply abs_le.mpr
      dsimp only [b, ρ]
      constructor <;> linarith only [ht, hta, hR]
  have hrad := (halfShort_disk_of_diameter hv hρ
    (by rw [hleft]; exact hshape.left_mem) (by rw [hright]; exact hmS) hcover).2
  intro z hz
  have hd := hmax z hz
  rw [hma, hs_dist_line _ _ _ hv, abs_of_pos ha] at hd
  dsimp only [ρ] at hrad
  linarith only [hd, hrad]

open Classical in
/-- In a `HalfShortTransferShape S v x`, any principal direction `d` is a nonzero scalar multiple of `v`, so `HalfCaseA S d` fails (the off-line mover `x` is not collinear with `d`), and the two rays of `d` are exactly the two rays of `v`, in some order: for `σ = 1` or `σ = -1`, `rayPts S d σ = rayPts S v (-1)` and `rayPts S d (-σ) = rayPts S v 1`. The sign `σ` records whether `d` points along `v` or along `-v`. -/
theorem hst_principal_rays {S : Finset P} {v x d : P} (hshape : HalfShortTransferShape S v x)
    (hd : IsPrincipalDir S d) :
    ¬ HalfCaseA S d ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      rayPts S d σ = rayPts S v (-1) ∧ rayPts S d (-σ) = rayPts S v 1 := by
  obtain ⟨hd₀, hdle⟩ := hd
  have hR := hshape.radius_pos
  have hdv : cross d v = 0 := by
    have h₁ := hdle _ hshape.right_mem
    have h₂ := hdle _ hshape.left_mem
    rw [add_sub_cancel_left, rif_cross_smul] at h₁
    rw [sub_sub_cancel_left, ← neg_smul, rif_cross_smul] at h₂
    rcases lt_trichotomy (cross d v) 0 with h | h | h
    · nlinarith only [h₂, mul_neg_of_pos_of_neg hR h]
    · exact h
    · nlinarith only [h₁, mul_pos hR h]
  have hvd : cross v d = 0 := by
    simp only [cross] at hdv ⊢
    linarith only [hdv]
  have hdeq : d = dot v d • v := by
    simpa only [sub_zero, zero_add] using
      hs_on_line 0 v d hshape.unit_axis (by simpa only [sub_zero] using hvd)
  obtain ⟨l, rfl⟩ : ∃ l : ℝ, d = l • v := ⟨_, hdeq⟩
  have hl₀ : l ≠ 0 := by
    intro he
    apply hd₀
    rw [he, zero_smul]
  constructor
  · intro hc
    have h := hc.1 x hshape.mover_mem
    rw [hs_cross_smul_left] at h
    exact mul_ne_zero hl₀ hshape.mover_off h
  · have hray (s : ℝ) : rayPts S (l • v) s = rayPts S v (s * l) := by
      unfold rayPts
      apply Finset.filter_congr
      intro z _
      rw [hs_cross_smul_left, hs_dot_smul_left, mul_eq_zero, or_iff_right hl₀, mul_assoc]
    have hp (s : ℝ) (hs : 0 < s) : rayPts S v s = rayPts S v 1 := by
      unfold rayPts
      apply Finset.filter_congr
      intro z _
      exact and_congr_right fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have hn (s : ℝ) (hs : s < 0) : rayPts S v s = rayPts S v (-1) := by
      unfold rayPts
      apply Finset.filter_congr
      intro z _
      exact and_congr_right fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rcases lt_or_gt_of_ne hl₀ with hl | hl
    · exact ⟨1, Or.inl rfl, (hray _).trans (hn _ (by linarith)),
        (hray _).trans (hp _ (by linarith))⟩
    · exact ⟨-1, Or.inr rfl, (hray _).trans (hn _ (by linarith)),
        (hray _).trans (hp _ (by linarith))⟩

open Classical in
/-- The destination rule `genDest W Fs Cr S y` for a configuration of at least five robots in a `HalfShortTransferShape S v x`: the off-line mover `x` is sent to `center S - (radius S / 3) • v`, the anti-footprint of the left endpoint; a robot `y` that is closest to the centre among `rayPts S v 1` and outside `SED/3(S)` (`¬ InSED3 S y`) is sent to `center S + (radius S / 3) • v`, the anti-footprint of the right endpoint; every other robot `y` stays at `{y}`. The walker, finish and crit rules `W`, `Fs`, `Cr` do not enter, since the configuration is not collinear, not central, and a half-disk. -/
theorem halfShort_transfer_dest {S : Finset P} (hn : 5 ≤ S.card) {v x : P}
    (hshape : HalfShortTransferShape S v x)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {y : P} (hy : y ∈ S) :
    genDest W Fs Cr S y =
      if y = x then {center S - (radius S / 3) • v}
      else if ClosestIn S (rayPts S v 1) y ∧ ¬ InSED3 S y then
        {center S + (radius S / 3) • v}
      else {y} := by
  have hv := hshape.unit_axis
  have hR := hshape.radius_pos
  have hRn : -radius S ≠ 0 := by linarith
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  let L : P := center S - radius S • v
  let E : P := center S + radius S • v
  let dL : P := center S - (radius S / 3) • v
  let dE : P := center S + (radius S / 3) • v
  have hLform : L = center S + (-radius S) • v := by
    change center S - radius S • v = _
    rw [neg_smul, sub_eq_add_neg]
  have hshort : rayPts S v (-1) = {L} := hshape.short_only
  have hEP : E ∈ rayPts S v 1 := (hst_pos_ray hv).mpr ⟨hshape.right_mem, _, hR, rfl⟩
  have hcol : ∀ z ∈ S, z ≠ x → cross v (z - center S) = 0 := by
    intro z hz hzX
    obtain ⟨a, rfl⟩ := hshape.on_line z hz hzX
    exact hst_cross_axis _ _ _
  have hcount : 3 ≤ (S.filter fun z => cross v (z - center S) = 0).card := by
    have hsub : S.erase x ⊆ S.filter fun z => cross v (z - center S) = 0 := by
      intro z hz
      obtain ⟨hzX, hzS⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_filter.mpr ⟨hzS, hcol z hzS hzX⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hshape.mover_mem] at hc
    omega
  have hnot := halfShort_collinear_not_polygon hn hv₀ hcount
  have hhalf : IsHalfDisk S := by
    by_cases hs : cross v (x - center S) ≤ 0
    · refine ⟨v, hv₀, ?_⟩
      intro z hz
      by_cases he : z = x
      · rwa [he]
      · exact (hcol z hz he).le
    · refine ⟨-v, by simpa using hv₀, ?_⟩
      intro z hz
      rw [← neg_one_smul ℝ v, hs_cross_smul_left]
      by_cases he : z = x
      · rw [he]
        have hpos := lt_of_not_ge hs
        linarith only [hpos]
      · rw [hcol z hz he, mul_zero]
  have hcases : ∀ z ∈ S, z = x ∨ z = L ∨ z ∈ rayPts S v 1 := by
    intro z hz
    by_cases he : z = x
    · exact Or.inl he
    obtain ⟨a, ha⟩ := hshape.on_line z hz he
    have ha₀ : a ≠ 0 := by
      intro ha₀
      apply hshape.not_central
      unfold IsCentral
      rw [ha, ha₀, zero_smul, add_zero] at hz
      exact hz
    right
    rcases lt_or_gt_of_ne ha₀ with ht | ht
    · left
      have hm : z ∈ rayPts S v (-1) := by
        unfold rayPts
        exact Finset.mem_filter.mpr ⟨hz, hcol z hz he, by
          rw [ha, hst_dot_axis _ _ hv]
          linarith only [ht]⟩
      rw [hshort, Finset.mem_singleton] at hm
      exact hm
    · exact Or.inr ((hst_pos_ray hv).mpr ⟨hz, a, ht, ha⟩)
  have hother : ∃ z ∈ rayPts S v 1, z ≠ E := by
    by_contra! hnone
    have hsub : S ⊆ ({x} : Finset P) ∪ ({L} ∪ {E}) := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton]
      rcases hcases z hz with he | he | hp
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (hnone z hp))
    have h₁ := Finset.card_union_le ({x} : Finset P) (({L} : Finset P) ∪ {E})
    have h₂ := Finset.card_union_le ({L} : Finset P) ({E} : Finset P)
    simp only [Finset.card_singleton] at h₁ h₂
    have h₃ := Finset.card_le_card hsub
    omega
  have hbound := hst_pos_ray_bound hshape hcases hEP
  have hLdist : dist L (center S) = radius S :=
    (hs_dist_sub _ _ _ hv).trans (abs_of_pos hR)
  have hEdist : dist E (center S) = radius S :=
    (hs_dist_line _ _ _ hv).trans (abs_of_pos hR)
  have hshortOut : ∀ z ∈ rayPts S v (-1), ¬ InSED3 S z := by
    intro z hz hz₃
    rw [hshort, Finset.mem_singleton] at hz
    change dist z (center S) ≤ radius S / 3 at hz₃
    rw [hz, hLdist] at hz₃
    linarith only [hz₃, hR]
  have hposAnchor : ∀ {z}, z ∈ rayPts S v 1 → OnSEC S z → z = E := by
    intro z hz hs
    obtain ⟨_, a, ha, rfl⟩ := (hst_pos_ray hv).mp hz
    change dist (center S + a • v) (center S) = radius S at hs
    rw [hs_dist_line _ _ _ hv, abs_of_pos ha] at hs
    rw [hs]
  have hantiL : antiFoot S L = dL := by
    change antiFoot S L = center S - (radius S / 3) • v
    rw [hLform, hst_anti_axis hv, abs_neg, abs_of_pos hR, mul_neg,
      div_mul_cancel₀ _ hR.ne', neg_smul, sub_eq_add_neg]
  have hantiE : antiFoot S E = dE := by
    change antiFoot S (center S + radius S • v) = center S + (radius S / 3) • v
    rw [hst_anti_axis hv, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  have hxL : x ≠ L := by
    intro he
    apply hshape.mover_off
    rw [he, hLform]
    exact hst_cross_axis _ _ _
  have hLx : 0 < theta S L x ∧ theta S L x < Real.pi := by
    rw [hLform]
    exact hst_theta_off_axis hRn hshape.mover_off
  have hEx : 0 < theta S E x ∧ theta S E x < Real.pi :=
    hst_theta_off_axis hR.ne' hshape.mover_off
  have hLpos (z : P) (hz : z ∈ rayPts S v 1) : theta S L z = Real.pi := by
    obtain ⟨_, a, ha, rfl⟩ := (hst_pos_ray hv).mp hz
    rw [hLform, hst_theta_axis hv hRn ha.ne',
      if_neg (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) ha.le))]
  have hEpos (z : P) (hz : z ∈ rayPts S v 1) : theta S E z = 0 := by
    obtain ⟨_, a, ha, rfl⟩ := (hst_pos_ray hv).mp hz
    change theta S (center S + radius S • v) (center S + a • v) = 0
    rw [hst_theta_axis hv hR.ne' ha.ne', if_pos (mul_pos hR ha)]
  have hEL : theta S E L = Real.pi := by
    rw [hLform]
    change theta S (center S + radius S • v) (center S + (-radius S) • v) = Real.pi
    rw [hst_theta_axis hv hR.ne' hRn,
      if_neg (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hR.le (neg_nonpos.mpr hR.le)))]
  let Best (e : P) : Prop :=
    y ≠ e ∧
    (∀ z ∈ S, z ≠ e → theta S e y ≤ theta S e z) ∧
    (∀ z ∈ S, z ≠ e → theta S e z = theta S e y →
      dist y (center S) ≤ dist z (center S))
  have hbestL : Best L ↔ y = x := by
    change (y ≠ L ∧ _ ∧ _) ↔ y = x
    constructor
    · rintro ⟨hyL, hmin, _⟩
      rcases hcases y hy with he | he | hp
      · exact he
      · exact (hyL he).elim
      · have h := hmin x hshape.mover_mem hxL
        rw [hLpos y hp] at h
        exact (not_le_of_gt hLx.2 h).elim
    · intro he
      subst y
      refine ⟨hxL, ?_, ?_⟩
      · intro z hz hzL
        rcases hcases z hz with rfl | he | hp
        · exact le_rfl
        · exact (hzL he).elim
        · rw [hLpos z hp]
          exact hLx.2.le
      · intro z hz hzL ht
        rcases hcases z hz with rfl | he | hp
        · exact le_rfl
        · exact (hzL he).elim
        · rw [hLpos z hp] at ht
          exact (hLx.2.ne ht.symm).elim
  have hbestE : Best E ↔ ClosestIn S (rayPts S v 1) y ∧ y ≠ E := by
    change (y ≠ E ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨hyE, hmin, htie⟩
      obtain ⟨q, hq, hqE⟩ := hother
      have h := hmin q ((hst_pos_ray hv).mp hq).1 hqE
      rw [hEpos q hq] at h
      have hyP : y ∈ rayPts S v 1 := by
        rcases hcases y hy with he | he | hp
        · rw [he] at h
          exact (not_le_of_gt hEx.1 h).elim
        · rw [he, hEL] at h
          exact (not_le_of_gt Real.pi_pos h).elim
        · exact hp
      refine ⟨⟨hyP, ?_⟩, hyE⟩
      intro z hz
      by_cases hzE : z = E
      · rw [hzE, hEdist]
        exact hbound y hyP
      · exact htie z ((hst_pos_ray hv).mp hz).1 hzE (by rw [hEpos z hz, hEpos y hyP])
    · rintro ⟨hC, hyE⟩
      refine ⟨hyE, ?_, ?_⟩
      · intro z hz _
        rw [hEpos y hC.1]
        rcases hcases z hz with he | he | hp
        · rw [he]
          exact hEx.1.le
        · rw [he, hEL]
          exact Real.pi_pos.le
        · simpa only [hEpos z hp] using (le_refl (0 : ℝ))
      · intro z hz _ ht
        rw [hEpos y hC.1] at ht
        rcases hcases z hz with he | he | hp
        · rw [he] at ht
          exact (hEx.1.ne ht.symm).elim
        · rw [he, hEL] at ht
          exact (Real.pi_pos.ne ht.symm).elim
        · exact hC.2 z hp
  have hclosest_ne (hC : ClosestIn S (rayPts S v 1) y) : y ≠ E := by
    intro he
    obtain ⟨q, hq, hqE⟩ := hother
    have hl := hC.2 q hq
    rw [he, hEdist] at hl
    exact hqE (hposAnchor hq (le_antisymm (hbound q hq) hl))
  let Moves : Set P := {p | (y = x ∧ p = dL) ∨
    ((ClosestIn S (rayPts S v 1) y ∧ ¬ InSED3 S y) ∧ p = dE)}
  have hmove (d : P) (hd : IsPrincipalDir S d) (p : P) :
      p ∈ halfDiskMoves S d y ↔ p ∈ Moves := by
    obtain ⟨hA, σ, hσ, hσL, hσE⟩ := hst_principal_rays hshape hd
    have hB : HalfCaseB S d := ⟨σ, hσ, by rw [hσL]; exact hshortOut⟩
    have hsides (s : ℝ) (hs : s = 1 ∨ s = -1) : s = σ ∨ s = -σ := by
      rcases hσ with rfl | rfl
      · exact hs
      · simpa only [neg_neg] using hs.symm
    unfold halfDiskMoves
    rw [if_neg hA, if_pos hB]
    simp only [Moves, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, hout, e, he, heSEC, hne, hmin, htie, hp⟩
      rcases hsides s hs with hside | hside
      · rw [hside, hσL, hshort, Finset.mem_singleton] at he
        subst e
        exact Or.inl ⟨hbestL.mp ⟨hne, hmin, htie⟩, hp.trans hantiL⟩
      · rw [hside, hσE] at he hout
        have heE := hposAnchor he heSEC
        subst e
        have hC := (hbestE.mp ⟨hne, hmin, htie⟩).1
        exact Or.inr ⟨⟨hC, hout y hC.1⟩, hp.trans hantiE⟩
    · rintro (⟨hyX, hp⟩ | ⟨⟨hC, hy₃⟩, hp⟩)
      · obtain ⟨hne, hmin, htie⟩ := hbestL.mpr hyX
        refine ⟨σ, hσ, ?_, L, ?_, hLdist, hne, hmin, htie, hp.trans hantiL.symm⟩
        · rw [hσL]
          exact hshortOut
        · rw [hσL, hshort]
          exact Finset.mem_singleton_self _
      · obtain ⟨hne, hmin, htie⟩ := hbestE.mpr ⟨hC, hclosest_ne hC⟩
        refine ⟨-σ, ?_, ?_, E, ?_, hEdist, hne, hmin, htie, hp.trans hantiE.symm⟩
        · rcases hσ with rfl | rfl <;> norm_num
        · rw [hσE]
          intro z hz hz₃
          exact hy₃ ((hC.2 z hz).trans hz₃)
        · rw [hσE]
          exact hEP
  have hdest : halfDiskDest S y = Moves := by
    ext p
    simp only [halfDiskDest, Set.mem_setOf_eq]
    constructor
    · rintro ⟨d, hd, hp⟩
      exact (hmove d hd p).mp hp
    · intro hp
      obtain ⟨d, hd⟩ := hhalf
      exact ⟨d, hd, (hmove d hd p).mpr hp⟩
  unfold genDest genStep
  rw [if_neg hnot.1, if_neg hnot.2, if_neg hshape.not_central, if_pos hhalf, hdest]
  unfold orStay
  by_cases hyX : y = x
  · have he : Moves = {dL} := by
      ext p
      simp [Moves, hyX, hshape.mover_inside]
    rw [if_pos hyX, he, if_pos (Set.singleton_nonempty _)]
  · by_cases hC : ClosestIn S (rayPts S v 1) y ∧ ¬ InSED3 S y
    · have he : Moves = {dE} := by
        ext p
        simp only [Moves, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hyx, _⟩ | ⟨_, hp⟩)
          · exact (hyX hyx).elim
          · exact hp
        · intro hp
          exact Or.inr ⟨hC, hp⟩
      rw [if_neg hyX, if_pos hC, he, if_pos (Set.singleton_nonempty _)]
    · have he : Moves = ∅ := by
        ext p
        simp only [Moves, Set.mem_setOf_eq, Set.mem_empty_iff_false, hyX, hC,
          false_and, false_or]
      rw [if_neg hyX, if_neg hC, he, if_neg Set.not_nonempty_empty]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
