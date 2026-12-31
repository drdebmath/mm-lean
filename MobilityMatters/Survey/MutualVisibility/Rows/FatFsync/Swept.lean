module

public import MobilityMatters.Assemble.Plane.Fat
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Fat robots: swept separation of moves away from each other, first hit and corridors

Stub of hub task #925 (split, Contract A approved 21 Dec 2026, shared facts S0a-S0c).  Status:
all three PROVED (plane geometry, no hypothesis beyond the stub's).  Radius-1 discs (`FatConfig`: centres at least 2 apart), boundary sight
`SeesFatBoundary` ([Alsaedi2022Fat] §2 p. 4).

| source | Lean name | status |
|---|---|---|
| #925 contract part 1 (L-away): moves making a non-acute angle with every other start keep start distances along all independently chosen swept points | `sweptPair_of_away` | PROVED |
| #925 contract part 1 (First-hit): the first disc met on the way to a robot is a seen robot | `firstHit_seen` | PROVED |
| #925 contract part 1 (corridor certification): seen centres more than 3 from a path starting at the robot imply every centre more than 2 from it | `corridor_clear` | PROVED |

Proof notes.  `firstHit_seen` takes the least parameter `s₀` of the segment `c i → c j` lying in a
closed disc of another robot `l` (a closed set of parameters); the point lies on `l`'s circle (by the
intermediate value theorem).  If no third disc contains it, the segment from `i`'s circle to it is
the sight segment.  Otherwise (a tie) a third disc `m` touches `l`'s disc at that point, the centre
segment is tangent to both there (`perp_of_sides`), and the end point is moved slightly along `l`'s
circle towards `i` and away from `m`; the other discs keep a positive distance by compactness
(`IsCompact.exists_thickening_subset_open`).  Helpers: `seg_param`, `seg_compact`, `eq_of_norm_add`,
`perp_of_sides`.
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Swept

open MobilityMatters.Plane MobilityMatters.Assemble.Plane

/-- Points of a segment in the plane, by their parameter from the first end. -/
theorem seg_param {a b z : P} :
    z ∈ segment ℝ a b ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, a + s • (b - a) = z := by
  rw [segment_eq_image_lineMap]
  simp only [Set.mem_image, AffineMap.lineMap_apply_module']
  constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by abel⟩

/-- A segment in the plane is compact. -/
theorem seg_compact (a b : P) : IsCompact (segment ℝ a b) := by
  have : segment ℝ a b = (fun s : ℝ => a + s • (b - a)) '' Set.Icc 0 1 := by
    ext z
    rw [seg_param]
    rfl
  rw [this]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

/-- Two vectors, the first of norm one and the second of norm at most one, whose sum has
norm at least two, are equal (two touching unit discs touch at one point only). -/
theorem eq_of_norm_add {a b : P} (ha : ‖a‖ = 1) (hb : ‖b‖ ≤ 1) (hab : 2 ≤ ‖a + b‖) :
    b = a := by
  have hp := parallelogram_law_with_norm ℝ a b
  have hb0 := norm_nonneg b
  have hs : ‖a - b‖ * ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a + b)]
  have : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

/-- A unit vector `w` such that `w ∓ ε v` stays longer than one for all small `ε > 0` is
orthogonal to `v`. -/
theorem perp_of_sides {w v : P} {s₀ : ℝ} (hw1 : ‖w‖ = 1) (hs : 0 < s₀)
    (h : ∀ ε, 0 < ε → ε ≤ s₀ → 1 < ‖w - ε • v‖ ∧ 1 < ‖w + ε • v‖) : inner ℝ w v = 0 := by
  by_contra hg
  set g := inner ℝ w v with hgdef
  have hgabs : 0 < |g| := abs_pos.mpr hg
  have hsq : ∀ ε : ℝ, ‖ε • v‖ ^ 2 = ε ^ 2 * ‖v‖ ^ 2 := by
    intro ε
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hV : 0 < ‖v‖ ^ 2 + 1 := by positivity
  set ε := min s₀ (|g| / (‖v‖ ^ 2 + 1)) with hε
  have hεpos : 0 < ε := lt_min hs (div_pos hgabs hV)
  have hεV : ε * (‖v‖ ^ 2 + 1) ≤ |g| := by
    have := min_le_right s₀ (|g| / (‖v‖ ^ 2 + 1))
    rw [← hε] at this
    calc ε * (‖v‖ ^ 2 + 1) ≤ |g| / (‖v‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1) := by gcongr
      _ = |g| := by field_simp
  obtain ⟨h1, h2⟩ := h ε hεpos (min_le_left _ _)
  have e1 := norm_sub_sq_real w (ε • v)
  have e2 := norm_add_sq_real w (ε • v)
  rw [real_inner_smul_right, hw1, hsq] at e1 e2
  have q1 : 1 < ‖w - ε • v‖ ^ 2 := by nlinarith
  have q2 : 1 < ‖w + ε • v‖ ^ 2 := by nlinarith
  have hεv : ε * ‖v‖ ^ 2 ≤ ε * (‖v‖ ^ 2 + 1) := by nlinarith
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [abs_of_neg hneg] at hεV
    nlinarith
  · rw [abs_of_pos hpos] at hεV
    nlinarith

/-- **(S0a, L-away)** If every robot's displacement makes a non-acute angle with the vector to
every other robot's start, then every pair of independently chosen swept points is at least as
far apart as `r`, a lower bound of the start distances.  A robot with `d i = c i` stands still. -/
theorem sweptPair_of_away {k : ℕ} {c d : Config k} {r : ℝ}
    (hsep : ∀ i j, i ≠ j → r ≤ dist (c i) (c j))
    (haway : ∀ i j, i ≠ j → inner ℝ (d i - c i) (c j - c i) ≤ 0) :
    ∀ i j, i ≠ j → ∀ p ∈ segment ℝ (c i) (d i), ∀ q ∈ segment ℝ (c j) (d j), r ≤ dist p q := by
  intro i j hij p hp q hq
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans dist_nonneg
  obtain ⟨a, ⟨ha0, -⟩, rfl⟩ := seg_param.1 hp
  obtain ⟨b, ⟨hb0, -⟩, rfl⟩ := seg_param.1 hq
  have h1 := haway i j hij
  have h2 := haway j i hij.symm
  have hs := hsep i j hij
  set u := d i - c i
  set w := d j - c j
  set e := c j - c i
  have he : c i - c j = -e := by simp [e]
  rw [he, inner_neg_right] at h2
  have hkey : ‖e‖ ^ 2 ≤ ‖a • u - b • w - e‖ ^ 2 := by
    rw [norm_sub_sq_real (a • u - b • w) e, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_nonneg ha0 (neg_nonneg.2 h1), mul_nonneg hb0 (neg_nonneg.2 h2),
      sq_nonneg ‖a • u - b • w‖]
  have hd : dist (c i + a • u) (c j + b • w) = ‖a • u - b • w - e‖ := by
    rw [dist_eq_norm]
    congr 1
    simp only [e]
    abel
  have hd0 : dist (c i) (c j) = ‖e‖ := by rw [dist_comm, dist_eq_norm]
  rw [hd]
  rw [hd0] at hs
  nlinarith [norm_nonneg (a • u - b • w - e), norm_nonneg e]

/-- **(S0b, First-hit)** In a fat configuration, the segment from robot `i`'s centre to robot
`j`'s centre meets the closed disc of some robot `l ≠ i` that `i` sees (possibly `l = j`). -/
theorem firstHit_seen {k : ℕ} (c : Config k) (hc : FatConfig c) (i j : Fin k) (hij : i ≠ j) :
    ∃ l, l ≠ i ∧ SeesFatBoundary c i l ∧
      (segment ℝ (c i) (c j) ∩ Metric.closedBall (c l) 1).Nonempty := by
  classical
  have hinj := hc.injective
  set v : P := c j - c i with hv
  set L : ℝ → P := fun s => c i + s • v with hLdef
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hLseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, L s ∈ segment ℝ (c i) (c j) :=
    fun s hs => seg_param.2 ⟨s, hs, rfl⟩
  have hLsub : ∀ s t, L s - L t = (s - t) • v := by
    intro s t
    simp only [hLdef]
    module
  have hdistL : ∀ s t, dist (L s) (L t) = |s - t| * ‖v‖ := by
    intro s t
    rw [dist_eq_norm, hLsub, norm_smul, Real.norm_eq_abs]
  have hV : 0 < ‖v‖ := by
    rw [norm_pos_iff, hv, sub_ne_zero]
    exact fun h => hij (hinj h).symm
  set V := ‖v‖ with hVdef
  -- the parameters of the points of the segment in some other closed disc
  set A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {s | ∃ n, n ≠ i ∧ dist (L s) (c n) ≤ 1} with hA
  have hAc : IsClosed A := by
    refine isClosed_Icc.inter ?_
    have : {s | ∃ n, n ≠ i ∧ dist (L s) (c n) ≤ 1} =
        ⋃ n, {s | n ≠ i ∧ dist (L s) (c n) ≤ 1} := by
      ext s
      simp
    rw [this]
    refine isClosed_iUnion_of_finite fun n => ?_
    by_cases hn : n = i
    · simp [hn]
    · simp only [hn, ne_eq, not_false_eq_true, true_and]
      exact isClosed_le (hLc.dist continuous_const) continuous_const
  have hAne : A.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, j, hij.symm, by
    have : L 1 = c j := by simp [hLdef, hv]
    rw [this, dist_self]
    norm_num⟩
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  have hsA := hAc.csInf_mem hAne hAb
  set s₀ := sInf A with hs₀
  have hmin : ∀ s ∈ A, s₀ ≤ s := fun s hs => csInf_le hAb hs
  obtain ⟨⟨hs0, hs1⟩, l, hli, hl1⟩ := hsA
  set x := L s₀ with hx
  have hpre : ∀ s, 0 ≤ s → s < s₀ → ∀ n, n ≠ i → 1 < dist (L s) (c n) := by
    intro s h0 hlt n hn
    by_contra h
    push Not at h
    exact absurd (hmin s ⟨⟨h0, by linarith⟩, n, hn, h⟩) (not_le.2 hlt)
  have hil : 2 ≤ dist (c i) (c l) := hc i l (Ne.symm hli)
  have hL0 : L 0 = c i := by simp [hLdef]
  -- the first hit point lies on the circle of robot `l`
  have hxl : dist x (c l) = 1 := by
    have hcont : ContinuousOn (fun s => dist (L s) (c l)) (Set.Icc 0 s₀) :=
      (hLc.dist continuous_const).continuousOn
    have hmem : (1 : ℝ) ∈ Set.Icc (dist (L s₀) (c l)) (dist (L 0) (c l)) :=
      ⟨hl1, by rw [hL0]; linarith⟩
    obtain ⟨s', ⟨hs'0, hs'1⟩, hs'⟩ := intermediate_value_Icc' hs0 hcont hmem
    have : s₀ ≤ s' := hmin s' ⟨⟨hs'0, by linarith⟩, l, hli, hs'.le⟩
    have : s' = s₀ := le_antisymm hs'1 this
    rw [hx, ← this]
    exact hs'
  have hix : dist (c i) x = s₀ * V := by
    rw [← hL0, hdistL, zero_sub, abs_neg, abs_of_nonneg hs0]
  have hix1 : 1 ≤ s₀ * V := by
    have := dist_triangle (c i) x (c l)
    linarith
  set a₀ := V⁻¹ with ha₀
  have ha₀V : a₀ * V = 1 := inv_mul_cancel₀ hV.ne'
  have ha₀pos : 0 < a₀ := inv_pos.mpr hV
  have ha₀s : a₀ ≤ s₀ := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h hV
    linarith
  set p := L a₀ with hp
  have hpS : p ∈ Metric.sphere (c i) 1 := by
    rw [Metric.mem_sphere, ← hL0, hdistL, sub_zero, abs_of_pos ha₀pos, ha₀V]
  have hxS : x ∈ Metric.sphere (c l) 1 := Metric.mem_sphere.mpr hxl
  have hxseg : x ∈ segment ℝ (c i) (c j) := hLseg s₀ ⟨hs0, hs1⟩
  have hhit : (segment ℝ (c i) (c j) ∩ Metric.closedBall (c l) 1).Nonempty :=
    ⟨x, hxseg, Metric.mem_closedBall.mpr hl1⟩
  -- points of the boundary segment from `p` to `x`
  have hpx : ∀ z ∈ segment ℝ p x, ∃ s, a₀ ≤ s ∧ s ≤ s₀ ∧ z = L s := by
    intro z hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := seg_param.1 hz
    have h1 := mul_nonneg ht0 (sub_nonneg.2 ha₀s)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 ha₀s) ht1
    refine ⟨a₀ + t * (s₀ - a₀), by linarith, by linarith, ?_⟩
    simp only [hp, hx, hLdef]
    module
  -- a third closed disc containing `x` is opposite to `l`'s disc
  have htan : ∀ n, n ≠ l → dist x (c n) ≤ 1 → x - c n = c l - x := by
    intro n hnl hn
    refine eq_of_norm_add ?_ ?_ ?_
    · rw [← dist_eq_norm, dist_comm]; exact hxl
    · rw [← dist_eq_norm]; exact hn
    · rw [show c l - x + (x - c n) = c l - c n by abel, ← dist_eq_norm]
      exact hc l n (Ne.symm hnl)
  by_cases htie : ∃ m, m ≠ i ∧ m ≠ l ∧ dist x (c m) ≤ 1
  swap
  · -- no tie: the segment from `p` to the first hit point
    push Not at htie
    refine ⟨l, hli, ⟨p, hpS, x, hxS, fun n hni hnl => ?_⟩, hhit⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨s, hs1, hs2, rfl⟩ := hpx z hz.1
    have hzn := Metric.mem_closedBall.mp hz.2
    rcases hs2.lt_or_eq with hlt | heq
    · exact absurd hzn (not_le.2 (hpre s (by linarith) hlt n hni))
    · subst heq
      exact absurd hzn (not_le.2 (htie n hni hnl))
  -- tie: two touching discs `l`, `m` at the first hit point
  obtain ⟨m, hmi, hml, hxm⟩ := htie
  set w : P := c l - x with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, ← dist_eq_norm, dist_comm]; exact hxl
  have hcm : c m = x - w := by
    have := htan m hml hxm
    rw [← this]
    abel
  have hcl : c l = x + w := by rw [hw]; abel
  have hs₀pos : 0 < s₀ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hV.le
    linarith
  -- the segment is tangent to both discs at `x`
  have hback : ∀ ε, 0 < ε → ε ≤ s₀ → L (s₀ - ε) = x - ε • v := by
    intro ε _ _
    simp only [hx, hLdef]
    module
  have hnormsq : ∀ α β : ℝ, ‖α • w + β • v‖ ^ 2 = α ^ 2 + 2 * (α * β) * inner ℝ w v
      + β ^ 2 * V ^ 2 := by
    intro α β
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hw1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hperp : inner ℝ w v = 0 := by
    refine perp_of_sides hw1 hs₀pos fun ε hε0 hεs => ?_
    have hpt := hback ε hε0 hεs
    have h1 := hpre (s₀ - ε) (by linarith) (by linarith) m hmi
    have h2 := hpre (s₀ - ε) (by linarith) (by linarith) l hli
    rw [hpt, dist_eq_norm, hcm, show x - ε • v - (x - w) = w - ε • v by abel] at h1
    rw [hpt, dist_eq_norm, hcl, show x - ε • v - (x + w) = -(w + ε • v) by abel,
      norm_neg] at h2
    exact ⟨h1, h2⟩
  -- `x` is strictly beyond `p`
  have hpx_lt : a₀ < s₀ := by
    have hcli : c l - c i = s₀ • v + w := by
      rw [hcl, hx]
      simp only [hLdef]
      abel
    have h4 : 4 ≤ ‖c l - c i‖ ^ 2 := by
      rw [← dist_eq_norm, dist_comm]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hil 2
    rw [hcli, show s₀ • v + w = (1 : ℝ) • w + s₀ • v by module, hnormsq, hperp] at h4
    by_contra h
    push Not at h
    have h5 : s₀ * V ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h hV.le
      linarith
    have h6 : (s₀ * V) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hs0 hV.le) h5
    have h7 : (s₀ * V) ^ 2 = s₀ ^ 2 * V ^ 2 := mul_pow _ _ _
    linarith
  -- room around the boundary segment from `p` to `x`
  set U : Set P := {y | ∀ n, n ≠ i → n ≠ l → n ≠ m → 1 < dist y (c n)} with hU
  have hUo : IsOpen U := by
    have : U = ⋂ n, {y : P | n ≠ i → n ≠ l → n ≠ m → 1 < dist y (c n)} := by
      ext y
      simp [hU]
    rw [this]
    refine isOpen_iInter_of_finite fun n => ?_
    by_cases hn : n ≠ i ∧ n ≠ l ∧ n ≠ m
    · simp only [hn.1, hn.2.1, hn.2.2, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (continuous_id.dist continuous_const)
    · have : {y : P | n ≠ i → n ≠ l → n ≠ m → 1 < dist y (c n)} = Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h1 h2 h3
        exact absurd ⟨h1, h2, h3⟩ hn
      rw [this]
      exact isOpen_univ
  have hsub : segment ℝ p x ⊆ U := by
    intro z hz n hni hnl hnm
    obtain ⟨s, hs1, hs2, rfl⟩ := hpx z hz
    rcases hs2.lt_or_eq with hlt | heq
    · exact hpre s (by linarith) hlt n hni
    · subst heq
      by_contra h
      push Not at h
      have h1 := htan n hnl h
      have : c n = c m := by
        have h2 := htan m hml hxm
        rw [← h2] at h1
        exact sub_right_injective h1
      exact hnm (hinj this)
  obtain ⟨δ, hδ, hthick⟩ := (seg_compact p x).exists_thickening_subset_open hUo hsub
  -- the perturbed end point on `l`'s circle
  set t : ℝ := δ / 4 with ht
  have htpos : 0 < t := by positivity
  set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2) with ha
  set b : ℝ := 2 * t / ((1 + t ^ 2) * V) with hb
  have hbpos : 0 < b := by positivity
  have ha1 : a < 1 := by
    rw [ha, div_lt_one (by positivity)]
    have := pow_pos htpos 2
    linarith
  set q : P := x + (1 - a) • w - b • v with hq
  have hqS : q ∈ Metric.sphere (c l) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, hcl,
      show q - (x + w) = (-a) • w + (-b) • v by rw [hq]; module]
    have := hnormsq (-a) (-b)
    rw [hperp] at this
    have h1 : (-a) ^ 2 + 2 * (-a * -b) * 0 + (-b) ^ 2 * V ^ 2 = 1 := by
      rw [ha, hb]
      field_simp
      ring
    rw [h1] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)
  have hqx : dist q x < δ := by
    rw [dist_eq_norm, show q - x = (1 - a) • w + (-b) • v by rw [hq]; module]
    have := hnormsq (1 - a) (-b)
    rw [hperp] at this
    have h1 : (1 - a) ^ 2 + 2 * ((1 - a) * -b) * 0 + (-b) ^ 2 * V ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) := by
      rw [ha, hb]
      field_simp
      ring
    rw [h1] at this
    have h2 : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
      div_le_self (by positivity) (by have := sq_nonneg t; linarith)
    have h3 : 4 * t ^ 2 < δ ^ 2 := by
      have := pow_pos hδ 2
      rw [ht]
      ring_nf
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).1 (by rw [this]; linarith)
  refine ⟨l, hli, ⟨p, hpS, q, hqS, fun n hni hnl => ?_⟩, hhit⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have hzn := Metric.mem_closedBall.mp hz.2
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hzq⟩ := seg_param.1 hz.1
  by_cases hnm : n = m
  · subst hnm
    set β := (1 - τ) * (s₀ - a₀) + τ * b with hβ
    have hβpos : 0 < β := by
      have h0 := mul_nonneg hτ0 hbpos.le
      rcases hτ1.lt_or_eq with h | h
      · have := mul_pos (sub_pos.2 h) (sub_pos.2 hpx_lt)
        linarith
      · rw [hβ, h]
        linarith
    have hz' : z - c n = (1 + τ * (1 - a)) • w + (-β) • v := by
      rw [← hzq, hcm, hq, hp, hx]
      simp only [hLdef, hβ]
      module
    rw [dist_eq_norm, hz'] at hzn
    have := hnormsq (1 + τ * (1 - a)) (-β)
    rw [hperp, mul_zero, add_zero] at this
    have h1 : 1 ≤ (1 + τ * (1 - a)) ^ 2 := by
      have := mul_nonneg hτ0 (sub_nonneg.2 ha1.le)
      exact one_le_pow₀ (by linarith)
    have h2 : 0 < (-β) ^ 2 * V ^ 2 := mul_pos (by rw [neg_sq]; exact pow_pos hβpos 2) (pow_pos hV 2)
    have h3 := pow_le_one₀ (n := 2) (norm_nonneg _) hzn
    linarith
  · have hzU : z ∈ U := by
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨p + τ • (x - p), seg_param.2 ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩, ?_⟩
      rw [← hzq, dist_eq_norm, show p + τ • (q - p) - (p + τ • (x - p)) = τ • (q - x) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0, ← dist_eq_norm]
      calc τ * dist q x ≤ 1 * dist q x := mul_le_mul_of_nonneg_right hτ1 dist_nonneg
        _ < δ := by rw [one_mul]; exact hqx
    exact absurd hzn (not_le.2 (hzU n hni hnl hnm))

/-- **(S0c, corridor certification)** If every robot seen by `i` has its centre more than 3 from a
path segment starting at `i`'s centre, then every other robot has its centre more than 2 from it. -/
theorem corridor_clear {k : ℕ} (c : Config k) (hc : FatConfig c) (i : Fin k) (y : P)
    (hvis : ∀ l, l ≠ i → SeesFatBoundary c i l → 3 < Metric.infDist (c l) (segment ℝ (c i) y)) :
    ∀ l, l ≠ i → 2 < Metric.infDist (c l) (segment ℝ (c i) y) := by
  intro l hl
  by_contra h
  push Not at h
  obtain ⟨z, hz, hzd⟩ := (seg_compact (c i) y).exists_infDist_eq_dist
    ⟨c i, left_mem_segment ℝ _ _⟩ (c l)
  obtain ⟨l', hl'i, hsee, u, hu, hu1⟩ := firstHit_seen c hc i l (Ne.symm hl)
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := seg_param.1 hu
  have hz' : c i + t • (z - c i) ∈ segment ℝ (c i) y :=
    (convex_segment (c i) y).segment_subset (left_mem_segment ℝ _ _) hz
      (seg_param.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have hd : dist (c i + t • (c l - c i)) (c i + t • (z - c i)) ≤ 2 := by
    rw [dist_eq_norm, show c i + t • (c l - c i) - (c i + t • (z - c i)) = t • (c l - z) by
      module, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm]
    calc t * dist (c l) z ≤ 1 * dist (c l) z := mul_le_mul_of_nonneg_right ht1 dist_nonneg
      _ ≤ 2 := by rw [one_mul, ← hzd]; exact h
  have h3 := Metric.infDist_le_dist_of_mem hz' (x := c l')
  have h4 := dist_triangle (c l') (c i + t • (c l - c i)) (c i + t • (z - c i))
  have h5 := Metric.mem_closedBall.mp hu1
  rw [dist_comm] at h5
  linarith [hvis l' hl'i hsee]

end MobilityMatters.Survey.MutualVisibility.FatFsync.Swept
