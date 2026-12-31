module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoUnknown
public import MobilityMatters.Survey.SegmentSearch.DiskEvacuationUpper
public import MobilityMatters.Survey.SegmentSearch.Lemmas.ShorelineTwoLower
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Two robots, unknown distance: the three-circle lower bound `√3 + π/6 + √17/4` (task #6824)

[Kranakis2026Segment] Theorem 3.2 (p. 10): even if the two robots know that the target lies on one of
the circles of radii `1/8`, `1/4` and `1` about their start `O`, no pair of paths of speed at most one
has all its ratios (first detection time over distance) below `√3 + π/6 + √17/4 = C₀ + δ₀`, with
`C₀ = 1 + √3 + π/6` and `δ₀ = √17/4 - 1`.

**The row is conditional.** Page 10 of the source says that the bound needs only the four-point lemma
(Lemma 3.4) and the narrow-strip lemma (Lemma 3.7). Inequality (43) in the proof of Lemma 3.7 also uses
the known-radius lower bound, whose lower half rests on Theorem 2.4 (p. 6), cited without proof from
[Dobrev2020Shoreline] Theorem 3 (p. 89). That theorem is the explicit hypothesis `ShorelineTwoLower`
(`Lemmas/ShorelineTwoLower.lean`), used once, in `first_contact_le`.

Proof. Suppose all ratios are below `C = √3 + π/6 + √17/4 - ε`. Let `τ` be the first time a robot
reaches the unit circle, at the point `u`.
* (43) Both robots go straight to their positions of time `τ` in time one and then follow their paths
  (`compressedTraj`). A unit target is seen only from time `τ` on, so the new pair sees each one by time
  `1 + C - τ`, and one of its robots has then touched the tangent line there (Lemma 2.5).
  So `C₀ ≤ 1 + C - τ`, that is `τ ≤ √17/4 - ε`.
* (44) Until `τ` the first robot stays within `√(τ² - 1)/2 < 1/8` of the line through `O` and `u`, by
  reflection in that line.
* The targets `±v/8`, `±v/4` with `v ⊥ u` are seen by time `C/4 < 1 ≤ τ`, so the other robot alone
  reaches those four levels along `v`, each before `4` times its distance, against Lemma 3.4.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Segment] Thm 2.4 (p. 6) = [Dobrev2020Shoreline] Thm 3 (p. 89) | `ShorelineTwoLower` | STATED ONLY (the hypothesis) |
| Lemma 2.5, for two robots | `exists_inner_ge_of_seenAt` with `exists_hit` | PROVED (private) |
| Lemma 3.4, four points on a line | `four_point_line_search` | PROVED |
| the compressed pair (27) | `compressedTraj` | DEFINED |
| Lemma 3.7, (43) | `first_contact_le` | PROVED (CONDITIONAL: [Dobrev2020Shoreline] Theorem 3, p. 89) |
| Lemma 3.7, (44) | `narrow_strip` | PROVED |
| Thm 3.2 (p. 10), row `obligation_lb_Kranakis2026Segment_two_unknown_0_at_model` | `Claims.segment_search.obligation_lb_Kranakis2026Segment_two_unknown_0_of_shoreline` | PROVED (CONDITIONAL: [Dobrev2020Shoreline] Theorem 3, p. 89) |
-/

namespace MobilityMatters.Assemble.SegmentSearch
open Set
open scoped RealInnerProductSpace

/-- A continuous function that starts at `0` takes every value between `0` and its value at `t`. -/
private theorem exists_hit {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {t z : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ uIcc 0 (f t)) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ f s = z := by
  have h := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn
  rw [h0] at h
  obtain ⟨s, hs, hfs⟩ := h hz
  rw [uIcc_of_le ht] at hs
  exact ⟨s, hs.1, hs.2, hfs⟩

private theorem norm_pos_le' (p : Traj) {t : ℝ} (ht : 0 ≤ t) : ‖p.pos t‖ ≤ t := by
  simpa [p.start, dist_zero_right, Real.dist_eq, abs_of_nonneg ht] using p.lip.dist_le_mul t 0

/-- With two robots, a seen target lies on the segment between them, in either order. -/
private theorem seenAt_pair {T : Team 2} {x : P} {t : ℝ} (h : seenAt .all T x t) {i j : Fin 2}
    (hij : i ≠ j) : ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) • (T i).pos t + s • (T j).pos t := by
  obtain ⟨k, l, ⟨hkl, _⟩, s, hs, hx⟩ := h
  have hc : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s, hs, hx⟩
  · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [hx, sub_sub_cancel, add_comm]⟩

/-- Lemma 2.5 for two robots: when a unit target `u` is seen, a robot is on or beyond the tangent
line at `u`. -/
private theorem exists_inner_ge_of_seenAt {T : Team 2} {u : P} (hu : ‖u‖ = 1) {t : ℝ}
    (h : seenAt .all T u t) : ∃ i, 1 ≤ ⟪u, (T i).pos t⟫ := by
  obtain ⟨s, hs, hx⟩ := seenAt_pair h (i := 0) (j := 1) (by decide)
  by_contra! hlt
  have h1 : ⟪u, u⟫ = (1 - s) * ⟪u, (T 0).pos t⟫ + s * ⟪u, (T 1).pos t⟫ := by
    have := congrArg (fun w => ⟪u, w⟫) hx
    simpa only [inner_add_right, real_inner_smul_right] using this
  rw [real_inner_self_eq_norm_sq, hu] at h1
  have h0 := hlt 0
  have h2 := hlt 1
  rcases hs.1.eq_or_lt with h3 | h3
  · rw [← h3] at h1; linarith
  · nlinarith [mul_pos h3 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h0).le]

/-- [Kranakis2026Segment] Lemma 3.4: a robot of speed one on a line that starts at `0` reaches one of
the levels `±r`, `±2r` no earlier than `4` times its distance, if at all. -/
theorem four_point_line_search {y : ℝ → ℝ} (hy : LipschitzWith 1 y) (h0 : y 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ({-(2 * r), -r, r, 2 * r} : Set ℝ), ∀ t, 0 ≤ t → y t = z → 4 * |z| ≤ t := by
  by_contra! h
  have L : ∀ s t, |y s - y t| ≤ |s - t| := fun s t => by
    simpa [Real.dist_eq] using hy.dist_le_mul s t
  obtain ⟨a, ha, ya, ta⟩ := h (-(2 * r)) (by simp)
  obtain ⟨b, hb, yb, tb⟩ := h (-r) (by simp)
  obtain ⟨c, hc, yc, tc⟩ := h r (by simp)
  obtain ⟨e, he, ye, te⟩ := h (2 * r) (by simp)
  rw [abs_neg, abs_of_pos (by positivity)] at ta
  rw [abs_neg, abs_of_pos hr] at tb
  rw [abs_of_pos hr] at tc
  rw [abs_of_pos (by positivity)] at te
  have key : ∀ s t, s ≤ t → y s - y t ≤ t - s ∧ y t - y s ≤ t - s := fun s t hst => by
    have := L s t
    rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 hst)] at this
    exact ⟨(le_abs_self _).trans this, by linarith [neg_abs_le (y s - y t)]⟩
  have a0 := key 0 a ha; have b0 := key 0 b hb
  have c0 := key 0 c hc; have e0 := key 0 e he
  rw [h0] at a0 b0 c0 e0
  rcases le_total a e with hae | hae
  · have := key a e hae
    rcases le_total c a with hca | hca
    · have := key c a hca; linarith
    · have := key a c hca; linarith
  · have := key e a hae
    rcases le_total b e with hbe | hbe
    · have := key b e hbe; linarith
    · have := key e b hbe; linarith

/-- [Kranakis2026Segment] (27): go straight to the position of time `τ` in time one, then follow
the path `a` from there. -/
noncomputable def compressedTraj (a : Traj) (τ : ℝ) (h : ‖a.pos τ‖ ≤ 1) : Traj where
  pos t := if t ≤ 1 then t • a.pos τ else a.pos (t + (τ - 1))
  start := by simp
  lip := by
    refine lip_glue (g := fun t => t • a.pos τ) (h := fun t => a.pos (t + (τ - 1))) ?_ ?_ (by simp)
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_one, one_mul, Real.dist_eq,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) h
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      simpa using a.lip.dist_le_mul (s + (τ - 1)) (t + (τ - 1))

private theorem compressedTraj_pos (a : Traj) {τ : ℝ} (h : ‖a.pos τ‖ ≤ 1) {s : ℝ} (hs : τ ≤ s) :
    (compressedTraj a τ h).pos (1 + s - τ) = a.pos s := by
  change (if 1 + s - τ ≤ 1 then (1 + s - τ) • a.pos τ else a.pos (1 + s - τ + (τ - 1))) = a.pos s
  split_ifs with h1
  · have : s = τ := by linarith
    subst this
    simp
  · congr 1; ring

private theorem continuous_inner_pos (u : P) (a : Traj) : Continuous fun t => ⟪u, a.pos t⟫ :=
  continuous_const.inner a.lip.continuous

/-- [Kranakis2026Segment] Lemma 3.7, (43), from Theorem 2.4: if every unit target is seen by time `C`,
then the first time `τ` at which a robot reaches the unit circle is at most
`1 + C - (1 + √3 + π/6)`. -/
theorem first_contact_le (h : ShorelineTwoLower) (T : Team 2) {C τ : ℝ} (hτ : 0 ≤ τ)
    (hdisc : ∀ x : P, ‖x‖ = 1 → ∃ t, 0 ≤ t ∧ t ≤ C ∧ seenAt .all T x t)
    (hbefore : ∀ i, ∀ t, 0 ≤ t → t < τ → ‖(T i).pos t‖ < 1)
    (hi : ∃ i, ‖(T i).pos τ‖ = 1) :
    1 ≤ τ ∧ τ ≤ 1 + C - (1 + Real.sqrt 3 + Real.pi / 6) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hi
    exact hi ▸ norm_pos_le' (T i) hτ
  have hle : ∀ i, ‖(T i).pos τ‖ ≤ 1 := by
    intro i
    by_contra! hgt
    obtain ⟨s, hs0, hs, hs1⟩ := exists_hit (f := fun t => ‖(T i).pos t‖) (z := 1)
      (T i).lip.continuous.norm (by simp [(T i).start]) hτ
      (by rw [uIcc_of_le (norm_nonneg _)]; exact ⟨zero_le_one, hgt.le⟩)
    rcases hs.lt_or_eq with h1 | h1
    · exact absurd hs1 (hbefore i s hs0 h1).ne
    · subst h1; exact hgt.ne' hs1
  suffices H : 1 + Real.sqrt 3 + Real.pi / 6 ≤ 1 + C - τ by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu, hline⟩ := h 1 one_pos (compressedTraj (T 0) τ (hle 0))
    (compressedTraj (T 1) τ (hle 1)) ε hε
  obtain ⟨s, hs0, hsC, hseen⟩ := hdisc u hu
  obtain ⟨i, hge⟩ := exists_inner_ge_of_seenAt hu hseen
  have hτs : τ ≤ s := by
    by_contra! hlt
    have h1 := hbefore i s hs0 hlt
    have h2 := real_inner_le_norm u ((T i).pos s)
    rw [hu, one_mul] at h2
    linarith
  obtain ⟨t, ht0, ht, hft⟩ := exists_hit (z := 1) (t := 1 + s - τ)
    (continuous_inner_pos u (compressedTraj (T i) τ (hle i)))
    (by rw [Traj.start, inner_zero_right]) (by linarith)
    (by
      rw [compressedTraj_pos (T i) (hle i) hτs, uIcc_of_le (zero_le_one.trans hge)]
      exact ⟨zero_le_one, hge⟩)
  have h3 := hline t ht0 (by
    fin_cases i
    · exact Or.inl hft
    · exact Or.inr hft)
  rw [div_one] at h3
  linarith

/-- [Kranakis2026Segment] Lemma 3.7, (44): a robot that is at a unit point `u` at time `τ` stays until
then within `√(τ² - 1)/2` of the line through the origin and `u`. -/
theorem narrow_strip (a : Traj) {τ : ℝ} (hu : ‖a.pos τ‖ = 1) {v : P} (hv : ‖v‖ = 1)
    (huv : ⟪v, a.pos τ⟫ = 0) {t : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) :
    |⟪v, a.pos t⟫| ≤ Real.sqrt (τ ^ 2 - 1) / 2 := by
  have h1 := norm_pos_le' a ht
  have h2 : ‖a.pos τ - a.pos t‖ ≤ τ - t := by
    have := a.lip.dist_le_mul τ t
    rwa [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htτ)]
      at this
  generalize hp : a.pos t = p at *
  generalize a.pos τ = u at *
  set y := ⟪v, p⟫ with hy
  have h3 : ‖(u - p) + (2 * y) • v‖ = ‖u - p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_smul_right,
      norm_smul, hv, real_inner_comm, inner_sub_right, huv, ← hy, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h4 : ‖u + (2 * y) • v‖ ^ 2 = 1 + (2 * y) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hv, real_inner_comm, huv, hu,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h5 : ‖u + (2 * y) • v‖ ≤ τ := by
    have h6 : u + (2 * y) • v = p + ((u - p) + (2 * y) • v) := by abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [h3]; linarith
  have h7 : ‖u + (2 * y) • v‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h8 : |2 * y| ≤ Real.sqrt (τ ^ 2 - 1) := Real.abs_le_sqrt (by linarith)
  rw [abs_mul, abs_two] at h8
  linarith

/-- A robot reaches the unit circle for the first time, if some unit target is seen. -/
private theorem exists_first_contact (T : Team 2) {x : P} (hx : ‖x‖ = 1) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h : seenAt .all T x t₀) :
    ∃ τ, 0 ≤ τ ∧ (∀ i, ∀ t, 0 ≤ t → t < τ → ‖(T i).pos t‖ < 1) ∧ ∃ i, ‖(T i).pos τ‖ = 1 := by
  let S : Set ℝ := {t | 0 ≤ t ∧ ∃ i, 1 ≤ ‖(T i).pos t‖}
  have hS : S = Ici 0 ∩ ⋃ i, {t | 1 ≤ ‖(T i).pos t‖} := by ext t; simp [S]
  have hcl : IsClosed S := by
    rw [hS]
    exact isClosed_Ici.inter (isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (T i).lip.continuous.norm)
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_inner_ge_of_seenAt hx h
    have h2 := real_inner_le_norm x ((T i).pos t₀)
    rw [hx, one_mul] at h2
    exact ⟨t₀, ht₀, i, hi.trans h2⟩
  have hb : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  obtain ⟨h0, i, hi⟩ := hcl.csInf_mem hne hb
  refine ⟨sInf S, h0, fun j t ht hlt => ?_, i, ?_⟩
  · by_contra! hge
    exact absurd (csInf_le hb ⟨ht, j, hge⟩) (not_le.2 hlt)
  · obtain ⟨s, hs0, hs, hs1⟩ := exists_hit (f := fun t => ‖(T i).pos t‖) (z := 1)
      (T i).lip.continuous.norm (by simp [(T i).start]) h0
      (by rw [uIcc_of_le (norm_nonneg _)]; exact ⟨zero_le_one, hi⟩)
    have : s = sInf S := le_antisymm hs (csInf_le hb ⟨hs0, i, hs1.ge⟩)
    rw [← this]; exact hs1

/-- A value between `p` and `q` that is larger in absolute value than `p` lies between `0` and `q`. -/
private theorem mem_uIcc_of_small {p q s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hp : |p| < |z|)
    (hz : z = (1 - s) * p + s * q) : z ∈ uIcc 0 q := by
  obtain ⟨hs0, hs1⟩ := hs
  rw [mem_uIcc]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at hp
    have hp' := (abs_lt.1 hp).2
    refine Or.inl ⟨h, ?_⟩
    by_contra! hq
    rcases hs0.eq_or_lt with h3 | h3
    · rw [← h3] at hz; linarith
    · nlinarith [mul_pos h3 (sub_pos.2 hq), mul_nonneg (sub_nonneg.2 hs1) (sub_pos.2 hp').le]
  · rw [abs_of_nonpos h] at hp
    have hp' := (abs_lt.1 hp).1
    refine Or.inr ⟨?_, h⟩
    by_contra! hq
    rcases hs0.eq_or_lt with h3 | h3
    · rw [← h3] at hz; linarith
    · nlinarith [mul_pos h3 (sub_pos.2 hq),
        mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ p - z by linarith)]

private theorem exists_unit_perp {u : P} (hu : ‖u‖ = 1) : ∃ v : P, ‖v‖ = 1 ∧ ⟪v, u⟫ = 0 := by
  refine ⟨pt (-(u 1)) (u 0), ?_, ?_⟩
  · rw [eq_pt u, norm_pt] at hu
    rw [norm_pt, neg_sq, add_comm]; exact hu
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring

/-- The core of Theorem 3.2: with `C < 4` and `τ < √17/4` the four targets `±v/8`, `±v/4` cannot all
be seen by time `C` times their distance. -/
private theorem no_fast_pair (T : Team 2) {C τ : ℝ} (hC : C < 4) (h1τ : 1 ≤ τ)
    (hτ : τ < Real.sqrt 17 / 4) {i : Fin 2} (hi : ‖(T i).pos τ‖ = 1)
    (hdisc : ∀ x : P, ‖x‖ = 1 / 8 ∨ ‖x‖ = 1 / 4 → ∃ t, 0 ≤ t ∧ t ≤ C * ‖x‖ ∧ seenAt .all T x t) :
    False := by
  obtain ⟨v, hv, hvu⟩ := exists_unit_perp hi
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by omega⟩
  have hstrip : Real.sqrt (τ ^ 2 - 1) / 2 < 1 / 8 := by
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have : Real.sqrt (τ ^ 2 - 1) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    linarith
  have hlip : LipschitzWith 1 fun t => ⟪v, (T j).pos t⟫ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, one_mul, ← dist_eq_norm]
    exact (T j).lip.dist_le_mul s t
  obtain ⟨z, hz, hslow⟩ := four_point_line_search hlip
    (by rw [Traj.start, inner_zero_right]) (r := 1 / 8) (by norm_num)
  have hzabs : |z| = 1 / 8 ∨ |z| = 1 / 4 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · right; norm_num [abs_of_pos]
    · left; norm_num [abs_of_pos]
    · left; norm_num [abs_of_pos]
    · right; norm_num [abs_of_pos]
  have hnorm : ‖z • v‖ = |z| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
  obtain ⟨t, ht0, htC, hseen⟩ := hdisc (z • v) (by rwa [hnorm])
  rw [hnorm] at htC
  have hzpos : 1 / 8 ≤ |z| ∧ |z| ≤ 1 / 4 := by rcases hzabs with h | h <;> rw [h] <;> norm_num
  have ht4 : t < 4 * |z| := htC.trans_lt (mul_lt_mul_of_pos_right hC (by linarith))
  obtain ⟨s, hs, hx⟩ := seenAt_pair hseen hij
  have hzv : z = (1 - s) * ⟪v, (T i).pos t⟫ + s * ⟪v, (T j).pos t⟫ := by
    have := congrArg (fun w => ⟪v, w⟫) hx
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow,
      mul_one] using this
  have hsmall : |⟪v, (T i).pos t⟫| < |z| :=
    ((narrow_strip (T i) hi hv hvu ht0 (by linarith)).trans_lt hstrip).trans_le hzpos.1
  obtain ⟨t', ht0', ht', hhit⟩ := exists_hit hlip.continuous
    (by rw [Traj.start, inner_zero_right]) ht0 (mem_uIcc_of_small hs hsmall hzv)
  linarith [hslow t' ht0' hhit]

end MobilityMatters.Assemble.SegmentSearch

namespace Claims.segment_search
open MobilityMatters.Assemble.SegmentSearch

/-- PROVED (CONDITIONAL: [Dobrev2020Shoreline] Theorem 3, p. 89). [Kranakis2026Segment] Theorem 3.2
(p. 10): on the circles of radii `1/8`, `1/4` and `1` no two robots have all ratios below
`√3 + π/6 + √17/4`. -/
theorem obligation_lb_Kranakis2026Segment_two_unknown_0_of_shoreline (h : ShorelineTwoLower) :
    obligation_lb_Kranakis2026Segment_two_unknown_0_at_model := by
  intro T hsol ε hε
  by_contra! hlt
  set C := Real.sqrt 3 + Real.pi / 6 + Real.sqrt 17 / 4 - ε with hC
  have hdisc : ∀ x : P, ThreeCircles x → ∃ t, 0 ≤ t ∧ t ≤ C * ‖x‖ ∧ seenAt .all T x t := by
    intro x hx
    have hmem := (detTime_isLeast (hsol ⟨x, hx⟩)).1
    have hc : detTime .all T x / ‖x‖ < C := hlt ⟨x, hx⟩
    rw [div_lt_iff₀ (norm_pos_iff.2 hx.ne_zero)] at hc
    exact ⟨_, hmem.1, hc.le, hmem.2⟩
  have hunit : ∀ x : P, ‖x‖ = 1 → ∃ t, 0 ≤ t ∧ t ≤ C ∧ seenAt .all T x t := by
    intro x hx
    simpa only [hx, mul_one] using hdisc x (Or.inr (Or.inr hx))
  have hx₀ : ‖pt 1 0‖ = 1 := by rw [norm_pt]; norm_num
  obtain ⟨t₀, ht₀, _, hseen⟩ := hunit _ hx₀
  obtain ⟨τ, hτ0, hbefore, i, hi⟩ := exists_first_contact T hx₀ ht₀ hseen
  obtain ⟨h1τ, hτ⟩ := first_contact_le h T hτ0 hunit hbefore ⟨i, hi⟩
  have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h17 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := Real.pi_lt_d2
  exact no_fast_pair T (C := C) (by linarith) h1τ (by linarith) hi
    fun x hx => hdisc x (hx.imp_right Or.inl)

end Claims.segment_search
