module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules

@[expose] public section

/-!
# Existence of an eligible shift from the finite local view

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1ShiftExist | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- The planar determinant. -/
def p1seDet (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Two planar vectors with equal coordinates `0` and `1` are equal. -/
theorem p1se_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The planar determinant is antisymmetric: `det u v = -det v u`. -/
theorem p1seDet_antisymm (u v : P) : p1seDet u v = -p1seDet v u := by
  simp only [p1seDet]; ring

/-- The planar determinant is additive in its first argument. -/
theorem p1seDet_add_left (u u' v : P) :
    p1seDet (u + u') v = p1seDet u v + p1seDet u' v := by
  simp only [p1seDet, PiLp.add_apply]; ring

/-- Scalars factor out of the first argument of the planar determinant. -/
theorem p1seDet_smul_left (c : ℝ) (u v : P) : p1seDet (c • u) v = c * p1seDet u v := by
  simp only [p1seDet, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalars factor out of the second argument of the planar determinant. -/
theorem p1seDet_smul_right (c : ℝ) (u v : P) : p1seDet u (c • v) = c * p1seDet u v := by
  simp only [p1seDet, PiLp.smul_apply, smul_eq_mul]; ring

/-- Expansion of `det (r • Y₁ - w) (s • Y₂ - w)` as `r * s * det Y₁ Y₂ - r * det Y₁ w - s * det w Y₂`. -/
theorem p1seDet_expand (r s : ℝ) (Y₁ Y₂ w : P) :
    p1seDet (r • Y₁ - w) (s • Y₂ - w) =
      r * s * p1seDet Y₁ Y₂ - r * p1seDet Y₁ w - s * p1seDet w Y₂ := by
  simp only [p1seDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- If `q, p₁, p₂` are collinear, then `det (p₁ - q) (p₂ - q) = 0`. -/
theorem p1seDet_collinear {q p₁ p₂ : P} (h : Collinear ℝ ({q, p₁, p₂} : Set P)) :
    p1seDet (p₁ - q) (p₂ - q) = 0 := by
  have hq : q ∈ ({q, p₁, p₂} : Set P) := by simp
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hq).mp h
  obtain ⟨r₁, h₁⟩ := hv p₁ (by simp)
  obtain ⟨r₂, h₂⟩ := hv p₂ (by simp)
  have e1 : p₁ - q = r₁ • v := by rw [h₁, vadd_eq_add]; abel
  have e2 : p₂ - q = r₂ • v := by rw [h₂, vadd_eq_add]; abel
  rw [e1, e2]
  simp only [p1seDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- If `v ≠ 0` and `det u v = 0`, then `u` is a real multiple of `v`. -/
theorem p1se_smul_of_det {u v : P} (hv : v ≠ 0) (h : p1seDet u v = 0) :
    ∃ r : ℝ, u = r • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      exact hv (p1se_ext (by simp [h0]) (by simp [h1]))
    have hu0 : u 0 = 0 := by
      have : u 0 * v 1 = 0 := by
        simp only [p1seDet, h0] at h
        linarith
      exact (mul_eq_zero.mp this).resolve_right h1
    refine ⟨u 1 / v 1, p1se_ext ?_ ?_⟩
    · simp [hu0, h0]
    · simp [h1]
  · refine ⟨u 0 / v 0, p1se_ext ?_ ?_⟩
    · simp [h0]
    · have : u 1 * v 0 = u 0 * v 1 := by
        simp only [p1seDet] at h
        linarith
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      exact this

/-- If `det A B ≠ 0` and `Y ≠ 0`, then at least one of `det A Y` and `det B Y` is nonzero. -/
theorem p1se_det_pair_ne {A B Y : P} (hAB : p1seDet A B ≠ 0) (hY : Y ≠ 0) :
    p1seDet A Y ≠ 0 ∨ p1seDet B Y ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hYB : p1seDet Y B = 0 := by
    rw [p1seDet_antisymm, h2, neg_zero]
  have e0 : p1seDet A B * Y 0 = p1seDet Y B * A 0 + p1seDet A Y * B 0 := by
    simp only [p1seDet]; ring
  have e1 : p1seDet A B * Y 1 = p1seDet Y B * A 1 + p1seDet A Y * B 1 := by
    simp only [p1seDet]; ring
  rw [hYB, h1] at e0 e1
  have y0 : Y 0 = 0 := (mul_eq_zero.mp (by simpa using e0)).resolve_left hAB
  have y1 : Y 1 = 0 := (mul_eq_zero.mp (by simpa using e1)).resolve_left hAB
  exact hY (p1se_ext (by simp [y0]) (by simp [y1]))

/-- A non-collinear set `S` with a point `x ∈ S` contains `a, b ∈ S` such that `a - x` and `b - x` have nonzero determinant. -/
theorem p1se_indep_pair {S : Set P} {x : P} (hnc : ¬ Collinear ℝ S) (hx : x ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, p1seDet (a - x) (b - x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hnc
  by_cases hall : ∀ y ∈ S, y = x
  · have hsub : S ⊆ {x} := fun y hy => by simpa using hall y hy
    exact (collinear_singleton ℝ x).subset hsub
  · push Not at hall
    obtain ⟨a, ha, hax⟩ := hall
    have hA : a - x ≠ 0 := sub_ne_zero.mpr hax
    rw [collinear_iff_of_mem (p₀ := x) hx]
    refine ⟨a - x, fun y hy => ?_⟩
    obtain ⟨r, hr⟩ := p1se_smul_of_det hA (hcon y hy a ha)
    exact ⟨r, by rw [vadd_eq_add, ← hr, sub_add_cancel]⟩

/-- For `ε > 0`, eventually as `t → 0⁺`, `|t * K| < ε`. -/
theorem p1se_ev_mul_lt (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t * K| < ε := by
  have h : Set.Ioo (0 : ℝ) (ε / (|K| + 1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [h] with t ht
  have h2 : t * (|K| + 1) < ε := (lt_div_iff₀ (by positivity)).mp ht.2
  rw [abs_mul, abs_of_pos ht.1]
  nlinarith [ht.1, abs_nonneg K]

/-- For `r, s ≥ 1`, `d ≠ 0` and `|p|, |q| < |d| / 3`, the equation `r * s * d = r * p + s * q` cannot hold. -/
theorem p1se_pair_bound {r s d p q : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : d ≠ 0)
    (hp : |p| < |d| / 3) (hq : |q| < |d| / 3) : r * s * d ≠ r * p + s * q := by
  intro h
  have hm : 0 < |d| := abs_pos.mpr hd
  have r0 : 0 ≤ r := by linarith
  have s0 : 0 ≤ s := by linarith
  obtain ⟨hp1, hp2⟩ := abs_lt.mp hp
  obtain ⟨hq1, hq2⟩ := abs_lt.mp hq
  have e3 : |r * s * d| = r * s * |d| := by
    rw [abs_mul, abs_mul, abs_of_nonneg r0, abs_of_nonneg s0]
  have key : |r * s * d| ≤ (r + s) * (|d| / 3) := by
    rw [h]
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg r0 (sub_nonneg.2 hp1.le), mul_nonneg s0 (sub_nonneg.2 hq1.le)]
    · nlinarith [mul_nonneg r0 (sub_nonneg.2 hp2.le), mul_nonneg s0 (sub_nonneg.2 hq2.le)]
  rw [e3] at key
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hs)) hm.le,
    mul_nonneg (add_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hs)) hm.le]

/-- For a finite non-collinear set `S` and an exposed point `x ∈ S` (`P1Exposed S x`), some point `q` is eligible (`P1Eligible S x q`). It is constructed as `x + t • w0` for a small `t > 0`, where `w0 = (a - x) + c • (b - x)` is chosen so that no determinant with `y - x` vanishes. -/
theorem p1_eligible_exists {S : Set P} {x : P} (hf : S.Finite)
    (hx : x ∈ S) (hnc : ¬ Collinear ℝ S) (he : P1Exposed S x) :
    ∃ q, P1Eligible S x q := by
  classical
  obtain ⟨L, hL⟩ := he
  have hT : {y | y ∈ S ∧ y ≠ x}.Finite := hf.subset fun y hy => hy.1
  have hY0 : ∀ y ∈ S, y ≠ x → y - x ≠ 0 := by
    intro y hy hyx h0
    have h1 := hL y hy hyx
    rw [h0, map_zero] at h1
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := p1se_indep_pair hnc hx
  have hBad : ((fun y : P => -p1seDet (a - x) (y - x) / p1seDet (b - x) (y - x)) ''
      {y | y ∈ S ∧ y ≠ x}).Finite := hT.image _
  obtain ⟨c, hc, hcB⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff hBad).nonempty
  have hc0 : 0 < c := hc
  obtain ⟨w0, hw0⟩ : ∃ w0 : P, w0 = (a - x) + c • (b - x) := ⟨_, rfl⟩
  have hw0Y : ∀ y ∈ S, y ≠ x → p1seDet w0 (y - x) ≠ 0 := by
    intro y hy hyx h0
    have e : p1seDet w0 (y - x) =
        p1seDet (a - x) (y - x) + c * p1seDet (b - x) (y - x) := by
      rw [hw0, p1seDet_add_left, p1seDet_smul_left]
    rw [e] at h0
    by_cases hB : p1seDet (b - x) (y - x) = 0
    · rw [hB, mul_zero, add_zero] at h0
      rcases p1se_det_pair_ne hab (hY0 y hy hyx) with h | h
      · exact h h0
      · exact h hB
    · apply hcB
      refine ⟨y, ⟨hy, hyx⟩, ?_⟩
      show -p1seDet (a - x) (y - x) / p1seDet (b - x) (y - x) = c
      rw [div_eq_iff hB]
      linarith
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t ∧ |t * (1 + c)| < 1 / 3 ∧
      |t * L w0| < 1 / 3 ∧
      ∀ y1 ∈ {y | y ∈ S ∧ y ≠ x}, ∀ y2 ∈ {y | y ∈ S ∧ y ≠ x},
        p1seDet (y1 - x) (y2 - x) ≠ 0 →
          (|t * p1seDet w0 (y2 - x)| < |p1seDet (y1 - x) (y2 - x)| / 3 ∧
           |t * p1seDet (y1 - x) w0| < |p1seDet (y1 - x) (y2 - x)| / 3) := by
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t :=
      eventually_mem_nhdsWithin.mono fun t ht => ht
    refine hpos.and ((p1se_ev_mul_lt _ _ (by norm_num)).and
      ((p1se_ev_mul_lt _ _ (by norm_num)).and ?_))
    refine (Filter.eventually_all_finite hT).2 fun y1 _ =>
      (Filter.eventually_all_finite hT).2 fun y2 _ => ?_
    by_cases hd : p1seDet (y1 - x) (y2 - x) = 0
    · exact Filter.Eventually.of_forall fun t h => (h hd).elim
    · have hpd : 0 < |p1seDet (y1 - x) (y2 - x)| / 3 :=
        div_pos (abs_pos.mpr hd) (by norm_num)
      exact ((p1se_ev_mul_lt _ _ hpd).and (p1se_ev_mul_lt _ _ hpd)).mono fun t ht _ => ht
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ := hev.exists
  have hd1 := (abs_lt.mp ht1).2
  have hd2 := (abs_lt.mp ht2).2
  refine ⟨x + t • w0, ⟨a, ha, b, hb, t, t * c, ht0, mul_pos ht0 hc0, ?_, ?_⟩,
    ⟨L, hL, ?_⟩, ?_⟩
  · have e : t + t * c = t * (1 + c) := by ring
    rw [e]
    exact hd1
  · rw [hw0, smul_add, smul_smul]
    abel
  · rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    exact hd2
  · intro a' ha' ha'x b' hb' hb'x r s hr hs hne hcol
    have hcol' := p1seDet_collinear hcol
    have e1 : x + r • (a' - x) - (x + t • w0) = r • (a' - x) - t • w0 := by abel
    have e2 : x + s • (b' - x) - (x + t • w0) = s • (b' - x) - t • w0 := by abel
    rw [e1, e2, p1seDet_expand] at hcol'
    by_cases hd : p1seDet (a' - x) (b' - x) = 0
    · obtain ⟨μ, hμ⟩ := p1se_smul_of_det (hY0 a' ha' ha'x)
        (by rw [p1seDet_antisymm, hd, neg_zero] : p1seDet (b' - x) (a' - x) = 0)
      have hne' : r ≠ s * μ := by
        intro h
        exact hne (by rw [hμ, smul_smul, ← h])
      have hδ : p1seDet w0 (a' - x) ≠ 0 := hw0Y a' ha' ha'x
      have h1 : p1seDet (a' - x) (t • w0) = -(t * p1seDet w0 (a' - x)) := by
        rw [p1seDet_smul_right, p1seDet_antisymm (a' - x) w0]
        ring
      have h2 : p1seDet (t • w0) (b' - x) = t * (μ * p1seDet w0 (a' - x)) := by
        rw [p1seDet_smul_left, hμ, p1seDet_smul_right]
      have h3 : (r - s * μ) * (t * p1seDet w0 (a' - x)) = 0 := by
        calc (r - s * μ) * (t * p1seDet w0 (a' - x))
            = r * s * p1seDet (a' - x) (b' - x) - r * p1seDet (a' - x) (t • w0)
              - s * p1seDet (t • w0) (b' - x) := by rw [hd, h1, h2]; ring
          _ = 0 := hcol'
      rcases mul_eq_zero.mp h3 with h | h
      · exact hne' (by linarith)
      · rcases mul_eq_zero.mp h with h | h
        · exact ht0.ne' h
        · exact hδ h
    · obtain ⟨hb1, hb2⟩ := ht3 a' ⟨ha', ha'x⟩ b' ⟨hb', hb'x⟩ hd
      rw [p1seDet_smul_right, p1seDet_smul_left] at hcol'
      exact p1se_pair_bound hr hs hd hb2 hb1 (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
