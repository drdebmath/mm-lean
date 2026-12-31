module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupSaTwoBalls
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: a seen robot above, avoiding a far line-mate (plane geometry)

Shared by `PhaseCertNoEntryPostMark` (`above_avoiding`, `strip_miss`) and
`PhaseCertLookS1OffSecond` (`os_above_avoiding`, `os_strip_miss`), which each had a copy of the
proofs.  New helper, no survey claim.

| Lean name | status |
|---|---|
| `oac_strip_miss` (the ray to the narrow strip misses a far line-mate) | PROVED |
| `oac_above_avoiding` (a robot sees some robot above it other than a given far line-mate) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

theorem oac_strip_miss (u v w z : P) (τ δ s : ℝ)
    (high : u 1 + 5 < v 1) (same : w 1 = v 1) (gap : 14 ≤ |v 0 - w 0|)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδD : δ * (|u 0 - v 0| + 1) < 1)
    (hs : s ∈ Set.Icc 0 (δ / 2)) (hτI : τ ∈ Set.Icc (0 : ℝ) 1)
    (z0 : z 0 = u 0 + τ * (v 0 + s - u 0))
    (z1 : z 1 = u 1 + 1 + τ * ((v 1 - 1 + δ / 2) - (u 1 + 1)))
    (hze : dist z w ≤ 1) : False := by
    have hb := dup_le1 hze
    have hx : |z 0 - w 0| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 1 - w 1)]
    have hy : w 1 - 1 ≤ z 1 := by nlinarith [sq_nonneg (z 0 - w 0)]
    rw [z1, same] at hy
    have ht : 1 - τ ≤ δ := by
      have ha : 1 ≤ (v 1 - 1 + δ / 2) - (u 1 + 1) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hτI.2) (sub_nonneg.mpr ha)]
    have hsmall : (1 - τ) * |u 0 - v 0| ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (u 0 - v 0))]
    have hz : |z 0 - v 0| ≤ 2 := by
      rw [z0]
      rw [show u 0 + τ * (v 0 + s - u 0) - v 0 =
        (1 - τ) * (u 0 - v 0) + τ * s by ring]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτI.2), abs_of_nonneg (mul_nonneg hτI.1 hs.1)]
      nlinarith [hs.1, hs.2, hτI.2]
    have := abs_sub_le (v 0) (z 0) (w 0)
    rw [abs_sub_comm (v 0) (z 0)] at this
    linarith


/-- Aim at a narrow strip on the lower arc of the target: some robot `e` other than `d` and `i`
above `d` is seen by `d`. -/
theorem oac_above_avoiding {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e0 i : Fin k) (high : c d 1 + 5 < c e0 1) (same : c i 1 = c e0 1)
    (gap : 14 ≤ |c e0 0 - c i 0|) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  classical
  have he0d : e0 ≠ d := by intro he; rw [he] at high; linarith
  let D := |c d 0 - c e0 0| + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num) (one_div_pos.mpr hd))
  have hδ1 := (lt_min_iff.mp hδ).1
  have hδD := (lt_div_iff₀ hd).mp (lt_min_iff.mp hδ).2
  set p : P := !₂[c d 0, c d 1 + 1] with hpdef
  have hp0 : p 0 = c d 0 := by simp [p]
  have hp1 : p 1 = c d 1 + 1 := by simp [p]
  set Y : ℝ := c e0 1 - 1 + δ / 2 with hYdef
  have hY : p 1 < Y := by rw [hp1]; linarith
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c e0 0 + p 0
  obtain ⟨s, hs, hsbad⟩ := (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
    (Finset.univ.image bad)
  set y0 : P := !₂[c e0 0 + s, Y] with hy0def
  have hy00 : y0 0 = c e0 0 + s := by simp [y0]
  have hy01 : y0 1 = Y := by simp [y0]
  have hy0b : dist y0 (c e0) ≤ 1 := by
    apply dup_of_le1
    rw [hy00, hy01, hYdef]
    nlinarith [hs.1, hs.2]
  set L : ℝ → P := fun t => p + t • (y0 - p) with hLdef
  have hLi : ∀ t i, L t i = p i + t * (y0 i - p i) := by intro t i; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1} with hSdef
  have hUcl : IsClosed (⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ l, l ≠ d ∧ dist (L t) (c l) ≤ 1 := by
    intro t; simp [S]
  have hL1 : L 1 = y0 := by simp [L]
  have hSn : S.Nonempty := ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, e0, he0d, by rw [hL1]; exact hy0b⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, e, hed, hze⟩ := (hmemS τ).1 hτS
  set z := L τ with hzdef
  -- the first point: any earlier point of the ray in a disc is `z`
  have hA : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ l, l ≠ d → dist (L (σ * τ)) (c l) ≤ 1 → σ * τ = τ := by
    intro σ hσ l hl hb
    have hst : σ * τ ≤ τ := by nlinarith [hσ.1, hσ.2, hτI.1]
    have hmem : σ * τ ∈ S := (hmemS _).2 ⟨⟨mul_nonneg hσ.1 hτI.1, le_trans hst hτI.2⟩, l, hl, hb⟩
    have h' : τ ≤ σ * τ := hτmin hmem
    linarith
  have hsep' : ∀ a b, a ≠ b → 4 ≤ (c a 0 - c b 0) ^ 2 + (c a 1 - c b 1) ^ 2 :=
    fun a b hab => dup_ge2 (hsep a b hab)
  -- no other disc contains `z`
  have hB : ∀ l, l ≠ d → l ≠ e → ¬ dist z (c l) ≤ 1 := by
    intro l hld hle hzl
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hzp : z = p := by rw [hzdef, ← h0]; simp [L]
      rw [hzp] at hze hzl
      obtain ⟨a0, a1⟩ := dup_top hp0 hp1 hze (hsep d e (Ne.symm hed))
      obtain ⟨b0, b1⟩ := dup_top hp0 hp1 hzl (hsep d l (Ne.symm hld))
      have := hsep' e l (Ne.symm hle)
      rw [a0, a1, b0, b1] at this
      norm_num at this
    · obtain ⟨m0, m1⟩ := dup_two_balls hze hzl (hsep e l (Ne.symm hle))
      have hz0 : z 0 = p 0 + τ * (c e0 0 + s - p 0) := by rw [hzdef, hLi, hy00]
      have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hy01]
      apply hsbad
      rw [Finset.mem_image]
      refine ⟨(e, l), Finset.mem_univ _, ?_⟩
      show ((c e 0 + c l 0) / 2 - p 0) * (Y - p 1) / ((c e 1 + c l 1) / 2 - p 1)
        - c e0 0 + p 0 = s
      rw [← m0, ← m1, hz0, hz1]
      have hne : τ * (Y - p 1) ≠ 0 := (mul_pos hpos (by linarith)).ne'
      have hne2 : Y - p 1 ≠ 0 := by linarith
      field_simp
      ring
  -- `e` is above `d`
  have hC : c d 1 < c e 1 := by
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hzp : z = p := by rw [hzdef, ← h0]; simp [L]
      rw [hzp] at hze
      obtain ⟨-, a1⟩ := dup_top hp0 hp1 hze (hsep d e (Ne.symm hed))
      linarith
    · have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hy01]
      have h1 := dup_le1 hze
      have hgt : p 1 < z 1 := by rw [hz1]; nlinarith
      by_contra hn
      rw [not_lt] at hn
      nlinarith [sq_nonneg (z 0 - c e 0)]
  have hei : e ≠ i := by
    intro he
    subst e
    exact oac_strip_miss (c d) (c e0) (c i) z τ δ s high same gap hδ0 hδ1 hδD hs hτI
      (by rw [hzdef, hLi, hy00, hp0]) (by rw [hzdef, hLi, hy01, hp1, hYdef]) hze
  -- the sphere point on `[p, z]`
  have hpd : dist p (c d) = 1 := by
    have h2 := dup_dsq p (c d)
    rw [hp0, hp1] at h2
    have h3 : dist p (c d) ^ 2 = 1 := by rw [h2]; ring
    nlinarith [dist_nonneg (x := p) (y := c d)]
  have hpe : 1 ≤ dist p (c e) := by
    have := hsep d e (Ne.symm hed)
    have := dist_triangle (c d) p (c e)
    rw [dist_comm (c d) p, hpd] at this
    linarith
  have hfc : Continuous fun θ : ℝ => dist (p + θ • (z - p)) (c e) :=
    (by fun_prop : Continuous fun θ : ℝ => p + θ • (z - p)).dist continuous_const
  have hf0 : dist (p + (0 : ℝ) • (z - p)) (c e) = dist p (c e) := by simp
  have hf1 : dist (p + (1 : ℝ) • (z - p)) (c e) = dist z (c e) := by simp
  obtain ⟨θ0, hθ0, hθ0e⟩ := intermediate_value_Icc' zero_le_one hfc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (dist (p + (1 : ℝ) • (z - p)) (c e))
      (dist (p + (0 : ℝ) • (z - p)) (c e)) by rw [hf0, hf1]; exact ⟨hze, hpe⟩)
  have hzp' : z - p = τ • (y0 - p) := by rw [hzdef]; simp [L]
  refine ⟨e, hed, hei, hC, p, Metric.mem_sphere.2 hpd, p + θ0 • (z - p), Metric.mem_sphere.2 hθ0e,
    fun l hld hle => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  have hq : p + θ0 • (z - p) ∈ segment ℝ p z := by
    rw [segment_eq_image']; exact ⟨θ0, hθ0, rfl⟩
  have hw' : w ∈ segment ℝ p z :=
    (convex_segment p z).segment_subset (left_mem_segment ℝ p z) hq hw
  rw [segment_eq_image'] at hw'
  obtain ⟨σ, hσ, rfl⟩ := hw'
  have hwL : p + σ • (z - p) = L (σ * τ) := by
    rw [hzp', smul_smul]
  rw [Metric.mem_closedBall] at hwb
  simp only at hwb
  rw [hwL] at hwb
  have heq := hA σ hσ l hld hwb
  have hzl : dist (L τ) (c l) ≤ 1 := by
    have h2 : L (σ * τ) = L τ := by rw [heq]
    rw [← h2]; exact hwb
  exact hB l hld hle hzl

end MobilityMatters.Survey.MutualVisibility.Shared
