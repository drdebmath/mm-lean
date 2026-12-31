module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLsUnitSq

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a robot sees a robot above it at most two units higher than any given robot above it (lower_seen, plane geometry)

Piece of hub task #3452 (`no_branch4_s1`, case S1 of Lemma 3.1, pp. 87-88; plan of #924).

Plane geometry, no run. For unit discs with centres pairwise >= 2 apart, if robot e is above d (c d 1 < c e 1), then d sees (SeesFatBoundary, closed discs) some robot f above d with c f 1 <= c e 1 + 2. Plan: segment from d's top point (c d + (0,1)) to a point q of e's sphere near e's top; its points other than the start lie strictly above height c d 1 + 1, so no robot with centre height <= c d 1 meets it (a disc containing d's top point is centred 2 units above d, sa_top in EntrantsS2SeesAbove.lean); the first disc it meets is seen, and its centre is within 1 of a point of height <= c e 1 + 1. Ties at a touching point (sa_two_balls: two discs >= 2 apart share at most the midpoint): perturb q on e's sphere to avoid the finitely many midpoints, as sees_above (#3441, EntrantsS2SeesAbove.lean) does; copy its helpers, do not import it if the closure grows. Note: the LOWEST robot above d need not be seen (a line-mate of d touching a higher robot can wall it off), which is why the bound is +2 above e.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, case S1 (piece) | `lower_seen` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.LowerSeen

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

private theorem ls_dist_sq (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := Shared.dus_dist_sq a b

private theorem ls_unit_sq (a b : P) :
    dist a b ≤ 1 ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ 1 := Shared.dus_unit_sq a b

private theorem ls_sep_sq {a b : P} (h : 2 ≤ dist a b) :
    4 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := Shared.dus_sep_sq h

private theorem ls_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1)
    (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 := Shared.dus_two_balls ha hb hab

private theorem ls_vertical {z a : P} (h : dist z a ≤ 1) :
    z 1 - 1 ≤ a 1 ∧ a 1 ≤ z 1 + 1 := Shared.dus_vertical h

private theorem ls_segment_parameter (p z w : P) (hw : w ∈ segment ℝ p z) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, w = p + t • (z - p) := by
  rw [segment_eq_image'] at hw
  obtain ⟨s, hs, hsw⟩ := hw
  have hcoeff (t : ℝ) : (1 - t) • p + t • z = p + t • (z - p) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hsr : 1 - s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2, by linarith only [hs.1]⟩
  have hflip : 1 - (1 - s) = s := by ring
  have hrev : z + s • (p - z) = p + (1 - s) • (z - p) := by
    rw [← hcoeff, hflip, smul_sub, sub_smul, one_smul]
    abel
  first
  | refine ⟨s, hs, hsw.symm.trans ?_⟩
    first
    | rfl
    | exact add_comm _ _
    | rw [← hcoeff] <;> exact add_comm _ _
  | refine ⟨1 - s, hsr, hsw.symm.trans ?_⟩
    first
    | rw [← hcoeff, hflip] <;> exact add_comm _ _
    | exact hrev
    | exact (add_comm _ _).trans hrev

theorem lower_seen {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e : Fin k) (he : c d 1 < c e 1) :
    ∃ f, f ≠ d ∧ c d 1 < c f 1 ∧ c f 1 ≤ c e 1 + 2 ∧ SeesFatBoundary c d f := by
  classical
  have hed : e ≠ d := by rintro rfl; exact lt_irrefl _ he
  set δ := min (c e 1 - c d 1) 1
  have hδ0 : 0 < δ := lt_min (by linarith only [he]) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ c e 1 - c d 1 := min_le_left _ _
  set p : P := !₂[c d 0, c d 1 + 1]
  have hp0 : p 0 = c d 0 := by simp [p]
  have hp1 : p 1 = c d 1 + 1 := by simp [p]
  set Y : ℝ := c e 1 + 1 - δ / 2 with hYdef
  have hY : p 1 < Y := by rw [hp1]; linarith only [hYdef, hδe, he]
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c e 0 + p 0
  obtain ⟨s, hs, hsbad⟩ := (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
    (Finset.univ.image bad)
  set q : P := !₂[c e 0 + s, Y]
  have hq0 : q 0 = c e 0 + s := by simp [q]
  have hq1 : q 1 = Y := by simp [q]
  have hqe : dist q (c e) ≤ 1 := by
    apply (ls_unit_sq q (c e)).2
    rw [hq0, hq1, hYdef]
    have hm : 0 ≤ (δ / 2 - s) * (δ / 2 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hδ0, hs.1])
    have hδm : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)
    nlinarith only [hm, hδm, hδ0]
  set L : ℝ → P := fun t => p + t • (q - p)
  have hLi : ∀ t i, L t i = p i + t * (q i - p i) := by intro t i; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}
  have hUcl : IsClosed (⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ l, l ≠ d ∧ dist (L t) (c l) ≤ 1 := by
    intro t; simp [S]
  have hL0 : L 0 = p := by simp [L]
  have hL1 : L 1 = q := by simp [L]
  have hSn : S.Nonempty :=
    ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, e, hed, by simpa only [hL1] using hqe⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, f, hfd, hzf⟩ := (hmemS τ).1 hτS
  set z := L τ with hzdef
  have hzeroBall (h0 : (0 : ℝ) = τ) (l : Fin k) (hl : dist z (c l) ≤ 1) :
      dist p (c l) ≤ 1 := by
    have hz0 : z = p := (congrArg L h0).symm.trans hL0
    rw [← hz0]
    exact hl
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ l, l ≠ d →
      dist (L t) (c l) ≤ 1 → t = τ := by
    intro t ht l hld hb
    have htS : t ∈ S := (hmemS t).2 ⟨⟨ht.1, ht.2.trans hτI.2⟩, l, hld, hb⟩
    exact le_antisymm ht.2 (hτmin htS)
  have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hq1]
  have hpd : dist p (c d) = 1 := by
    have hs' := ls_dist_sq p (c d)
    rw [hp0, hp1] at hs'
    have hsq : dist p (c d) ^ 2 = 1 := by rw [hs']; ring
    have hm : (dist p (c d) - 1) * (dist p (c d) + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hm with h | h
    · linarith only [h]
    · linarith only [h, dist_nonneg (x := p) (y := c d)]
  have htop : ∀ l, l ≠ d → dist p (c l) ≤ 1 → c l 0 = p 0 ∧ c l 1 = p 1 + 1 := by
    intro l hld hl
    obtain ⟨hx, hy⟩ := ls_two_balls hpd.le hl (hsep d l (Ne.symm hld))
    exact ⟨by linarith only [hx, hp0], by linarith only [hy, hp1]⟩
  have hclear : ∀ l, l ≠ d → l ≠ f → ¬ dist z (c l) ≤ 1 := by
    intro l hld hlf hzl
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · obtain ⟨fx, fy⟩ := htop f hfd (hzeroBall h0 f hzf)
      obtain ⟨lx, ly⟩ := htop l hld (hzeroBall h0 l hzl)
      have hs' := ls_sep_sq (hsep f l (Ne.symm hlf))
      rw [fx, fy, lx, ly] at hs'
      norm_num at hs'
    · obtain ⟨m0, m1⟩ := ls_two_balls hzf hzl (hsep f l (Ne.symm hlf))
      have hx : z 0 - p 0 = τ * (c e 0 + s - p 0) := by
        rw [hzdef, hLi, hq0]
        ring
      have hy : z 1 - p 1 = τ * (Y - p 1) := by rw [hz1]; ring
      apply hsbad
      rw [Finset.mem_image]
      refine ⟨(f, l), Finset.mem_univ _, ?_⟩
      show ((c f 0 + c l 0) / 2 - p 0) * (Y - p 1) / ((c f 1 + c l 1) / 2 - p 1)
        - c e 0 + p 0 = s
      rw [← m0, ← m1, hx, hy]
      field_simp [hpos.ne', (sub_pos.mpr hY).ne'] <;> ring
  have hheight := ls_vertical hzf
  have hfAbove : c d 1 < c f 1 := by
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hf := (htop f hfd (hzeroBall h0 f hzf)).2
      linarith only [hf, hp1]
    · have hzgt : p 1 < z 1 := by
        rw [hz1]
        exact lt_add_of_pos_right _ (mul_pos hpos (sub_pos.mpr hY))
      linarith only [hzgt, hp1, hheight.1]
  have hfUpper : c f 1 ≤ c e 1 + 2 := by
    have hm := mul_le_mul_of_nonneg_right hτI.2 (sub_nonneg.mpr hY.le)
    have hzY : z 1 ≤ Y := by linarith only [hz1, hm]
    linarith only [hheight.2, hzY, hYdef, hδ0]
  have hpf : 1 ≤ dist p (c f) := by
    have hs' := hsep d f (Ne.symm hfd)
    have ht := dist_triangle (c d) p (c f)
    rw [dist_comm (c d) p, hpd] at ht
    linarith only [hs', ht]
  have hzSphere : dist z (c f) = 1 := by
    have hcont : Continuous (fun t => dist (L t) (c f)) := hLc.dist continuous_const
    obtain ⟨t, ht, htf⟩ := intermediate_value_Icc' hτI.1 hcont.continuousOn
      (show (1 : ℝ) ∈ Set.Icc (dist (L τ) (c f)) (dist (L 0) (c f)) by
        rw [hL0]
        exact ⟨hzf, hpf⟩)
    have htau := hfirst t ht f hfd htf.le
    simpa only [htau] using htf
  refine ⟨f, hfd, hfAbove, hfUpper, p, Metric.mem_sphere.2 hpd, z,
    Metric.mem_sphere.2 hzSphere, fun l hld hlf => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  obtain ⟨σ, hσ, hwσ⟩ := ls_segment_parameter p z w hw
  have hzp : z - p = τ • (q - p) := by
    rw [hzdef]
    simp [L]
  have hwL : w = L (σ * τ) := by rw [hwσ, hzp, smul_smul]
  have hwb' : dist (L (σ * τ)) (c l) ≤ 1 := by
    rw [← hwL]
    exact Metric.mem_closedBall.1 hwb
  have htI : σ * τ ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨mul_nonneg hσ.1 hτI.1, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ.2 hτI.1
  have htau := hfirst (σ * τ) htI l hld hwb'
  rw [htau] at hwb'
  exact hclear l hld hlf hwb'
end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.LowerSeen
