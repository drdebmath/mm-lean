module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHocCwPi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial hand-off legs are clean (Lemma 5.3.6)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.4 and 5.3.6 pp. 59-63. Piece of hub #1296.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63 (hand-off to Lemma 5.3.4, invariant of p. 60) | `handoff_legs_clean` | PROVED |
| helper: `cw` in sine/cosine form | `hoc_cw_pi` (thin application of `ucf_cw_pi`), `hoc_cross_nonneg` | PROVED |
| helper: an `EarlyRadial` leg does not end at the centre unless Half-disk | `hoc_no_center_end` | PROVED |
| helper: points of a leg are positive multiples of the start around the centre | `hoc_leg` | PROVED |

Proof. Let `c` be the centre. No robot is at `c` (not Central). On a leg `x → d` with `d - c` on
the ray of `x - c`, `d - c = k (x - c)` with `k ≥ 0`. If `k = 0` then `c` lies on the segment from
`x` to a point `q` of `SEC/3`, so `q - c` is a negative multiple of `x - c`, the clockwise angle
between them is `π`, and the sector condition puts every other robot in one closed half-plane
bounded by the line through `c` and `x`: the configuration is Half-disk, excluded. So `k > 0` and
every point of the leg is a positive multiple of `x - c`; the positions themselves are clean (not
Central, Co-radial or Half-disk), and `rif_clean_mono` carries this to the legs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The clockwise angle `cw c x y` lies in the half-open interval `[0, 2π)`. -/
theorem hoc_cw_mem (c x y : P) : cw c x y ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
  toIcoMod_mem_Ico _ _ _

/-- Opposite directions are at clockwise angle `π`. -/
theorem hoc_cw_pi {c x y : P} (h0 : cross (x - c) (y - c) = 0) (hd : dot (x - c) (y - c) < 0) :
    cw c x y = Real.pi :=
  ucf_cw_pi h0 hd

/-- A clockwise angle beyond `π` means a nonnegative cross product. -/
theorem hoc_cross_nonneg {c x y : P} (h : Real.pi < cw c x y) : 0 ≤ cross (x - c) (y - c) := by
  obtain ⟨A, B, hA, hB, hcr, -⟩ := cw_cross_dot_trig c x y
  obtain ⟨-, hm2⟩ := hoc_cw_mem c x y
  have hs : Real.sin (cw c x y) < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := cw c x y - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  rw [hcr]
  nlinarith [mul_nonneg hA hB]

/-- The dot product of `x - c` with itself is the squared distance from `x` to `c`. -/
theorem hoc_dot_self (x c : P) : dot (x - c) (x - c) = dist x c ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, dot, PiLp.sub_apply, Real.dist_eq, sq_abs]
  ring

/-- An `EarlyRadial` leg whose end is the centre makes the configuration Half-disk. -/
theorem hoc_no_center_end {S : Finset P} {x q : P} (hx : x ∈ S) (hxc : x ≠ center S)
    (hq3 : OnSEC3 S q) (hcq : center S ∈ segment ℝ x q)
    (hss : SameSector (center S) (S.erase x) x q) : IsHalfDisk S := by
  have hR : 0 < radius S := by
    have h1 := (isSED_center ⟨x, hx⟩).1 x hx
    have h2 := dist_pos.2 hxc
    linarith
  obtain ⟨a, b, ha, hb, hab, hcab⟩ := hcq
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hxc
      have ha1 : a = 1 := by linarith
      rw [← h, zero_smul, add_zero, ha1, one_smul] at hcab
      exact hcab
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      have hb1 : b = 1 := by linarith
      rw [← h, zero_smul, zero_add, hb1, one_smul] at hcab
      unfold OnSEC3 at hq3
      rw [hcab, dist_self] at hq3
      linarith
  have h1 : b • (q - center S) = a • (center S - x) := by
    rw [← hcab]
    obtain rfl : a = 1 - b := by linarith
    module
  have ht : 0 < b⁻¹ * a := mul_pos (inv_pos.2 hb0) ha0
  have hqc : q - center S = (b⁻¹ * a) • (center S - x) := by
    have : q - center S = b⁻¹ • (b • (q - center S)) := by
      rw [smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
    rw [this, h1, smul_smul]
  have hxx : 0 < dot (x - center S) (x - center S) := by
    rw [hoc_dot_self]
    exact pow_pos (dist_pos.2 hxc) 2
  have hcw1 : cw (center S) x q = Real.pi := by
    apply hoc_cw_pi
    · rw [hqc]
      simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · have : dot (x - center S) (q - center S) =
          -(b⁻¹ * a) * dot (x - center S) (x - center S) := by
        rw [hqc]
        simp only [dot, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [this]
      nlinarith [mul_pos ht hxx]
  have hcw2 : cw (center S) q x = Real.pi := by
    apply hoc_cw_pi
    · rw [hqc]
      simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · have : dot (q - center S) (x - center S) =
          -(b⁻¹ * a) * dot (x - center S) (x - center S) := by
        rw [hqc]
        simp only [dot, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [this]
      nlinarith [mul_pos ht hxx]
  unfold IsHalfDisk IsPrincipalDir
  rcases hss with h | h
  · refine ⟨center S - x, sub_ne_zero.2 (Ne.symm hxc), fun z hz => ?_⟩
    have hneg : cross (center S - x) (z - center S) = -cross (x - center S) (z - center S) := by
      simp only [cross, PiLp.sub_apply]
      ring
    by_cases hzx : z = x
    · rw [hzx]
      have : cross (center S - x) (x - center S) = 0 := by
        simp only [cross, PiLp.sub_apply]
        ring
      linarith
    · have h2 := h z (Finset.mem_erase.2 ⟨hzx, hz⟩)
      rw [hcw1] at h2
      have h3 := hoc_cross_nonneg h2
      linarith
  · refine ⟨x - center S, sub_ne_zero.2 hxc, fun z hz => ?_⟩
    by_cases hzx : z = x
    · rw [hzx]
      have : cross (x - center S) (x - center S) = 0 := by
        simp only [cross, PiLp.sub_apply]
        ring
      linarith
    · have h2 := h z (Finset.mem_erase.2 ⟨hzx, hz⟩)
      rw [hcw2] at h2
      have h3 := hoc_cross_nonneg h2
      have h4 : cross (q - center S) (z - center S) =
          -(b⁻¹ * a) * cross (x - center S) (z - center S) := by
        rw [hqc]
        simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [h4] at h3
      by_contra hX
      push Not at hX
      nlinarith [mul_pos ht hX]

/-- Every point of a frozen or `EarlyRadial` leg along its own ray is a positive multiple of the
start around the centre, unless the configuration is Half-disk. -/
theorem hoc_leg {S : Finset P} {x d : P} (hx : x ∈ S) (hxc : x ≠ center S)
    (hh : ¬ IsHalfDisk S)
    (hleg : d = x ∨ (EarlyRadial S x d ∧ SameRay ℝ (d - center S) (x - center S))) :
    ∀ p ∈ segment ℝ x d, ∃ l : ℝ, 0 < l ∧ p - center S = l • (x - center S) := by
  intro p hp
  rcases hleg with rfl | ⟨⟨-, -, q, hq3, hdq, hss⟩, hsr⟩
  · exact ⟨1, one_pos, by rw [rif_seg_self hp, one_smul]⟩
  · obtain ⟨k, hk0, hk⟩ := hsr.symm.exists_nonneg_left (sub_ne_zero.2 hxc)
    have hd : d = center S + k • (x - center S) := by
      rw [hk]
      abel
    have hkpos : 0 < k := by
      rcases hk0.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hh
        have hdc : d = center S := by rw [hd, ← h, zero_smul, add_zero]
        exact hoc_no_center_end hx hxc hq3 (by rw [← hdc]; exact hdq) hss
    rw [hd] at hp
    obtain ⟨a, b, ha, hb, hab, hpq⟩ := rif_seg_ray hp
    exact ⟨a + b * k, rif_pos_comb ha hb hab hkpos, hpq⟩

/-- At a configuration that is not Central, Half-disk or Co-radial, robots that are frozen or on
`EarlyRadial` legs along their own rays have `LegsClean` legs (the hypothesis `hclean` of
`radial_interior_freezes`). -/
theorem handoff_legs_clean {n : ℕ} (hn : 5 ≤ n) {x d : Fin n → P} (hx : Function.Injective x)
    (hc : ¬ IsCentral (Finset.univ.image x)) (hh : ¬ IsHalfDisk (Finset.univ.image x))
    (hco : ¬ IsCoRadial (Finset.univ.image x))
    (hleg : ∀ i, d i = x i ∨
      (EarlyRadial (Finset.univ.image x) (x i) (d i) ∧
        SameRay ℝ (d i - center (Finset.univ.image x)) (x i - center (Finset.univ.image x)))) :
    LegsClean (center (Finset.univ.image x)) x d := by
  have hxS : ∀ i, x i ∈ Finset.univ.image x :=
    fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hxc : ∀ i, x i ≠ center (Finset.univ.image x) := fun i h =>
    hc (show center (Finset.univ.image x) ∈ Finset.univ.image x by rw [← h]; exact hxS i)
  have hbase : LegsClean (center (Finset.univ.image x)) x x := by
    intro y hy
    have hyx : ∀ i, y i = x i := fun i => rif_seg_self (hy i)
    refine ⟨fun i => by rw [hyx i]; exact hxc i, fun i j hij hs => ?_, ?_⟩
    · rw [hyx i, hyx j] at hs
      apply hco
      unfold IsCoRadial IsCoRadialPt CoRadialWith
      exact ⟨x i, hxS i, x j, hxS j, fun h => hij (hx h), hs⟩
    · rintro ⟨v, hv, hall⟩
      apply hh
      unfold IsHalfDisk IsPrincipalDir
      refine ⟨v, hv, fun z hz => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [← hyx i]
      exact hall i
  exact rif_clean_mono hbase fun i p hp => by
    obtain ⟨l, hl, hpl⟩ := hoc_leg (hxS i) (hxc i) hh (hleg i) p hp
    exact ⟨x i, left_mem_segment ℝ _ _, l, hl, hpl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
