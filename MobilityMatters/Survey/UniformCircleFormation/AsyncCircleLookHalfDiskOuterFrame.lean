module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# UCF ASYNC (#1329): Half-disk transfer keeps SED, Half-disk and non-centrality

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, stationary antipodal anchors | `hdg_frame` | PROVED |

Proof (helpers `hdg_*`, the same argument as `hdo_frame` in `AsyncCircleLookHalfDiskOuterStep`).
Every new position lies in a segment from `x k` to a point of the principal line (or is `x k`), so it
stays in the closed disk, in the closed half-plane of the principal direction, and off the centre.
The anchors do not move and are `2ρ` apart, so the old disk is the smallest enclosing disk of the new
image (`isSED_center`, `isSED_unique`).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point `z` of the segment from `y` to `f` has, relative to any origin `o`, the form `α • (y - o) + β • (f - o)` with `α, β ≥ 0` and `α + β = 1`. -/
theorem hdg_seg_decomp {o y f z : P} (h : z ∈ segment ℝ y f) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ z - o = α • (y - o) + β • (f - o) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  refine ⟨α, β, hα, hβ, hαβ, ?_⟩
  calc α • y + β • f - o = α • y + β • f - (α + β) • o := by rw [hαβ, one_smul]
    _ = α • (y - o) + β • (f - o) := by rw [add_smul, smul_sub, smul_sub]; abel

/-- The cross product is linear in its second argument: `cross v (α • y + β • w) = α * cross v y + β * cross v w`. -/
theorem hdg_cross_comb (v y w : P) (α β : ℝ) :
    cross v (α • y + β • w) = α * cross v y + β * cross v w := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- If `u ≠ 0` and both `v` and `w` have zero cross product with `u` (both are parallel to `u`), then `cross v w = 0`. -/
theorem hdg_cross_par {u v w : P} (hu : u ≠ 0) (h1 : cross u v = 0) (h2 : cross u w = 0) :
    cross v w = 0 := by
  have hid : dot u u * cross v w = cross u w * dot u v - cross u v * dot u w := by
    simp only [dot, cross]; ring
  have huu : dot u u ≠ 0 := fun h0 => hu (chg_zero_of hu (by simp only [cross]; ring) h0)
  rw [h1, h2] at hid
  have : dot u u * cross v w = 0 := by rw [hid]; ring
  exact (mul_eq_zero.1 this).resolve_left huu

/-- One event that moves every robot inside its current path keeps the smallest enclosing disk
(the stationary antipodal anchors pin it), the Half-disk property and non-centrality. -/
theorem hdg_frame {n : ℕ} {x x' : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hinj : Function.Injective x)
    (hS : IsHalfDisk (Finset.univ.image x)) (hnc : ¬ IsCentral (Finset.univ.image x))
    (hr : 0 < radius (Finset.univ.image x))
    (hab : Antipodal (Finset.univ.image x) (x a) (x b)) (hpa : p a = {x a}) (hpb : p b = {x b})
    (hall : ∀ k, p k = {x k} ∨
      (cross (x a - center (Finset.univ.image x)) (x k - center (Finset.univ.image x)) = 0 ∧
        ¬ InSED3 (Finset.univ.image x) (x k) ∧
        p k ⊆ segment ℝ (x k) (antiFoot (Finset.univ.image x) (x k)) ∧
        ∀ j, j ≠ k → SameRay ℝ (x j - center (Finset.univ.image x)) (x k - center (Finset.univ.image x)) →
          dist (x k) (center (Finset.univ.image x)) < dist (x j) (center (Finset.univ.image x))) ∨
      ∃ e, CentralHalfCaseB (Finset.univ.image x) x p (x a - center (Finset.univ.image x)) k e)
    (hpos : ∀ k, x' k ∈ p k) :
    center (Finset.univ.image x') = center (Finset.univ.image x) ∧ radius (Finset.univ.image x') = radius (Finset.univ.image x) ∧
      IsHalfDisk (Finset.univ.image x') ∧ ¬ IsCentral (Finset.univ.image x') := by
  set S := Finset.univ.image x with hSd
  set S' := Finset.univ.image x' with hS'd
  set o := center S with ho
  set ρ := radius S with hρd
  obtain ⟨v, hv0, hv⟩ := hS
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem x (Finset.mem_univ k)
  have hmemS' : ∀ k, x' k ∈ S' := fun k => Finset.mem_image_of_mem x' (Finset.mem_univ k)
  have hsed : IsSED S o ρ := isSED_center ⟨x a, hmemS a⟩
  have hdist : ∀ k, dist (x k) o ≤ ρ := fun k => hsed.1 _ (hmemS k)
  obtain ⟨hA1, hA2, hA3⟩ := hab
  have hA1' : dist (x a) o = ρ := hA1
  have hab' : x b - o = -(x a - o) := by rw [hA3, neg_neg]
  have hva : cross v (x a - o) = 0 := by
    have h1 := hv _ (hmemS a)
    have h2 := hv _ (hmemS b)
    rw [hab'] at h2
    have : cross v (-(x a - o)) = -cross v (x a - o) := by
      simp only [cross, PiLp.neg_apply]; ring
    linarith
  have hua : x a - o ≠ 0 := by
    intro h
    have : dist (x a) o = 0 := by rw [dist_eq_norm, h, norm_zero]
    linarith
  have hxo : ∀ k, x k ≠ o := fun k h0 => hnc (by show o ∈ S; rw [← h0]; exact hmemS k)
  have hkey : ∀ k, dist (x' k) o ≤ ρ ∧ cross v (x' k - o) ≤ 0 ∧ x' k ≠ o := by
    intro k
    rcases hall k with h | ⟨-, -, h3, -⟩ | ⟨e, -, he2, he3, he4, he5, -⟩
    · have hk : x' k = x k := by have := hpos k; rw [h] at this; exact this
      rw [hk]
      exact ⟨hdist k, hv _ (hmemS k), hxo k⟩
    · obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hdg_seg_decomp (o := o) (h3 (hpos k))
      have hd : 0 < dist (x k) o := dist_pos.2 (hxo k)
      have hf : antiFoot S (x k) - o = (ρ / 3 / dist (x k) o) • (x k - o) :=
        add_sub_cancel_left _ _
      rw [hf, smul_smul, ← add_smul] at hz
      have hc' : 0 < ρ / 3 / dist (x k) o := by positivity
      have hc : 0 < α + β * (ρ / 3 / dist (x k) o) := by
        rcases eq_or_lt_of_le hα with h0 | h0
        · have hb1 : β = 1 := by linarith
          rw [← h0, hb1]; linarith
        · have := mul_nonneg hβ hc'.le
          linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← dist_eq_norm]
        have h' : (α + β * (ρ / 3 / dist (x k) o)) * dist (x k) o =
            α * dist (x k) o + β * (ρ / 3) := by field_simp
        rw [h']
        have := hdist k
        nlinarith
      · rw [hz, ucf_cross_smul_right]
        have := hv _ (hmemS k)
        nlinarith
      · intro h0
        have h00 : x' k - o = 0 := by rw [h0, sub_self]
        rw [hz] at h00
        rcases smul_eq_zero.1 h00 with h | h
        · linarith
        · exact hxo k (sub_eq_zero.1 h)
    · obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hdg_seg_decomp (o := o) (he5 (hpos k))
      have he2' : dist e o = ρ := he2
      have hf : antiFoot S e - o = (1 / 3 : ℝ) • (e - o) := by
        have : antiFoot S e - o = (ρ / 3 / dist e o) • (e - o) := add_sub_cancel_left _ _
        rw [this, he2']
        congr 1
        field_simp
      rw [hf, smul_smul] at hz
      have hve : cross v (e - o) = 0 :=
        hdg_cross_par hua (by rw [ucf_cross_swap, hva, neg_zero]) he3
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, hz]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα,
          abs_of_nonneg (by positivity), ← dist_eq_norm, ← dist_eq_norm, he2']
        have := hdist k
        nlinarith
      · rw [hz, hdg_cross_comb, hve]
        have := hv _ (hmemS k)
        nlinarith
      · intro h0
        have h00 : x' k - o = 0 := by rw [h0, sub_self]
        rw [hz] at h00
        have hcr := congrArg (cross (x a - o)) h00
        rw [hdg_cross_comb, he3] at hcr
        have hc0 : cross (x a - o) 0 = 0 := by simp only [cross, PiLp.zero_apply]; ring
        rw [hc0] at hcr
        have hα0 : α = 0 := by
          have : α * cross (x a - o) (x k - o) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right he4
        have hb1 : β = 1 := by linarith
        rw [hα0, hb1, zero_smul, zero_add] at h00
        rcases smul_eq_zero.1 h00 with h | h
        · norm_num at h
        · have : dist e o = 0 := by rw [dist_eq_norm, h, norm_zero]
          linarith
  have ha' : x' a = x a := by have := hpos a; rw [hpa] at this; exact this
  have hb' : x' b = x b := by have := hpos b; rw [hpb] at this; exact this
  have hsed' : IsSED S' o ρ := by
    refine ⟨fun z hz => ?_, fun c' ρ' hcov => ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hkey k).1
    · have h1 := hcov _ (hmemS' a)
      have h2 := hcov _ (hmemS' b)
      rw [ha'] at h1
      rw [hb'] at h2
      have h3 : dist (x a) (x b) = 2 * ρ := by
        have : x a - x b = (x a - o) - (x b - o) := by abel
        rw [dist_eq_norm, this, hab', sub_neg_eq_add, ← two_smul ℝ, norm_smul, ← dist_eq_norm,
          hA1']
        norm_num
      have := dist_triangle (x a) c' (x b)
      rw [dist_comm c' (x b)] at this
      linarith
  obtain ⟨hc1, hc2⟩ := isSED_unique (isSED_center ⟨x' a, hmemS' a⟩) hsed'
  refine ⟨hc1, hc2, ⟨v, hv0, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hc1]
    exact (hkey k).2.1
  · intro hcen
    unfold IsCentral at hcen
    rw [hc1] at hcen
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hcen
    exact (hkey k).2.2 hk

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
