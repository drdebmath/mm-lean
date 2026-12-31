module

public import MobilityMatters.Variants.Gathering.LightsSsyncHybridDefs

@[expose] public section

/-!
# gathering/lights-ssync: every native round of the hybrid program is an `IsHybridStep` (hub task 915)

Bridge from the native engine to the global round `IsHybridStep`, for an equivariant pre-rule.
Model it reproduces: `TwoColourAwareNative.native_isAwareStep` (same view lemmas:
`awarePointsOf_actual`, `seen_actual`, `native_rule_aware`, `native_step_eq_aware`).
-/

namespace MobilityMatters.Survey.Gathering.LightsSsyncHybrid

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

/-- A map of the plane that is affine (`f (r • v + p) = r • L v + f p`) keeps collinear sets
collinear. -/
theorem collinear_image_of_affine {f : P → P} (L : P → P)
    (hf : ∀ (r : ℝ) (v p : P), f (r • v + p) = r • L v + f p) {s : Set P}
    (h : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p₀, v, hv⟩ := h
  refine ⟨f p₀, L v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := hv x hx
  exact ⟨r, by rw [vadd_eq_add, vadd_eq_add, hf]⟩

/-- Local coordinates are affine. -/
theorem toLocal_smul_add (F : Frame) (r : ℝ) (v p : P) :
    F.toLocal (r • v + p) =
      r • WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp v)) + F.toLocal p := by
  have h : (F.toLocal (r • v + p)).ofLp =
      (r • WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp v)) + F.toLocal p).ofLp := by
    simp only [Frame.toLocal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      WithLp.ofLp_sub, add_sub_assoc, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
      smul_comm F.scale r]
  exact (WithLp.equiv (2 : ENNReal) (Fin 2 → ℝ)).injective h

/-- Global coordinates are affine. -/
theorem toGlobal_smul_add (F : Frame) (r : ℝ) (v p : P) :
    F.toGlobal (r • v + p) =
      r • WithLp.toLp 2 (F.scale⁻¹ • F.R.transpose.mulVec (WithLp.ofLp v)) + F.toGlobal p := by
  have h : (F.toGlobal (r • v + p)).ofLp =
      (r • WithLp.toLp 2 (F.scale⁻¹ • F.R.transpose.mulVec (WithLp.ofLp v)) +
        F.toGlobal p).ofLp := by
    simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm F.scale⁻¹ r]
    abel
  exact (WithLp.equiv (2 : ENNReal) (Fin 2 → ℝ)).injective h

/-- The domain of Algorithm 1 does not depend on the frame. -/
theorem inAlg1_image_iff (F : Frame) (a b : Finset P) :
    InAlg1 (a.image F.toLocal) (b.image F.toLocal) ↔ InAlg1 a b := by
  have hcoe : ((a.image F.toLocal ∪ b.image F.toLocal : Finset P) : Set P) =
      F.toLocal '' ((a ∪ b : Finset P) : Set P) := by
    rw [← Finset.image_union, Finset.coe_image]
  have hback : F.toGlobal '' (F.toLocal '' ((a ∪ b : Finset P) : Set P)) =
      ((a ∪ b : Finset P) : Set P) := by
    rw [Set.image_image]
    simp only [Frame.toGlobal_toLocal, Set.image_id']
  unfold InAlg1
  rw [hcoe, Finset.card_image_of_injective _ (toLocal_injective F), Finset.image_nonempty]
  constructor
  · rintro (h | h)
    · left
      rw [← hback]
      exact collinear_image_of_affine _ (toGlobal_smul_add F) h
    · exact Or.inr h
  · rintro (h | h)
    · left
      exact collinear_image_of_affine _ (toLocal_smul_add F) h
    · exact Or.inr h

/-- Every colour is A or B. -/
theorem colour_A_or_B' (c : Fin 2) : c = A ∨ c = B := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

open MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot in
/-- Position and light projection of one actual engine round of the hybrid program. -/
theorem native_step_eq_hybrid {n : ℕ} (e : LocalRule) (active : Set (Fin n)) (adv : PlaneAdv n)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (hybridPlaneAlgorithm e n))
      (planeState axes_lights_ssync.memory)) (i : Fin n) :
    (Common.step (PlaneAlgo.system axes_lights_ssync (hybridPlaneAlgorithm e n))
      (PlaneAlgo.algorithm axes_lights_ssync (hybridPlaneAlgorithm e n)) active adv cfg i).1 =
      if i ∈ active then
        (stopPoint (cfg i).1.1 ((adv.frames i).toGlobal
            (hybridLightRule e (actualView adv (fun j => (cfg j).1) i)).2) (adv.travel i) 1,
          (hybridLightRule e (actualView adv (fun j => (cfg j).1) i)).1)
      else (cfg i).1 := by
  by_cases hi : i ∈ active
  all_goals simp only [Common.step, hi, ↓reduceIte]
  rfl

open MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot in
/-- The hybrid rule read from the native view: Algorithm 1 on `InAlg1` configurations, the
pre-rule on the local images of the supports otherwise. -/
theorem hybridLightRule_actual {n : ℕ} (e : LocalRule) (adv : PlaneAdv n)
    (c0 : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    hybridLightRule e (actualView adv c0 i) =
      if InAlg1 (support c0 A) (support c0 B) then awareLightRule (actualView adv c0 i)
      else e ((adv.frames i).toLocal (c0 i).1) (c0 i).2
        ((support c0 A).image (adv.frames i).toLocal)
        ((support c0 B).image (adv.frames i).toLocal) := by
  by_cases h : InAlg1 (support c0 A) (support c0 B)
  · have hc : InAlg1 (awarePointsOf (actualView adv c0 i) A)
        (awarePointsOf (actualView adv c0 i) B) := by
      rwa [awarePointsOf_actual, awarePointsOf_actual, inAlg1_image_iff]
    rw [ite_eq_left h]
    unfold hybridLightRule
    rw [ite_eq_left hc]
  · have hc : ¬ InAlg1 (awarePointsOf (actualView adv c0 i) A)
        (awarePointsOf (actualView adv c0 i) B) := by
      rwa [awarePointsOf_actual, awarePointsOf_actual, inAlg1_image_iff]
    rw [ite_eq_right h]
    unfold hybridLightRule
    rw [ite_eq_right hc, awarePointsOf_actual, awarePointsOf_actual, actual_own,
      actual_ownLight, Option.getD_some]

/-- Every native round, under chirality frames (`det = 1`), is a round of `IsHybridStep D 1`. -/
theorem native_isHybridStep {n : ℕ} {e : LocalRule} {D : GlobalRule} (hE : Equivariant e D)
    (active : Set (Fin n)) (adv : PlaneAdv n) (hdet : ∀ i, (adv.frames i).R.det = 1)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (hybridPlaneAlgorithm e n))
      (planeState axes_lights_ssync.memory)) :
    IsHybridStep D 1 active adv.travel (fun j => (cfg j).1)
      (fun j => (Common.step (PlaneAlgo.system axes_lights_ssync (hybridPlaneAlgorithm e n))
        (PlaneAlgo.algorithm axes_lights_ssync (hybridPlaneAlgorithm e n)) active adv cfg j).1) := by
  refine ⟨fun hin i hi => ?_, fun hnin i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨lp, hlp, heq⟩ := native_rule_aware adv (fun j => (cfg j).1) i
    refine ⟨lp, hlp, ?_⟩
    rw [native_step_eq_hybrid]
    simp only [hi, ↓reduceIte]
    erw [hybridLightRule_actual e adv (fun j => (cfg j).1) i, ite_eq_left hin]
    rw [← heq]
  · have hx : (cfg i).1.1 ∈ support (fun j => (cfg j).1) A ∪ support (fun j => (cfg j).1) B := by
      refine (Finset.mem_union (α := P)).mpr ?_
      rcases colour_A_or_B' (cfg i).1.2 with h | h
      · exact Or.inl ((mem_support_iff _ A _).mpr ⟨i, h, rfl⟩)
      · exact Or.inr ((mem_support_iff _ B _).mpr ⟨i, h, rfl⟩)
    have hEq := hE (adv.frames i) (hdet i) (support (fun j => (cfg j).1) A)
      (support (fun j => (cfg j).1) B) (cfg i).1.1 (cfg i).1.2 hx
    rw [native_step_eq_hybrid]
    simp only [hi, ↓reduceIte]
    erw [hybridLightRule_actual e adv (fun j => (cfg j).1) i, ite_eq_right hnin]
    rw [← hEq]
  · rw [native_step_eq_hybrid]
    simp only [hi, ↓reduceIte]
    rfl

end MobilityMatters.Survey.Gathering.LightsSsyncHybrid
