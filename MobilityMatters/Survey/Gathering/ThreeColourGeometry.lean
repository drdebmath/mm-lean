module

public import MobilityMatters.Variants.Gathering.ThreeColourWitness
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Geometry of the native three-colour program

The arithmetic centre belongs to the convex hull of a nonempty finite set,
and taking this centre commutes with an arbitrary native robot frame.
The actual unlimited full-light view is also identified with the support of
the configuration, including the observing robot and coincident robots.
-/

namespace MobilityMatters.Survey.Gathering.ThreeColourGeometry

open scoped ENNReal

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness

/-- A nonempty point set has positive real cardinality. -/
theorem centre_nonempty {s : Finset P} (hs : s.Nonempty) :
    0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos

/-- The centre of the occupied points belongs to their convex hull. -/
theorem centre_mem_hull {s : Finset P} (hs : s.Nonempty) :
    centre s ∈ convexHull ℝ (s : Set P) := by
  have h := s.centerMass_mem_convexHull (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one)
    (by simpa using centre_nonempty hs) (z := id) (fun _ h => h)
  simpa [Finset.centerMass, centre] using h

/-- Averaging commutes with an injective affine transformation. -/
theorem centre_affine_image (s : Finset P) (hs : s.Nonempty)
    (L : P →ₗ[ℝ] P) (o : P)
    (hinj : Function.Injective (fun p => o + L p)) :
    centre (s.image fun p => o + L p) = o + L (centre s) := by
  have hn : (s.card : ℝ) ≠ 0 := (centre_nonempty hs).ne'
  have hcancel : (s.card : ℝ)⁻¹ * (s.card : ℝ) = 1 := inv_mul_cancel₀ hn
  rw [centre, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun x _ y _ h => hinj h)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_add, centre]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcancel, one_smul]
  congr 1
  rw [map_smul, map_sum]

/-- The linear part of the native frame's conversion to global coordinates. -/
noncomputable def frameGlobalLinear (F : Frame) : P →ₗ[ℝ] P where
  toFun u := WithLp.toLp (2 : ℝ≥0∞)
    (F.scale⁻¹ • F.R.transpose.mulVec u.ofLp)
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_add, Matrix.mulVec_add]
    constructor <;> ring
  map_smul' := by
    intro r x
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_smul, Matrix.mulVec_smul, mul_comm]
    constructor <;> ring

/-- Returning a centre computed in the robot's frame gives the global centre. -/
theorem centre_frame (F : Frame) (s : Finset P) (hs : s.Nonempty) :
    F.toGlobal (centre (s.image F.toLocal)) = centre s := by
  have hi : Function.Injective F.toGlobal := by
    intro x y h
    have := congrArg F.toLocal h
    simpa only [F.toLocal_toGlobal] using this
  have h := centre_affine_image (s.image F.toLocal) (hs.image _)
    (frameGlobalLinear F) F.origin hi
  change centre ((s.image F.toLocal).image F.toGlobal) =
    F.toGlobal (centre (s.image F.toLocal)) at h
  simpa only [Finset.image_image, Function.comp_def, F.toGlobal_toLocal,
    Finset.image_id', id_eq] using h.symm

/-- The native unlimited full-light view seen by a robot. -/
noncomputable def actualView (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) : LightView3 :=
  planeSnapshot.view .both
    ((planeLightSystem 3 .none .unlimited (.nonRigid 1) .both 3).look adv cfg i)

/-- The actual coloured view is the support of all coloured positions. -/
theorem actual_lights (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) :
    (actualView adv cfg i).othersLights =
      Finset.univ.image (fun j => ((adv.frames i).toLocal (cfg j).1, (cfg j).2)) := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

/-- Colour classes in an actual view are exactly the local images of the
robots having that colour, with coincident positions identified. -/
theorem pointsOf_actual (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) (c : Fin 3) :
    pointsOf (actualView adv cfg i) c =
      (Finset.univ.filter (fun j => (cfg j).2 = c)).image
        (fun j => (adv.frames i).toLocal (cfg j).1) := by
  ext p
  simp only [pointsOf, actual_lights, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨⟨j, rfl⟩, hc⟩, rfl⟩
    exact ⟨j, hc, rfl⟩
  · rintro ⟨j, hc, h⟩
    exact ⟨((adv.frames i).toLocal (cfg j).1, (cfg j).2), ⟨⟨j, rfl⟩, hc⟩, h⟩

/-- The uncoloured support also contains all positions, including the observer. -/
theorem actual_seen (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) :
    (actualView adv cfg i).seen =
      Finset.univ.image (fun j => (adv.frames i).toLocal (cfg j).1) := by
  ext p
  change p ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩


/-- The observing robot sees its own actual colour. -/
@[simp] theorem actual_ownLight (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) : (actualView adv cfg i).ownLight = some (cfg i).2 := rfl

/-- The observing robot sees its own position in its local frame. -/
@[simp] theorem actual_own (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) : (actualView adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := rfl

/-- Colour supports commute with the observer's frame. -/
theorem pointsOf_actual_image (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) (c : Fin 3) :
    pointsOf (actualView adv cfg i) c =
      ((Finset.univ.filter (fun j => (cfg j).2 = c)).image
        (fun j => (cfg j).1)).image (adv.frames i).toLocal := by
  rw [pointsOf_actual, Finset.image_image]
  rfl

/-- A centre computed from the actual colour view denotes the global centre
of that colour's occupied positions. -/
theorem centre_pointsOf_actual (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) (c : Fin 3)
    (hs : ((Finset.univ.filter (fun j => (cfg j).2 = c)).image
      (fun j => (cfg j).1)).Nonempty) :
    (adv.frames i).toGlobal (centre (pointsOf (actualView adv cfg i) c)) =
      centre ((Finset.univ.filter (fun j => (cfg j).2 = c)).image
        (fun j => (cfg j).1)) := by
  rw [pointsOf_actual_image]
  exact centre_frame _ _ hs

/-- The centre of all visible positions denotes the centre of all actual
occupied positions. -/
theorem centre_seen_actual (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) :
    (adv.frames i).toGlobal (centre (actualView adv cfg i).seen) =
      centre (Finset.univ.image (fun j => (cfg j).1)) := by
  rw [actual_seen]
  have hs : (Finset.univ.image (fun j => (cfg j).1)).Nonempty :=
    Finset.Nonempty.image ⟨i, Finset.mem_univ i⟩ _
  simpa only [Finset.image_image, Function.comp_def] using
    centre_frame (adv.frames i) _ hs

end MobilityMatters.Survey.Gathering.ThreeColourGeometry
