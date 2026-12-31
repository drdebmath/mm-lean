module

public import MobilityMatters.Survey.Gathering.ThreeColourGeometry
public import MobilityMatters.Variants.Gathering.ThreeColourPhases

@[expose] public section

/-!
# Native execution of the global three-colour rule

The actual anonymous view and the global configuration give the same rule,
including coincident robots, arbitrary frames, and non-rigid stopping.
This is an unconditional bridge; convergence is proved separately.
-/

namespace MobilityMatters.Survey.Gathering.ThreeColourNative

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Variants.Gathering.ThreeColourPhases
open MobilityMatters.Survey.Gathering.ThreeColourGeometry

/-- The three colour supports partition the occupied positions. -/
theorem support_union (cfg : Fin 3 → P × Fin 3) :
    support cfg A ∪ support cfg B ∪ support cfg C =
      Finset.univ.image (fun j => (cfg j).1) := by
  ext p
  simp only [support, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨j, _, hp⟩ | ⟨j, _, hp⟩) | ⟨j, _, hp⟩) <;> exact ⟨j, hp⟩
  · rintro ⟨j, hp⟩
    have hc : (cfg j).2 = A ∨ (cfg j).2 = B ∨ (cfg j).2 = C := by
      generalize (cfg j).2 = c
      fin_cases c <;> simp [A, B, C, colorA, colorB, colorC]
    rcases hc with hc | hc | hc
    · exact Or.inl (Or.inl ⟨j, hc, hp⟩)
    · exact Or.inl (Or.inr ⟨j, hc, hp⟩)
    · exact Or.inr ⟨j, hc, hp⟩

/-- Native local computation, converted to global coordinates, is exactly the
rule on global colour supports. -/
theorem native_rule (adv : PlaneAdv 3) (cfg : Fin 3 → P × Fin 3)
    (i : Fin 3) :
    ((threeColourRule (actualView adv cfg i)).1,
      (adv.frames i).toGlobal (threeColourRule (actualView adv cfg i)).2) =
      globalRule cfg i := by
  have hempty (c : Fin 3) :
      pointsOf (actualView adv cfg i) c = ∅ ↔ support cfg c = ∅ := by
    rw [pointsOf_actual_image]
    simp only [support, Finset.image_eq_empty]
  have hne (c : Fin 3) :
      (pointsOf (actualView adv cfg i) c).Nonempty ↔ (support cfg c).Nonempty := by
    rw [pointsOf_actual_image]
    simp only [support, Finset.image_nonempty]
  have hcentre (c : Fin 3) (h : (support cfg c).Nonempty) :
      (adv.frames i).toGlobal (centre (pointsOf (actualView adv cfg i) c)) =
        centre (support cfg c) := centre_pointsOf_actual adv cfg i c h
  have hown : (adv.frames i).toGlobal (actualView adv cfg i).own = (cfg i).1 := by
    rw [actual_own, Frame.toGlobal_toLocal]
  have hbcentre (h : (support cfg B).Nonempty) :
      (actualView adv cfg i).own = centre (pointsOf (actualView adv cfg i) B) ↔
        (cfg i).1 = centre (support cfg B) := by
    constructor
    · intro he
      have he' := congrArg (adv.frames i).toGlobal he
      simpa only [hown, hcentre B h] using he'
    · intro he
      apply_fun (adv.frames i).toLocal at he
      rw [← hcentre B h, Frame.toLocal_toGlobal] at he
      exact he
  have hseen := centre_seen_actual adv cfg i
  rw [← support_union cfg] at hseen
  simp only [A, B, C] at *
  simp only [threeColourRule, globalRule, A, B, C, actual_ownLight, Option.getD_some,
    hempty, hne]
  split_ifs <;> simp_all [Finset.nonempty_iff_ne_empty]
  all_goals split_ifs <;> simp_all [Frame.toGlobal_toLocal]

/-- Position and light projection of an actual engine round is the global
step, independently of the private state tape. -/
theorem native_step (active : Set (Fin 3)) (adv : PlaneAdv 3)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync planeAlgorithm)
      (planeState axes_lights_ssync.memory)) :
    (fun i => (Common.step (PlaneAlgo.system axes_lights_ssync planeAlgorithm)
      (PlaneAlgo.algorithm axes_lights_ssync planeAlgorithm) active adv cfg i).1) =
      globalStep active adv.travel (fun i => (cfg i).1) := by
  funext i
  have hr := native_rule adv (fun j => (cfg j).1) i
  have hc := congrArg Prod.fst hr
  have hd := congrArg Prod.snd hr
  change (threeColourRule (actualView adv (fun j => (cfg j).1) i)).1 =
    (globalRule (fun j => (cfg j).1) i).1 at hc
  change (adv.frames i).toGlobal (threeColourRule (actualView adv (fun j => (cfg j).1) i)).2 =
    (globalRule (fun j => (cfg j).1) i).2 at hd
  by_cases hi : i ∈ active
  all_goals simp only [Common.step, globalStep, hi, ↓reduceIte]
  · change (stopPoint (cfg i).1.1
      ((adv.frames i).toGlobal (threeColourRule (actualView adv (fun j => (cfg j).1) i)).2)
      (adv.travel i) 1,
      (threeColourRule (actualView adv (fun j => (cfg j).1) i)).1) = _
    rw [hc, hd]

end MobilityMatters.Survey.Gathering.ThreeColourNative
