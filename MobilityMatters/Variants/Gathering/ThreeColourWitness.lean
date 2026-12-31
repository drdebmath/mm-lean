module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Survey.Gathering.Models.LightsSsync

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# A three-colour algorithm for three robots in `lights-ssync`

This file defines a genuine full-light algorithm with three robots and three colours.
It is an admissible member of the generated `lights-ssync` model, so the model has
a nonempty algorithm class at the advertised team and colour count.  The convergence
proof is intentionally separate: this module records the native program and the
elementary facts about its centre operation and admissibility.

Colours are `A = 0`, `B = 1`, and `C = 2`.  The program classifies the points in
the anonymous light view by colour and moves toward the centre of mass of the
relevant colour class.  The branch table is encoded in `threeColourRule`.
-/

namespace MobilityMatters.Variants.Gathering.ThreeColourWitness

open Classical
open MobilityMatters
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Problems
open MobilityMatters.Survey.Gathering.Models

abbrev LightView3 := planeView .none .both 3 3

def colorA : Fin 3 := 0
def colorB : Fin 3 := 1
def colorC : Fin 3 := 2

/-- The occupied points whose visible light is `c`. -/
noncomputable def pointsOf (v : LightView3) (c : Fin 3) : Finset P :=
  (v.othersLights.filter fun q => q.2 = c).image Prod.fst

/-- The arithmetic centre of a finite set of points.  For the empty set its
value is immaterial; all active uses in the rules are on nonempty sets. -/
noncomputable def centre (s : Finset P) : P :=
  (↑s.card : ℝ)⁻¹ • ∑ p ∈ s, p

@[simp] theorem centre_singleton (p : P) : centre {p} = p := by
  simp [centre]

/-- One look-compute rule: the returned pair is the new colour and local
destination.  `seen` is the multiplicity-free support of the positions. -/
noncomputable def threeColourRule (v : LightView3) : Fin 3 × P := by
  let ownColor := v.ownLight.getD colorA
  let aPoints := pointsOf v colorA
  let bPoints := pointsOf v colorB
  let cPoints := pointsOf v colorC
  by_cases hc : cPoints.Nonempty
  · exact if ownColor = colorC then (colorC, v.own)
    else (ownColor, centre cPoints)
  · by_cases hb : bPoints = ∅
    · exact (colorB, v.own)
    · by_cases ha : aPoints = ∅
      · exact (colorA, centre v.seen)
      · exact if ownColor = colorB then (colorB, v.own)
        else if ownColor = colorA then
          if v.own = centre bPoints then (colorC, v.own)
          else (colorA, centre bPoints)
        else (ownColor, v.own)

/-- The anonymous three-robot, three-colour full-light algorithm.  The private
state is carried by the engine but ignored by the program. -/
noncomputable def planeAlgorithm : PlaneAlgo axes_lights_ssync 3 where
  c := 3
  init := fun _ => false
  initLight := colorA
  compute := fun v =>
    let r := threeColourRule v
    (fun _ => false, r.1, r.2)

/-- Admissibility read from the parts; definitionally equal to the former statement. -/
theorem planeAlgorithm_admissible :
    LightConstraint parts_lights_ssync.memory.access (PlaneAlgo.system axes_lights_ssync planeAlgorithm) ∧
      parts_lights_ssync.algorithm.holds planeAlgorithm ∧ TeamOk goal_lights_ssync.team 3 := by
  refine ⟨lightConstraint_both _, ?_, ?_⟩
  · intro s s' v
    rfl
  · simp [TeamOk, goal_lights_ssync, GatherThreePlus]

/-- The native algorithm as an element of the generated survey model. -/
noncomputable def algorithm : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Algo :=
  ⟨3, PlaneProgram.ofAlgo planeAlgorithm, ⟨planeAlgorithm_admissible.1, fun _ => planeAlgorithm_admissible.2.1,
      planeAlgorithm_admissible.2.2⟩⟩

@[simp] theorem algorithm_agents : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).agents algorithm = 3 := rfl

@[simp] theorem algorithm_colours : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).colours algorithm = 3 := rfl

end MobilityMatters.Variants.Gathering.ThreeColourWitness
