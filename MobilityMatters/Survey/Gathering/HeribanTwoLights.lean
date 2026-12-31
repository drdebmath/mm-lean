module

public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Variants.Gathering.TwoFcomConvergence

@[expose] public section

/-!
# Heriban's two-light rendezvous, in the plane's round semantics

Algorithm 1 of Heriban et al. (2018), specialised to two robots.  The plane's
ASYNC executions were atomic rounds until 10 Nov 2026; since 11 Nov 2026 they are event runs
(`Assemble/PlaneEventModel.lean`), and the rows rest on the event-level proof
`HeribanTwoLightsAsync.gathersN` (`HeribanTwoLightsAsyncNonRigid.lean`).  This module gives the
program and its round step.
-/

namespace MobilityMatters.Survey.Gathering.HeribanTwoLights

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoRobotNormalised
open MobilityMatters.Variants.Gathering.TwoColourProgram
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other other_ne eq_or_eq_other)

abbrev Config := Fin 2 → P × Fin 2
abbrev View := planeView .none .both 2 2

def white : Fin 2 := 0
def black : Fin 2 := 1

/-- The colour and destination of Algorithm 1, on global or local coordinates. -/
noncomputable def rule (p q : P) (a b : Fin 2) : Fin 2 × P :=
  if a = white then
    if p = q then (a, p)
    else if b = white then (black, Plane.midpoint p q) else (a, q)
  else if b = black then (white, p) else (a, p)

/-- In a full-light view the set also contains the observer's pair.  Erasing
that pair leaves the other pair unless it is identical, in which case the
observer's pair is the correct fallback. -/
noncomputable def observedOther (v : View) : P × Fin 2 :=
  let own := (v.own, v.ownLight.getD white)
  if h : (v.othersLights.erase own).Nonempty then Classical.choose h else own

noncomputable def localRule (v : View) : Fin 2 × P :=
  rule v.own (observedOther v).1 (v.ownLight.getD white) (observedOther v).2

noncomputable def planeAlgorithm : PlaneAlgo axes_two_lights 2 where
  c := 2
  init := fun _ => false
  initLight := white
  compute := fun v => let r := localRule v; (fun _ => false, r.1, r.2)

/-- `planeAlgorithm` is admissible for `parts_two_lights`: it meets the light constraint of the full
lights, its output does not depend on the internal state, and its team of two robots is allowed.
Used to define `algorithm` in `HeribanTwoLightsSolves`. -/
theorem planeAlgorithm_admissible : parts_two_lights.AlgoAdmissible axes_two_lights goal_two_lights
    planeAlgorithm := by
  refine ⟨lightConstraint_both _, ?_, rfl⟩
  intro s s' v
  rfl

noncomputable def actualView (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) : View :=
  planeSnapshot.view .both
    ((planeLightSystem 2 .none .unlimited (.nonRigid 1) .both 2).look adv cfg i)

/-- In the view `actualView adv cfg i`, the visible lights are the set of the two robots' pairs
(position in the frame `adv.frames i`, colour): the pair of `i` itself and the pair of `other i`.
The two pairs coincide when the robots share both position and colour. Used in
`observedOther_actual`. -/
theorem actual_othersLights (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    (actualView adv cfg i).othersLights =
      {((adv.frames i).toLocal (cfg i).1, (cfg i).2),
       ((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map, Finset.mem_val,
    visibleRobots, Finset.mem_filter, Finset.mem_univ, Visibility.Sees, SeesUnlimited,
    and_true, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · rcases eq_or_eq_other i j with rfl | rfl
      · exact absurd rfl hj
      · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨other i, other_ne i, h.symm⟩

/-- On the view `actualView adv cfg i`, `observedOther` returns the pair of the robot `other i`: its
position in the frame `adv.frames i` and its colour. This holds also when that pair equals the pair
of `i`. Used in `native_rule`. -/
theorem observedOther_actual (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    observedOther (actualView adv cfg i) =
      ((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2) := by
  let a := ((adv.frames i).toLocal (cfg i).1, (cfg i).2)
  let b := ((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)
  have hset : (actualView adv cfg i).othersLights = {a, b} := actual_othersLights adv cfg i
  have hown : ((actualView adv cfg i).own, ((actualView adv cfg i).ownLight).getD white) = a := rfl
  unfold observedOther
  rw [hown, hset]
  dsimp only
  change (if h : ({a, b} : Finset (P × Fin 2)).erase a |>.Nonempty then Classical.choose h else a) = b
  by_cases h : b = a
  · rw [h]
    simp
  · have hs : ({a, b} : Finset (P × Fin 2)).erase a = {b} := by simp [h, Ne.symm h]
    rw [hs]
    have hn : ({b} : Finset (P × Fin 2)).Nonempty := Finset.singleton_nonempty b
    rw [dif_pos hn]
    exact Finset.mem_singleton.mp (Classical.choose_spec hn)

/-- Algorithm 1 does not depend on the frame: `localRule` on the view `actualView adv cfg i`, with
its destination mapped back by `(adv.frames i).toGlobal`, gives the colour and destination of `rule`
on the global positions and colours of `i` and `other i`. Used in `native_step` and in
`HeribanTwoLightsAsync`. -/
theorem native_rule (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    ((localRule (actualView adv cfg i)).1,
      (adv.frames i).toGlobal (localRule (actualView adv cfg i)).2) =
      rule (cfg i).1 (cfg (other i)).1 (cfg i).2 (cfg (other i)).2 := by
  have hinj : (adv.frames i).toLocal (cfg i).1 = (adv.frames i).toLocal (cfg (other i)).1 ↔
      (cfg i).1 = (cfg (other i)).1 := by
    constructor
    · intro h
      simpa only [Frame.toGlobal_toLocal] using congrArg (adv.frames i).toGlobal h
    · intro h; rw [h]
  have hp : (actualView adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := rfl
  have hc : (actualView adv cfg i).ownLight.getD white = (cfg i).2 := rfl
  simp only [localRule, observedOther_actual, hp, hc, rule, hinj]
  split_ifs <;> simp only [Frame.toGlobal_toLocal, Frame.toLocal_toGlobal_midpoint]

noncomputable def step (δ : ℝ) (act : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) : Config :=
  fun i => if i ∈ act then
    (stopPoint (cfg i).1 (rule (cfg i).1 (cfg (other i)).1 (cfg i).2 (cfg (other i)).2).2 (τ i) δ,
      (rule (cfg i).1 (cfg (other i)).1 (cfg i).2 (cfg (other i)).2).1) else cfg i

/-- One round of the engine running `planeAlgorithm`, read on positions and colours, is the global
round `step` with `δ = 1`, for every activated set `act`, every adversary choice `adv` (its stops
enter as `adv.travel`) and every configuration `cfg`. Used in `native_gathers` of
`HeribanTwoLightsSolves`. -/
theorem native_step (act : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system axes_two_lights planeAlgorithm)
      (planeState axes_two_lights.memory)) :
    (fun i => (Common.step (PlaneAlgo.system axes_two_lights planeAlgorithm)
      (PlaneAlgo.algorithm axes_two_lights planeAlgorithm) act adv cfg i).1) =
      step 1 act adv.travel (fun i => (cfg i).1) := by
  funext i
  by_cases hi : i ∈ act
  · simp only [Common.step, hi, ↓reduceIte, step]
    rw [← native_rule adv (fun j => (cfg j).1) i]
    rfl
  · simp only [Common.step, hi, ↓reduceIte, step]

end MobilityMatters.Survey.Gathering.HeribanTwoLights
