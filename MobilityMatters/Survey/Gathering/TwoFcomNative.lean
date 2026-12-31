module

public import MobilityMatters.Variants.Gathering.TwoFcomRendezvous
public import MobilityMatters.Survey.Gathering.Models.TwoFcomSsync

@[expose] public section

/-!
# The native engine runs Algorithm 3 of Flocchini et al.

Source: Flocchini2016Constant (arXiv:1306.1956v1), Algorithm 3 and Theorem 16
(PDF pp. 12--13): two robots with an external light (FCOM) of three colours
`A`, `B`, `C`.  The analytical round of `TwoFcomRendezvous.lean` reads the
colours of the other robot off the global configuration; this module runs the
same rule as a program of the plane engine, in the survey's generated model
`(assemble axes_two_fcom_ssync goal_two_fcom_ssync)` (memory `fcom`, frames `none`, movement `nonRigid 1`,
no multiplicity detection, unlimited visibility), and shows that one engine
round projects, position and light, onto the analytical round `step 1`.

The engine's *Look* under the access level `.others` lists the positions and
colours of the other robots only (`planeLightSystem`, branch `.others`:
`ownLight := none`, and `visibleRobots` keeps the robots `j ≠ i`).  With two
robots the external-light view is the singleton of the other robot, in the
observer's own frame; the program reads it off with `otherSeen`.  The
destination of Algorithm 3 commutes with every frame (the midpoint, the own
position and the other's position are all equivariant), which is what
`native_rule` records.

| Source item | Lean declaration | Status |
|---|---|---|
| the external-light view of the robots (§2, FCOM) | `FcomView`, `otherSeen` | DEFINED |
| Algorithm 3 as a program on the view | `fcomRule` | DEFINED |
| Algorithm 3 as an algorithm of the engine | `fcomAlgorithm` | DEFINED |
| FCOM: a robot reads the other lights, not its own (§2) | `lightConstraint_others_planeLightSystem` | PROVED |
| the algorithm fits the axes and the goal of the variant | `fcomAlgorithm_admissible` | PROVED |
| the actual view of a robot | `actualView`, `actual_own`, `actual_othersLights`, `otherSeen_actual` | PROVED |
| Algorithm 3 is frame independent (class `L`) | `native_rule` | PROVED |
| one engine round is one analytical round | `native_step` | PROVED |
| Theorem 16 for native executions, the algorithm of the model and the claim | `TwoFcomSolves.lean` | separate module |
-/

namespace MobilityMatters.Survey.Gathering.TwoFcomNative

open Classical MobilityMatters
-- `Plane.other` and `Common.step` clash with the `other` and `step` of the
-- analytical module; the statements below use the analytical ones.
open MobilityMatters.Common hiding step
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous

/-- The view of an FCOM robot of a two-robot team with three colours, without
multiplicity detection: own local position, the seen positions, no own light,
and the local positions and colours of the other robots (§2, FCOM). -/
abbrev FcomView := planeView .none .others 3 2

/-- The other robot's reported position and colour: the unique element of the
external-light view.  The fallback (own position, colour `A`) is never used
with two robots (`actual_othersLights`). -/
noncomputable def otherSeen (v : FcomView) : P × Fin 3 :=
  if h : v.othersLights.Nonempty then Classical.choose h else (v.own, cA)

/-- Algorithm 3 on the external-light view: new colour and local destination
(lines 1--8). -/
noncomputable def fcomRule (v : FcomView) : Fin 3 × P :=
  (nextColour (otherSeen v).2, dest v.own (otherSeen v).1 (otherSeen v).2)

/-- The native program: three colours, every robot initially `A` (any initial
colouring works, Theorem 16; the model fixes one).  The private state is
carried by the engine and ignored by the program. -/
noncomputable def fcomAlgorithm : PlaneAlgo axes_two_fcom_ssync 2 where
  c := 3
  init := fun _ => false
  initLight := cA
  compute := fun v => let r := fcomRule v; (fun _ => false, r.1, r.2)

/-- The FCOM look reads positions and the other robots' lights only (§2: the
external light).  This is `planeLightSystem_fcom` of `Plane/LCM.lean`, restated
under the name the FCOM lanes use. -/
theorem lightConstraint_others_planeLightSystem (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (c : ℕ) :
    LightConstraint .others (planeLightSystem n d vis mv .others c) :=
  planeLightSystem_fcom n d vis mv c

/-- Algorithm 3 is admissible for the variant "Rendezvous, external light
(FCOM), SSYNC": its look obeys the FCOM constraint, its program is state-blind,
and its team is two. -/
theorem fcomAlgorithm_admissible :
    parts_two_fcom_ssync.AlgoAdmissible axes_two_fcom_ssync goal_two_fcom_ssync fcomAlgorithm := by
  refine ⟨lightConstraint_others_planeLightSystem _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · exact rfl

/-- The actual view of robot `i`: the engine's look under the access level
`.others`, with the frame forgotten. -/
noncomputable def actualView (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) : FcomView :=
  planeSnapshot.view .others
    ((planeLightSystem 2 .none .unlimited (.nonRigid 1) .others 3).look adv cfg i)

/-- The own position of the actual view is the robot's position in its frame. -/
theorem actual_own (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    (actualView adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := rfl

/-- The external-light view of robot `i` lists exactly the other robot, in
`i`'s frame. -/
theorem actual_othersLights (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    (actualView adv cfg i).othersLights =
      {((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [visibleColoredRobots, Multiset.mem_map, Finset.mem_val, visibleRobots,
    Finset.mem_filter, Finset.mem_univ, Visibility.Sees, SeesUnlimited, and_true, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases eq_or_eq_other i j with rfl | rfl
    · exact absurd rfl hj
    · exact h.symm
  · intro h
    exact ⟨other i, other_ne i, h.symm⟩

/-- What robot `i` reads as the other robot is the other robot, in `i`'s frame. -/
theorem otherSeen_actual (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    otherSeen (actualView adv cfg i) =
      ((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2) := by
  have hne : (actualView adv cfg i).othersLights.Nonempty := by
    rw [actual_othersLights]
    exact Finset.singleton_nonempty _
  have hmem : Classical.choose hne ∈
      ({((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} : Finset (P × Fin 3)) :=
    Eq.mp (congrArg (fun s => Classical.choose hne ∈ s) (actual_othersLights adv cfg i))
      (Classical.choose_spec hne)
  unfold otherSeen
  rw [dite_eq_left hne]
  exact Finset.mem_singleton.mp hmem

/-- The native rule, read back in global coordinates, is the analytical rule:
Algorithm 3 is frame independent (the paper's class `L`). -/
theorem native_rule (adv : PlaneAdv 2) (cfg : Config) (i : Fin 2) :
    ((fcomRule (actualView adv cfg i)).1, (adv.frames i).toGlobal (fcomRule (actualView adv cfg i)).2)
      = rule cfg i := by
  simp only [fcomRule, otherSeen_actual, actual_own, rule]
  refine Prod.ext rfl ?_
  show (adv.frames i).toGlobal (dest ((adv.frames i).toLocal (cfg i).1)
    ((adv.frames i).toLocal (cfg (other i)).1) (cfg (other i)).2) =
      dest (cfg i).1 (cfg (other i)).1 (cfg (other i)).2
  unfold dest
  split_ifs
  · exact Frame.toLocal_toGlobal_midpoint _ _ _
  · exact Frame.toGlobal_toLocal _ _
  · exact Frame.toGlobal_toLocal _ _

/-- Position-and-light projection of one engine round is the analytical round
`step 1`: the move under `.nonRigid 1` is the stopping point towards the global
destination, and the new light is the one of the rule. -/
theorem native_step (active : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system axes_two_fcom_ssync fcomAlgorithm)
      (planeState axes_two_fcom_ssync.memory)) :
    (fun i => (Common.step (PlaneAlgo.system axes_two_fcom_ssync fcomAlgorithm)
      (PlaneAlgo.algorithm axes_two_fcom_ssync fcomAlgorithm) active adv cfg i).1) =
      step 1 active adv.travel (fun i => (cfg i).1) := by
  funext i
  by_cases hi : i ∈ active
  · simp only [Common.step, hi, ↓reduceIte, Variants.Gathering.TwoFcomRendezvous.step]
    rw [← native_rule adv (fun j => (cfg j).1) i]
    rfl
  · simp only [Common.step, hi, ↓reduceIte, Variants.Gathering.TwoFcomRendezvous.step]

end MobilityMatters.Survey.Gathering.TwoFcomNative
