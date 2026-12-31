module

public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Formalization.Bound.Gathering.TwoLights

@[expose] public section

/-!
# `two-lights`: one colour does not suffice, over the variant's own model

Row 34 of the family `gathering`, bound to `model_two_lights` (two robots, full lights, ASYNC event
runs, non-rigid moves, **arbitrary initial colours**).

Source: [Viglietta2013Rendezvous], Proposition 1.1, pp. 3-4: "If only one color is available,
Rendezvous is solvable in non-rigid FSynch and unsolvable in rigid SSynch."

| source | Lean name | status |
|---|---|---|
| [Viglietta2013Rendezvous] Prop. 1.1, p. 3, one colour, as the row `obligation_lb_Viglietta2013Rendezvous_two_lights_0` over `model_two_lights` | `obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_proved` | PROVED |
| the same, for each start with two distinct points and each pair of initial colours | `one_colour_not_solves` | PROVED |
| one-colour programs exist in the model and cover a start of two distinct points | `one_colour_covers` | PROVED |
| Prop. 1.1 in the source's own model (rigid SSYNC, fixed symmetric axes) | | NOT STATED |
| Prop. 1.1, first half (one colour solves rendezvous in non-rigid FSYNC) | | NOT STATED |

**What was already there.**  `HeribanTwoLights.obligation_lb_Viglietta2013Rendezvous_two_lights_0_discharged`
(`HeribanTwoLightsSolves.lean`) is a proof over `model_two_lights` as well: it transfers the
impossibility of the sibling `model_two_lights_program_lights` (initial colours chosen by the
program) by `questionOnT_of_old`.  This file does not claim a new result for the row.  It gives the
proof under the bound name and a stronger form, for every start and every initial colouring.

**The difference between the two models** is the initial colours: the instance chooses them in
`model_two_lights`.  A palette of one colour has one initial colouring (`initialConf_eq`), so a
one-colour program has the same runs in both models, and the normalised-frame adversary of
`TwoRobotNormalised.lights_one_not_solves` applies.

**Relation to the source.**  The model's adversary is stronger than the one of Prop. 1.1: moves
are non-rigid, the runs are ASYNC, and each Look may use a new similarity frame.  The row is
therefore weaker than Prop. 1.1.  The adversary is the library's, not the paper's (the paper uses
fixed axes in opposite directions).

**Non-vacuity.**  `one_colour_covers` here; the two-colour solver of the same model is
`HeribanTwoLights.algorithmU_solves` (both are in `HeribanTwoLights.nonvacuousT`).
-/

namespace MobilityMatters.Survey.Gathering.TwoLightsLowerAtModel

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
  MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
  MobilityMatters.Survey.Gathering.TwoRobotNormalised
open MobilityMatters.Assemble.PlaneArbitraryLights (LightWorld initialConf)
open MobilityMatters.Assemble.PlaneArbitraryLights.Compose (EventAdmitted liftWorld
  solves_old_of_new uniformRun_eq covers_lift)

/-- **One colour has one initial colouring**: the start of a run of a one-colour program does not
depend on the colours of the instance. -/
theorem initialConf_eq (b : PlaneWorld) (i i' : Fin b.1 → ℕ) {k : ℕ}
    (alg : PlaneAlgo axes_two_lights k) (hc : alg.c ≤ 1) (h : b.1 = k) :
    initialConf axes_two_lights alg ⟨b, i⟩ h = initialConf axes_two_lights alg ⟨b, i'⟩ h := by
  have hs : Subsingleton (Fin alg.c) :=
    ⟨fun x y => Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
  funext j
  exact congrArg (fun l => ((b.2.start (Fin.cast h.symm j), l), alg.init))
    (@Subsingleton.elim (Fin alg.c) hs _ _)

/-- A one-colour program that solves an instance solves it from every initial colouring. -/
theorem solves_recolour (u : model_two_lights.Algo) (hc : u.1.c ≤ 1) (b : PlaneWorld)
    (i i' : Fin b.1 → ℕ)
    (hwf : (parts_two_lights.readings axes_two_lights goal_two_lights).wellFormed b)
    (h : model_two_lights.Solves u ⟨⟨b, i⟩, hwf⟩) :
    model_two_lights.Solves u ⟨⟨b, i'⟩, hwf⟩ := by
  have hev : (parts_two_lights.readings axes_two_lights goal_two_lights).events := ⟨rfl, rfl⟩
  simp only [model_two_lights, Assemble.PlaneArbitraryLights.Compose.composeT, hev,
    ↓reduceIte] at h ⊢
  intro r d hd
  refine h r d ?_
  unfold EventAdmitted at hd ⊢
  rw [initialConf_eq b i i' _ hc rfl]
  exact hd

/-- **One colour never suffices**: over `model_two_lights`, no one-colour program solves any
instance whose robots start at two distinct points, whatever the initial colours. -/
theorem one_colour_not_solves (u : model_two_lights.Algo) (w : model_two_lights.World)
    (hc : model_two_lights.coloursAt u w ≤ 1) (hw : Function.Injective w.1.base.2.start) :
    ¬ model_two_lights.Solves u w := by
  obtain ⟨⟨⟨k, inst⟩, init⟩, hwf⟩ := w
  obtain rfl : k = 2 := hwf.1
  intro hS
  have hne : inst.start 0 ≠ inst.start 1 := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (hw h)
  have hold := solves_old_of_new axes_two_lights goal_two_lights parts_two_lights rfl u
    ⟨⟨2, inst⟩, hwf⟩ (solves_recolour u hc ⟨2, inst⟩ init _ hwf hS)
  change (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Solves
    (Compose.uniformRun axes_two_lights goal_two_lights
      (parts_two_lights.readings axes_two_lights goal_two_lights)
      (parts_two_lights.admitsIdle axes_two_lights goal_two_lights rfl) u () 2)
    ⟨⟨2, inst⟩, hwf⟩ at hold
  rw [uniformRun_eq axes_two_lights goal_two_lights parts_two_lights rfl u 2 hwf.1] at hold
  exact lights_one_not_solves (mv := .nonRigid 1) (sch := .async) goal_two_lights rfl (Or.inr rfl)
    ((u.1.run 2).at inst.pattern) hc
    (Compose.Parts.algoAdmissible_at _ (u.2 2 hwf.1) _) inst hwf hne hold

/-- The two-point start `(0, 0)`, `(1, 0)`, both robots with colour `0`. -/
noncomputable def twoPoint : model_two_lights.World :=
  ⟨⟨⟨2, inst2⟩, fun _ => 0⟩,
    wf_inst2 (mem := .lights) (mv := .nonRigid 1) (sch := .async) goal_two_lights rfl rfl⟩

/-- **Row 34** ([Viglietta2013Rendezvous], Proposition 1.1, p. 3), at the variant's own model: no
program with at most one colour solves every instance. -/
theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_proved :
    Claims.gathering.obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model := by
  rintro ⟨u, C, -, hc, -, -, hs⟩
  exact one_colour_not_solves u twoPoint (hc _ ⟨⟨trivial, trivial⟩, trivial⟩) inst2_injective
    (hs _ ⟨⟨trivial, trivial⟩, trivial⟩)

/-- **The row is not vacuous**: a one-colour program is in the model and covers a start of two
distinct points. -/
theorem one_colour_covers :
    ∃ (u : model_two_lights.Algo) (w : model_two_lights.World),
      Covers model_two_lights .finite 0 u w ∧ model_two_lights.coloursAt u w = 1 ∧
        Function.Injective w.1.base.2.start := by
  obtain ⟨alg, w, hw, hc, hinj⟩ := small_admitted (mem := .lights) (mv := .nonRigid 1)
    (sch := .async) goal_two_lights rfl rfl (by decide)
  obtain ⟨u, -, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  obtain ⟨hcov, hcol⟩ := covers_lift axes_two_lights goal_two_lights parts_two_lights rfl u w
  exact ⟨u, liftWorld parts_two_lights rfl u.1 w, hcov, hcol.trans (hcu.trans hc), hinj⟩

end MobilityMatters.Survey.Gathering.TwoLightsLowerAtModel
