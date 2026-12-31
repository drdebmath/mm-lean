module

public import MobilityMatters.Survey.LeaderElectionPlane.ModelSanity
public import MobilityMatters.Formalization.Claims.LeaderElectionPlane.Disoriented

@[expose] public section

/-!
# Leader election in the plane, variant `disoriented`: the model and its lower-bound row

HAND-WRITTEN (hub task 6825).  Source: [Dieudonne2013Geoleader] (arXiv 1202.4486).

## The model

`model_disoriented` is the static-decision model `Assemble.Plane.Decision.model` at the axes of the
variant.  The robots (the source's sensors) do not move: each takes one snapshot of all the
positions in its own frame and decides whether it is the leader.  The program may depend on the
number of robots.  Scheduler, movement, memory and multiplicity keep their level-0 values, and the
static decision does not read them.

**Frames.**  The variant is "with or without chirality", and the survey records no value of the
axis, so the model takes the level-0 value `frames = none`: the adversary may give every robot any
similarity, reflections included.  The remark after Theorem 3.13 is in the source's section 3, with
chirality.  The adversary's two frames here differ by a half-turn, which keeps the handedness (and
the unit), so the same proof covers both values: `questionOn_two` and `no_program_elects_two` hold
for `none` and `chirality`, and `lb_two_chirality` is the row's statement with chirality.

## Deviations from the source

* (a) **Quantifier.**  The row is uniform: no single program elects on all teams of two.  The source
  speaks of each configuration of two robots, which is stronger; `no_program_elects_two` states and
  proves that form.
* (b) **Agreement.**  The source asks the robots to agree on one robot `L`; here every robot decides
  whether it is `L`.  Robots that agree on `L` also decide this, so the impossibility here gives the
  source's.  This transfer is argued here only; it is NOT a Lean theorem.
* (c) **No solved instance in the class.**  By `no_program_elects_two` no instance of the row's class
  is solved by any program, so `QuestionOn.Met` is false on it, as for every impossibility that holds
  instance by instance.  That the model is not degenerate is shown on three robots
  (`model_disoriented_solvable`).

## Rows

| source | Lean name | status |
|---|---|---|
| assumptions of the variant | `model_disoriented_assumptions` | PROVED |
| lower-bound row 0, teams of two (remark after Thm 3.13, p. 10) | `obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model` | PROVED, from `every_program_fails_two` |
| the class of the row is inhabited | `obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model_inhabited` | PROVED |
| the same remark for every configuration of two robots, with and without chirality | `no_program_elects_two` | PROVED |
| the row's statement with chirality | `lb_two_chirality` | PROVED |
| some program elects on some admitted instance (three robots) | `model_disoriented_solvable` | PROVED |
| result row, characterisation (Thms 4.15 and 4.17, p. 14) | none | NOT STATED (generated file; outside this task) |
| optimality of `colours` and `time` | none | NOT STATED (generated file) |
-/

namespace MobilityMatters.Survey.LeaderElectionPlane.DisorientedModel

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.LeaderElectionPlane.ModelSanity

noncomputable section

/-- The axes of the variant `disoriented`: no agreement on the frames. -/
def axes_disoriented : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The model of the variant `disoriented`: the static decision over its axes. -/
def model_disoriented : Model := Decision.model axes_disoriented

/-- The model has the assumptions the survey records for the variant. -/
theorem model_disoriented_assumptions : model_disoriented.assumptions = Claims.leader_election_plane.assumptions_disoriented := rfl

/-- The same axes, with a common handedness (the source's section 3). -/
def axes_disoriented_chirality : PlaneAxes := { axes_disoriented with frames := .chirality }

/-- Every program written for two robots admits the two-robot instance. -/
theorem admits_twoWorld (prog : Decision.DecisionProgram) (hk : prog.k = 2) :
    model_disoriented.admits prog twoWorld := ⟨hk, startOk_twoWorld _⟩

/-- The class of the teams of two is inhabited by an admitted instance. -/
theorem obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model_inhabited :
    QuestionOn.Inhabited model_disoriented (fun w => model_disoriented.team w = 2) :=
  ⟨allSame true 2, twoWorld, admits_twoWorld _ rfl, rfl⟩

/-- No program elects on all the teams of two, whichever of the two frames axes is taken. -/
theorem questionOn_two (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited)
    (hfr : axes.frames = .none ∨ axes.frames = .chirality)
    (a c b t : Bound (Decision.model axes).World) :
    QuestionOn (Decision.model axes) (fun w => (Decision.model axes).team w = 2) a c b t := by
  refine QuestionOn.of_forall fun prog ⟨w, hw, hp⟩ => ?_
  have hk : prog.k = 2 := hw.1.trans hp
  exact ⟨twoWorld, ⟨hk, startOk_twoWorld axes⟩, rfl,
    every_program_fails_two axes hop hvis hfr prog⟩

/-- **The survey's row** at the model. -/
theorem obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model :
    Claims.leader_election_plane.obligation_lb_Dieudonne2013Geoleader_disoriented_0
      model_disoriented model_disoriented_assumptions :=
  questionOn_two axes_disoriented rfl rfl (Or.inl rfl) _ _ _ _

/-- The same impossibility for sensors with chirality. -/
theorem lb_two_chirality :
    QuestionOn (Decision.model axes_disoriented_chirality)
      (fun w => (Decision.model axes_disoriented_chirality).team w = 2)
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  questionOn_two axes_disoriented_chirality rfl rfl (Or.inr rfl) _ _ _ _

/-- The frame centred on `o`, with the global axes. -/
def frameAt (o : P) : Frame where
  origin := o
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- The frame centred on `o`, turned by a half-turn. -/
def frameTurned (o : P) : Frame where
  origin := o
  scale := 1
  scale_pos := one_pos
  R := -1
  orthogonal := by simp

/-- The adversary's frames on any two robots: each centred on its robot, half a turn apart. -/
def turnedFrames (c : Config 2) : Fin 2 → Frame := ![frameAt (c 0), frameTurned (c 1)]

/-- The half-turn keeps the handedness: the frames are admissible with and without chirality. -/
theorem turnedFrames_admissible (axes : PlaneAxes)
    (hfr : axes.frames = .none ∨ axes.frames = .chirality) (c : Config 2) :
    Decision.FramesAdmissible axes (turnedFrames c) := by
  intro i
  rcases hfr with h | h
  · rw [h]; exact Subgroup.mem_top _
  · rw [h]
    refine mem_chiralityFrames_similarity.2 ?_
    fin_cases i
    · simp [turnedFrames, frameAt]
    · simp [turnedFrames, frameTurned, Matrix.det_neg]

/-- Each robot sits at its own origin. -/
theorem turned_own (c : Config 2) (i : Fin 2) : (turnedFrames c i).toLocal (c i) = 0 := by
  fin_cases i <;> simp [turnedFrames, frameAt, frameTurned, Frame.toLocal]

/-- Each robot sees the other at the same local point. -/
theorem turned_other (x y : P) : (frameAt x).toLocal y = (frameTurned y).toLocal x := by
  ext m
  fin_cases m <;>
    simp [frameAt, frameTurned, Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two robots have the same snapshot. -/
theorem turned_view (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited) (c : Config 2) (i : Fin 2) :
    Decision.decisionView axes (turnedFrames c i) c i =
      Decision.decisionView axes (turnedFrames c 0) c 0 := by
  simp only [Decision.decisionView, hop, hvis, PlaneVisibility.visibility, visiblePositions,
    visibleRobots_two, turned_own]
  fin_cases i
  · rfl
  · simp [turnedFrames, turned_other]

/-- **The source's remark, for every configuration of two robots**: no program elects there. -/
theorem no_program_elects_two (axes : PlaneAxes) (hop : axes.opacity = .transparent)
    (hvis : axes.visibility = .unlimited)
    (hfr : axes.frames = .none ∨ axes.frames = .chirality) (prog : Decision.DecisionProgram)
    (w : PlaneWorld) (hw : (Decision.model axes).team w = 2) :
    ¬ (Decision.model axes).Solves prog w := by
  obtain ⟨k, inst⟩ := w
  obtain rfl : k = 2 := hw
  refine Decision.not_solves_of_agreeing axes prog _ le_rfl (turnedFrames inst.start)
    (turnedFrames_admissible axes hfr _) (fun i j => ?_)
  have key : ∀ m : Fin 2, Decision.decisionOf axes prog inst.start (turnedFrames inst.start) m =
      Decision.decisionOf axes prog inst.start (turnedFrames inst.start) 0 := by
    intro m
    simp only [Decision.decisionOf, turned_own, turned_view axes hop hvis]
  exact (key i).trans (key j).symm

/-- The model is not degenerate: the longest-side rule elects on a scalene triangle. -/
theorem model_disoriented_solvable : model_disoriented.Solves longestSide triWorld :=
  longestSide_solves axes_disoriented rfl rfl

end

end MobilityMatters.Survey.LeaderElectionPlane.DisorientedModel
