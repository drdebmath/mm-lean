module

public import MobilityMatters.Survey.UniversalPatternFormation.Models.Sequential
public import MobilityMatters.Formalization.Bound.UniversalPatternFormation.Sequential
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Universal pattern formation, variant `sequential`: model-level sanity

Hub task 1418 (follow-up (iii) and point 4 of the acceptance of hub task 716).  The sanity facts
of #716 (`Assemble/Plane/Assumptions/Family/UniversalPatternFormation/Goal.lean`, S1 and S2) are
at the level of the goal's reading, and the runs they exhibit never activate a robot.  Here the
facts are proved **over the generated model** `model_sequential`
(`Survey/UniversalPatternFormation/Models/Sequential.lean`), with a run that is admitted by the
model: it starts at the instance, its schedule is **sequential and fair** (robot `t mod 2` in
round `t`, `altSched`), its frames are allowed (the global frame, unit `1`), and it is
fault-free.  Every round activates a robot, which runs the idle program (it stays where it is).

* **meets** (S1): two robots at distinct points `p`, `q`, pattern `{p, q}`: the idle program
  solves the instance (every admitted run meets UPF\*) and some admitted run exists;
* **fails** (S2): both robots at one point `p`, pattern `{p, q}` (`q ≠ p`): the idle program
  does not solve the instance, and no admitted run meets UPF\*, while an admitted run exists.

Both instances are worlds of the model: two robots (`team = any`, so `n ≥ 2`), a set pattern of
two points (`2 ≤ |P̂| ≤ n`, §2.3 p.5 of [Flocchini2026Universal]), an arbitrary start (the start
of S2 has a multiplicity point, allowed by the abstract, p.1).

**The two rows (proof route).**  In the team-from-instance model the declared colours of every
program are `0` (`colours_eq_zero`), the agents, bits and time bounds of the row are `finite`
(`True`), so both rows of the variant reduce to the same statement: **some uniform program
admits an instance and solves every instance** (`obligation_Flocchini_iff_solver`,
`obligation_optimal_colours_iff_solver`, `rows_equivalent`).  That statement is
[Flocchini2026Universal] Theorems 2-3; it is STATED ONLY here (the route is posted on the task).

| source / brief item | Lean name | status |
|---|---|---|
| the idle program as a program of the model | `idleU`, `idleU_run`, `idleUniformRun` | DEFINED / PROVED |
| a fair sequential schedule of two robots | `altSched`, `altSched_sequential` | PROVED |
| an admitted run of the idle program from any two-robot instance | `idleRun`, `idleRun_admitted` | PROVED |
| the S1 instance is a world of the model and admitted | `twoW`, `admits_twoW` | PROVED |
| S1: the idle program solves it; some admitted run meets UPF\* | `idle_solves_twoW`, `idle_goal_twoW` | PROVED |
| the S2 instance is a world of the model and admitted | `allW`, `admits_allW` | PROVED |
| S2: the idle program does not solve it; no admitted run meets UPF\* | `idle_not_solves_allW`, `idle_not_goal_allW` | PROVED |
| colours of every program are `0` | `colours_eq_zero` | PROVED |
| `obligation_Flocchini2026Universal_sequential_0_at_model` iff a solver exists | `obligation_Flocchini_iff_solver` | PROVED |
| `obligation_optimal_colours_sequential_at_model` iff a solver exists | `obligation_optimal_colours_iff_solver` | PROVED |
| the two rows are equivalent | `rows_equivalent` | PROVED |
| [Flocchini2026Universal] Theorems 2-3 (a solver exists) | — | STATED ONLY |
-/

namespace MobilityMatters.Survey.UniversalPatternFormation.ModelSanity

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.UniversalPatternFormation.Models
open MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal
  (twoWorld allAtWorld start_twoRobots start_allAt_pair idle_meets_twoRobots idle_fails_allAt)

noncomputable section

/-! ## The idle program of the model -/

/-- **The idle program**: every robot stays where it is. -/
def idleU : UniformAlgo (parts_sequential.readings axes_sequential goal_sequential)
    goal_sequential :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_sequential 0)),
    Parts.uniform_admissible parts_sequential axes_sequential goal_sequential rfl _⟩

/-- The idle program run by `k` robots is the idle algorithm of `k` robots. -/
theorem idleU_run (k : ℕ) :
    idleU.1.run k = PlaneProgram.ofAlgo (idlePlaneAlgo axes_sequential k) := rfl

/-- The idle program, run by a team the family allows. -/
theorem idleUniformRun (k : ℕ) (hk : TeamOk goal_sequential.team k) :
    uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) idleU () k =
    ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_sequential k),
      parts_sequential.admitsIdle axes_sequential goal_sequential rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- The sequential scheduler selects the round runs, not the event runs. -/
theorem not_events : ¬ (parts_sequential.readings axes_sequential goal_sequential).events :=
  fun h => (Assemble.Plane.Assumptions.Model.Scheduler.Sequential.eventGuard_iff).1 h.1

/-! ## An admitted run with a fair sequential schedule -/

/-- **The fair sequential schedule of two robots**: robot `t mod 2` in round `t`. -/
def altSched : RoundSchedule (Fin 2) := fun t => {⟨t % 2, Nat.mod_lt _ (by norm_num)⟩}

/-- The schedule is sequential (one robot per round) and fair (each robot infinitely often). -/
theorem altSched_sequential : IsSequential altSched := by
  refine ⟨fun t => ⟨_, rfl⟩, fun a t => ⟨2 * t + a.val, by omega, ?_⟩⟩
  show a ∈ ({⟨(2 * t + a.val) % 2, _⟩} : Set (Fin 2))
  rw [Set.mem_singleton_iff]
  have ha := a.isLt
  ext
  simp only
  omega

/-- The adversary's choice in every round: the global frame, full moves. -/
def compassAdv : PlaneAdv 2 := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The configurations of the idle program from the instance `w` under `altSched`. -/
def idleConf (w : PlaneInstance 2) : ℕ →
    Configuration (PlaneAlgo.system axes_sequential (idlePlaneAlgo axes_sequential 2))
      (planeState axes_sequential.memory)
  | 0 => PlaneInstance.initialConf axes_sequential _ rfl w
  | t + 1 => step (PlaneAlgo.system axes_sequential (idlePlaneAlgo axes_sequential 2))
      (PlaneAlgo.algorithm axes_sequential (idlePlaneAlgo axes_sequential 2)) (altSched t)
      compassAdv (idleConf w t)

/-- **The run of the idle program** from the instance `w`, under `altSched`: every round
activates one robot, which performs its Look-Compute-Move cycle. -/
def idleRun (w : PlaneInstance 2) : PlaneRun axes_sequential (idlePlaneAlgo axes_sequential 2) where
  conf := idleConf w
  sched := altSched
  adv := fun _ => compassAdv

/-- **The run is admitted by the model**: it starts at the instance, its schedule is sequential
and fair, its frames are allowed, and it is fault-free. -/
theorem idleRun_admitted (w : PlaneInstance 2) :
    (idleRun w).conf 0 = PlaneInstance.initialConf axes_sequential _ rfl w ∧
      (parts_sequential.readings axes_sequential goal_sequential).sched 2 _ (idleRun w) ∧
      (parts_sequential.readings axes_sequential goal_sequential).frames 2 _ (idleRun w) ∧
      (parts_sequential.readings axes_sequential goal_sequential).faults 2 _ (idleRun w) := by
  refine ⟨rfl, altSched_sequential, ?_, fun _ _ => rfl⟩
  simp only [Parts.readings]
  refine PlaneUnit.withUnit_intro ?_ (PlaneUnit.holds_of_one _ fun _ _ => rfl)
  intro t i
  exact Subgroup.mem_top _

/-! ## S1 over the model: the idle program meets UPF* on two robots at the two pattern points -/

/-- **The world of S1**: two robots at distinct points `p`, `q`, pattern `{p, q}`. -/
def twoW (p q : P) (hpq : p ≠ q) : model_sequential.World :=
  ⟨⟨2, twoWorld p q⟩, ⟨le_rfl, trivial, start_twoRobots goal_sequential axes_sequential _ hpq⟩⟩

/-- The idle program admits the world of S1. -/
theorem admits_twoW (p q : P) (hpq : p ≠ q) :
    model_sequential.admits (idleU : model_sequential.Algo) (twoW p q hpq) :=
  composeT_admits parts_sequential rfl _ _

/-- **S1, every run**: the idle program solves the world of S1 in the model. -/
theorem idle_solves_twoW (p q : P) (hpq : p ≠ q) :
    model_sequential.Solves (idleU : model_sequential.Algo) (twoW p q hpq) := by
  change (compose axes_sequential goal_sequential parts_sequential).Solves
    (uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) idleU () 2) (twoW p q hpq)
  rw [idleUniformRun 2 le_rfl]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  intro h e h0 _ _ hf
  exact idle_meets_twoRobots goal_sequential axes_sequential hpq e hf h0

/-- **S1, some run**: an admitted run with a fair sequential schedule meets UPF\* on the world
of S1 (so `idle_solves_twoW` is not vacuous). -/
theorem idle_goal_twoW (p q : P) (hpq : p ≠ q) :
    model_sequential.goal (idleU : model_sequential.Algo) (twoW p q hpq) := by
  change (compose axes_sequential goal_sequential parts_sequential).goal
    (uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) idleU () 2) (twoW p q hpq)
  rw [idleUniformRun 2 le_rfl]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  obtain ⟨h0, hs, hfr, hf⟩ := idleRun_admitted (twoWorld p q)
  exact ⟨rfl, idleRun (twoWorld p q), h0, hs, hfr, hf,
    idle_meets_twoRobots goal_sequential axes_sequential hpq _ hf h0⟩

/-! ## S2 over the model: the idle program fails on two robots at one point -/

/-- **The world of S2**: two robots at one point `p`, pattern `{p, q}`, `q ≠ p`. -/
def allW (p q : P) (hpq : p ≠ q) : model_sequential.World :=
  ⟨⟨2, allAtWorld p q⟩, ⟨le_rfl, trivial, start_allAt_pair goal_sequential axes_sequential _ hpq⟩⟩

/-- The idle program admits the world of S2. -/
theorem admits_allW (p q : P) (hpq : p ≠ q) :
    model_sequential.admits (idleU : model_sequential.Algo) (allW p q hpq) :=
  composeT_admits parts_sequential rfl _ _

/-- **S2, every run**: the idle program does not solve the world of S2 in the model; the
admitted run `idleRun` (fair sequential schedule) does not meet UPF\*. -/
theorem idle_not_solves_allW (p q : P) (hpq : p ≠ q) :
    ¬ model_sequential.Solves (idleU : model_sequential.Algo) (allW p q hpq) := by
  change ¬ (compose axes_sequential goal_sequential parts_sequential).Solves
    (uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) idleU () 2) (allW p q hpq)
  rw [idleUniformRun 2 le_rfl]
  rintro ⟨-, hs⟩
  simp only [not_events, ↓reduceIte] at hs
  obtain ⟨h0, hsq, hfr, hf⟩ := idleRun_admitted (allAtWorld p q)
  exact idle_fails_allAt goal_sequential axes_sequential hpq _ hf h0
    (hs rfl (idleRun (allAtWorld p q)) h0 hsq hfr hf)

/-- **S2, some run**: no admitted run of the idle program meets UPF\* on the world of S2. -/
theorem idle_not_goal_allW (p q : P) (hpq : p ≠ q) :
    ¬ model_sequential.goal (idleU : model_sequential.Algo) (allW p q hpq) := by
  change ¬ (compose axes_sequential goal_sequential parts_sequential).goal
    (uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) idleU () 2) (allW p q hpq)
  rw [idleUniformRun 2 le_rfl]
  rintro ⟨-, hs⟩
  simp only [not_events, ↓reduceIte] at hs
  obtain ⟨h, e, h0, -, -, hf, hg⟩ := hs
  exact idle_fails_allAt goal_sequential axes_sequential hpq e hf h0 hg

/-! ## The two rows of the variant reduce to one solvability statement -/

/-- **Every program has `0` colours** (the declared measure of the team-from-instance model). -/
theorem colours_eq_zero (u : model_sequential.Algo) : model_sequential.colours u = 0 := rfl

/-- **`obligation_Flocchini2026Universal_sequential_0_at_model` is solvability**: some uniform
program admits an instance and solves every instance it admits. -/
theorem obligation_Flocchini_iff_solver :
    _root_.Claims.universal_pattern_formation.obligation_Flocchini2026Universal_sequential_0_at_model ↔
      ∃ u : model_sequential.Algo, (∃ w, model_sequential.admits u w) ∧
        ∀ w, model_sequential.admits u w → model_sequential.Solves u w := by
  constructor
  · rintro ⟨u, -, -, -, -, hw, hs⟩
    exact ⟨u, hw, hs⟩
  · rintro ⟨u, hw, hs⟩
    exact ⟨u, trivial, fun _ => le_rfl, trivial, trivial, hw, hs⟩

/-- **`obligation_optimal_colours_sequential_at_model` is solvability**: its lower half holds for
every program (`0` colours), its upper half is a solver. -/
theorem obligation_optimal_colours_iff_solver :
    _root_.Claims.universal_pattern_formation.obligation_optimal_colours_sequential_at_model ↔
      ∃ u : model_sequential.Algo, (∃ w, model_sequential.admits u w) ∧
        ∀ w, model_sequential.admits u w → model_sequential.Solves u w := by
  constructor
  · rintro ⟨⟨u, -, hw, hs⟩, -⟩
    exact ⟨u, hw, hs⟩
  · rintro ⟨u, hw, hs⟩
    exact ⟨⟨u, le_rfl, hw, hs⟩, fun _ _ => Nat.zero_le _⟩

/-- **The two rows of the variant are equivalent** over its model. -/
theorem rows_equivalent :
    _root_.Claims.universal_pattern_formation.obligation_Flocchini2026Universal_sequential_0_at_model ↔
      _root_.Claims.universal_pattern_formation.obligation_optimal_colours_sequential_at_model :=
  obligation_Flocchini_iff_solver.trans obligation_optimal_colours_iff_solver.symm

end

end MobilityMatters.Survey.UniversalPatternFormation.ModelSanity
