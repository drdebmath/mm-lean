module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.Async
public import MobilityMatters.Survey.UniformCircleFormation.ExecutionFacts
public import MobilityMatters.Survey.PatternFormation.ExecutionAssumptions
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Uniform circle formation, ASYNC: the co-located impossibility as a row (hub task 115)

[Flocchini2017Uniform] p. 1: "we constructively prove that indeed the Uniform Circle Formation
problem is solvable for any initial configuration in which the robots are in distinct locations,
without any additional assumption (if two robots are in the same location, the problem is easily
seen to be unsolvable)"; p. 5: the initial positions "must be n distinct locations".  The model of
the variant, `model_async`, has distinct starts only, so the impossibility is read over its
generated **start sibling** `model_async_anyStart` (every start admitted; same axes, goal record,
runs and goal reading), on the class `colocatedStart` of the starts with two robots on one point.
Only the row `obligation_lb_Flocchini2017Uniform_async_0` is read over the sibling; the other rows
of the variant are well-typed there and false (a co-located start is admitted).

| Source | Lean name | Status |
|---|---|---|
| [Flocchini2017Uniform] p. 1, co-located start unsolvable (ASYNC, oblivious, disoriented), teams `n ≥ 3` | `obligation_lb_Flocchini2017Uniform_async_0_proved` (the generated row over `model_async_anyStart`, class `colocatedStart`) | PROVED |
| the class is inhabited | `colocated_inhabited` (`QuestionOnT.Inhabited`, the idle program on three co-located robots) | PROVED |
| the sibling carries the variant's assumptions | `model_async_anyStart_assumptions` | PROVED |
| the round-run form over the sibling | `async_colocated_unsolvable_anyStart` (the statement of `Proofs.async_colocated_unsolvable` over the sibling's readings, same adversary) | PROVED |

**The proof.**  The adversary is the paper's (§2): the same frame for every robot and every robot
activated in every round, so co-located robots stay co-located (`Scope.homeExec`,
`Proofs.home_never_forms`, in `ExecutionFacts.lean`).  `Proofs.async_colocated_unsolvable` gives
it as an admitted **round** run of `model_async`'s readings; the readings of the sibling agree with
the variant's on runs (`readings_anyStart_eq_of_runs`: they differ only in the start condition),
and `async_colocated_unsolvable_anyStart` is the same statement over the sibling, proved with the
same adversary (`Proofs.lean` itself is not imported: the closure would be 62 files, over the
budget of 60).  The model's `Solves` reads the
**event** runs, though (the ASYNC event guard of the scheduler meaning), so the row is proved from
the same home execution as an event run (`WExecution`, `Parts.eventAdmitted_wrun`): its positions
at the times `3 k t` are the round positions (`WExecution.run_seen`), so a regular polygon formed
and kept by the event run would be formed and kept by the home run, which `home_never_forms`
excludes.  Depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.ColocatedRow

open MobilityMatters MobilityMatters.Assemble MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Assemble.Plane.Compose (Parts Admitted composeT_admits)

/-- The start sibling carries the assumptions of the variant (the same axes and goal record). -/
theorem model_async_anyStart_assumptions :
    model_async_anyStart.assumptions = Claims.uniform_circle_formation.assumptions_async := by
  decide

/-- **The readings of the sibling agree with the variant's on runs**: the parts differ only in the
start condition of the goal, which only the well-formedness of an instance reads. -/
theorem readings_anyStart_eq_of_runs :
    (parts_async_anyStart.readings axes_async goal_async).sched =
        (parts_async.readings axes_async goal_async).sched ∧
      (parts_async_anyStart.readings axes_async goal_async).frames =
        (parts_async.readings axes_async goal_async).frames ∧
      (parts_async_anyStart.readings axes_async goal_async).faults =
        (parts_async.readings axes_async goal_async).faults ∧
      (parts_async_anyStart.readings axes_async goal_async).goalRun =
        (parts_async.readings axes_async goal_async).goalRun :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The **co-located instance** of `k` robots: all of them at the origin (as
`Proofs.colocatedInst`, which is not imported here: `Proofs.lean` would bring the closure of this
file to 62 files, over the budget of 60). -/
noncomputable def colocatedInstance (k : ℕ) : PlaneInstance k :=
  ⟨fun _ => !₂[0, 0], 0⟩

/-- **[Flocchini2017Uniform] §2, the round-run form over the sibling** (the statement of
`Proofs.async_colocated_unsolvable`, over the readings of the sibling, with the same adversary and
proof): every uniform program of `model_async_anyStart`, run by `k ≥ 3` robots from the co-located
start, has an admitted round run in which no regular `k`-gon is formed and kept. -/
theorem async_colocated_unsolvable_anyStart (alg : model_async_anyStart.Algo) (k : ℕ)
    (hk : 3 ≤ k) :
    ∃ e : PlaneRun axes_async ((alg.1.run k).at (colocatedInstance k).pattern),
      Admitted (parts_async_anyStart.readings axes_async goal_async) (alg.1.run k) rfl
          (colocatedInstance k) e ∧
        ¬ (parts_async_anyStart.readings axes_async goal_async).goalRun _ _ e
          (colocatedInstance k).pattern := by
  let c0 := PlaneInstance.initialConf axes_async ((alg.1.run k).at (colocatedInstance k).pattern)
    rfl (colocatedInstance k)
  refine ⟨(Survey.PatternFormation.Scope.homeExec axes_async _ c0).toRun,
    ⟨rfl, Survey.PatternFormation.Scope.homeExec_admitted_parts parts_async_anyStart axes_async
      goal_async rfl rfl _ (by omega) c0⟩, ?_⟩
  exact Proofs.home_never_forms axes_async rfl (by omega) _ c0 (fun _ _ => rfl)

/-- The co-located instance of `k ≥ 3` robots, an instance of the sibling. -/
noncomputable def colocatedWorld (k : ℕ) (hk : 3 ≤ k) : model_async_anyStart.World :=
  ⟨⟨k, colocatedInstance k⟩, hk, trivial, trivial⟩

/-- The co-located instance is in the class: robots `0` and `1` start at the same point. -/
theorem colocatedWorld_mem (k : ℕ) (hk : 3 ≤ k) : colocatedStart (colocatedWorld k hk) :=
  show ∃ i j : Fin k, i ≠ j ∧ (colocatedInstance k).start i = (colocatedInstance k).start j
    from ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => absurd (congrArg Fin.val h) (by simp), rfl⟩

/-- **No uniform program solves the co-located instance** of `k ≥ 3` robots in the sibling, read
with its event runs: the home execution (the paper's adversary) is an admitted event run in which
no regular `k`-gon is formed and kept. -/
theorem not_solves_colocated (u : model_async_anyStart.Algo) (k : ℕ) (hk : 3 ≤ k) :
    ¬ model_async_anyStart.Solves u (colocatedWorld k hk) := by
  intro hS
  have hT : TeamOk goal_async.team k := hk
  have heq : Compose.uniformRun axes_async goal_async _
      (parts_async_anyStart.admitsIdle axes_async goal_async rfl) u () k =
      ⟨k, u.1.run k, u.2 k hT⟩ := by
    unfold Compose.uniformRun; exact dite_eq_left hT
  have hS' : (Compose.modelOf axes_async goal_async
      (parts_async_anyStart.readings axes_async goal_async)).Solves ⟨k, u.1.run k, u.2 k hT⟩
      (colocatedWorld k hk) := heq ▸ hS
  have hev : (parts_async_anyStart.readings axes_async goal_async).events := ⟨rfl, rfl⟩
  have hs : (parts_async_anyStart.events axes_async).solves k (u.1.run k)
      (colocatedWorld k hk).1 := by
    have h := hS'.2
    rwa [ite_eq_left hev] at h
  let inst : PlaneInstance k := colocatedInstance k
  let c0 := PlaneInstance.initialConf axes_async ((u.1.run k).at inst.pattern) rfl inst
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let ex := (Survey.PatternFormation.Scope.homeExec axes_async _ c0).toW
    (PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl))
  have hgoal := hs rfl _ _ (parts_async_anyStart.eventAdmitted_wrun (show 0 < k by omega) rfl
    (PlaneAlgo.noHalt_of_axes _ rfl) ex rfl (fun _ t => ⟨t, le_rfl, trivial⟩)
    (PlaneUnit.withUnit_intro
      (fun _ _ => Survey.PatternFormation.Scope.homeFrame_mem_meaning parts_async_anyStart.frames _)
      (PlaneUnit.holds_of_one _ (fun _ _ => rfl))))
  have hG : Survey.UniformCircleFormation.Goal (PlaneEventRun.posAt (axes := axes_async) ex.run) :=
    hgoal
  apply Proofs.home_never_forms axes_async rfl (by omega) _ c0 (fun _ _ => rfl)
  have hseen : ∀ t, (fun i =>
      ((Survey.PatternFormation.Scope.homeExec axes_async _ c0).toRun.conf t i).1.1 : Config k) =
      PlaneEventRun.posAt (axes := axes_async) ex.run (3 * k * t) := by
    intro t; funext i
    exact (congrArg Prod.fst (congrFun (ex.run_seen (by omega) t) i)).symm
  obtain ⟨T, hreg, hstay⟩ := Survey.UniformCircleFormation.formsRegularPolygon_iff.1 hG
  have hT3 : ∀ t ≥ T, T ≤ 3 * k * t :=
    fun t ht => le_trans ht (Nat.le_mul_of_pos_left t (by omega))
  refine Survey.UniformCircleFormation.formsRegularPolygon_iff.2 ⟨T, ?_, fun t ht => ?_⟩
  · rw [hseen T, hstay _ (hT3 T le_rfl)]; exact hreg
  · rw [hseen t, hseen T, hstay _ (hT3 t ht), hstay _ (hT3 T le_rfl)]

/-- **[Flocchini2017Uniform] p. 1, the row**: no uniform algorithm of the ASYNC, oblivious,
disoriented robots meets the goal on every covered start with two robots on one point (teams
`n ≥ 3`), over the start sibling of the variant's model. -/
theorem obligation_lb_Flocchini2017Uniform_async_0_proved :
    Claims.uniform_circle_formation.obligation_lb_Flocchini2017Uniform_async_0
      model_async_anyStart model_async_anyStart_assumptions colocatedStart :=
  QuestionOnT.of_forall fun u _ _ =>
    ⟨colocatedWorld 3 le_rfl, ⟨composeT_admits parts_async_anyStart rfl u _, le_rfl⟩,
      colocatedWorld_mem 3 le_rfl, not_solves_colocated u 3 le_rfl⟩

/-- The idle program of the sibling: the robots stay where they are. -/
noncomputable def idleUniform : model_async_anyStart.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_async 3)),
    Compose.Parts.uniform_admissible parts_async_anyStart axes_async goal_async rfl _⟩

/-- **The class of the row is inhabited**: the idle program covers the start of three robots on
one point. -/
theorem colocated_inhabited :
    QuestionOnT.Inhabited model_async_anyStart colocatedStart (Bound.atLeast (fun _ => 3)) :=
  ⟨idleUniform, 0, colocatedWorld 3 le_rfl,
    ⟨composeT_admits parts_async_anyStart rfl idleUniform _, le_rfl⟩, colocatedWorld_mem 3 le_rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.ColocatedRow
