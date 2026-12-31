module

public import MobilityMatters.Survey.CircleFormation.SsyncModel
public import MobilityMatters.Survey.CircleFormation.DirectRuleRun
public import MobilityMatters.Survey.CircleFormation.ModelSanity
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# Circle formation, variant `ssync`: the three rows, by the direct rule

Every fair SSYNC round run is a fair ASYNC event run (`WExecution.run`), so the direct rule
(`DirectRule.formsCircle_of_eventRun`) forms a circle, frozen, on every admitted run of `model_ssync`; the frozen goal
implies `GoalSsync = GoalOnCircle` (`goalSsync_of_goal`).

The rows are **stronger** than the sources they cite.  [Defago2002Circle] (Theorem 2; the supporting
lemmas are proof sketches) caps each step at one local unit (p. 98); [Defago2008NonUniform] (Problem
3.2, p. 8; Theorem 5.15, p. 20) assumes chirality (p. 6) and a step cap (p. 7).  Here there is neither.
No time bound is claimed.  `n = 1` is outside the model.

| source | Lean name | status |
|---|---|---|
| survey row [Defago2002Circle] `ssync` 0 | `obligation_Defago2002Circle_ssync_0_proved` | PROVED as a statement of our own, by our own ASYNC program; stronger than the cited source; not a formalisation of its algorithm, step cap, chirality or convergence |
| survey row [Defago2008NonUniform] `ssync` 1 | `obligation_Defago2008NonUniform_ssync_1_proved` | PROVED as a statement of our own, by our own ASYNC program; stronger than the cited source; not a formalisation of its algorithm, step cap, chirality or convergence |
| survey row, colours of `ssync` tight at 0 | `obligation_optimal_colours_ssync_proved` | PROVED as a statement of our own, by our own ASYNC program; stronger than the cited source; not a formalisation of its algorithm, step cap, chirality or convergence |
| the algorithms of [Defago2002Circle] and [Defago2008NonUniform], and their convergence to a uniform circle (2002 Thm 3; 2008 Thm 5.22) | — | NOT STATED |
| the direct rule on every fair round run | `formsCircle_of_round` | PROVED |
| admitted instance; the program solves every instance | `circleW`, `directU_solves` | DEFINED, PROVED |
| failing algorithm: the idle program on three collinear robots | `idle_fails` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CircleFormation.SsyncSolver

open MobilityMatters.Plane
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.CircleFormation.Models
open MobilityMatters.Survey.CircleFormation.DirectRule

/-- **The direct rule on round runs**: every fault-free, fair round run from distinct points forms a
circle and keeps it, because its rounds are a fair event run (`WExecution.run`). -/
theorem formsCircle_of_round {k : ℕ} (hk : 2 ≤ k)
    (e : PlaneRun axes_ssync (((directProgram .ssync).run k).at 0)) (hnf : NoFaults e)
    (hfair : e.sched.Fair) (hinj : Function.Injective fun i => ((e.conf 0 i).1.1 : P)) :
    Goal (fun t i => (e.conf t i).1.1) := by
  let alg : PlaneAlgo axes_ssync k := ((directProgram .ssync).run k).at 0
  let ex : Execution (PlaneAlgo.system axes_ssync alg) (PlaneAlgo.algorithm axes_ssync alg) :=
    NoFaults.toExecution e hnf
  let wx := ex.toW (planePaths_plain (PlaneAlgo.noKeep_of_axes alg rfl))
  have hk0 : 0 < k := by omega
  have hseen : ∀ t i, PlaneEventRun.posAt (axes := axes_ssync) wx.run (3 * k * t) i =
      (e.conf t i).1.1 := fun t i => congrArg Prod.fst (congrFun (wx.run_seen hk0 t) i)
  have hev : Goal (PlaneEventRun.posAt (axes := axes_ssync) wx.run) :=
    formsCircle_of_eventRun (s₀ := .ssync) hk wx.run hinj (wx.run_fair hk0 hfair)
  obtain ⟨T, o, r, hr, hinjT, hon, hst⟩ := hev
  have hT : ∀ t ≥ T, (fun i => (e.conf t i).1.1) =
      PlaneEventRun.posAt (axes := axes_ssync) wx.run T := by
    intro t ht
    funext i
    rw [← hseen, hst (3 * k * t) (le_trans ht (Nat.le_mul_of_pos_left t (by omega)))]
  refine ⟨T, o, r, hr, ?_, fun i => ?_, fun t ht => (hT t ht).trans (hT T le_rfl).symm⟩
  · show Function.Injective (fun i => (e.conf T i).1.1)
    rw [hT T le_rfl]; exact hinjT
  · rw [← hon i]
    exact congrArg (fun p => dist p o) (congrFun (hT T le_rfl) i)

/-- The direct rule as an algorithm of the model. -/
noncomputable def directU : model_ssync.Algo :=
  (⟨directProgram .ssync, parts_ssync.uniform_admissible axes_ssync goal_ssync rfl _⟩ :
    Compose.UniformAlgo (parts_ssync.readings axes_ssync goal_ssync) goal_ssync)

/-- An admitted instance: three robots on the unit circle. -/
noncomputable def circleW : model_ssync.World :=
  ⟨⟨3, ModelSanity.circleWorld⟩, ⟨show 2 ≤ 3 by norm_num, trivial, onUnitCircle_injective⟩⟩

/-- The SSYNC scheduler selects the round runs. -/
theorem not_events : ¬ (parts_ssync.readings axes_ssync goal_ssync).events :=
  fun h => (Assumptions.Model.Scheduler.Ssync.eventGuard_iff).1 h.1

/-- A program of the model, run by an allowed team. -/
theorem run_ssync (u : Compose.UniformAlgo (parts_ssync.readings axes_ssync goal_ssync) goal_ssync) (k : ℕ)
    (hk : TeamOk goal_ssync.team k) :
    Compose.uniformRun axes_ssync goal_ssync (parts_ssync.readings axes_ssync goal_ssync)
      (parts_ssync.admitsIdle axes_ssync goal_ssync rfl) u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- **The direct rule solves every instance of the model.** -/
theorem directU_solves (w : model_ssync.World) : model_ssync.Solves directU w := by
  have hok : TeamOk goal_ssync.team w.1.1 := w.2.1
  have hk : 2 ≤ w.1.1 := hok
  change (Compose.compose axes_ssync goal_ssync parts_ssync).Solves
    (Compose.uniformRun axes_ssync goal_ssync (parts_ssync.readings axes_ssync goal_ssync)
      (parts_ssync.admitsIdle axes_ssync goal_ssync rfl) directU () w.1.1) w
  rw [run_ssync directU _ hok]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  intro h e h0 hsched hfr hnf
  refine goalSsync_of_goal (formsCircle_of_round hk e hnf hsched.2 ?_)
  show Function.Injective fun i => ((e.conf 0 i).1.1 : P)
  rw [h0]
  exact w.2.2.2

/-- Every algorithm admits every instance. -/
theorem admits_all (u : model_ssync.Algo) (w : model_ssync.World) : model_ssync.admits u w := by
  change (Compose.uniformRun axes_ssync goal_ssync (parts_ssync.readings axes_ssync goal_ssync)
    (parts_ssync.admitsIdle axes_ssync goal_ssync rfl) u () w.1.1).1 = w.1.1
  rw [run_ssync u _ w.2.1]

/-- **Survey row [Defago2002Circle], `ssync` 0**: PROVED as a statement of our own, by our own ASYNC
program; stronger than the cited source; not a formalisation of its algorithm, step cap, chirality or
convergence. -/
theorem obligation_Defago2002Circle_ssync_0_proved :
    Claims.circle_formation.obligation_Defago2002Circle_ssync_0 model_ssync
      model_ssync_assumptions :=
  ⟨directU, trivial, fun _ => le_of_eq rfl, trivial, trivial, ⟨circleW, admits_all _ _⟩,
    fun w _ => directU_solves w⟩

/-- **Survey row [Defago2008NonUniform], `ssync` 1**: PROVED as a statement of our own, by our own
ASYNC program; stronger than the cited source; not a formalisation of its algorithm, step cap,
chirality or convergence. -/
theorem obligation_Defago2008NonUniform_ssync_1_proved :
    Claims.circle_formation.obligation_Defago2008NonUniform_ssync_1 model_ssync
      model_ssync_assumptions :=
  ⟨directU, trivial, fun _ => le_of_eq rfl, trivial, trivial, ⟨circleW, admits_all _ _⟩,
    fun w _ => directU_solves w⟩

/-- **Survey row, the colours of `ssync` are tight at `0`**: PROVED as a statement of our own, by our
own ASYNC program; stronger than the cited source; not a formalisation of its algorithm, step cap,
chirality or convergence.  The lower half is `0 ≤ colours`. -/
theorem obligation_optimal_colours_ssync_proved :
    Claims.circle_formation.obligation_optimal_colours_ssync model_ssync model_ssync_assumptions :=
  ⟨⟨directU, le_of_eq rfl, ⟨circleW, admits_all _ _⟩, fun w _ => directU_solves w⟩,
    fun _ _ => Nat.zero_le _⟩

/-! ## A failing algorithm -/

/-- The idle program. -/
noncomputable def idleU : model_ssync.Algo :=
  (⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_ssync 0)),
    parts_ssync.uniform_admissible axes_ssync goal_ssync rfl _⟩ :
    Compose.UniformAlgo (parts_ssync.readings axes_ssync goal_ssync) goal_ssync)

/-- An admitted instance: three collinear robots. -/
noncomputable def lineW : model_ssync.World :=
  ⟨⟨3, ModelSanity.lineWorld⟩, ⟨show 2 ≤ 3 by norm_num, trivial, ModelSanity.lineConf_injective⟩⟩

/-- The configurations of the idle program from `w` when every robot is active in every round. -/
noncomputable def idleConf (w : PlaneInstance 3) : ℕ →
    Configuration (PlaneAlgo.system axes_ssync (idlePlaneAlgo axes_ssync 3))
      (planeState axes_ssync.memory)
  | 0 => PlaneInstance.initialConf axes_ssync _ rfl w
  | t + 1 => step (PlaneAlgo.system axes_ssync (idlePlaneAlgo axes_ssync 3))
      (PlaneAlgo.algorithm axes_ssync (idlePlaneAlgo axes_ssync 3)) Set.univ
      (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3) (idleConf w t)

/-- The run of the idle program from `w` in which every robot is active in every round. -/
noncomputable def idleRun (w : PlaneInstance 3) :
    PlaneRun axes_ssync (idlePlaneAlgo axes_ssync 3) where
  conf := idleConf w
  sched := fun _ => Set.univ
  adv := fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3)

/-- **The idle program fails** on three collinear robots, so the goal is not vacuous. -/
theorem idle_fails : model_ssync.admits idleU lineW ∧ ¬ model_ssync.Solves idleU lineW := by
  refine ⟨admits_all _ _, ?_⟩
  change ¬ (Compose.compose axes_ssync goal_ssync parts_ssync).Solves
    (Compose.uniformRun axes_ssync goal_ssync (parts_ssync.readings axes_ssync goal_ssync)
      (parts_ssync.admitsIdle axes_ssync goal_ssync rfl) idleU () 3) lineW
  rw [run_ssync idleU 3 (show 2 ≤ 3 by norm_num)]
  rintro ⟨-, hs⟩
  simp only [not_events, ↓reduceIte] at hs
  have hnf : NoFaults (idleRun ModelSanity.lineWorld) := fun _ _ => rfl
  have hsched : IsSSync (idleRun ModelSanity.lineWorld).sched :=
    ⟨fun _ => ⟨0, trivial⟩, fun _ t => ⟨t, le_rfl, trivial⟩⟩
  have hfr : (parts_ssync.readings axes_ssync goal_ssync).frames 3 _
      (idleRun ModelSanity.lineWorld) := by
    simp only [Compose.Parts.readings]
    refine PlaneUnit.withUnit_intro ?_ (PlaneUnit.holds_of_one _ fun _ _ => rfl)
    intro t i
    exact Subgroup.mem_top _
  exact ModelSanity.idle_fails_line true axes_ssync (idleRun ModelSanity.lineWorld) hnf rfl
    (hs rfl (idleRun ModelSanity.lineWorld) rfl hsched hfr hnf)

end MobilityMatters.Survey.CircleFormation.SsyncSolver
