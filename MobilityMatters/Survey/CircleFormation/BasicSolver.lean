module

public import MobilityMatters.Survey.CircleFormation.BasicModel
public import MobilityMatters.Survey.CircleFormation.DirectRuleRun
public import MobilityMatters.Survey.CircleFormation.ModelSanity
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# Circle formation, variant `basic`: the two rows, by the direct rule

The direct rule (`DirectRule.lean`) as one oblivious program for every team size, run on the event
runs of `model_basic` (ASYNC, no chirality, non-rigid).  The end of a move is fixed by the snapshot at
the *Look*, which turns every event run into a run of `DirectRuleRun.lean`
(`DirectRule.formsCircle_of_eventRun`).

**Own program**, implied by [Flocchini2017Uniform] Theorem 6.1 (p. 76), **not a formalisation of it**:
the goal here is a circle, not a uniform circle, and the algorithm is ours and simpler.  No time bound
is claimed (`finite` in the row puts no constraint on time).  `n = 1` is outside the model.

| source | Lean name | status |
|---|---|---|
| survey row [Flocchini2017Uniform] `basic` 0 | `obligation_Flocchini2017Uniform_basic_0_proved` | PROVED: own program, implied by [Flocchini2017Uniform] Thm 6.1, not a formalisation of it |
| survey row, colours of `basic` tight at 0 | `obligation_optimal_colours_basic_proved` | PROVED: own program for the upper half; the lower half is `0 ≤ colours` |
| [Flocchini2017Uniform] Thm 6.1 (p. 76), uniform circle | — | NOT STATED here |
| every fair event run of the program from distinct points forms a circle and keeps it | `DirectRule.formsCircle_of_eventRun`, `direct_events` | PROVED |
| admitted instance; the program solves every instance | `circleW`, `directU_solves` | DEFINED, PROVED |
| failing algorithm: the idle program on three collinear robots | `idle_fails` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CircleFormation.BasicSolver

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.CircleFormation.Models
open MobilityMatters.Survey.CircleFormation.DirectRule

/-! ## The rows -/

/-- The direct rule as an algorithm of the model. -/
noncomputable def directU : model_basic.Algo :=
  (⟨directProgram .async, parts_basic.uniform_admissible axes_basic goal_basic rfl _⟩ :
    Compose.UniformAlgo (parts_basic.readings axes_basic goal_basic) goal_basic)

/-- An admitted instance: three robots on the unit circle. -/
noncomputable def circleW : model_basic.World :=
  ⟨⟨3, ModelSanity.circleWorld⟩, ⟨show 2 ≤ 3 by norm_num, trivial, onUnitCircle_injective⟩⟩

/-- The direct rule meets the goal on every admitted event run from distinct points. -/
theorem direct_events {k : ℕ} (hk : 2 ≤ k) (w : PlaneWorld) (hinj : Function.Injective w.2.start) :
    (parts_basic.events axes_basic).solves k ((directProgram .async).run k) w := by
  intro hw r d hadm
  obtain ⟨hc₀, -, hbud, hfair, -⟩ := hadm
  have hnc : ∀ i, i ∉ d.crashed := by
    intro i hi
    have h0 : d.crashed.ncard = 0 := Nat.le_zero.mp hbud.2
    rw [Set.ncard_eq_zero hbud.1] at h0
    rw [h0] at hi
    exact hi
  have hfair' : r.Fair := fun i T =>
    hfair i (hnc i) (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hpos : ∀ i, r.posAt 0 i = w.2.start (Fin.cast hw.symm i) := by
    intro i
    show ((r.c₀ i).1.1 : P) = _
    rw [hc₀]
    rfl
  have h₀ : Function.Injective (r.posAt 0) := by
    intro i j hij
    rw [hpos, hpos] at hij
    exact Fin.cast_injective _ (hinj hij)
  exact formsCircle_of_eventRun (s₀ := .async) hk r h₀ hfair'

/-- A program of the model, run by an allowed team. -/
theorem run_basic (u : Compose.UniformAlgo (parts_basic.readings axes_basic goal_basic) goal_basic) (k : ℕ)
    (hk : TeamOk goal_basic.team k) :
    Compose.uniformRun axes_basic goal_basic (parts_basic.readings axes_basic goal_basic)
      (parts_basic.admitsIdle axes_basic goal_basic rfl) u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- **The direct rule solves every instance of the model.** -/
theorem directU_solves (w : model_basic.World) : model_basic.Solves directU w := by
  have hk : TeamOk goal_basic.team w.1.1 := w.2.1
  change (Compose.compose axes_basic goal_basic parts_basic).Solves
    (Compose.uniformRun axes_basic goal_basic (parts_basic.readings axes_basic goal_basic)
      (parts_basic.admitsIdle axes_basic goal_basic rfl) directU () w.1.1) w
  rw [run_basic directU _ hk]
  refine ⟨rfl, ?_⟩
  have hev : (parts_basic.readings axes_basic goal_basic).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true]
  exact direct_events hk w.1 w.2.2.2

/-- Every algorithm admits every instance. -/
theorem admits_all (u : model_basic.Algo) (w : model_basic.World) : model_basic.admits u w := by
  change (Compose.uniformRun axes_basic goal_basic (parts_basic.readings axes_basic goal_basic)
    (parts_basic.admitsIdle axes_basic goal_basic rfl) u () w.1.1).1 = w.1.1
  rw [run_basic u _ w.2.1]

/-- **Survey row [Flocchini2017Uniform], `basic` 0**: own program, implied by Theorem 6.1, not a
formalisation of it. -/
theorem obligation_Flocchini2017Uniform_basic_0_proved :
    Claims.circle_formation.obligation_Flocchini2017Uniform_basic_0 model_basic
      model_basic_assumptions :=
  ⟨directU, trivial, fun _ => le_of_eq rfl, trivial, trivial, ⟨circleW, admits_all _ _⟩,
    fun w _ => directU_solves w⟩

/-- **Survey row, the colours of `basic` are tight at `0`**: own program. -/
theorem obligation_optimal_colours_basic_proved :
    Claims.circle_formation.obligation_optimal_colours_basic model_basic model_basic_assumptions :=
  ⟨⟨directU, le_of_eq rfl, ⟨circleW, admits_all _ _⟩, fun w _ => directU_solves w⟩,
    fun _ _ => Nat.zero_le _⟩

/-! ## A failing algorithm -/

/-- The idle program. -/
noncomputable def idleU : model_basic.Algo :=
  (⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_basic 0)),
    parts_basic.uniform_admissible axes_basic goal_basic rfl _⟩ :
    Compose.UniformAlgo (parts_basic.readings axes_basic goal_basic) goal_basic)

/-- An admitted instance: three collinear robots. -/
noncomputable def lineW : model_basic.World :=
  ⟨⟨3, ModelSanity.lineWorld⟩, ⟨show 2 ≤ 3 by norm_num, trivial, ModelSanity.lineConf_injective⟩⟩

/-- The configurations of the idle program from `w` when every robot is active in every round. -/
noncomputable def idleConf (w : PlaneInstance 3) : ℕ →
    Configuration (PlaneAlgo.system axes_basic (idlePlaneAlgo axes_basic 3))
      (planeState axes_basic.memory)
  | 0 => PlaneInstance.initialConf axes_basic _ rfl w
  | t + 1 => step (PlaneAlgo.system axes_basic (idlePlaneAlgo axes_basic 3))
      (PlaneAlgo.algorithm axes_basic (idlePlaneAlgo axes_basic 3)) Set.univ
      (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3) (idleConf w t)

/-- The rounds of the idle program from `w` in which every robot is active, as an execution. -/
noncomputable def idleExec (w : PlaneInstance 3) :
    WExecution (PlaneAlgo.system axes_basic (idlePlaneAlgo axes_basic 3))
      (PlaneAlgo.algorithm axes_basic (idlePlaneAlgo axes_basic 3))
      (planePaths axes_basic (idlePlaneAlgo axes_basic 3)) :=
  (NoFaults.toExecution
    (⟨idleConf w, fun _ => Set.univ, fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3)⟩ :
      PlaneRun axes_basic (idlePlaneAlgo axes_basic 3)) (fun _ _ => rfl)).toW
    (planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl))

/-- The event run of these rounds is admitted by the model. -/
theorem idleExec_admitted (w : PlaneInstance 3) :
    parts_basic.eventAdmitted axes_basic
      (PlaneInstance.initialConf axes_basic (idlePlaneAlgo axes_basic 3) rfl w) (idleExec w).run
      ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩ := by
  refine ⟨rfl, PlaneUnit.withUnit_intro (fun _ _ => Subgroup.mem_top _)
      (PlaneUnit.holds_of_one _ fun m i => ?_), AtMostFaulty.empty _,
    fun i _ _ T => (idleExec w).run_fair (by norm_num) (fun _ t => ⟨t, le_rfl, trivial⟩) i T,
    fun i t ht => absurd ⟨t, ht⟩
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) (idleExec w).run i)⟩
  exact (idleExec w).run_adv_ok (Ok := fun a => ∀ i,
    ((show PlaneAdv 3 from a).frames i).scale = 1) (fun _ _ => rfl) m i

/-- **The idle program fails** on three collinear robots, so the goal is not vacuous. -/
theorem idle_fails : model_basic.admits idleU lineW ∧ ¬ model_basic.Solves idleU lineW := by
  refine ⟨admits_all _ _, ?_⟩
  change ¬ (Compose.compose axes_basic goal_basic parts_basic).Solves
    (Compose.uniformRun axes_basic goal_basic (parts_basic.readings axes_basic goal_basic)
      (parts_basic.admitsIdle axes_basic goal_basic rfl) idleU () 3) lineW
  rw [run_basic idleU 3 (show 2 ≤ 3 by norm_num)]
  rintro ⟨-, hs⟩
  have hev : (parts_basic.readings axes_basic goal_basic).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true] at hs
  exact ModelSanity.idle_event_fails_line false axes_basic (idleExec ModelSanity.lineWorld).run
    (fun _ => rfl) ∅ (fun _ => 0) ModelSanity.lineWorld.pattern
    (hs rfl _ _ (idleExec_admitted ModelSanity.lineWorld))

end MobilityMatters.Survey.CircleFormation.BasicSolver
