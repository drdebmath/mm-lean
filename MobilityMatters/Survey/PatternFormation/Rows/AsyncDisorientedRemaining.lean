module

public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Formalization.Bound.PatternFormation.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedTwoRobots

@[expose] public section

/-!
# Pattern formation, ASYNC without agreement on coordinates

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] Thm 7.1 (§7 p. 440), weaker bound `QuestionT` | `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0` | PROVED for the generated bound row |
| [Flocchini2008Arbitrary] original result row | — | NOT STATED (withdrawn by #305) |
| [Cicerone2019Asynchronous] Thm 1 (§1.2 p. 4), sufficiency on `IsLeaderConfig` | `obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model` | STATED ONLY (#1712) |
| [Cicerone2019Asynchronous] Thm 1 (§1.2 p. 4), zero-colour upper bound on `IsLeaderConfig` | `obligation_optimal_colours_async_disoriented_at_model` | STATED ONLY (#1712) |

The generated lower bound rules out a uniform solver by using two robots and a point pattern.
The source proof starts with a regular polygon and excludes targets that are regular polygons
or single points.

The solver bridge `claim_of_solver` lifts correctness on every admitted team event run
from a leader configuration to the corresponding uniform zero-colour class claim.
The middle robot of the three-robot start used for coverage is a leader
(`isLeaderConfig_spread3`). The two generated class witnesses are tracked in #1408.
-/

namespace MobilityMatters.Survey.PatternFormation.Rows.AsyncDisorientedRemaining

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- Three robots on a line, three units apart: the middle robot is fixed by every
distance-preserving map of the robots (it is the only one with two robots at distance 3). -/
theorem isLeaderConfig_spread3 : IsLeaderConfig (Compose.spreadConfig : Config 3) := by
  have hd : ∀ i j : Fin 3, dist (Compose.spreadConfig (n := 3) i) (Compose.spreadConfig j) =
      |(0 + 3 * (i.val : ℝ)) - (0 + 3 * (j.val : ℝ))| := fun i j => by
    simp only [Compose.spreadConfig, Compose.spreadConfigAt]
    exact Compose.dist_planePoints _ _
  refine ⟨1, fun φ h => ?_⟩
  have h10 := h 1 0
  have h12 := h 1 2
  have h02 := h 0 2
  rw [hd, hd] at h10 h12 h02
  have h1 : φ 1 = 1 := by
    revert h10 h12 h02
    generalize φ 0 = a
    generalize φ 1 = b
    generalize φ 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num
  rw [h1]

/-- A uniform program that solves every admitted event run from a leader configuration
gives the variant's zero-colour class claim. -/
theorem claim_of_solver {program : PlaneUniformProgram axes_async_disoriented}
    (hT : ∀ (k : ℕ) (w : PlaneWorld) (h : w.1 = k)
      (r : PlaneEventRun axes_async_disoriented ((program.run k).at w.2.pattern))
      (d : PlaneEventCrash r),
      w.2.pattern.card = k → Function.Injective w.2.start → IsLeaderConfig w.2.start →
      parts_async_disoriented.eventAdmitted axes_async_disoriented
        (PlaneInstance.initialConf axes_async_disoriented ((program.run k).at w.2.pattern)
          h w.2) r d →
      GoalTerminating r.posAt w.2.pattern) :
    ClaimTOn model_async_disoriented
      (fun w => IsLeaderConfig w.1.2.start)
      Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite := by
  let u : Compose.UniformAlgo (parts_async_disoriented.readings axes_async_disoriented
      goal_async_disoriented) goal_async_disoriented :=
    ⟨program, parts_async_disoriented.uniform_admissible axes_async_disoriented
      goal_async_disoriented rfl _⟩
  let w₀ : model_async_disoriented.World :=
    ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
        refine ⟨by simp [TeamOk, goal_async_disoriented, Problems.GatherAny], trivial, ?_⟩
        refine ⟨?_, Compose.spreadConfig_injective, fun h => absurd h (by decide)⟩
        simp [strongSnapshot]⟩
  refine ⟨u, 0, ⟨w₀, ⟨@Compose.composeT_admits axes_async_disoriented goal_async_disoriented
    parts_async_disoriented rfl u w₀, trivial⟩, isLeaderConfig_spread3⟩,
    fun _ _ => le_of_eq rfl, trivial, trivial, ?_⟩
  rintro w ⟨⟨-, -⟩, hlead⟩
  have hkT : TeamOk goal_async_disoriented.team w.1.1 := w.2.1
  have hrun : Compose.uniformRun axes_async_disoriented goal_async_disoriented
      (parts_async_disoriented.readings axes_async_disoriented goal_async_disoriented)
      (parts_async_disoriented.admitsIdle axes_async_disoriented goal_async_disoriented rfl)
      u () w.1.1 = ⟨w.1.1, u.1.run w.1.1, u.2 _ hkT⟩ := by
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  show (Compose.modelOf axes_async_disoriented goal_async_disoriented
    (parts_async_disoriented.readings axes_async_disoriented goal_async_disoriented)).Solves
    (Compose.uniformRun axes_async_disoriented goal_async_disoriented
      (parts_async_disoriented.readings axes_async_disoriented goal_async_disoriented)
      (parts_async_disoriented.admitsIdle axes_async_disoriented goal_async_disoriented rfl)
      u () w.1.1) w
  rw [hrun]
  show _ = _ ∧ (if (parts_async_disoriented.readings axes_async_disoriented
    goal_async_disoriented).events then _ else _)
  refine ⟨rfl, ?_⟩
  have hev : (parts_async_disoriented.readings axes_async_disoriented goal_async_disoriented).events :=
    (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧
      axes_async_disoriented.atomicAsync = false)
  simp only [hev, ↓reduceIte]
  intro hw r d hadm
  obtain ⟨hcard, hinj, -⟩ :
      w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧ _ := w.2.2.2
  exact hT _ w.1 hw r d hcard hinj hlead hadm

/-- The generated lower bound associated with [Flocchini2008Arbitrary] Thm 7.1.
Two robots and a point pattern suffice to refute the uniform claim. -/
theorem obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 :
    Claims.pattern_formation.obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model :=
  AsyncDisorientedTwoRobots.lb_two_robots_point

end MobilityMatters.Survey.PatternFormation.Rows.AsyncDisorientedRemaining
