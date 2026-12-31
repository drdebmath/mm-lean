module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncStopChiralityPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStopChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobotCore
public import MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColourRun
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2.TwoRobots
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2.ThreeRobots

@[expose] public section

/-!
# Terminating grid exploration, ASYNC, common chirality, `φ = 2`: the five generated rows

Rows of the variant `grid_async_stop_chirality_phi2` (family `exploration-luminous`) over
`model_grid_async_stop_chirality_phi2`; readings of audit #243 (accepted, ruling of 22 Nov 2026).

| Source | Lean name | Status |
| --- | --- | --- |
| [Nagahama2022Grid] §4.3.1, Algorithm 6 (2 robots, 3 colours) | `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0` | PROVED: `GridAsyncStopChiralityPhi2.twoRobotsThreeColours` (subtask #1114), all admitted grids; the witness is our own sweep with the same resources, not Algorithm 6 |
| [Nagahama2022Grid] §4.3.3, Algorithm 8 (3 robots, 2 colours) | `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_1` | PROVED: `GridAsyncStopChiralityPhi2.threeRobotsTwoColours` (subtask #1115), all admitted grids; the witness is our own sweep with the same resources, not Algorithm 8 |
| [Bramas2023Chirality] Theorem 1 (one robot), terminating | `obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0` | PROVED: `GridOneRobot.not_explores_one` (bouncing run on `9 × 9`), FSYNC run admitted by ASYNC (`Async.admitsFSync`) |
| [Bramas2023Chirality] Theorem 2 (two robots, one colour), terminating | `obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1` | PROVED: `GridTwoOneColour.not_task_two` (a terminating adversary on `20 × 20`, not Bramas' perpetual proof), transferred by `task_fsync_of_async` |
| Survey optimality, agents = 2 | `obligation_optimal_agents_grid_async_stop_chirality_phi2` | PROVED: upper half `twoRobotsThreeColours` (subtask #1114); lower half the one-robot row above |

Declared deviations of audit #243 the proofs rely on: GR-async (`scheduler = async` is fair rounds
of atomic subsets and admits the fully synchronous runs, used by both lower rows); towers and strong
multiplicity (faithful to Nagahama); G1 (the goal is `ObliviousExploration.TerminatingGoal`: every
node visited and the configuration eventually constant); GR3 (fixed by hub task #1513: compute does not read the sides; the witnesses `TR.prog`,
`TT.prog` never did, only their designated starts read them) and GR4
(every grid `a, b ≥ 1` is admitted, thinner than the source's `m ≥ 2, n ≥ 3`) for the upper rows,
which the subtasks prove on all admitted grids, for every fair round schedule and every choice of
rotation frames. The upper rows are existence statements: their witnesses are sequential sweeps
written for this task (two robots and three colours; three robots and two colours; lights the only
memory, `φ = 2`, common chirality), not Nagahama's Algorithms 6 and 8, which stay NOT FORMALISED. The lower rows use the grids `9 × 9` and `20 × 20`,
inside the source's range. The colour row's transfer from perpetual to terminating exploration,
unverified in the source (audit #243, A4), is replaced by the terminating adversary of
`GridTwoOneColour` (FSYNC runs, hence admitted by ASYNC).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopChiralityPhi2
open MobilityMatters MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- A fault-free FSYNC run is an ASYNC run (`Async.admitsFSync`): a program that meets the goal
under ASYNC meets it in the FSYNC sibling `grid_fsync_stop_chirality_phi2` (same other parts). -/
theorem task_fsync_of_async (alg : EgoAlgorithm) (w : GridRobotInstance)
    (hne : 0 < alg.program.robots)
    (hT : Assumptions.Model.Topology.GridEgo.task parts_grid_async_stop_chirality_phi2 alg w) :
    Assumptions.Model.Topology.GridEgo.task parts_grid_fsync_stop_chirality_phi2 alg w := by
  intro e h0 henv hs
  have : Nonempty (Fin alg.program.robots) := ⟨⟨0, hne⟩⟩
  exact hT e h0 henv (Assumptions.Family.Scheduler.Async.admitsFSync (e.toExecution henv.2.2.1) hs)

theorem obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0
      model_grid_async_stop_chirality_phi2 model_grid_async_stop_chirality_phi2_assumptions := by
  obtain ⟨alg, hk, hc, hs⟩ := GridAsyncStopChiralityPhi2.twoRobotsThreeColours
  exact ⟨alg, fun _ => hk, fun _ => hc, trivial, trivial, ⟨GridOneRobot.grid9, (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial)⟩,
    fun w _ => hs w⟩

theorem obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_1
      model_grid_async_stop_chirality_phi2 model_grid_async_stop_chirality_phi2_assumptions := by
  obtain ⟨alg, hk, hc, hs⟩ := GridAsyncStopChiralityPhi2.threeRobotsTwoColours
  exact ⟨alg, fun _ => hk, fun _ => hc, trivial, trivial, ⟨GridOneRobot.grid9, (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial)⟩,
    fun w _ => hs w⟩

theorem obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0
      model_grid_async_stop_chirality_phi2 model_grid_async_stop_chirality_phi2_assumptions := by
  rintro ⟨alg, hteam, -, -, -, -, hsolves⟩
  let Q : Assumptions.Model.Topology.GridEgo.Parts :=
    { parts_grid_async_stop_chirality_phi2 with
      scheduler := Assumptions.Family.Scheduler.FSync.meaning }
  have hk : alg.1.team ≤ 1 := hteam GridOneRobot.grid9
  obtain ⟨e, hstart, henv, hsched, hnf, D, hmiss⟩ :=
    GridOneRobot.not_explores_one Q rfl rfl rfl Assumptions.Engine.Exclusivity.Towers.admitsSolo
      (by decide) (by decide) alg.1 hk
  have hs : Assumptions.Family.Scheduler.Async.meaning.run e := by
    by_cases hzero : alg.1.team = 0
    · have noRobot (i : Fin alg.1.program.robots) : False := by
        have hi := i.isLt
        change alg.1.program.robots = 0 at hzero
        omega
      let ae : Async.AsyncExecution _
          (alg.1.program.toAlgorithm GridOneRobot.grid9.a GridOneRobot.grid9.b Q.visibility.range) :=
        ⟨e.conf 0, fun _ => .idle, e.adv⟩
      refine ⟨fun i => (noRobot i).elim, fun _ => ⟨ae, fun i => (noRobot i).elim, ?_⟩⟩
      intro t
      funext i
      exact (noRobot i).elim
    · have : Nonempty (Fin alg.1.program.robots) := ⟨⟨0, Nat.pos_of_ne_zero hzero⟩⟩
      exact Assumptions.Family.Scheduler.Async.admitsFSync (e.toExecution hnf) hsched
  have hg := hsolves GridOneRobot.grid9 (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial) trivial e hstart henv hs
  obtain ⟨t, r, hr⟩ := hg.1 D
  exact hmiss t r hr

theorem obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1
      model_grid_async_stop_chirality_phi2 model_grid_async_stop_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, hcol, -, -, -, hall⟩
  have hk : alg.1.team = 2 := ha GridTwoOneColour.grid20
  have hc1 : alg.1.colours ≤ 1 := hcol GridTwoOneColour.grid20
  have hadm := alg.2
  have hc : alg.1.colours = 1 := by have := hadm.1.1; omega
  have hne : 0 < alg.1.program.robots := by
    change 0 < alg.1.team
    omega
  exact GridTwoOneColour.not_task_two alg.1 hk hc hadm.1.2
    (task_fsync_of_async alg.1 _ hne (hall GridTwoOneColour.grid20 (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial) trivial))

theorem obligation_optimal_agents_grid_async_stop_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_grid_async_stop_chirality_phi2
      model_grid_async_stop_chirality_phi2 model_grid_async_stop_chirality_phi2_assumptions := by
  obtain ⟨alg, hk, -, hs⟩ := GridAsyncStopChiralityPhi2.twoRobotsThreeColours
  refine ⟨⟨alg, hk, ⟨GridOneRobot.grid9, (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial)⟩, fun w _ => hs w⟩, ?_⟩
  intro alg' hall
  by_contra hlt
  have hk' : alg'.1.team ≤ 1 := by
    have : model_grid_async_stop_chirality_phi2.agents alg' < 2 := by omega
    exact Nat.lt_succ_iff.mp this
  exact obligation_lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0
    ⟨alg', fun _ => hk', trivial, trivial, trivial, ⟨GridOneRobot.grid9, (And.intro (Or.inl (And.intro (by decide) (by decide))) trivial), trivial⟩,
      fun w hw _ => hall w hw⟩

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopChiralityPhi2
