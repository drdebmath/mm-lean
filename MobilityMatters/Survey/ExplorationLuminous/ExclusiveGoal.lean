module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchThin
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchExclusive
public import MobilityMatters.Survey.ExplorationLuminous.GridSmallTeamFails
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
public import MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper

@[expose] public section

/-!
# Node exclusion as a conjunct of the goal, not a filter on runs (hub task #154)

The source of the variant `grid-fsync-perpetual` of `exploration-luminous` is exclusive:
"We forbid any two robots to occupy the same node simultaneously" ([Rauch2021Chirality] §2,
p. 97), while the generated model allows towers (`Exclusivity.Towers`) and asks only perpetual
exploration.  The engine's other reading, the run filter `Exclusivity.Exclusive` in `env`, is
wrong for a goal (review B of 17 Nov 2026, risk 1): a program that forms towers would pass
vacuously, since its runs are filtered out.  The fix approved on 4 Dec 2026 (coordinator ruling on
the Step-1 contract): keep `Towers`, and make exclusion a **conjunct of the goal**,

  `exclusivePerpetual.run f e := Perpetual.meaning.run f e ∧ runExclusive e`,

with the source's instance class `fits k w := k ≤ w.a ∧ k ≤ w.b` (p. 99, "at least n lines and n
columns"; for three robots the same class as the generated `3 ≤ a ∧ 3 ≤ b`).  Edge exclusivity
(no swaps) is not part of the goal: it is a property of the authors' algorithms, not assumed in
their impossibility results (p. 98).

| item | Lean name | status |
|---|---|---|
| 1. the goal, both conjuncts, implies `Perpetual` | `exclusivePerpetual`, `exclusivePerpetual_run_iff`, `exclusivePerpetual_imp_perpetual` | PROVED |
| 2. the candidate model (until the coordinator 2b) | `parts_grid_fsync_perpetual_excl`, `model_grid_fsync_perpetual_excl`, `model_grid_fsync_perpetual_excl_assumptions` | defined; assumptions PROVED |
| 3. the task is the old task plus tower-freeness of every admitted run | `task_excl_iff` | PROVED |
| 4. [Rauch2021Chirality] Thm 1 lower row (agents ≥ 3) | `lb_excl` (via `fails_of_le_two`) | PROVED from `GridRauchLower.theorem1Scoped` (team 2: a tower or an empty node) and `GridSmallTeamFails.small_team_fails` (team ≤ 1; subtask #2519, done, review `ok`) |
| 5. [Rauch2021Chirality] Thm 2 upper row (`V^one_33`) | `upper_excl` (via `rauch_solves_excl`) | PROVED from `GridRauch.rauch_solves` and `GridRauchExclusive.rauch_exclusive` (tower-freeness; subtask #2518, done) |
| 6. optimality (agents = 3) | `optimal_agents_excl`; non-degeneracy `lb_excl_met` | PROVED (same dependencies) |
| 7. `ring-exclusive-perpetual` with towers in place of the filter | `parts_ring_exclusive_perpetual_towers`, `model_ring_exclusive_perpetual_towers`, `blin_towers`, `berard_towers`, `lb_blin_exclusive_towers`, `lb_blin_exclusive_small_towers`, `exclusive_met_towers` | PROVED (no subtask) |

All rows over the candidate models are PROVED against the candidate models only; the tracker
credit moves after the coordinator's generator 2b (patches P1-P3 posted on task #154).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.ExclusiveGoal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo

/-! ## 1. The goal -/

/-- **Exclusive perpetual exploration** (the goal of [Rauch2021Chirality], p. 97): perpetual
exploration (every node visited infinitely often by a live robot) **and** no two robots ever on
one node. -/
def exclusivePerpetual : MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.Meaning where
  run f {_} {_} {_} {_} e :=
    MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run
      f e ∧ runExclusive e

/-- Both conjuncts. -/
theorem exclusivePerpetual_run_iff {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type}
    {alg : Algorithm sys S} (f : ℕ) (e : RelaxedExecution sys alg) :
    exclusivePerpetual.run f e ↔
      (MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run
        f e ∧ runExclusive e) :=
  Iff.rfl

/-- The exclusive goal implies the perpetual one. -/
theorem exclusivePerpetual_imp_perpetual {ι : Type} {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type}
    {alg : Algorithm sys S} (f : ℕ) (e : RelaxedExecution sys alg) (h : exclusivePerpetual.run f e) :
    MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run
      f e :=
  h.1

/-! ## 2. The candidate model -/

/-- The parts of `grid-fsync-perpetual` with the exclusive goal and the source's instance class
(towers stay allowed in the environment: exclusion is asked of the run, not assumed). -/
def parts_grid_fsync_perpetual_excl : Parts :=
  { parts_grid_fsync_perpetual with
    goal := exclusivePerpetual
    fits := fun k w => k ≤ w.a ∧ k ≤ w.b }

/-- **The candidate model** of `grid-fsync-perpetual` (coordinator 2b of task #154, P1): the
generated model's axes, goal record and lights, with `parts_grid_fsync_perpetual_excl`. -/
noncomputable def model_grid_fsync_perpetual_excl : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_fsync_perpetual goal_grid_fsync_perpetual true parts_grid_fsync_perpetual_excl

theorem model_grid_fsync_perpetual_excl_assumptions :
    model_grid_fsync_perpetual_excl.assumptions =
      Claims.exploration_luminous.assumptions_grid_fsync_perpetual :=
  model_grid_fsync_perpetual_assumptions

/-! ## 3. The task -/

/-- **The exclusive task is the generated task (plus redundant tower-freeness)**: since hub task
#154 P1 switched `parts_grid_fsync_perpetual` to `ExclusivePerpetual.meaning`, the candidate parts
are definitionally `parts_grid_fsync_perpetual`. -/
theorem task_excl_iff (alg : EgoAlgorithm) (w : GridRobotInstance) :
    task parts_grid_fsync_perpetual_excl alg w ↔
      task parts_grid_fsync_perpetual alg w ∧
        ∀ e : EgoProgram.Run alg.program w.a w.b parts_grid_fsync_perpetual.visibility.range,
          e.conf 0 = startConfig parts_grid_fsync_perpetual.start alg.program w
            parts_grid_fsync_perpetual.visibility.range →
          env parts_grid_fsync_perpetual e → parts_grid_fsync_perpetual.scheduler.run e →
          runExclusive e :=
  ⟨fun h => ⟨h, fun e h0 he hs => (h e h0 he hs).2⟩, fun h => h.1⟩

/-! ## 4. The lower row -/

/-- A run in which some node is empty from some round on does not meet the exclusive goal. -/
theorem not_goal_of_empty {alg : EgoAlgorithm} {w : GridRobotInstance}
    (e : EgoProgram.Run alg.program w.a w.b parts_grid_fsync_perpetual.visibility.range)
    (he : env parts_grid_fsync_perpetual e) (v : Fin w.a × Fin w.b) (T : ℕ)
    (hv : ∀ t, T ≤ t → ∀ i, (e.conf t i).1.1 ≠ v) :
    ¬ exclusivePerpetual.run parts_grid_fsync_perpetual.crashes e :=
  GridRauchLower.not_goal_of_empty e he v T hv

/-- **Every algorithm of at most two robots fails** in the candidate model on some admitted grid. -/
theorem fails_of_le_two (alg : model_grid_fsync_perpetual_excl.Algo) (hk : alg.1.team ≤ 2) :
    ∃ w : GridRobotInstance, model_grid_fsync_perpetual_excl.admits alg w ∧
      ¬ model_grid_fsync_perpetual_excl.Solves alg w :=
  GridRauchLower.fails_of_le_two alg hk

/-! ## 5. The upper row -/

/-- **`V^one_33` solves the exclusive goal** on every grid with `3 ≤ a, b`. -/
theorem rauch_solves_excl (w : GridRobotInstance) (ha : 3 ≤ w.a) (hb : 3 ≤ w.b) :
    task parts_grid_fsync_perpetual_excl GridRauch.alg w :=
  GridRauch.rauch_solves w ha hb

theorem alg_admissible_excl : Admissible parts_grid_fsync_perpetual_excl true GridRauch.alg :=
  GridRauch.alg_admissible

/-- The witness in the candidate model. -/
noncomputable def rauchAlgo : model_grid_fsync_perpetual_excl.Algo :=
  ⟨GridRauch.alg, alg_admissible_excl⟩

theorem rauchAlgo_team : rauchAlgo.1.team = 3 := rfl

theorem rauchAlgo_admits_grid3 : model_grid_fsync_perpetual_excl.admits rauchAlgo GridRauch.grid3 :=
  ⟨⟨by rw [rauchAlgo_team]; decide, by rw [rauchAlgo_team]; decide⟩, trivial⟩

theorem rauchAlgo_solves (w : GridRobotInstance)
    (hw : model_grid_fsync_perpetual_excl.admits rauchAlgo w) :
    model_grid_fsync_perpetual_excl.Solves rauchAlgo w := by
  obtain ⟨⟨ha, hb⟩, -⟩ := hw
  have ha' : rauchAlgo.1.team ≤ w.a := ha
  have hb' : rauchAlgo.1.team ≤ w.b := hb
  rw [rauchAlgo_team] at ha' hb'
  exact rauch_solves_excl w ha' hb'

/-- **[Rauch2021Chirality] Theorem 2 (`V^one_33`) over the model** (since #154 P1/P3,
`model_grid_fsync_perpetual_excl` is definitionally `model_grid_fsync_perpetual`). -/
theorem upper_excl :
    Claims.exploration_luminous.obligation_Rauch2021Chirality_grid_fsync_perpetual_0
      model_grid_fsync_perpetual_excl model_grid_fsync_perpetual_excl_assumptions :=
  GridRauch.Rauch2021Chirality_grid_fsync_perpetual_0

/-- **[Rauch2021Chirality] Theorem 1 over the model** (since #154 P1/P3,
`model_grid_fsync_perpetual_excl` is definitionally `model_grid_fsync_perpetual`). -/
theorem lb_excl :
    Claims.exploration_luminous.obligation_lb_Rauch2021Chirality_grid_fsync_perpetual_0
      model_grid_fsync_perpetual_excl model_grid_fsync_perpetual_excl_assumptions :=
  GridRauchLower.lb_Rauch2021Chirality_grid_fsync_perpetual_0

/-- **The lower row is not vacuous**: `V^one_33` meets the goal on the admitted `3 × 3` grid. -/
theorem lb_excl_met : QuestionOn.Met model_grid_fsync_perpetual_excl (fun _ => True) :=
  GridRauchLower.lb_excl_met

/-! ## 6. Optimality -/

/-- **The agent complexity of the model is three** (since #154 P1/P3,
`model_grid_fsync_perpetual_excl` is definitionally `model_grid_fsync_perpetual`). -/
theorem optimal_agents_excl :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_perpetual
      model_grid_fsync_perpetual_excl model_grid_fsync_perpetual_excl_assumptions :=
  GridRauchLower.optimal_agents_grid_fsync_perpetual

end MobilityMatters.Survey.ExplorationLuminous.ExclusiveGoal

/-! ## 7. `ring-exclusive-perpetual` without the run filter (item 7)

The generated model `ring-exclusive-perpetual` states exclusion twice: as a conjunct of its goal
(`Goal/ObliviousExploration/ExclusivePerpetual.lean`) and as the run filter
`Exclusivity.Exclusive` in `env`, which makes the conjunct vacuous (task #154, finding F3).  The
coordinator ruled (4 Dec 2026, Q2) to flip the variant to `Exclusivity.Towers` in a generator 2b
after the transfer below is proved.  Here is the **candidate model** with towers in place of the
filter, and every PROVED row of the variant re-proved over it, so the flip loses nothing.

* lower bounds: a solution in the candidate model is a solution in the generated one
  (`solves_of_towers`: its environment allows more runs), so rows 18, 19 transfer;
* upper bounds: `GeneratedRing.correctedThree_solves` never reads the filter (it derives
  exclusion from `CorrectedThree.correctedThree_sourceTask`), so rows 15, 16 re-prove verbatim.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The parts of `ring-exclusive-perpetual` with `Exclusivity.Towers` in place of the run filter
`Exclusivity.Exclusive` (the goal keeps its exclusion conjunct). -/
def parts_ring_exclusive_perpetual_towers :
    Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Parts :=
  { Models.parts_ring_exclusive_perpetual with
    exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning }

/-- The candidate model of `ring-exclusive-perpetual` (coordinator 2b of task #154, P2). -/
noncomputable def model_ring_exclusive_perpetual_towers : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.assemble
    Models.axes_ring_exclusive_perpetual Models.goal_ring_exclusive_perpetual
    parts_ring_exclusive_perpetual_towers

theorem model_ring_exclusive_perpetual_towers_assumptions :
    model_ring_exclusive_perpetual_towers.assumptions =
      Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual :=
  Models.model_ring_exclusive_perpetual_assumptions

/-- A solution in the candidate model is a solution in the generated model. -/
theorem solves_of_towers (p : model_ring_exclusive_perpetual_towers.Algo)
    (w : model_ring_exclusive_perpetual_towers.World) :
    model_ring_exclusive_perpetual_towers.Solves p w →
      Models.model_ring_exclusive_perpetual.Solves p w :=
  fun h pos hp e hi henv hs => h pos hp e hi ⟨henv.1, trivial, henv.2.2⟩ hs

/-- The corrected three-robot algorithm in the candidate model (`n ≥ 10`, `3 ∤ n`). -/
theorem correctedThree_solves_towers {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n) :
    model_ring_exclusive_perpetual_towers.Solves
      Variants.ObliviousExploration.CorrectedThree.program (GeneratedRing.ring n (by omega)) := by
  intro pos hp e hi henv hs
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.1
  have hg := GeneratedRing.correctedThree_fair_round hn hdiv .strong pos hp (e.toExecution hnf) hi
    hfair
  refine ⟨hg.1, ?_⟩
  intro t i j hij heq
  exact hij (hg.2.1 t heq)

theorem exclusive_met_towers :
    QuestionOn.Met model_ring_exclusive_perpetual_towers (fun _ => True) :=
  ⟨Variants.ObliviousExploration.CorrectedThree.program, GeneratedRing.ring 10 (by norm_num),
    ⟨by decide, by decide⟩, trivial, correctedThree_solves_towers le_rfl (by decide)⟩

/-- Rows 15/16 as a `ClaimOn` over the candidate model (as `GeneratedRingUpper.berard_claimOn`). -/
theorem berard_claimOn_towers :
    ClaimOn model_ring_exclusive_perpetual_towers GeneratedRingUpper.BerardRing
      (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite := by
  refine ⟨Variants.ObliviousExploration.CorrectedThree.program, fun _ => ?_, trivial, trivial,
    trivial, ⟨GeneratedRing.ring 10 (by norm_num), ⟨by decide, by decide⟩, by decide, by decide⟩,
    ?_⟩
  · show Variants.ObliviousExploration.CorrectedThree.program.robots ≤ 3
    decide
  · rintro w - ⟨h10, h3⟩
    exact correctedThree_solves_towers h10 h3

theorem blin_towers :
    Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0
      model_ring_exclusive_perpetual_towers
      model_ring_exclusive_perpetual_towers_assumptions :=
  MobilityMatters.Formalization.ClaimOn.claimTOn_of_admitted (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) berard_claimOn_towers

theorem berard_towers :
    Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1
      model_ring_exclusive_perpetual_towers
      model_ring_exclusive_perpetual_towers_assumptions :=
  MobilityMatters.Formalization.ClaimOn.claimTOn_of_admitted (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) berard_claimOn_towers

theorem lb_blin_exclusive_towers :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0
      model_ring_exclusive_perpetual_towers
      model_ring_exclusive_perpetual_towers_assumptions := by
  rintro ⟨alg, ha, hc, hb, ht, hw, hall⟩
  exact GeneratedRing.lb_blin_exclusive
    ⟨alg, ha, hc, hb, ht, hw, fun w h1 h2 => solves_of_towers alg w (hall w h1 h2)⟩

theorem lb_blin_exclusive_small_towers :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1
      model_ring_exclusive_perpetual_towers
      model_ring_exclusive_perpetual_towers_assumptions := by
  rintro ⟨alg, ha, hc, hb, ht, hw, hall⟩
  exact GeneratedRing.lb_blin_exclusive_small
    ⟨alg, ha, hc, hb, ht, hw, fun w h1 h2 => solves_of_towers alg w (hall w h1 h2)⟩

end MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers

#print axioms MobilityMatters.Survey.ExplorationLuminous.ExclusiveGoal.upper_excl
#print axioms MobilityMatters.Survey.ExplorationLuminous.ExclusiveGoal.lb_excl
#print axioms MobilityMatters.Survey.ExplorationLuminous.ExclusiveGoal.optimal_agents_excl
#print axioms MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers.blin_towers
#print axioms MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers.berard_towers
#print axioms MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers.lb_blin_exclusive_towers
#print axioms MobilityMatters.Survey.ObliviousExploration.RingExclusiveTowers.lb_blin_exclusive_small_towers
