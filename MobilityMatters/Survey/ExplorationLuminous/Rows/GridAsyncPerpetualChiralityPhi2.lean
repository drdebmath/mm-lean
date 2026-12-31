module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A2Wide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A2Thin
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobotCore

@[expose] public section
/-!
# Perpetual grid exploration with common chirality and visibility two

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid, Table 1, and Bramas2023Chirality §7.2 | `obligation_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0` | PROVED (hub task 442; uniform since hub task 1513) with A2 of Bramas2026AsyncGrid (Theorem 5): one rule `A2W.snake` on every grid (`stitchUniform`), explored from `A2W.startPos` on every admitted grid (`A2W.main`, both sides at least three). Deviation: the source row cites the transformation of Bramas2023Chirality; the same generated bound (3 robots, 2 colours) is proved with A2. |
| Bramas2026AsyncGrid §4.1, Theorem 4 | `obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1` | STATED ONLY since hub task 1513 (GR3, uniform rule open): the proof of hub task 631 used a different rule when a side is four (`a1ThinWidth4`, hub task 609) and when both sides are at least five (`a1Wide`, hub task 600); a program may no longer choose its rule by the sides. The per-grid certificates are kept as `obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1_perGrid` in `Rows/GridAsyncPerpetualChiralityPhi2A1.lean`. |
| Bramas2023Chirality, Theorem 1, PDF pp. 15–16 | `obligation_lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0` | PROVED (hub task 442) from `GridOneRobot.not_explores_one` on the `9 × 9` grid. |
| Bramas2026AsyncGrid §3, Theorem 3 | `obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1` | STATED ONLY for the paper's Theorem 3. The line-based Lean proof (witness `threeOblivious`, a `1 × n` line) was retired with GR4 (hub task 375, 25 Nov 2026): the model now asks `3 ≤ a ∧ 3 ≤ b` (`GRID_EGO_FITS`), which excludes the line. Not booked; the paper's argument on grids with large sides is not formalised. |
| Survey colour optimality | `obligation_optimal_colours_grid_async_perpetual_chirality_phi2` | STATED ONLY: the A2 upper half is proved; the lower half is the Theorem 3 row, whose line-based proof was retired with GR4 (hub task 375). |

Declared deviations (audit #240) the proofs rely on: the generated ASYNC scheduler is read
as fair rounds of atomic subsets and admits the fully synchronous run (GR-async); views are
transparent with strong multiplicity, towers are allowed and edge exclusivity is not
modelled (GR-excl); since hub task 1513 Compute does not read the dimensions (GR3 fixed: one rule
for every grid, only the designated start reads the sides); since hub task 375 the model requires
both sides to be at least the team size (`GRID_EGO_FITS`), which excludes the `1 × n` line (GR4).
The upper bound runs the single rule `A2W.snake` on every grid (`stitchUniform`) and is proved on
the admitted grids. The model has a single designated start per grid. The one-robot
lower bound uses the fully synchronous bouncing run on the `9 × 9` grid. The three-robot
lower bound used GR4: its witness was a `1 × n` line, a grid the paper excludes; since hub
task 375 the model requires both sides to be at least the team size, and that proof was
retired. `one_robot_class_met`
(one robot on the `1 × 1` grid) is only the non-vacuity witness of the `QuestionOn` rows.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2

open MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

noncomputable abbrev gridModel := model_grid_async_perpetual_chirality_phi2

def pointGrid : GridRobotInstance :=
  ⟨1, 1, by decide, by decide, fun _ _ => (0, 0)⟩

/-- A `3 × 3` grid (the adversary's placement is not read: the start is designated): it meets
every instance condition of the grid variants (engine finding GR4, hub task #375). -/
def grid3 : GridRobotInstance :=
  ⟨3, 3, by decide, by decide, fun _ _ => (0, 0)⟩

/-- A team of three admits the `3 × 3` grid, with or without the source's instance condition
(`k ≤ a ∧ k ≤ b`, [Bramas2026AsyncGrid] §2 p.3; engine finding GR4, hub task #375). -/
private theorem grid3_admits (alg : gridModel.Algo) (hk : alg.1.team = 3) :
    gridModel.admits alg grid3 := by
  refine And.intro ?_ trivial
  first
    | trivial
    | exact And.intro ((Nat.le_of_eq hk).trans (by decide)) ((Nat.le_of_eq hk).trans (by decide))

def idleRobot : MobilityMatters.Assemble.GridEgo.EgoAlgorithm where
  colours := 1
  states := 1
  program :=
    { robots := 1
      initPos := fun _ _ ha hb _ => (⟨0, ha⟩, ⟨0, hb⟩)
      init := 0
      initLight := 0
      startLights := fun _ => 0
      compute := fun _ _ => (0, 0, .stay)
      stopped := fun _ => False
      staysWhenStopped := fun _ _ h => h.elim }

/-- A one-robot program meets the goal on an admitted grid of one node. -/
theorem one_robot_class_met : QuestionOn.Met gridModel (fun _ => True) := by
  refine ⟨⟨idleRobot, ⟨⟨by decide, rfl⟩, fun h => by cases h⟩⟩, pointGrid,
    And.intro (by trivial) trivial, trivial, ?_⟩
  intro e _ _ _ d hd v T
  change AtMostFaulty 0 d.crashed at hd
  have hempty := (Set.ncard_eq_zero hd.1).mp (Nat.le_zero.mp hd.2)
  refine ⟨T, le_rfl, (0 : Fin 1), Or.inl ?_, ?_⟩
  · rw [hempty]
    exact Set.notMem_empty _
  · change ((e.conf T (0 : Fin 1)).1.1 : Fin 1 × Fin 1) = v
    exact Subsingleton.elim (α := Fin 1 × Fin 1) _ _

/-- A2 as one program: the rule `A2W.snake` on every grid (GR3, hub task #1513), solving the task on
every grid with both sides at least three. -/
private theorem twoColourSolver :
    ∃ alg : gridModel.Algo, alg.1.team = 3 ∧ alg.1.colours = 2 ∧
      ∀ w : GridRobotInstance, 3 ≤ w.a → 3 ≤ w.b → gridModel.Solves alg w := by
  obtain ⟨alg, hk, hc, solves⟩ :=
    stitchUniform a2Lights 0 A2W.snake (fun a b ha hb => ⟨_, A2W.main a b ha hb⟩)
  exact ⟨alg, hk, hc, solves⟩

/-- The generated three-robot, two-colour upper bound via Bramas2026AsyncGrid A2. -/
theorem obligation_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0
      model_grid_async_perpetual_chirality_phi2 model_grid_async_perpetual_chirality_phi2_assumptions := by
  obtain ⟨alg, hk, hc, solves⟩ := twoColourSolver
  refine ⟨alg, fun _ => ?_, fun _ => ?_, trivial, trivial, ⟨grid3, grid3_admits alg hk⟩,
    fun w hw => solves w ?_ ?_⟩
  · show alg.1.team ≤ 3
    omega
  · show alg.1.colours ≤ 2
    omega
  · have h := hw.1
    change alg.1.team ≤ w.a ∧ alg.1.team ≤ w.b at h
    omega
  · have h := hw.1
    change alg.1.team ≤ w.a ∧ alg.1.team ≤ w.b at h
    omega

/-- Bramas2023Chirality, Theorem 1 (PDF pp. 15–16), specialized to visibility two.
The generated scheduler admits the fully synchronous bouncing run. -/
theorem obligation_lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0
      model_grid_async_perpetual_chirality_phi2 model_grid_async_perpetual_chirality_phi2_assumptions := by
  rintro ⟨alg, hteam, -, -, -, -, hsolves⟩
  let P := parts_grid_async_perpetual_chirality_phi2
  let Q : Assumptions.Model.Topology.GridEgo.Parts :=
    { P with scheduler := Assumptions.Family.Scheduler.FSync.meaning }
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
  have hgoal := hsolves GridOneRobot.grid9
    (And.intro (by first | trivial | exact And.intro (hk.trans (by decide)) (hk.trans (by decide)))
      trivial) trivial e hstart henv hs
  obtain ⟨d, -, hd⟩ := hnf.noCrash (f := 0)
  obtain ⟨t, -, r, -, hr⟩ := hgoal d hd D 0
  exact hmiss t r hr

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2

#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2.one_robot_class_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2.obligation_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2.obligation_lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0
