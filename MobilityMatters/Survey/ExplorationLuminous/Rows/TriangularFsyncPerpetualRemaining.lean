module

public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TriangularFsyncPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TriangularFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneAvoid
public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneBridge

@[expose] public section

/-!
# `triangular-fsync-perpetual`: two robots with one colour cannot explore (row `_1`)

Hub task #904.  [Das2025Triangular] Theorem 3.2 (p. 251): two oblivious robots (one colour),
`φ = 2` and hence `φ = 1`, cannot perpetually explore a triangular grid.  The paper's sketch is
for *self-inconsistent* robots (the adversary sets each robot's local orientation in every
round).  The generated model `model_triangular_fsync_perpetual` has `frameConsistency =
perRobot` (each robot keeps its mirror bit).  The adversary here uses **rotations only** (every
mirror bit `false`), so the proof does not rest on a model stronger than the source: it holds
for robots that keep their chirality, and a fortiori for self-inconsistent ones.  The argument
is ours (the paper's sketch does not cover consistent robots):

* `TriangularTwoOneBridge.bridge`: for every program of two robots, one colour, one state,
  the adversary builds a run of the model whose positions follow the abstract rounds `AStep`
  (`TriangularTwoOneGame`): a lone robot or a tower on a complete node is sent one step
  towards the border; a robot with its partner on a neighbour has its partner named `(1,0)`, so
  two such robots move symmetrically.
* `TriangularTwoOneAvoid.avoid`: on the `11 × 11` grid every run of abstract rounds eventually
  avoids some node of depth four or more (invariant `Inv`, `TriangularTwoOneInv`; runs outside
  it, `TriangularTwoOneOutside`).  Simulated first on grids up to `15 × 15`, every rule class.

Non-vacuity: the same model has a solver, two robots with three colours
(`TriangularConsistent.Das2025Triangular_triangular_fsync_perpetual_0`, `cons_solves`), and
every program of two robots admits every grid (designated start).

| Source | Lean name | Status |
|---|---|---|
| [Das2025Triangular] Thm 3.2, p. 251 (two robots, one colour, `φ = 1`) | `lb_Das2025Triangular_triangular_fsync_perpetual_1` | PROVED, for robots keeping their chirality (stronger than the source's self-inconsistent setting), through the sorry-free files `TriangularTwoOne{Game,Inv,Outside,Avoid,Bridge}` (subtasks #3356-#3360). Declared deviations GR-tri: the program reads the sides (an impossibility against such programs is stronger); PROVED without the no-collision conjunct (towers are allowed, task 154). |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsTriangularFsyncPerpetualRemaining

open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

/-- The `11 × 11` triangular grid. -/
def grid11' : TriRobotInstance := ⟨11, 11, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

/-- **[Das2025Triangular] Theorem 3.2, `φ = 1`, as generated**: no algorithm of two robots with
one colour explores every triangular grid perpetually, in the model with no common chirality,
each robot keeping its own (`model_triangular_fsync_perpetual`). -/
theorem lb_Das2025Triangular_triangular_fsync_perpetual_1 :
    Claims.exploration_luminous.obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1
      Models.model_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual_assumptions := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hk : alg.1.program.robots = 2 := ha grid11'
  have hc1 : alg.1.colours ≤ 1 := hc grid11'
  obtain ⟨hc0, hs⟩ : 1 ≤ alg.1.colours ∧ alg.1.states = 1 := alg.2
  have hcol : alg.1.colours = 1 := by omega
  obtain ⟨R, e, h0, henv, hrun, hstep⟩ := bridge alg.1 hk hcol hs grid11'
  have hT : Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run 0 e :=
    hall grid11' trivial trivial e h0 henv hrun
  have hnf : NoFaults e := henv.2.2.1
  let d : CrashData e :=
    ⟨∅, fun _ => 0, fun t i _ => hnf t i, fun i hi => absurd hi (by simp)⟩
  obtain ⟨D, T, hD⟩ := avoid (a := grid11'.a) (b := grid11'.b) (by decide) (by decide) R _ hstep
  obtain ⟨t', ht', r, -, hr⟩ := hT d (AtMostFaulty.empty _) D T
  obtain ⟨r, hrl⟩ := r
  have hr2 : r = 0 ∨ r = 1 := by omega
  rcases hr2 with rfl | rfl
  · exact (hD t' ht').1 hr
  · exact (hD t' ht').2 hr

end MobilityMatters.Survey.ExplorationLuminous.RowsTriangularFsyncPerpetualRemaining

#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsTriangularFsyncPerpetualRemaining.lb_Das2025Triangular_triangular_fsync_perpetual_1
