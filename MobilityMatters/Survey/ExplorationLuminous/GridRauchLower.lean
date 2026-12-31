module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.CornerBoxes
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairCore
public import MobilityMatters.Survey.ExplorationLuminous.GridSmallTeamFails
public import MobilityMatters.Survey.ExplorationLuminous.GridRauch

@[expose] public section

/-!
# Two robots with visibility 1 cannot perpetually explore grids: Theorem 1 and optimality (hub tasks #121, #154)

[Rauch2021Chirality] Theorem 1 (NETYS 2021, p. 103): "The PFGE is not solvable with only two
robots with visibility range 1, for any bounded number of colors."  Since hub task #154 P1/P3,
`model_grid_fsync_perpetual` has node exclusion as a conjunct of its goal (`ExclusivePerpetual`)
and the source's instance condition `fits k w := k ≤ w.a ∧ k ≤ w.b`, so `theorem1Scoped`
(two robots) together with `GridSmallTeamFails.small_team_fails` (at most one robot) directly
discharges the generated lower-bound and agent-optimality rows.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Theorem 1, p. 103 (scoped, APPROVAL #121 (C)) | `Theorem1Scoped`, `theorem1Scoped` | PROVED (from `pairCoreNear_proof`, subtask #157, and its subtasks #158-#160; standard axioms only) |
| reduction: robots at distance `≥ 6` are frozen, so only near pairs matter | `good_all_of_near`, `theorem1Scoped_of_near` | PROVED (`PairCoreNear` is a hypothesis here, discharged by `pairCoreNear_proof`) |
| the core: two robots near each other lose (Lemmas 1-7, pp. 101-103, made rigorous) | `PairCoreNear`, `pairCoreNear_proof` (`PairCore.lean`) | PROVED |
| the adversary's tools (confinement, freezing, admitted policy runs) | `CornerBoxes.lean` | PROVED |
| `obligation_lb_Rauch2021Chirality_grid_fsync_perpetual_0` (hub task #154 P3) | `lb_Rauch2021Chirality_grid_fsync_perpetual_0`, `lb_excl_met` | PROVED (standard axioms only) |
| `obligation_optimal_agents_grid_fsync_perpetual` (hub task #154 P3) | `optimal_agents_grid_fsync_perpetual` | PROVED (standard axioms only) |

**What is new compared with the paper.**  The paper's Lemmas 1-7 (pp. 101-103) are sketches;
Lemmas 3-6 have no proof, and the bound `B = |Cl|(|Cl|+1)/2` of the periodicity argument (p. 101)
counts colour pairs but not the relative positions of the robots.  The proof here is a rigorous
adversary argument on one square grid of side `N` chosen per program (not the paper's
`9B × 9B`): far pairs are frozen (`good_far`), near pairs lose by `pairCoreNear_proof` (straight
motion of an adjacent pair far from the walls, the adversary's choice of side on an axis of
symmetry, and a potential argument in place of the corner boxes).  With node exclusion in the goal
(#154 P1), a tower is a failure of the goal, so `theorem1Scoped` plus `small_team_fails` proves
both the lower-bound row and the agents-optimality row over `model_grid_fsync_perpetual`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo

/-- **[Rauch2021Chirality] Theorem 1, scoped (APPROVAL #121 (C))**: for every admissible program of
two robots of `model_grid_fsync_perpetual`, some admitted grid has an admitted run from the
designated start in which the two robots share a node at some round, or some node is empty from
some round on.  Proved as `theorem1Scoped`. -/
def Theorem1Scoped : Prop :=
  ∀ alg : model_grid_fsync_perpetual.Algo, alg.1.team = 2 →
    ∃ w : GridRobotInstance, model_grid_fsync_perpetual.admits alg w ∧
      ∃ e : EgoProgram.Run alg.1.program w.a w.b parts_grid_fsync_perpetual.visibility.range,
        e.conf 0 = startConfig parts_grid_fsync_perpetual.start alg.1.program w
          parts_grid_fsync_perpetual.visibility.range ∧
        env parts_grid_fsync_perpetual e ∧ parts_grid_fsync_perpetual.scheduler.run e ∧
        ((∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1) ∨
          ∃ v T, ∀ t, T ≤ t → ∀ i, (e.conf t i).1.1 ≠ v)

/-- **The core of the adversary argument** (robots near each other): for every program of two
robots there is a square grid of side `N ≥ 5` on which every configuration with the two robots
within distance `5` is good (`Good`: the adversary reaches a tower or empties a node for ever).
This is where [Rauch2021Chirality] Lemmas 1-7 (pp. 101-103) are needed. -/
def PairCoreNear : Prop :=
  ∀ alg : model_grid_fsync_perpetual.Algo, alg.1.team = 2 →
    ∃ N, 5 ≤ N ∧ ∀ c : Cfg alg.1.program N N,
      (∃ i j, i ≠ j ∧ mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i)) ≤ 5) →
        Good alg.1.program N N c

/-- With the core, every configuration is good: robots at distance `≥ 6` are frozen
(`good_far`). PROVED. -/
theorem good_all_of_near (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) (N : ℕ)
    (hN : 5 ≤ N)
    (hnear : ∀ c : Cfg alg.1.program N N,
      (∃ i j, i ≠ j ∧ mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i)) ≤ 5) →
        Good alg.1.program N N c)
    (c : Cfg alg.1.program N N) : Good alg.1.program N N c := by
  have hr : alg.1.program.robots = 2 := h2
  by_cases hfar : ∀ i j, i ≠ j →
      6 ≤ mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i))
  · exact good_far alg.1.program N N c (by omega) (by rw [hr]; omega) (by omega) hfar
  · push Not at hfar
    obtain ⟨i, j, hij, hlt⟩ := hfar
    exact hnear c ⟨i, j, hij, by omega⟩

/-- **Theorem 1 (scoped) from the core.** PROVED (CONDITIONAL: `PairCoreNear`). -/
theorem theorem1Scoped_of_near (h : PairCoreNear) : Theorem1Scoped := by
  intro alg h2
  obtain ⟨N, hN, hnear⟩ := h alg h2
  let w : GridRobotInstance := ⟨N, N, by omega, by omega, fun _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨π, hπ⟩ := good_all_of_near alg h2 N hN hnear
    (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1)
  obtain ⟨h0, henv, hsch⟩ := polRun_admitted alg w π
  have hw : model_grid_fsync_perpetual.admits alg w := by
    refine And.intro ?_ True.intro
    exact ⟨by show alg.1.team ≤ N; omega, by show alg.1.team ≤ N; omega⟩
  refine ⟨w, hw, polRun alg.1.program w.a w.b π
    (startConfig parts_grid_fsync_perpetual.start alg.1.program w 1), h0, henv, hsch, ?_⟩
  rcases hπ with ⟨t, i, j, hij, he⟩ | ⟨v, T, hT⟩
  · exact Or.inl ⟨t, i, j, hij, he⟩
  · exact Or.inr ⟨v, T, hT⟩

/-- **[Rauch2021Chirality] Theorem 1, scoped (APPROVAL #121 (C))**, from the core
`pairCoreNear_proof` (subtask #157). PROVED. -/
theorem theorem1Scoped : Theorem1Scoped :=
  theorem1Scoped_of_near pairCoreNear_proof

/-! ## The lower-bound and optimality rows (hub task #154 P3) -/

/-- A run in which some node is empty from some round on does not meet the exclusive goal. -/
theorem not_goal_of_empty {alg : EgoAlgorithm} {w : GridRobotInstance}
    (e : EgoProgram.Run alg.program w.a w.b parts_grid_fsync_perpetual.visibility.range)
    (he : env parts_grid_fsync_perpetual e) (v : Fin w.a × Fin w.b) (T : ℕ)
    (hv : ∀ t, T ≤ t → ∀ i, (e.conf t i).1.1 ≠ v) :
    ¬ parts_grid_fsync_perpetual.goal.run parts_grid_fsync_perpetual.crashes e := by
  intro h
  have hnf : NoFaults e := he.2.2.1
  let d : CrashData e :=
    { crashed := ∅, crashAt := fun _ => 0, correct := fun t i _ => hnf t i,
      crashes := fun i hi => absurd hi (by simp) }
  obtain ⟨t', ht', r, -, hr⟩ := h.1 d ⟨Set.finite_empty, by simp [d]⟩ v T
  exact hv t' ht' r hr

/-- **Every algorithm of at most two robots fails** in `model_grid_fsync_perpetual` on some
admitted grid. -/
theorem fails_of_le_two (alg : model_grid_fsync_perpetual.Algo) (hk : alg.1.team ≤ 2) :
    ∃ w : GridRobotInstance, model_grid_fsync_perpetual.admits alg w ∧
      ¬ model_grid_fsync_perpetual.Solves alg w := by
  rcases Nat.lt_or_eq_of_le hk with hlt | h2
  · obtain ⟨w, ha5, hb5, e, h0, henv, hsch, v, T, hv⟩ :=
      GridSmallTeamFails.small_team_fails alg.1 (by omega)
    refine ⟨w, ⟨⟨by show alg.1.team ≤ w.a; omega, by show alg.1.team ≤ w.b; omega⟩, trivial⟩, ?_⟩
    intro hsol
    exact not_goal_of_empty e henv v T hv (hsol e h0 henv hsch)
  · obtain ⟨w, hw, e, h0, henv, hsch, hbad⟩ := theorem1Scoped alg h2
    refine ⟨w, hw, ?_⟩
    intro hsol
    have hg := hsol e h0 henv hsch
    rcases hbad with ⟨t, i, j, hij, heq⟩ | ⟨v, T, hv⟩
    · exact hg.2 t i j hij heq
    · exact not_goal_of_empty e henv v T hv hg

/-- **[Rauch2021Chirality] Theorem 1 over `model_grid_fsync_perpetual`** (hub task #154 P3): no
algorithm with at most two robots explores every admitted grid perpetually and exclusively. -/
theorem lb_Rauch2021Chirality_grid_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_lb_Rauch2021Chirality_grid_fsync_perpetual_0
      model_grid_fsync_perpetual model_grid_fsync_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  obtain ⟨w, hw, hns⟩ := fails_of_le_two alg (ha GridRauch.grid3)
  exact hns (hall w hw trivial)

/-- **Non-vacuity of the lower bound**: `V^one_33` meets the goal on the admitted `3 × 3` grid. -/
theorem lb_excl_met : QuestionOn.Met model_grid_fsync_perpetual (fun _ => True) := by
  have hadm : model_grid_fsync_perpetual.admits ⟨GridRauch.alg, GridRauch.alg_admissible⟩
      GridRauch.grid3 := ⟨⟨by decide, by decide⟩, trivial⟩
  exact ⟨⟨GridRauch.alg, GridRauch.alg_admissible⟩, GridRauch.grid3, hadm, trivial,
    GridRauch.rauch_solves GridRauch.grid3 (by decide) (by decide)⟩

/-- **The agent complexity of `model_grid_fsync_perpetual` is three** (hub task #154 P3). -/
theorem optimal_agents_grid_fsync_perpetual :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_perpetual
      model_grid_fsync_perpetual model_grid_fsync_perpetual_assumptions := by
  have hadm : model_grid_fsync_perpetual.admits ⟨GridRauch.alg, GridRauch.alg_admissible⟩
      GridRauch.grid3 := ⟨⟨by decide, by decide⟩, trivial⟩
  refine ⟨⟨⟨GridRauch.alg, GridRauch.alg_admissible⟩, le_rfl, ⟨GridRauch.grid3, hadm⟩,
    fun w hw => GridRauch.rauch_solves w hw.1.1 hw.1.2⟩, ?_⟩
  intro alg hall
  by_contra hlt
  obtain ⟨w, hw, hns⟩ := fails_of_le_two alg (by
    show alg.1.team ≤ 2
    exact Nat.le_of_lt_succ (by
      simpa [model_grid_fsync_perpetual,
        Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble] using hlt))
  exact hns (hall w hw)

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
