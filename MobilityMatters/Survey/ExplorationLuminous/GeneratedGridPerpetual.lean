module

public import MobilityMatters.Theorems.GridPerpetualTwoOneColour
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncPerpetualChirality

@[expose] public section

/-!
# The perpetual grid rows with chirality of `exploration-luminous`, over the generated models

Since 5 Nov 2026 the generated models of `grid-fsync-perpetual-chirality` (`φ = 1`) and
`grid-fsync-perpetual-chirality-phi2` (`φ = 2`) are the grid models of
`Assemble/LuminousGridPerpetual.lean`: every team, every number of colours, every rule table on
the canonical views (the least of the four rotated copies), a designated start, FSYNC, every
grid; an algorithm of `k` robots admits the grids with at least `k` rows and `k` columns
([Bramas2023Chirality] §2.4); the goal is perpetual exploration (every node occupied infinitely
often) under every admissible scheduler.

| obligation | theorem | status |
|---|---|---|
| `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_0` (≥ 2 robots) | `lb_agents_chirality` | proved |
| `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0` (≥ 2 robots) | `lb_agents_chirality_phi2` | proved |
| `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1` (2 robots: ≥ 2 colours) | `lb_colours_chirality_phi2` | proved |
| `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (2 robots: ≥ 3 colours) | — | open here (Theorem 3 of the paper; the one-colour half is Theorem 2) |
| the results (2 robots with 3 colours; 2 with 2 at `φ = 2`; 3 with 1 at `φ = 2`) | `GeneratedGridPerpetualUpper`, `GeneratedGridPerpetualVTwo22`, `GeneratedGridPerpetualVTwo13` | PROVED (5 Nov 2026; `V^one_32`, `V^two_22` with a `3 × 3` correction, `V^two_13`) |
| `optimal_agents_*`, `optimal_colours_*` | lower halves: `two_le_agents_chirality`, `two_le_agents_chirality_phi2`, `two_le_colours_chirality_phi2` | upper halves need the algorithms |

**Not vacuous.**  `lb_agents_chirality_met`, `lb_agents_chirality_phi2_met`: one robot meets the
goal on the `1 × 2` grid, which it admits (`oscillate_solvesC`, `oscillate_solvesR2`); so some
algorithm meets the goal in each model.  The smaller teams exist and admit instances
(`one_robot_inhabited*`; `two_one_inhabited_phi2`: an algorithm of two robots with one colour
that admits the `13 × 13` grid).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Assemble.LuminousGrid (GridAlgo)
open MobilityMatters.Theorems.GridPerpetualTwoOneColour (two_robots_one_colour_fail_R2)

/-- The grids used. -/
def w12 : PGridWorld := ⟨(1, 2), by norm_num, by norm_num⟩
def w34 : PGridWorld := ⟨(3, 4), by norm_num, by norm_num⟩
def w56 : PGridWorld := ⟨(5, 6), by norm_num, by norm_num⟩
def w13 : PGridWorld := ⟨(13, 13), by norm_num, by norm_num⟩

/-! ## `φ = 1` -/

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality`: at least two robots — PROVED
over the generated model** (Theorem 1: one robot, any number of colours, fails on the `3 × 4`
grid, which it admits). -/
theorem lb_agents_chirality :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_0
      model_grid_fsync_perpetual_chirality model_grid_fsync_perpetual_chirality_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have h1 : (alg : GridAlgo).robots ≤ 1 := ha w34
  exact one_robot_fails_C alg h1 (hall w34 ⟨by show alg.robots ≤ 3; omega,
    by show alg.robots ≤ 4; omega⟩ trivial)

/-- **Every algorithm that explores every admitted grid has at least two robots** (the lower
half of `optimal_agents_grid_fsync_perpetual_chirality`, `AgentComplexityIs _ 2`). -/
theorem two_le_agents_chirality (alg : model_grid_fsync_perpetual_chirality.Algo)
    (h : ∀ w, model_grid_fsync_perpetual_chirality.admits alg w →
      model_grid_fsync_perpetual_chirality.Solves alg w) :
    2 ≤ model_grid_fsync_perpetual_chirality.agents alg := by
  show 2 ≤ (alg : GridAlgo).robots
  by_contra hlt
  exact one_robot_fails_C alg (by omega)
    (h w34 ⟨by show alg.robots ≤ 3; omega, by show alg.robots ≤ 4; omega⟩)

/-- **Not vacuous**: one robot meets the goal on the `1 × 2` grid, which it admits. -/
theorem lb_agents_chirality_met :
    QuestionOn.Met model_grid_fsync_perpetual_chirality (fun _ => True) :=
  ⟨oscC, w12, ⟨by decide, by decide⟩, trivial, oscillate_solvesC⟩

/-- The class of the bound (one robot) is inhabited. -/
theorem one_robot_inhabited :
    ∃ alg : model_grid_fsync_perpetual_chirality.Algo,
      model_grid_fsync_perpetual_chirality.agents alg ≤ 1 ∧
      model_grid_fsync_perpetual_chirality.admits alg w34 :=
  ⟨oscC, le_refl 1, ⟨by decide, by decide⟩⟩

/-! ## `φ = 2` -/

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality-phi2`: at least two robots —
PROVED over the generated model** (Theorem 1: one robot fails on the `5 × 6` grid). -/
theorem lb_agents_chirality_phi2 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have h1 : (alg : GridAlgoR2).robots ≤ 1 := ha w56
  exact one_robot_fails_R2 alg h1 (hall w56 ⟨by show alg.robots ≤ 5; omega,
    by show alg.robots ≤ 6; omega⟩ trivial)

/-- The lower half of `optimal_agents_grid_fsync_perpetual_chirality_phi2`. -/
theorem two_le_agents_chirality_phi2 (alg : model_grid_fsync_perpetual_chirality_phi2.Algo)
    (h : ∀ w, model_grid_fsync_perpetual_chirality_phi2.admits alg w →
      model_grid_fsync_perpetual_chirality_phi2.Solves alg w) :
    2 ≤ model_grid_fsync_perpetual_chirality_phi2.agents alg := by
  show 2 ≤ (alg : GridAlgoR2).robots
  by_contra hlt
  exact one_robot_fails_R2 alg (by omega)
    (h w56 ⟨by show alg.robots ≤ 5; omega, by show alg.robots ≤ 6; omega⟩)

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality-phi2`: two robots need at least
two colours — PROVED over the generated model** (Theorem 2: two robots with one colour fail on
the `13 × 13` grid, which they admit). -/
theorem lb_colours_chirality_phi2 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have h2 : (alg : GridAlgoR2).robots = 2 := ha w13
  have h1 : (alg : GridAlgoR2).colours ≤ 1 := hc w13
  have hpos := (alg : GridAlgoR2).colours_pos
  exact two_robots_one_colour_fail_R2 alg h2 (by omega)
    (hall w13 ⟨by show alg.robots ≤ 13; omega, by show alg.robots ≤ 13; omega⟩ trivial)

/-- The lower half of `optimal_colours_grid_fsync_perpetual_chirality_phi2` for its team: every
algorithm of two robots that explores every admitted grid has at least two colours. -/
theorem two_le_colours_chirality_phi2 (alg : model_grid_fsync_perpetual_chirality_phi2.Algo)
    (h2 : model_grid_fsync_perpetual_chirality_phi2.agents alg = 2)
    (h : ∀ w, model_grid_fsync_perpetual_chirality_phi2.admits alg w →
      model_grid_fsync_perpetual_chirality_phi2.Solves alg w) :
    2 ≤ model_grid_fsync_perpetual_chirality_phi2.colours alg := by
  show 2 ≤ (alg : GridAlgoR2).colours
  have hpos := (alg : GridAlgoR2).colours_pos
  have h2' : (alg : GridAlgoR2).robots = 2 := h2
  by_contra hlt
  exact two_robots_one_colour_fail_R2 alg h2' (by omega)
    (h w13 ⟨by show alg.robots ≤ 13; omega, by show alg.robots ≤ 13; omega⟩)

/-- **Not vacuous**: one robot meets the goal on the `1 × 2` grid, which it admits. -/
theorem lb_agents_chirality_phi2_met :
    QuestionOn.Met model_grid_fsync_perpetual_chirality_phi2 (fun _ => True) :=
  ⟨oscR2, w12, ⟨by decide, by decide⟩, trivial, oscillate_solvesR2⟩

/-- An algorithm of two robots with one colour (they stay where they start). -/
def twoStay : GridAlgoR2 where
  robots := 2
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule _ := (0, .stay)
  start _ _ := fun i => ⟨(0, i.val), 0⟩

/-- The class of the colour bound (two robots, one colour) is inhabited: `twoStay` admits the
`13 × 13` grid. -/
theorem two_one_inhabited_phi2 :
    ∃ alg : model_grid_fsync_perpetual_chirality_phi2.Algo,
      model_grid_fsync_perpetual_chirality_phi2.agents alg = 2 ∧
      model_grid_fsync_perpetual_chirality_phi2.colours alg = 1 ∧
      model_grid_fsync_perpetual_chirality_phi2.admits alg w13 :=
  ⟨twoStay, rfl, rfl, ⟨by decide, by decide⟩⟩

theorem one_robot_inhabited_phi2 :
    ∃ alg : model_grid_fsync_perpetual_chirality_phi2.Algo,
      model_grid_fsync_perpetual_chirality_phi2.agents alg ≤ 1 ∧
      model_grid_fsync_perpetual_chirality_phi2.admits alg w56 :=
  ⟨oscR2, le_refl 1, ⟨by decide, by decide⟩⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.lb_agents_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.lb_agents_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.lb_colours_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.two_le_agents_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.two_le_agents_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.two_le_colours_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.lb_agents_chirality_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual.lb_agents_chirality_phi2_met
