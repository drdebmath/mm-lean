module

public import MobilityMatters.Survey.GrayHoleExploration.Rows.TreeAnyLower
public import MobilityMatters.Survey.GrayHoleExploration.Rows.TreeHomeLower
public import MobilityMatters.Survey.GrayHoleExploration.Rows.TreeUpper

@[expose] public section

/-!
# Four and six agents are optimal on trees with a gray hole (hub task #6272)

Four agents explore some component of every tree minus its gray hole, and six agents explore the
component of the home.  Every protocol that does so on all trees has at least four, respectively six,
agents.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Cor. 37 p. 40 with Thm 6 p. 6; some component | `tree_any_optimal` | PROVED (the row) |
| Thm 36 p. 40 with Thm 7 p. 6; the component of the home | `tree_home_optimal` | PROVED (the row) |
| every number of agents has an admitted path of every size `m + 2` | `any_admitted`, `home_admitted` | PROVED |

## Proof

The upper bounds are those of `TreeUpper` (hub task #6271).  The lower bounds are those of
`TreeAnyLower` (#6269) and `TreeHomeLower` (#6270), which are about the classes of trees with at least
9 and at least 145 nodes.  The size is unknown to the agents, so every protocol admits a path of each of
these classes, and a protocol that explores all its trees explores those of the class.

## Declared deviations

* The rows are uniform: the protocol has to explore all trees.  They do not say that four or six agents
  are needed on each tree, or for each size.
* The lower bound for the component of the home is proved on paths with at least 4974 nodes, which are in
  the class of the source (at least 145 nodes); see `TreeHomeLower`.
* The other deviations of the three imported files apply.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.TreeOptimal

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.PathGame

/-- Every protocol admits a path with `m + 2` nodes, in the model of `tree_any`. -/
theorem any_admitted (alg : model_tree_any.Algo) (m : ℕ) :
    ∃ w : model_tree_any.World, model_tree_any.admits alg w ∧ model_tree_any.size w = m + 2 := by
  have hfit : Fits axes_tree_any (pathInst m (alg : GHAlgo).k 1 (by simp)) :=
    ⟨path_tree m, fun _ => rfl, fun _ _ => rfl⟩
  exact ⟨⟨_, hfit⟩, admits_iff.2 ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
    rfl⟩

/-- Every protocol admits a path with `m + 2` nodes, in the model of `tree_home`. -/
theorem home_admitted (alg : model_tree_home.Algo) (m : ℕ) :
    ∃ w : model_tree_home.World, model_tree_home.admits alg w ∧ model_tree_home.size w = m + 2 := by
  have hfit : Fits axes_tree_home (pathInst m (alg : GHAlgo).k 1 (by simp)) :=
    ⟨path_tree m, fun _ => rfl, fun _ _ => rfl⟩
  exact ⟨⟨_, hfit⟩, admits_iff.2 ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
    rfl⟩

/-- **The survey's row** ([Bhattacharya2025Perpetual] Cor. 37 p. 40, Thm 6 p. 6): four agents are optimal
for the perpetual exploration of some component of all trees with a gray hole. -/
theorem tree_any_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_tree_any_at_model := by
  obtain ⟨C, alg, ha, hw, hall⟩ := TreeUpper.tree_any_upper
  refine ⟨⟨alg, ha, hw, fun w h => (hall w h).1⟩, fun alg hall => ?_⟩
  by_contra hlt
  obtain ⟨w, hw, hs⟩ := any_admitted alg 7
  exact TreeAnyLower.tree_any_lb ⟨alg, fun _ => Nat.le_of_lt_succ (Nat.lt_of_not_le hlt), trivial,
    trivial, trivial, ⟨w, hw, hs.ge⟩, fun v hv _ => hall v hv⟩

/-- **The survey's row** ([Bhattacharya2025Perpetual] Thm 36 p. 40, Thm 7 p. 6): six agents are optimal
for the perpetual exploration of the component of the home of all trees with a gray hole. -/
theorem tree_home_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_tree_home_at_model := by
  obtain ⟨C, alg, ha, hw, hall⟩ := TreeUpper.tree_home_upper
  refine ⟨⟨alg, ha, hw, fun w h => (hall w h).1⟩, fun alg hall => ?_⟩
  by_contra hlt
  obtain ⟨w, hw, hs⟩ := home_admitted alg 143
  exact TreeHomeLower.tree_home_lb ⟨alg, fun _ => Nat.le_of_lt_succ (Nat.lt_of_not_le hlt), trivial,
    trivial, trivial, ⟨w, hw, hs.ge⟩, fun v hv _ => hall v hv⟩

end MobilityMatters.Survey.GrayHoleExploration.Rows.TreeOptimal
