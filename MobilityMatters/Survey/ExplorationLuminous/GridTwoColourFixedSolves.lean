module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedThin

@[expose] public section

set_option linter.unusedVariables false

/-!
# Two robots with two colours explore every admitted grid and stop, from ONE start

`proof/grid-two-colour-fixed-start.md`, Section 4.7, in the model
`model_grid_fsync_stop_chirality` (FSYNC, `φ = 1`, common chirality, towers allowed): the
algorithm `twoColFixed` (the 26-view table `Rw`, two robots, two colours, the start
`SStar = ⟨(0,0), 0; (0,1), 1⟩` on every grid) satisfies `SolvesC` on every admitted grid
`(2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)`, for every admissible scheduler:

* `n = 2` (so `m ≥ 3`): Theorem C (`halts_cols`);
* `m = 2` (so `n ≥ 3`): Theorem T (`halts_two`);
* otherwise `m ≥ 3` and `n ≥ 3`: Theorem W (`halts_wide`).

`fixed_start_two_colours`: there is an algorithm with two robots, two colours and a start that
is the same configuration on every grid, which solves every admitted grid.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

open MobilityMatters.Assemble.LuminousGrid (GConfig GridAlgo)
open MobilityMatters.Assemble.LuminousGridVariants (SolvesC)
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (St OnG toC)

/-- The start is on every admitted grid. -/
theorem s0_on (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : OnG m n (s0 m n) := by
  show OnG m n SStar
  unfold OnG SStar
  rcases h with h | h <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega)

/-- From the start, on every admitted grid, the run stops and every node is occupied. -/
theorem s0_halts (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n) := by
  show Halts m n SStar _
  rcases h with ⟨hm, hn⟩ | ⟨hm, rfl⟩
  · rcases Nat.lt_or_ge m 3 with h2 | h3
    · obtain rfl : m = 2 := by omega
      exact halts_two hn
    · exact halts_wide h3 hn
  · exact halts_cols hm

/-- **Two robots with two colours explore every admitted grid and stop, from one start.** -/
theorem twoColFixed_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesC twoColFixed m n :=
  solvesC_of_halts m n (s0_on m n h) (s0_halts m n h)

/-- **The statement of the report**: an algorithm with two robots, two colours and a start that
is the same configuration on every grid solves every admitted grid. -/
theorem fixed_start_two_colours :
    ∃ alg : GridAlgo, alg.robots = 2 ∧ alg.colours = 2 ∧
      (∃ c : GConfig alg.colours alg.robots, ∀ m n, alg.start m n = c) ∧
      ∀ m n, ((2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) → SolvesC alg m n :=
  ⟨twoColFixed, rfl, rfl, ⟨toC SStar, fun _ _ => rfl⟩, twoColFixed_solves⟩

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed

#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed.twoColFixed_solves
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed.fixed_start_two_colours
