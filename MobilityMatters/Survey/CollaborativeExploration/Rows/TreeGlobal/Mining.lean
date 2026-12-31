module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Rows.TreeGlobal.Potential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The overhead of tree-mining ([Cosson2024Mining] Theorem 1.1), from the overhead `k D`

Row `obligation_Cosson2024Mining_tree_global_2` of the variant `tree_global` of the family
`collaborative-exploration` (hub task 6292), at its pin (`measures axes_tree_global`). The row is
an existence statement: some program explores every tree in
`2 ⌈n / k⌉ + O(k ^ (log₂ k - 1) D)` rounds.

**The proof is not the source's.** It goes through [Cosson2024Potential] Theorem 4.2, p. 18: the
program of `Rows/TreeGlobal/Potential.lean` (hub task 6290) has overhead `O(k D)`, and
`k ≤ 4 ⌈k ^ (log₂ k - 1)⌉` for every `k` (`team_le`), so the same program meets this row. The
recursive tree-mining strategy of [Cosson2024Mining] Theorem 2.6 is not formalised.

| source | Lean name | status |
|---|---|---|
| [Cosson2024Mining] Theorem 1.1, p. 3 (row `tree_global_2`) | `obligation_Cosson2024Mining_tree_global_2_at_model` | PROVED at `measures axes_tree_global`, through [Cosson2024Potential] Theorem 4.2 |
| the row `tree_global_3` implies the row `tree_global_2` (no paper statement) | `mining_of_potential` | PROVED |
| `k ≤ 4 ⌈k ^ (log₂ k - 1)⌉` (no paper statement) | `team_le` | PROVED |
| [Cosson2024Mining] Theorem 2.6, p. 8, the recursive tree-mining strategy | none | NOT STATED (not formalised) |

**Declared deviations.** Those of `Rows/TreeGlobal/Potential.lean`, whose program is used: the
time is the first round by which every node has been visited (the return to the root is not
counted), and the robots communicate by the global view of the lights, one round late.

**Imports.** This file imports the proof file of another row, `Rows/TreeGlobal/Potential.lean`,
and its import closure is 61 files; both by the coordinator's waiver of 23 Dec 2026.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Mining

open MobilityMatters.Formalization

/-- The overhead factor of [Cosson2024Mining] Theorem 1.1 is at least a quarter of the team. -/
theorem team_le (k : ℕ) :
    k ≤ 4 * ⌈Real.rpow (k : ℝ) (Real.log (k : ℝ) / Real.log 2 - 1)⌉₊ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge k 4 with h | h
  · have hp : 0 < Real.rpow (k : ℝ) (Real.log (k : ℝ) / Real.log 2 - 1) :=
      Real.rpow_pos_of_pos (by linarith) _
    have := Nat.ceil_pos.2 hp
    omega
  · have h4 : (4 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : 2 * Real.log 2 ≤ Real.log k := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [← e]
      exact Real.log_le_log (by norm_num) h4
    have he : (1 : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 - 1 := by
      have : 2 ≤ Real.log (k : ℝ) / Real.log 2 := (le_div_iff₀ h2).2 hl
      linarith
    have hr : (k : ℝ) ≤ Real.rpow (k : ℝ) (Real.log (k : ℝ) / Real.log 2 - 1) := by
      have := Real.rpow_le_rpow_of_exponent_le hk1 he
      rwa [Real.rpow_one] at this
    have hc : k ≤ ⌈Real.rpow (k : ℝ) (Real.log (k : ℝ) / Real.log 2 - 1)⌉₊ := by
      exact_mod_cast hr.trans (Nat.le_ceil _)
    omega

/-- **The row of [Cosson2024Mining] follows from the row of [Cosson2024Potential]**: the program
with overhead `O(k D)` has overhead `O(k ^ (log₂ k - 1) D)`. -/
theorem mining_of_potential
    (h : Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_global_3_at_model) :
    Claims.collaborative_exploration.obligation_Cosson2024Mining_tree_global_2_at_model := by
  obtain ⟨a, hne, C, hC⟩ := h
  refine ⟨a, hne, 4 * C, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC w hw
  refine ⟨h1, h2, h3.trans ?_⟩
  have h4 := Nat.mul_le_mul_left C (Nat.mul_le_mul_right
    ((MobilityMatters.Assemble.CollaborativeExploration.measures
      MobilityMatters.Survey.CollaborativeExploration.Models.axes_tree_global (by decide)).depth w)
    (team_le (MobilityMatters.Survey.CollaborativeExploration.Models.model_tree_global.team w)))
  dsimp only at h4 ⊢
  nlinarith [h4]

/-- **[Cosson2024Mining] Theorem 1.1, p. 3**, at the variant's model: some program explores every
tree with `n` nodes and depth `D` with `k` robots in `2 ⌈n / k⌉ + O(k ^ (log₂ k - 1) D)` rounds.
The program is the one of [Cosson2024Potential] Theorem 4.2, not the recursive strategy of the
source. -/
theorem obligation_Cosson2024Mining_tree_global_2_at_model :
    Claims.collaborative_exploration.obligation_Cosson2024Mining_tree_global_2_at_model :=
  mining_of_potential Potential.obligation_Cosson2024Potential_tree_global_3

end MobilityMatters.Survey.CollaborativeExploration.Rows.Mining
