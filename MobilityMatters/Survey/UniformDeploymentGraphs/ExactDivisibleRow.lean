module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingExact
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingExact

@[expose] public section

/-!
# The `k ∣ n` impossibility row of [Shibata2022Almost], Theorem 1 (`dynamic-ring-exact`)

The row `Claims.uniform_deployment_graphs.obligation_lb_Shibata2022Almost_dynamic_ring_exact_0`
reads: over the generated model `model_dynamic_ring_exact`, on the class of instances with
`k ∣ n`, no algorithm (with any constant) meets the goal on every covered instance of the class
(`QuestionOnT M (fun w => M.team w ∣ M.size w) .finite .finite .finite .finite`).

## Source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Shibata2022Almost], Theorem 1, p. 4 (proof p. 4–5) — the generated row | `obligation_lb_Shibata2022Almost_dynamic_ring_exact_0` | PROVED |
| Non-vacuity: the class has a covered instance | `inhabited_dynamic_ring_exact_0` | PROVED |
| Non-vacuity: some algorithm meets the goal on a covered instance of the class | `met_dynamic_ring_exact_0` | PROVED |

The main theorem is the exact generated statement over the generated model, with no added
hypothesis.

## How it is proved

By `QuestionOnT.of_forall`: for every algorithm and constant, the instance `w4` (a ring of four
nodes, two agents on the adjacent nodes `0` and `1`) is covered (it is well formed), lies in the
class (`2 ∣ 4`), and is not solved, by `Impossibility.exact_impossible` (the adversary argument
is not re-proved here).

## Audit of `Impossibility.exact_impossible` (`Survey/UniformDeploymentGraphs/Impossibility.lean`)

Its hypotheses: the axes have `dynamics = .oneInterval` (at most one missing edge per step on a
1-interval connected ring) and `goal = .exact` (every agent on a distinct node, adjacent
distances `⌊n/k⌋` or `⌈n/k⌉`, i.e. exactly `n/k` when `k ∣ n`); the instance has `2 ≤ k < n`,
`k ∣ n`, and a start that is not already uniform (`¬ Deployed .exact w.start`). Its conclusion is
`¬ USolves ax alg w` for every algorithm. These match Theorem 1 of [Shibata2022Almost] ("In
dynamic rings, agents cannot solve the uniform deployment problem to require that every adjacent
distance between two adjacent agents should be n/k when n is divisible by k"); the variant's axes
`axes_dynamic_ring_exact` have exactly `dynamics := .oneInterval` and `goal := .exact`, which
discharge them by `rfl`. The excluded starts (already uniform; always the case when `k = n`) are
the reason the row is the class form: from such a start the goal is met at once
(`met_dynamic_ring_exact_0`), as the row's comment in the generated claims file says.
Theorem 1 holds for any `k ∣ n` with `2 ≤ k < n`; this row needs one instance per algorithm, and
the fixed-`n`-and-`k` form (`exact_impossible` itself) is stronger and not this row.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.ExactDivisibleRow

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Impossibility
open MobilityMatters.Survey.UniformDeploymentGraphs.Models

/-- The instance of the impossibility: two agents on adjacent nodes of a ring of four. -/
abbrev w4 : UInstance := ⟨4, 2, fun i => ((i.val : ℕ) : ZMod 4)⟩

/-- `w4` is well formed (`InstanceOk`): `3 ≤ n` (`n = 4`), `1 ≤ k` and `k ≤ n` (`k = 2`), and the start is injective (the two agents sit on the distinct nodes `0` and `1`).
Used in `obligation_lb_Shibata2022Almost_dynamic_ring_exact_0`, as `⟨w4_ok, trivial⟩`, to show that `w4` lies in the covered class of `model_dynamic_ring_exact`. -/
theorem w4_ok : InstanceOk w4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The start of `w4` is not uniformly deployed (`¬ Deployed .exact`): with `n = 4` and `k = 2` the required adjacent distance is `n/k = 2`, but the agents on nodes `0` and `1` are at distance `1`.
Used in `obligation_lb_Shibata2022Almost_dynamic_ring_exact_0`, as the `¬ Deployed .exact w.start` hypothesis of `Impossibility.exact_impossible`. -/
theorem w4_not_uniform : ¬ Deployed .exact w4.start := by
  rintro ⟨-, -, hU⟩
  have h0 : (0 : ZMod 4) ∈ Finset.univ.image w4.start :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have h1 : (0 : ZMod 4) + ((1 : ℕ) : ZMod 4) ∈ Finset.univ.image w4.start :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  exact (hU 0 h0).1 1 le_rfl (by decide) h1

/-- **[Shibata2022Almost], Theorem 1, the `k ∣ n` row**, exactly as generated, over the
generated model: from `Impossibility.exact_impossible` at `w4`. -/
theorem obligation_lb_Shibata2022Almost_dynamic_ring_exact_0 :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2022Almost_dynamic_ring_exact_0
      model_dynamic_ring_exact model_dynamic_ring_exact_assumptions := by
  refine QuestionOnT.of_forall fun alg C _ => ⟨w4, ⟨w4_ok, trivial⟩, ?_, ?_⟩
  · show 2 ∣ 4
    decide
  · exact exact_impossible axes_dynamic_ring_exact rfl rfl alg w4 (by decide) (by decide)
      (by decide) w4_not_uniform

/-- The algorithm that halts at once and never moves. -/
def haltAlg : UAlgorithm where
  states _ _ := 1
  init _ _ := 0
  halted _ _ _ := true
  step _ _ s _ := (s, .stay)

/-- A uniform start: three agents on the three nodes of a ring of three (`k = n`, `3 ∣ 3`). -/
abbrev w3 : UInstance := ⟨3, 3, fun i => ((i.val : ℕ) : ZMod 3)⟩

/-- `w3` is well formed (`InstanceOk`): `3 ≤ n`, `1 ≤ k ≤ n` (`n = k = 3`), and the start is injective (agent `i` on node `i`).
Used in `w3_uniform` (its injectivity component `w3_ok.2.2.2`), in `haltAlg_solves_w3`, and in `met_dynamic_ring_exact_0` (as `⟨w3_ok, trivial⟩`, membership in the covered class). -/
theorem w3_ok : InstanceOk w3 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The start of `w3` is uniformly deployed (`Deployed .exact`): the three agents occupy all three nodes of the ring, so every adjacent distance is `1 = n/k`.
Used in `haltAlg_solves_w3`, where it gives the goal at time `0`. -/
theorem w3_uniform : Deployed .exact w3.start := by
  refine ⟨w3_ok.2.2.2, ?_⟩
  have himg : Finset.univ.image w3.start = Finset.univ := by decide
  rw [himg]
  refine ⟨by decide, fun u _ => ⟨fun d hd hd' => ?_, ⟨1, le_rfl, by decide, Finset.mem_univ _⟩⟩⟩
  exact absurd hd' (by simp only at hd' ⊢; omega)

/-- `haltAlg` solves `w3` in the variant: the start is already uniform and every agent halted. -/
theorem haltAlg_solves_w3 : model_dynamic_ring_exact.Solves haltAlg w3 := by
  refine ⟨w3_ok, fun sch adv _ _ => ⟨0, ?_, fun _ => rfl⟩⟩
  exact w3_uniform

/-- **Non-vacuity, strong form**: some algorithm meets the goal on a covered instance of the
class `k ∣ n` of the row. -/
theorem met_dynamic_ring_exact_0 :
    QuestionOnT.Met model_dynamic_ring_exact
      (fun w => model_dynamic_ring_exact.team w ∣ model_dynamic_ring_exact.size w) .finite :=
  ⟨haltAlg, 0, w3, ⟨w3_ok, trivial⟩, dvd_refl 3, haltAlg_solves_w3⟩

/-- **Non-vacuity**: the class `k ∣ n` of the row has a covered instance. -/
theorem inhabited_dynamic_ring_exact_0 :
    QuestionOnT.Inhabited model_dynamic_ring_exact
      (fun w => model_dynamic_ring_exact.team w ∣ model_dynamic_ring_exact.size w) .finite :=
  met_dynamic_ring_exact_0.inhabited

end MobilityMatters.Survey.UniformDeploymentGraphs.ExactDivisibleRow

