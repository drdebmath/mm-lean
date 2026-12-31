module

public import MobilityMatters.Survey.Rendezvous.CoverageModels
public import MobilityMatters.Survey.Rendezvous.InternalRegular

@[expose] public section

/-!
# The ball volume `z(D)` of the infinite regular tree (hub task #6106, ruling of 22 Dec 2026)

NOT GENERATED.  [Bhagat2024Deterministic] Theorem 2.1 (PDF p.18) bounds the time of Algorithm URT
by `O(z(D) log L)`, where `z(D)` is the number of nodes within distance `D` of a node of the
**infinite** `Δ`-regular tree: a function of `Δ` and `D` only, which the agents compute and use as
a clock (§2 p.4; §4 p.26).  `startBall` counts the ball of the actual finite tree.  It can be
smaller (two leaves of a star with `Δ` leaves have `D = 2`, a ball of `Δ + 1` nodes, and
`z(2) = Δ² + 1`), so an upper bound with `startBall` asks for more than the theorem gives.

Only the **upper** row of the variant `rendezvous/labelled-infinite-trees` reads this quantity.
The lower row keeps `startBall`.

| item | Lean | status |
|---|---|---|
| `z(D) = 1 + Δ ∑_{i<D} (Δ-1)^i` | `regularBall` | DEFINED |
| `Δ`, the largest degree of the instance's graph | `largestDegree` | DEFINED |
| `z(D)` of an instance, `D` the initial distance | `regBall` | DEFINED |
| the variant's model with `q = regBall` | `model_labelled_infinite_trees_regBall`, `…_toModel` (`rfl`) | DEFINED |
| `z(D) = 2D + 1` on the infinite path (`Δ = 2`) | `regularBall_two` | PROVED |
| `z(2) = Δ² + 1` | `regularBall_radius_two` | PROVED |
| one edge (`Δ = 1`): two nodes from distance `1` on | `regularBall_one` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Assemble.GraphAgents

/-- `z(D)` of [Bhagat2024Deterministic]: the number of nodes within distance `D` of a node of the
`Δ`-regular tree. -/
def regularBall (Δ D : ℕ) : ℕ :=
  1 + Δ * ∑ i ∈ Finset.range D, (Δ - 1) ^ i

/-- On the infinite path the ball of radius `D` has `2D + 1` nodes. -/
theorem regularBall_two (D : ℕ) : regularBall 2 D = 2 * D + 1 := by
  simp [regularBall, Nat.add_comm]

/-- The ball of radius two of the `Δ`-regular tree has `Δ² + 1` nodes (`Δ ≥ 1`). -/
theorem regularBall_radius_two {Δ : ℕ} (h : 1 ≤ Δ) : regularBall Δ 2 = Δ ^ 2 + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [regularBall, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_sub_cancel_left,
    pow_zero, pow_one, zero_add]
  ring

/-- The `1`-regular tree is one edge: its balls of positive radius have two nodes. -/
theorem regularBall_one {D : ℕ} (h : 1 ≤ D) : regularBall 1 D = 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [regularBall, Finset.sum_range_succ']

/-- The largest degree of the instance's graph.  On an internally regular tree with an internal
node it is the common internal degree `Δ`. -/
def largestDegree (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun v : Fin w.n => @nbrCount w.n w.H w.hAdj v

/-- `z(D)` of the instance: `Δ` is the largest degree and `D` the initial distance. -/
noncomputable def regBall (w : GraphAgentInstance) : ℕ :=
  regularBall (largestDegree w) (Assemble.GraphAgentsArbitraryLabels.startDistance w)

end MobilityMatters.Survey.Rendezvous

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization

/-- **`labelled_infinite_trees` with the ball volume `z(D)` of the infinite regular tree**:
`model_labelled_infinite_trees` with `q = regBall` ([Bhagat2024Deterministic] Theorem 2.1, PDF
p.18). -/
noncomputable def model_labelled_infinite_trees_regBall : Model.WithNat "regBall" :=
  { model_labelled_infinite_trees with q := fun w => regBall w }

/-- Forgetting the quantity gives back `model_labelled_infinite_trees` unchanged (`rfl`). -/
theorem model_labelled_infinite_trees_regBall_toModel :
    model_labelled_infinite_trees_regBall.toModel = model_labelled_infinite_trees := rfl

end MobilityMatters.Survey.Rendezvous.Models
