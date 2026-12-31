module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The team from the instance: a competitive ratio to an instance benchmark (task #56, step 2a)

NEW MODULE (16 Nov 2026), additive: no existing declaration changes.  A new shape goes into a
new small file, never into the core.

The survey records some lower bounds on the number of agents as a **competitive ratio** to an
optimum that depends on the instance, e.g. `Ω(n / log n) · opt` for monotone connected
decontamination of unknown graphs ([Ilcinkas2009Monotonicity], Theorem 2), where `opt` is the
search number `mcs(G, v₀)` of the graph.  `NeedsOmegaEach` and `NeedsOmegaT` compare the team with
a function of the size only; `NeedsTeamRatio` compares it with `f w · opt w`.

The benchmark `opt : M.World → ℕ` is an explicit parameter of the shape (APPROVAL #56, Q1: no new
`Model` field), bound to a native quantity of the model by a reviewed table of the generator (step
2b); for `decontamination/unknown-monotone` it is `searchNumber_lb` at the pinned lower-bound model
`model_unknown_monotone_lb` (`Survey/Decontamination/MonotoneSearchModel.lean`, APPROVAL #56 step
2a, 16 Nov 2026), the body of `searchNumber_unknown_monotone` (`Survey/Decontamination/SearchNumber.lean`).

| item | Lean | status |
|---|---|---|
| the shape `Ω(f) · opt` | `NeedsTeamRatio` | definition |
| a junk benchmark `0` is not vacuous: the shape is then false | `not_needsTeamRatio_zero` | PROVED |
-/

namespace MobilityMatters.Formalization

/-- **`Ω(f) · opt`, a competitive ratio** (option A, the team from the instance): for every
algorithm there is a constant `c > 0` such that for every `N` there is an admitted instance of the
class `P`, of size at least `N` (the growth clause), on which the benchmark is positive, the team
is at least the benchmark and at least `f · opt / c` (`f w · opt w ≤ c · (team + 1)`), and the
algorithm still fails.  So the algorithm needs more than `f · opt / c - 1` agents there: its
competitive ratio is `Ω(f)`.

The guard `0 < opt w` keeps a junk benchmark `0` from making the shape vacuous
(`not_needsTeamRatio_zero`), and `opt w ≤ teamAt` keeps the failure from being the trivial one
below the optimum. -/
def NeedsTeamRatio (M : Model) (opt : M.World → ℕ) (f : M.World → ℕ)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ alg : M.Algo, ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World,
    M.admits alg w ∧ P w ∧ N ≤ M.size w ∧ 0 < opt w ∧ opt w ≤ M.teamAt alg w ∧
      f w * opt w ≤ c * (M.teamAt alg w + 1) ∧ ¬ M.Solves alg w

/-- **A junk benchmark is not vacuous**: with the benchmark `0` the shape is false, as soon as the
model has an algorithm. -/
theorem not_needsTeamRatio_zero (M : Model) [Nonempty M.Algo] (f : M.World → ℕ)
    (P : M.World → Prop) : ¬ NeedsTeamRatio M (fun _ => 0) f P := by
  intro h
  obtain ⟨_, _, hN⟩ := h (Classical.arbitrary M.Algo)
  obtain ⟨_, _, _, _, hpos, _⟩ := hN 0
  exact (lt_irrefl 0) hpos

end MobilityMatters.Formalization
