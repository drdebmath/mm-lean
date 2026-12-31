module

public import MobilityMatters.Survey.Rendezvous.Rows.AnonymousLogSpace
public import MobilityMatters.Survey.Rendezvous.Rows.AnonymousMemoryLower

@[expose] public section

/-!
# Rendezvous of anonymous agents: `Θ(log n)` memory bits is tight (hub task #6711)

The tightness row of [Czyzowicz2012Forget] at the reviewed model `model_anonymous_nonsym` (two
anonymous agents, nonsymmetric starts, every start delay): the conjunction of the upper row
(`Rows/AnonymousLogSpace.lean`, hub task #6709) and of the lower row
(`Rows/AnonymousMemoryLower.lean`, hub task #6710), both on the measure `bits`.

| source | Lean | status |
|---|---|---|
| [Czyzowicz2012Forget] Theorem 1 (upper) and Theorem 2 (lower): `Θ(log n)` bits | `obligation_optimal_memory_anonymous_at_model` | PROVED |
| the solvers that the lower half bounds exist | `lower_half_nonvacuous` | PROVED |
| Theorem 2: the lower bound holds already for rings | — | NOT FORMALISED (the witnesses are hypercubes with a pendant node) |
| the lower bound holds even for simultaneous start | — | NOT FORMALISED as a statement (ruling Q2 of #105) |

**The two shapes.**  The lower row is a `NeedsOmega`: admitted instances of unbounded size `n` with
`log₂ n ≤ c · bits + c`.  The lower half of `ThetaBoundT` is a `NeedsOmegaT`: the bound `log₂ n`
itself is unbounded on the witnesses.  Since `log₂ n ≥ N` as soon as `n ≥ 2 ^ N`,
`NeedsOmegaT.of_size` gives the second from the first.  The upper half is the upper row unchanged.

**Declared deviations** are those of the two halves (see their docstrings).  In short: one algorithm
serves the graphs of all sizes, while the source makes one for each bound `n`; the memory is the
number of bits of the register contents that occur, the entry port included; the table of
exploration sequences is part of the program, and its computation in logarithmic space is NOT
FORMALISED; an agent met before its wake-up round counts as met.

**Imports.**  A tightness row is the conjunction of two rows, so this file imports their two proof
files, and its closure is above the budget of 60 files because theirs already are.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.AnonymousMemoryTight

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-- `log₂` of the size is at least `N` on every instance with at least `2 ^ N` nodes. -/
theorem log_size_grows (N : ℕ) : ∃ N', ∀ w, N' ≤ model_anonymous_nonsym.size w →
    N ≤ Nat.log2 (model_anonymous_nonsym.size w) :=
  ⟨2 ^ N, fun _ hw => (Nat.le_log2 (Nat.pos_iff_ne_zero.mp
    (lt_of_lt_of_le (Nat.two_pow_pos N) hw))).mpr hw⟩

/-- **The tightness row of [Czyzowicz2012Forget]** (Theorems 1 and 2): `Θ(log n)` bits of memory are
sufficient and necessary for two anonymous agents to meet from all nonsymmetric starts, under every
delay. -/
theorem obligation_optimal_memory_anonymous_at_model :
    Claims.rendezvous.obligation_optimal_memory_anonymous_at_model :=
  ⟨AnonymousLogSpace.obligation_Czyzowicz2012Forget_anonymous_0,
    NeedsOmegaT.of_size log_size_grows
      AnonymousMemoryLower.obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model⟩

/-- The lower half is not vacuous: some algorithm meets on every admitted instance. -/
theorem lower_half_nonvacuous : ∃ alg : model_anonymous_nonsym.Algo,
    ∀ w, model_anonymous_nonsym.admits alg w → model_anonymous_nonsym.Solves alg w := by
  obtain ⟨alg, _, _, _, _, _, h⟩ := AnonymousLogSpace.obligation_Czyzowicz2012Forget_anonymous_0
  exact ⟨alg, fun w hw => h w ⟨hw, trivial⟩⟩

end MobilityMatters.Survey.Rendezvous.Rows.AnonymousMemoryTight
