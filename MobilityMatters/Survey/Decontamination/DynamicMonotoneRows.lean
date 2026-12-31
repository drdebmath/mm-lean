module

public import MobilityMatters.Formalization.Bound.Decontamination.DynamicMonotone
public import MobilityMatters.Survey.Decontamination.DynamicMonotoneWheel
public import MobilityMatters.Survey.Decontamination.DynamicMonotoneMany

@[expose] public section

/-!
# Decontamination of dynamic graphs: the survey rows of [Bar2026Monotone], Theorems 1 and 2

| source | Lean name | status |
|---|---|---|
| Theorem 2, p. 7, Corollary 1, p. 8, for every `n > 4` | `obligation_lb_Bar2026Monotone_dynamic_monotone_1` | PROVED |
| for every `n > 4` the class of the row has an instance: an `n`-node wheel from the hub with `m - n + 1` agents | `row1_inhabited` | PROVED |
| Theorem 1, p. 6, WITHOUT its condition on the degree, for every `n > 4` (the graph is `K_n`) | `obligation_lb_Bar2026Monotone_dynamic_monotone_0` | PROVED |
| Theorem 1 with maximum degree `n/2`, `n ≥ 10`, ports and home fixed before the program | `DynamicMonotoneMany.not_lowerAt_halfDegree` | the negation is PROVED |

The model is `model_dynamic_monotone` (hub task 6907).  Row 1 was restated for every `n` on 24 Dec
2026 and row 0 on 27 Dec 2026 (hub task 7368); before, one small instance proved them.  In row 0 the
graph, its ports and its home come before the program.  In row 1 the port numbers of the wheel are chosen after the
algorithm; the source fixes the graph first and does not speak of ports.  Programs that solve
instances of this model exist (`crossOnce_solves`, `bicliqueUpper`); none is shown for an instance of
this row's class.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

/-- **The survey's lower bound `n - 1`** ([Bar2026Monotone] Theorem 1 without its condition on the
degree): for every `n > 4` some graph on `n` nodes, with ports and home, defeats every program with at
most `n - 2` agents, although every missing edge comes back within a bounded time. -/
theorem obligation_lb_Bar2026Monotone_dynamic_monotone_0 :
    Claims.decontamination.obligation_lb_Bar2026Monotone_dynamic_monotone_0_at_model := by
  intro n hn
  obtain ⟨S, -, h⟩ := DynamicMonotoneMany.row0 n hn
  refine ⟨S, fun k hk hkn a => ?_⟩
  obtain ⟨w, ⟨lab, hw⟩, hf, hs⟩ := h k hk hkn a
  refine ⟨w, ⟨hk, lab, hw⟩, ?_, ?_, hf, hs⟩
  · change w.inst.n = n
    rw [hw]
  · change w.inst.team = k
    rw [hw]

/-- **The survey's lower bound `m - n + 2`**: for every `n > 4`, no algorithm solves all `n`-node
instances whose team is at most `m - n + 1`. -/
theorem obligation_lb_Bar2026Monotone_dynamic_monotone_1 :
    Claims.decontamination.obligation_lb_Bar2026Monotone_dynamic_monotone_1_at_model :=
  lb_Bar2026Monotone_1

/-- For every `n > 4` some instance has `n` nodes and a team of exactly `m - n + 1` agents. -/
theorem row1_inhabited (a : DMAlgo) (n : ℕ) (hn : 4 < n) :
    ∃ w : DMWorld, model_dynamic_monotone.size w = n ∧ IsWheelFromHub w ∧
      model_dynamic_monotone.team w =
        model_dynamic_monotone.edges w - model_dynamic_monotone.size w + 1 := by
  obtain ⟨w, h1, hw, he, hk, -⟩ := barTheorem2 n (by omega) (n - 1) (by omega) le_rfl a
  refine ⟨w, h1, hw, ?_⟩
  simp only [model_dynamic_monotone, h1, he, hk]
  omega

end MobilityMatters.Survey.Decontamination.DynamicMonotoneRows
