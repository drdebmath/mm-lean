module

public import MobilityMatters.Formalization.Bound.Decontamination.Hypercube
public import MobilityMatters.Survey.Decontamination.HypercubeIsoperimetry
public import MobilityMatters.Survey.Decontamination.HypercubeSweep

@[expose] public section

/-!
# Decontamination of hypercubes: the survey rows at the bound model

The two rows of [Flocchini2008Hypercubes] at `model_hypercube` (hub task #6906). The scope parameter
`programs` of the lower row is bound to all programs: that a run is monotone and keeps the clean part
connected is already asked by the goal (`HypercubeGoal`), not by the class.

| source | Lean name | status |
|---|---|---|
| Theorems 3 and 4, p. 172 | `obligation_Flocchini2008Hypercubes_hypercube_0` | PROVED in fair SSYNC, for our own program; weaker than the source's asynchronous agents |
| Theorem 1, p. 169 | `obligation_lb_Flocchini2008Hypercubes_hypercube_0` | PROVED, by a vertex-boundary inequality; the source cites pathwidth |
| one program solves every instance with a team of the order of the bound (non-vacuity) | `programs_met` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.Decontamination.HypercubeRows

open MobilityMatters.Survey.Decontamination.Models

/-- Survey row 0: `O(n/√log n)` agents and `O(n log n)` time suffice. -/
theorem obligation_Flocchini2008Hypercubes_hypercube_0 :
    Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0_at_model :=
  hypercube_0

/-- The survey's lower bound: `Ω(n/√log n)` agents. -/
theorem obligation_lb_Flocchini2008Hypercubes_hypercube_0 :
    Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model :=
  lb_hypercube_0 _

/-- Non-vacuity of the lower row: one program solves every instance whose team is at least
`A (n/√log n) + A`. No program solves every admitted instance, since small teams fail. -/
theorem programs_met :
    Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model_programs_met :=
  exists_solver_of_team

end MobilityMatters.Survey.Decontamination.HypercubeRows
