module

public import MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel
public import MobilityMatters.Formalization.Claims.Gathering.ByzantineRoundRobin

@[expose] public section

/-!
# The model of the variant `byzantine_round_robin` of the family `gathering`

The accepted model of hub task #812 (`Survey/Gathering/ByzantineRoundRobinModel.lean`), under the
name the survey's rows are bound to. No semantics is added.

| Source | Lean declaration | Status |
| --- | --- | --- |
| [Frei2026Byzantine] §2 pp. 4–5, Definition 1 p. 5 | `model_byzantine_round_robin` | DEFINED |
| the survey's nine assumptions of the variant | `model_byzantine_round_robin_assumptions` | PROVED |

What the model says, checked against §2 pp. 4–5: teams `n ≥ 2`, every start (multiplicities
included), one fixed cyclic order of all robots (the Byzantine ones included), exactly one robot
active per turn, rigid moves, a snapshot with exact multiplicities centred at the active robot in
a similarity frame chosen anew at each turn. A Byzantine robot moves arbitrarily at its own turn
and keeps its position between two turns. The fault set is static, with at most `⌊√n⌋/2` robots,
that is `4 f² ≤ n` (`ByzantineRoundRobinModel.budget_iff`), and the program is not told `f`.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **model** of the variant "Byzantine faults, round-robin, rigid moves, strong multiplicity
detection" of the family `gathering`: the accepted model of hub task #812
([Frei2026Byzantine] §2 pp. 4–5, with the fault budget of Theorem 1 p. 6). -/
noncomputable def model_byzantine_round_robin : Model :=
  MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel.model

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_byzantine_round_robin_assumptions :
    model_byzantine_round_robin.assumptions =
      Claims.gathering.assumptions_byzantine_round_robin :=
  MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel.model_assumptions

end MobilityMatters.Survey.Gathering.Models
