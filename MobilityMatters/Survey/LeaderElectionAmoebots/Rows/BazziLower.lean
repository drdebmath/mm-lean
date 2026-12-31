module

public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.StationaryChirality

@[expose] public section

/-!
# Row 10a on the source runtime ([Bazzi2019Stationary] §5.3; hub task #2982, coordinator 2b)

The row `obligation_lb_Bazzi2019Stationary_stationary_chirality_0` is bound to
`model_stationary_chirality_bazzi_fewer` (`BazziStationaryRuntime.lowerModel`) on the class
`SymmetricStart` (a start with a free rotation of order `k > 1`), with the goal `FewerGoal k`.
Both statements below follow from the accepted runtime leaf (Lean 5564eeb67):
`lower_impossible` (an equivariant fair read-all/write-all run defeats every program on every
symmetric start) and `lowerModel_inhabited` (the contracted adjacent pair, symmetricity 2).

| statement | status |
|---|---|
| `obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model` | PROVED |
| `obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_inhabited` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Rows.BazziLower

open MobilityMatters.Formalization MobilityMatters.Assemble.Matter

/-- **Row 10a** at its bound model: on symmetric starts no program meets `FewerGoal k`. -/
theorem obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model :
    Claims.leader_election_amoebots.obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model := by
  rintro ⟨P, -, -, -, -, ⟨w, hw, hs⟩, hall⟩
  exact BazziStationaryRuntime.lower_impossible P w hs (hall w hw hs)

/-- **The class of row 10a is inhabited** at its bound model: the contracted adjacent pair. -/
theorem obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_inhabited :
    Claims.leader_election_amoebots.obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_inhabited :=
  BazziStationaryRuntime.lowerModel_inhabited _

end MobilityMatters.Survey.LeaderElectionAmoebots.Rows.BazziLower
