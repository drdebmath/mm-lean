module

public import MobilityMatters.Survey.ShapeFormationAmoebots.SilbotChiralityImpossible

@[expose] public section

/-!
# shape-formation-amoebots / silbot-chirality: the two optimality rows

Hub task #6101.  Both rows record that line formation is **impossible** in SILBOT when the
particles share only a common chirality ([Navarra2023Line], Theorem 1, PDF p. 5).

**No new argument is made here.**  The proof is the one of hub task #890 (accepted, `a38fc71a8`)
in `Survey/ShapeFormationAmoebots/SilbotChiralityImpossible.lean`; this file states its result
as the bound statement of each row, over the generated `model_silbot_chirality`.

| source | Lean | status |
|---|---|---|
| survey optimality `moves` = impossible; [Navarra2023Line] Thm 1, PDF p. 5 | `obligation_optimal_moves_silbot_chirality_proved` : `Claims.shape_formation_amoebots.obligation_optimal_moves_silbot_chirality_at_model` | PROVED (from #890) |
| survey optimality `time` = impossible; [Navarra2023Line] Thm 1, PDF p. 5 | `obligation_optimal_time_silbot_chirality_proved` : `Claims.shape_formation_amoebots.obligation_optimal_time_silbot_chirality_at_model` | PROVED (from #890) |
| survey lower bound record "impossible" | none | NOT STATED (withheld by the ruling of 4 Dec 2026 on #890) |
| open question (one shared direction) | none | NOT STATED (open) |

Where the impossibility comes from: three pairwise adjacent contracted particles (Figure 2(b),
PDF p. 4) whose frames differ by rotations of 120°, under synchronous rounds.  The configuration
at every round end is invariant under the rotation by 120° about the centre of the triangle, which
fixes no node, so the three particles are never all contracted and aligned
(`SilbotChiralityImpossible.triangle_not_solves`, `never_contracted_aligned`).  The goal itself is
reachable in the same model: `SilbotChiralityImpossible.goal_nonvacuous` (one particle).

Declared deviations and readings:
* The two rows are the same proposition, `QuestionT` with every bound `Bound.finite`.  It says that
  no program solves every admitted instance, so neither the number of moves nor the number of
  rounds enters the statement; no bound on either measure is claimed.
* The model asks for a line that is kept; the paper only asks that a line is reached.  The
  reach-once form is excluded too (`never_contracted_aligned`).
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.RowsSilbotChirality

/-- **Survey optimality `moves` = impossible** ([Navarra2023Line], Theorem 1, PDF p. 5): over
`model_silbot_chirality` no program forms a line from every admitted start, whatever the number of
moves.  The proof is that of hub task #890 (the symmetric triangle start). -/
theorem obligation_optimal_moves_silbot_chirality_proved :
    Claims.shape_formation_amoebots.obligation_optimal_moves_silbot_chirality_at_model :=
  SilbotChiralityImpossible.question _

/-- **Survey optimality `time` = impossible** ([Navarra2023Line], Theorem 1, PDF p. 5): over
`model_silbot_chirality` no program forms a line from every admitted start, whatever the number of
rounds.  The proof is that of hub task #890 (the symmetric triangle start). -/
theorem obligation_optimal_time_silbot_chirality_proved :
    Claims.shape_formation_amoebots.obligation_optimal_time_silbot_chirality_at_model :=
  SilbotChiralityImpossible.question _

end MobilityMatters.Survey.ShapeFormationAmoebots.RowsSilbotChirality
