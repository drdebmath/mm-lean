module

public import MobilityMatters.Formalization.Claims.CollaborativeExploration.Connected
public import MobilityMatters.Survey.CollaborativeExploration.Connected.Program

@[expose] public section

/-!
# Collaborative exploration, variant `connected`: the row of [Mutzari2026Competitive]

The generated obligation is a closed proposition over the hand-written model `model_connected`
(`ConnectedModel.lean`, hub task 7030).  It is proved for every `M` that carries the assumptions of the
variant, from the program of `Connected/Program.lean` (hub task 7036).

| source | Lean | status |
|---|---|---|
| Corollary 3 and Theorem 4, p. 5, as one minimum; hypothesis `n ≤ k` | `obligation_Mutzari2026Competitive_connected_0` | PROVED, by OUR program, not by the printed algorithms |
| open question, Section 8, p. 8 | none | not treated here (`ccOpenSublinear`, OPEN) |

Readings (`ConnectedModel.lean`): a visited node shows the labels of its neighbours (Q1); the optimum
does not return to the root (Q2); one program that knows neither `n` nor `D` reaches the minimum of the
two printed bounds, while the paper has one algorithm per bound (Q3).  The program is centralised and
deterministic, and its memory and computation are not bounded.  The printed argument has the gaps G1 to
G6 listed there, found by hand; nothing here says that it is right or wrong.  The stronger form of p. 2, which is the text of the survey, is
`Connected.Program.ccRowMutzariIntro_proved`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsConnected

open MobilityMatters.Formalization

/-- The row holds for every `M` with the assumptions of the variant. -/
theorem obligation_Mutzari2026Competitive_connected_0 (M : Model)
    (hassumptions : M.assumptions = Claims.collaborative_exploration.assumptions_connected) :
    Claims.collaborative_exploration.obligation_Mutzari2026Competitive_connected_0 M hassumptions :=
  Connected.Program.ccRowMutzari_proved

end MobilityMatters.Survey.CollaborativeExploration.RowsConnected
