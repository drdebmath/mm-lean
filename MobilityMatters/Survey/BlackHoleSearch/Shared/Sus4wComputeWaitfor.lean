module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared: `compute` updates only the selected agent's waiting set

Shared lemma of the Dobrev token protocol files (cleanup #4883; one proof used by
`sus4w_compute_waitFor`, `l15_compute_waitFor'`, `owv_compute_waitFor`).

| source | Lean name | status |
|---|---|---|
| model fact (TokenPlaces `compute`): only agent `i`'s waiting set changes | `compute_waitFor` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.TokenPlaces

/-- `compute` updates the waiting set of agent `i` to the reply's `waitFor` and leaves the others unchanged. -/
theorem compute_waitFor {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).waitFor = Function.update c.waitFor i a.waitFor := by
  unfold compute
  split <;> (try split) <;> rfl

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
