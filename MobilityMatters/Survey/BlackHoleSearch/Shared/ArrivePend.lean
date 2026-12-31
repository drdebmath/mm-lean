module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared helper: an arrival clears the pending move

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) [Dobrev2013Tokens], Alg. 1 (p. 32)
bookkeeping: `arrive` processes the move recorded in `pending`.

| Source | Lean name | Status |
|---|---|---|
| bookkeeping of Alg. 1 (p. 32): `arrive` leaves no pending move | `arrive_pending` | PROVED |

Replaces the identical proofs `TokensProtocolTraceSound.arrive_pending`,
`TokensLivelockVerifyStepRank.arrive_pending` and `TokensLivelockIniRank.arrive_pend`,
which are now thin applications of this lemma. No survey claim.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.ArrivePend
open MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

/-- After `arrive`, no move is pending (with no pending move `arrive` is the identity). -/
theorem arrive_pending (u : NView) (m : Mem) : (arrive u m).pending = none := by
  unfold arrive
  split
  · assumption
  · split <;> rfl

end MobilityMatters.Survey.BlackHoleSearch.Shared.ArrivePend
