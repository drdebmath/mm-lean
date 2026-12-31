module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Typing at the port bound keeps a centre put (shared helper)

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45 (the protocol of §3, as
implemented in `TokensProtocolImplementation`).

| Source | Lean name | Status |
|---|---|---|
| `decorate` types the core reply at the port bound `D` (implementation detail, no paper statement) | `convOp_put_shared` | PROVED |

Shared by `TokensProtocolCentrePutFrame.convOp_put`, `TokensProtocolVerifyPutPot.convOp_put'` and
`TokensProtocolWakePutCharge.convOp_put`, which are thin applications of it.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut
open MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

/-- If `convOp D o` is a centre put `some (true, none)`, so is the untyped operation `o`. -/
theorem convOp_put_shared (D : ℕ) (o : Option (Bool × Option ℕ))
    (h : convOp D o = some (true, none)) : o = some (true, none) := by
  rcases o with _ | ⟨b, _ | q⟩
  · simp [convOp] at h
  · simp [convOp, convPlace] at h; simp [h]
  · by_cases hq : q < D <;> simp [convOp, convPlace, hq] at h

end MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut
