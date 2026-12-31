module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Transport of a word from `y` to `q` sends `y` to `q`

The transport `qnTransport y q π` reads a word through the frame `1` at `y` and re-reads it
through the frame `π` at `q`; it sends the origin `y` to `q` itself.

| Source | Lean name | Status |
| --- | --- | --- |
| Transport of the origin, used by the `HypercubeUPath3EndOutHighCOutTAQNbrR*` runs | `qnTransportOrigin` | PROVED |

Factored out of `...RNear`, `...ROutFInBack` and `...RStay`, where the identical proof was copied
behind each file's private `qnTransport` definition (the same formula as `qnTransport` here).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The transport of a word from `y` to `q` through the frame `π`: read `x` at `y` with frame
`1`, then re-read the result at `q` with frame `π`. -/
def qnTransport {d : ℕ} (y q : Fin d → Bool) (π : Equiv.Perm (Fin d)) (x : Fin d → Bool) :
    Fin d → Bool := hframe q π (hframe y 1 x)

/-- The transport sends its origin `y` to `q`. -/
theorem qnTransportOrigin {d : ℕ} (y q : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    qnTransport y q π y = q := by
  funext l
  change xor (q l) (xor (y (π.symm l)) (y (π.symm l))) = q l
  cases q l <;> cases y (π.symm l) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin
