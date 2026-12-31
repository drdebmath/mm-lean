module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin

@[expose] public section

/-!
# The frame at a transported word

The transport `qnTransport y q π` (from `Qntransportorigin`) reads a word through the frame
`1` at `y` and re-reads it through the frame `π` at `q`. Composing it with a further frame
`π` at the transported word equals transporting the word read through the frame `1`
beforehand: `hframe (qnTransport y q π p) π z = qnTransport y q π (hframe p 1 z)`. The two
sides differ only in how the four `xor` summands `q l`, `y (π.symm l)`, `p (π.symm l)` and
`z (π.symm l)` are bracketed, and `xor` on `Bool` is associative.

| Source | Lean name | Status |
| --- | --- | --- |
| Frame of a transported word, used by the `HypercubeUPath3EndOutHighCOutTAQNbrR*` runs | `qnTransportFrame` | PROVED |

Factored out of `...RNear`, `...ROutFInBack` and `...RStay`, where the identical proof was
copied behind each file's private `qnTransport` definition (the same formula as `qnTransport`
in `Qntransportorigin`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportframe

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin

/-- Reading a transported word through the frame `π` at the transported word is the same as
transporting the word read through the frame `1` at `p`. -/
theorem qnTransportFrame {d : ℕ} (y q p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hframe (qnTransport y q π p) π z = qnTransport y q π (hframe p 1 z) := by
  funext l
  change xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (q l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases z (π.symm l) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportframe
