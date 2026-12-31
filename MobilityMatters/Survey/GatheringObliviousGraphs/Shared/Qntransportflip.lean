module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin

@[expose] public section

/-!
# Transport commutes with flipping a coordinate

The transport `qnTransport y q π` (from `Qntransportorigin`) reads a word through the frame
`1` at `y` and re-reads it through the frame `π` at `q`. Flipping coordinate `i` of the
input word flips coordinate `π i` of the transported word.

| Source | Lean name | Status |
| --- | --- | --- |
| Transport of a flipped word, used by the `HypercubeUPath3EndOutHighCOutTAQNbrR*` runs | `qnTransportFlip` | PROVED |

Factored out of `...RNear`, `...ROutFInBack` and `...RStay`, where the identical proof was
copied behind each file’s private `qnTransport` definition (the same formula as
`qnTransport` in `Qntransportorigin`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportflip

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin

/-- Transporting a flipped word flips the image at the coordinate transported by `π`. -/
theorem qnTransportFlip {d : ℕ} (y q p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    qnTransport y q π (flipR p i) = flipR (qnTransport y q π p) (π i) := by
  funext l
  change xor (q l) (xor (y (π.symm l))
      (xor (p (π.symm l)) (decide (π.symm l = i)))) =
    xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (decide (l = π i))
  simp only [Equiv.symm_apply_eq]
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases decide (l = π i) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportflip
