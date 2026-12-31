module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutFrameInjective

@[expose] public section

/-!
# A hypercube frame is injective (the `qn` runs)

Source: [Cicerone2025Gathering] §5.2 p.9 (frames are cube automorphisms).

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] §5.2 p.9 (the frame `z ↦ p xor π z` is a bijection of `Q_d` words) | `qnFrameInj` | PROVED |

Shared by the `HypercubeUPath3EndOutHighCOutTAQNbrR…` runs (`…RNear`, `…ROutFInBack`, `…RStay`),
which each carried a private copy of this proof under the name `qnFrameInj`; they now apply this
lemma.  The proof is the library's `Shared.BoutFrameInjective.hframe_injective`, so no new proof
copy is introduced.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnframeinj

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The frame `hframe p π` (the word `z` read as `p xor π z`) is injective on the words of
`Q_d`. -/
theorem qnFrameInj {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) :=
  Shared.BoutFrameInjective.hframe_injective p π

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnframeinj
