module

@[expose] public section

/-!
# A frame chosen by `Classical.choose` keeps an invariant

Shared helper of the `HypercubeUPath3EndOutHighCOutTAQOutRStayW{Far,In,Out}` branches
(cleanup task #5139); no survey claim. If every state satisfying `S` has a successor frame
keeping `S`, and `sel` picks that frame by `Classical.choose` on the states satisfying `S`,
then `sel` keeps `S`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `selectFrameSafe_of_choose` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Selectframesafe

universe u v

/-- If `sel p q r` is the `Classical.choose` of a safe successor frame whenever `S p q r`
holds, then it is a safe successor frame. -/
theorem selectFrameSafe_of_choose {W : Type u} {P : Type v} (S : W → W → W → Prop)
    (next : W → W → W → P → W) (sel : W → W → W → P)
    (hsucc : ∀ p q r, S p q r → ∃ π, S q r (next p q r π))
    (hsel : ∀ p q r (hs : S p q r), sel p q r = Classical.choose (hsucc p q r hs))
    {p q r : W} (hs : S p q r) : S q r (next p q r (sel p q r)) := by
  rw [hsel p q r hs]
  exact Classical.choose_spec (hsucc p q r hs)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Selectframesafe
