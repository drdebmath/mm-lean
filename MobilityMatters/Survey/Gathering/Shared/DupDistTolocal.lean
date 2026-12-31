module

public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# Shared `dist_toLocal` (hub task 7770)

The five former copies — `FcomAlg5.dist_toLocal`, `FcomSixAsync.dist_toLocal`,
`TwoFstaLine.dist_toLocal`, `TwoColourAwareNative.Frame.dist_toLocal` and
`NakaiN.ru_dist` — all proved the same statement,
`dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y`.  The single proof
already lives in the lower module `MobilityMatters.Plane.FrameDist`
(`MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal`); each of
the five files now keeps its old public name as a thin application of it.
This module only re-exports that lemma, so no new proof copy is added here.
-/
