module

public import MobilityMatters.Techniques.CompleteVisibility.Clocked
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync

@[expose] public section

/-!
# Moved to the technique layer

The content of this module moved verbatim (names and namespace unchanged) to `MobilityMatters.Techniques.CompleteVisibility.Clocked`
(hub task #4673, technique layer of the complete-visibility solver). The variant model stays imported here so that the family files which open its namespace (`CV/Phase1.lean`, `CV/Phase2.lean`, `CV/Program.lean`) keep their import closure.
-/
