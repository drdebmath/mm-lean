module

public import MobilityMatters.Survey.Exploration.StopImpossibleParts

@[expose] public section

/-! Compatibility import forwarding to the assumption-based impossibility proof.
The stop impossibility proof itself is in `StopImpossibleParts`, which imports
only assumption-based models and axis-independent execution/idle constructors.
Import that module directly in migrated clients. -/
