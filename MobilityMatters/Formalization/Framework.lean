module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.RealStrict
public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.Framework.Examples

@[expose] public section

/-!
# The interface of the survey's claims (umbrella)

Since 12 Nov 2026 the interface is split: `Framework/Core.lean` (the `Model` structure, the
bounds and the shapes every family uses) and small files for the specialised shapes
(`Framework/Real.lean`, `Framework/Omega.lean`, `Framework/Complexity.lean`) and the toy models
(`Framework/Examples.lean`).  This file imports them all, so that every file importing it sees
what it saw before; import the parts you use to depend on less.  A new shape goes into a new
small file, never into the core.
-/
