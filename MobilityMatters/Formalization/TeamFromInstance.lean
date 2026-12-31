module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.Contracts
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Bridges
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Construction
public import MobilityMatters.Formalization.TeamFromInstance.Examples
public import MobilityMatters.Formalization.TeamFromInstance.Programs
public import MobilityMatters.Formalization.TeamFromInstance.Admitted

@[expose] public section

/-!
# Claims read on the covered instances (umbrella)

Since 12 Nov 2026 the team-from-instance reading is split into `TeamFromInstance/Core.lean` and
small files for the other shapes; this file imports them all (and the whole `Framework`), so
that every file importing it sees what it saw before.  Import the parts you use to depend on
less.  A new shape goes into a new small file, never into the core.
-/
