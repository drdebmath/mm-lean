module

public import MobilityMatters.Techniques.LinearDispersion.IDDFSCode
public import MobilityMatters.Survey.Dispersion.IDDFS

@[expose] public section

/-!
# Moved to the technique layer

The content of this module moved (same namespaces, same names) to
`MobilityMatters.Techniques.LinearDispersion.IDDFSCode` (hub task 445): dispersion and leader election
both use it.  This file only re-exports it for the files of its own family; files of other families
import the technique directly.
The other import keeps the import closure of its importers unchanged.
-/
