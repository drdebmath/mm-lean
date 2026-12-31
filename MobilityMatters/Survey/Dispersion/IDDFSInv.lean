module

public import MobilityMatters.Techniques.GraphDFS.IDDFSInv
public import MobilityMatters.Survey.Dispersion.IDDFSRun

@[expose] public section

/-!
# Moved to the technique layer

The content of this module moved verbatim (same namespaces, same names) on 18 Dec 2026 to
`MobilityMatters.Techniques.GraphDFS.IDDFSInv` (hub task 4674): more than one family uses it. This file only re-exports
it for the files of its own family, and keeps its former import of
`MobilityMatters.Survey.Dispersion.IDDFSRun` so that the import closure of its importers is unchanged; files of other families import the technique directly.
-/
