module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Uniform circle formation in ASYNC: procedure Cautious Move

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1, pp. 33-34.

The definitions of this module (`OnRay`, `pathCritical`, `cautiousDest`) live in `AsyncCircleAlgorithm`, which this module
re-exports; they were merged there.  Measured with `scripts/check_closure.py` on 25 Dec 2026,
this file's import closure is 59 files (116 raw), 4 same-family proof files, within the budget of 60;
`AsyncMany` itself measures 592 files (649 raw), 537 same-family proof files.
-/
