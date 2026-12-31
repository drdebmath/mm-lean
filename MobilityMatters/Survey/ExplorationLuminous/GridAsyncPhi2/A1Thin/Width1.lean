module

@[expose] public section

/-!
# Record: grids of width one (cancelled hub task 606)

Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: the `1 × b` and `a × 1`
lines with more than four nodes. This file contains no declaration.

Hub task 606 asked for four oblivious one-colour robots with visibility two that perpetually
explore these lines (`a1ThinWidth1`, with the certificate shape of `a1Thin`). The task was
cancelled. The statement is believed false for long lines: the rule searches of #606
(note 4578) found no four-robot one-colour visibility-two rule that explores a long line, and
hub task 630 (`A1LineObstruction.lean`) asks for the Lean obstruction, an adversary against
the bounded-span train. The lines are outside the source, which quantifies only over grids
with at least `n` lines and columns (§2, PDF p. 4), and the coordinator's ruling of
21 Nov 2026 took them out of the A1 contract (`a1Thin` assumes both sides at least two or at
most four nodes). This file is a record only and is imported nowhere.
-/
