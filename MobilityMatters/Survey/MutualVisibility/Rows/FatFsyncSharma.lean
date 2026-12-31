module

public import MobilityMatters.Formalization.Bound.MutualVisibility.FatFsync

@[expose] public section

/-!
# Mutual visibility, variant "Fat robots, FSYNC, rigid": the row of [Sharma2018Fat] (hub task #6036)

**This file proves nothing.**  It records the status of one row and why it is open.

| source | row (`Claims.mutual_visibility.…`) | Lean | status |
|---|---|---|---|
| [Sharma2018Fat] Thm 1.1 p. 1 (9 colours, `O(N)` rounds, start without touching, no collision, FSYNC) | `obligation_Sharma2018Fat_fat_fsync_0_at_model` | none | STATED ONLY |

The model is `model_fat_fsync_sharma`: strict start, centre sight, `.noTouch`, rigid FSYNC.

**Source gap.**  The source is a brief announcement.  Its Section 2 says of the algorithm: "Due to
space, we briefly describe Phases 1–3 here and defer details to a full version."  So the row needs
a program of our own, and none is known to us that is proved correct.

**What was tried** (hub task #6036, notes of 22 Dec 2026; paper arguments and simulations, no
Lean proof in the library):

* The solver of the sibling row (`Rows/FatFsync/Alsaedi`) does not transfer: its hull and corridor
  lemmas use boundary sight and fail under centre sight.
* Long jumps certified by one view (candidate G2): refuted by a collision from a start of 10 robots.
* Steps of at most a constant times the nearest distance (candidate G3): on a dense regular ring
  of `k` robots with co-rotated frames they need at least about `k log k` rounds (paper argument),
  so they cannot give `O(N)`.  This excludes such programs only; it is no evidence against the row.
* Memory coded in tiny displacements (candidate G4): open.  Its lemma GLUE (equal views after
  enough rounds imply isometric configurations) is neither proved nor refuted, and the code it was
  based on does not exist in the form proposed: for some pairs of views the new distances agree
  whatever the displacements are.
-/
