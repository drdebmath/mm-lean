module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenSideways
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenTwoViewStay

@[expose] public section

/-!
# Scattering under event-driven activation: the row is false

This file completes `Rows/EventDrivenTables.lean`, `Rows/EventDrivenTwoViewStay.lean` and
`Rows/EventDrivenSideways.lean` over `model_event_driven` (one-hop views, no common orientation or
chirality, scheduler `Silbot.EDAtOnce`: "activated as soon as it is (or becomes) neighboring", §4.1, PDF
p. 6). The row `obligation_Navarra2025Scattering_event_driven_0` of [Navarra2025Scattering] (Theorem 6,
Corollary 2, PDF p. 7) asks for one program that scatters every contracted start, connected or not.
**The row is refuted: over this model no program does this.** Every program fails on some admitted start
of at most 18 particles. No symmetry of the program is assumed. "Solves up to `N`" is the hypothesis that
`P` scatters every admitted start with at most `N` particles; it is a consequence of the row for `P`.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7): the row | `Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model` | | REFUTED over the model, by `ea_row_false` |
| the negation of the row | `ea_row_false` | none | PROVED |
| every program fails on an admitted start of at most 18 particles | `ea_no_solver` | none | PROVED |
| no statement of the source: `oneView` does not follow an alternating table | `ea_no_alternating` | `P` solves up to 18 | PROVED |
| no statement of the source: `oneView e` is not answered `e + 3` for all `e` (whatever `P` answers on `threeView`) | `ea_no_straight` | `P` solves up to 18 | PROVED |
| no statement of the source: with the alternating table in a frame, `twoView e` is answered `e + 2` or `e + 4`, for `e = 0, 2, 4` in that frame | `ea_two_cases` | `P` solves up to 12; `oneView` answered by the table in the frame `σ` | PROVED |
| no statement of the source: then `e + 2` excludes `threeView (e + 5)` answered `e + 4`, and `e + 4` excludes `threeView (e + 1)` answered `e + 2` | `ea_two_three` | the same | PROVED |

**The argument.** `es_oneView_tables` (#7965) leaves the straight table `e + 3` and four alternating
tables on `oneView`.

* *Alternating tables.* A frame turns all four into one: `e + 2` for even `e`, `e + 3` for odd `e`
  (`ea_frame`). For even `e`, four certificates exclude the answers `e`, `e + 1`, `e + 3`, `e + 5` on
  `twoView e`, and `no_twoView_stay` (#7964) excludes staying; `e + 2` and `e + 4` are left. By
  `ea_two_three` and `threeView_sideways` (#7951), `e + 2` forces the answer `e` on `threeView (e + 5)`,
  and `e + 4` forces the answer `e` on `threeView (e + 1)`. So `e + 4` at `e` and `e + 2` at `e + 2` would
  give two answers on `threeView (e + 1)`. Going round the three even directions, all answer `e + 2` or
  all answer `e + 4`. Both cases lose to one walker among three pinned particles.
* *Straight table.* The certificate `eaSectors` shows that `threeView d` answered `d + 5` excludes
  `twoView (d + 1)` answered `d + 4`. By `es_straight_twoView` the answer there is `d + 1`, and then
  `es_straight_toward` excludes `threeView d` answered `d + 5`. The answer `d + 1` is the mirror image.

Views with two or more neighbours are never used, so the result does not depend on the answers there.

**What is a computation.** The starts and loops were found by a search outside Lean (about 22
CPU-minutes, all attempts included). Nothing in this file rests on that search: each run is a finite
certificate, checked by the kernel (`Cert.Ok`), and `Cert.defeats` turns it into an admitted run of
`EDAtOnce` that is never scattered.

**Relation to the source.** Theorem 6 is about Algorithm A; `RowsEventDriven.algorithmA_fails` already
refutes it over this model from a connected line of five particles. This file refutes the existence of
any algorithm, so it also contradicts Corollary 2, in the reading of ED-Async that the model fixes: the
adversary chooses each particle's frame, the delay of every decision and the order of the moves.

**Not covered.**
* Connected starts only: the starts used here are contracted, but not connected. Whether some program
  scatters all connected starts is open here.
* Other readings of the scheduler: only `Silbot.EDAtOnce` is treated.
* Particles with a common orientation or a common chirality.
* The smallest number of particles that is enough: 18 is what the certificates need, not a sharp value.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenAlternating

open MobilityMatters
open MobilityMatters.Formalization
open MobilityMatters.Matter (LocalOrientation)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater (inv inv_left inv_right)
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTables
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTwoViewStay (no_twoView_stay)
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenSideways

/-! ## Certificates -/

/-- Twelve particles in the group of order six generated by a third turn and a reflection. Alternating table and
`twoView 2` answered `2`: a step toward the neighbour that is expanded away. -/
def eaAhead0 : Ref := ⟨12, simCert ![(-2, 1), (2, -2), (1, -2), (1, 2), (-2, 2), (2, 1), (-1, -2), (4, -1), (-2, -1), (-2, 4), (-1, 4), (4, -2)] [.lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 256 (some 1), .lk 5 16 (some 5), .lk 6 16 (some 5), .lk 7 256 (some 1), .lk 8 1024 (some 2), .lk 9 1 (some 3), .lk 10 64 (some 0), .lk 11 4 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 256 (some 0), .lk 1 1 (some 2), .lk 2 64 (some 1), .lk 3 16 (some 4), .lk 4 4 (some 5), .lk 5 1024 (some 3), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 8 (some 1), .lk 7 128 (some 3), .lk 8 2 (some 0), .lk 9 2048 (some 5), .lk 10 512 (some 4), .lk 11 32 (some 2), .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1024 (some 2), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 64 (some 0), .lk 4 1 (some 3), .lk 5 256 (some 1), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 256 (some 1), .lk 5 16 (some 5), .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 1 (some 3), .lk 7 16 (some 5), .lk 8 4 (some 4), .lk 9 256 (some 1), .lk 10 1024 (some 2), .lk 11 64 (some 0), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 16 (some 5), .lk 7 256 (some 1), .lk 8 1024 (some 2), .lk 9 1 (some 3), .lk 10 64 (some 0), .lk 11 4 (some 4)] 18 (0, 0) [(0, 4, some 4), (1, 64, some 0), (2, 1, some 3), (3, 1024, some 2), (4, 256, some 1), (5, 16, some 5), (6, 16, some 5), (7, 256, some 1), (8, 1024, some 2), (9, 1, some 3), (10, 64, some 0), (11, 4, some 4), (0, 256, some 0), (1, 1, some 2), (2, 64, some 1), (3, 16, some 4), (4, 4, some 5), (5, 1024, some 3), (6, 8, some 1), (7, 128, some 3), (8, 2, some 0), (9, 2048, some 5), (10, 512, some 4), (11, 32, some 2), (0, 1024, some 2), (1, 4, some 4), (2, 16, some 5), (3, 64, some 0), (4, 1, some 3), (5, 256, some 1), (6, 1, some 3), (7, 16, some 5), (8, 4, some 4), (9, 256, some 1), (10, 1024, some 2), (11, 64, some 0)], by decide +kernel⟩

/-- As `eaAhead0`, with `twoView 4` answered `5`. -/
def eaAhead1 : Ref := ⟨12, simCert ![(-2, 1), (2, -2), (1, -2), (1, 2), (-2, 2), (2, 1), (-1, -2), (4, -1), (-2, -1), (-2, 4), (-1, 4), (4, -2)] [.lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 256 (some 1), .lk 5 16 (some 5), .lk 6 16 (some 5), .lk 7 256 (some 1), .lk 8 1024 (some 2), .lk 9 1 (some 3), .lk 10 64 (some 0), .lk 11 4 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 256 (some 0), .lk 1 1 (some 2), .lk 2 64 (some 1), .lk 3 16 (some 4), .lk 4 4 (some 5), .lk 5 1024 (some 3), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 8 (some 2), .lk 7 128 (some 4), .lk 8 2 (some 5), .lk 9 2048 (some 0), .lk 10 512 (some 3), .lk 11 32 (some 1), .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1024 (some 2), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 64 (some 0), .lk 4 1 (some 3), .lk 5 256 (some 1), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 256 (some 1), .lk 5 16 (some 5), .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 16 (some 5), .lk 7 256 (some 1), .lk 8 1024 (some 2), .lk 9 1 (some 3), .lk 10 64 (some 0), .lk 11 4 (some 4)] 18 (0, 0) [(0, 4, some 4), (1, 64, some 0), (2, 1, some 3), (3, 1024, some 2), (4, 256, some 1), (5, 16, some 5), (6, 16, some 5), (7, 256, some 1), (8, 1024, some 2), (9, 1, some 3), (10, 64, some 0), (11, 4, some 4), (0, 256, some 0), (1, 1, some 2), (2, 64, some 1), (3, 16, some 4), (4, 4, some 5), (5, 1024, some 3), (6, 8, some 2), (7, 128, some 4), (8, 2, some 5), (9, 2048, some 0), (10, 512, some 3), (11, 32, some 1), (0, 1024, some 2), (1, 4, some 4), (2, 16, some 5), (3, 64, some 0), (4, 1, some 3), (5, 256, some 1)], by decide +kernel⟩

/-- As `eaAhead0`, with `twoView 2` answered `5`. -/
def eaAhead3 : Ref := ⟨12, simCert ![(-2, -1), (4, -2), (-1, -2), (-1, 4), (-2, 4), (4, -1), (-2, 1), (2, -2), (1, -2), (1, 2), (-2, 2), (2, 1)] [.lk 0 1024 (some 1), .lk 1 4 (some 3), .lk 2 16 (some 0), .lk 3 64 (some 5), .lk 4 1 (some 4), .lk 5 256 (some 2), .lk 6 4 (some 5), .lk 7 64 (some 1), .lk 8 1 (some 2), .lk 9 1024 (some 3), .lk 10 256 (some 0), .lk 11 16 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 8 (some 4), .lk 1 128 (some 0), .lk 2 2 (some 3), .lk 3 2048 (some 2), .lk 4 512 (some 1), .lk 5 32 (some 5), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1024 (some 1), .lk 1 4 (some 3), .lk 2 16 (some 0), .lk 3 64 (some 5), .lk 4 1 (some 4), .lk 5 256 (some 2), .lk 6 1024 (some 3), .lk 7 4 (some 5), .lk 8 16 (some 4), .lk 9 64 (some 1), .lk 10 1 (some 2), .lk 11 256 (some 0), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 256 (some 1), .lk 7 1 (some 3), .lk 8 64 (some 0), .lk 9 16 (some 5), .lk 10 4 (some 4), .lk 11 1024 (some 2), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 4 (some 5), .lk 7 64 (some 1), .lk 8 1 (some 2), .lk 9 1024 (some 3), .lk 10 256 (some 0), .lk 11 16 (some 4)] 18 (0, 0) [(0, 1024, some 1), (1, 4, some 3), (2, 16, some 0), (3, 64, some 5), (4, 1, some 4), (5, 256, some 2), (6, 4, some 5), (7, 64, some 1), (8, 1, some 2), (9, 1024, some 3), (10, 256, some 0), (11, 16, some 4), (0, 8, some 4), (1, 128, some 0), (2, 2, some 3), (3, 2048, some 2), (4, 512, some 1), (5, 32, some 5), (6, 1024, some 3), (7, 4, some 5), (8, 16, some 4), (9, 64, some 1), (10, 1, some 2), (11, 256, some 0), (6, 256, some 1), (7, 1, some 3), (8, 64, some 0), (9, 16, some 5), (10, 4, some 4), (11, 1024, some 2)], by decide +kernel⟩

/-- As `eaAhead0`, with `twoView 0` answered `5`. -/
def eaAhead5 : Ref := ⟨12, simCert ![(-1, -2), (4, -1), (-2, -1), (-2, 4), (-1, 4), (4, -2), (-2, 1), (2, -2), (1, -2), (1, 2), (-2, 2), (2, 1)] [.lk 0 16 (some 5), .lk 1 256 (some 1), .lk 2 1024 (some 2), .lk 3 1 (some 3), .lk 4 64 (some 0), .lk 5 4 (some 4), .lk 6 4 (some 5), .lk 7 64 (some 1), .lk 8 1 (some 2), .lk 9 1024 (some 3), .lk 10 256 (some 0), .lk 11 16 (some 4), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 1024 (some 3), .lk 7 4 (some 5), .lk 8 16 (some 4), .lk 9 64 (some 1), .lk 10 1 (some 2), .lk 11 256 (some 0), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 256 (some 1), .lk 7 1 (some 3), .lk 8 64 (some 0), .lk 9 16 (some 5), .lk 10 4 (some 4), .lk 11 1024 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 8 (some 2), .lk 1 128 (some 4), .lk 2 2 (some 5), .lk 3 2048 (some 0), .lk 4 512 (some 3), .lk 5 32 (some 1), .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 4 (some 5), .lk 7 64 (some 1), .lk 8 1 (some 2), .lk 9 1024 (some 3), .lk 10 256 (some 0), .lk 11 16 (some 4), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 1024 (some 3), .lk 7 4 (some 5), .lk 8 16 (some 4), .lk 9 64 (some 1), .lk 10 1 (some 2), .lk 11 256 (some 0), .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 16 (some 5), .lk 1 256 (some 1), .lk 2 1024 (some 2), .lk 3 1 (some 3), .lk 4 64 (some 0), .lk 5 4 (some 4)] 42 (0, 0) [(0, 16, some 5), (1, 256, some 1), (2, 1024, some 2), (3, 1, some 3), (4, 64, some 0), (5, 4, some 4), (6, 4, some 5), (7, 64, some 1), (8, 1, some 2), (9, 1024, some 3), (10, 256, some 0), (11, 16, some 4), (6, 1024, some 3), (7, 4, some 5), (8, 16, some 4), (9, 64, some 1), (10, 1, some 2), (11, 256, some 0), (6, 256, some 1), (7, 1, some 3), (8, 64, some 0), (9, 16, some 5), (10, 4, some 4), (11, 1024, some 2), (0, 8, some 2), (1, 128, some 4), (2, 2, some 5), (3, 2048, some 0), (4, 512, some 3), (5, 32, some 1)], by decide +kernel⟩

/-- Two walkers on triangles, mirror images of each other, each with a pinned neighbour; two helpers leave.
Alternating table, `twoView 2` answered `4` and `threeView 1` answered `0`. -/
def eaMeetTwo : Ref := ⟨6, simCert ![(-3, -2), (-2, -3), (-4, 0), (0, -4), (-3, 0), (0, -3)] [.lk 0 1024 (some 2), .lk 1 16 (some 5), .lk 2 1 (some 4), .lk 3 4 (some 3), .lk 4 64 (some 0), .lk 5 256 (some 1), .mv 2, .mv 3, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 12 (some 0), .lk 1 3 (some 1), .junk 2, .junk 3, .mv 2, .mv 3, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 32 (some 4), .lk 1 2048 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 2), .lk 1 16 (some 5)] 14 (0, 0) [(0, 1024, some 2), (1, 16, some 5), (2, 1, some 4), (3, 4, some 3), (4, 64, some 0), (5, 256, some 1), (0, 12, some 0), (1, 3, some 1), (0, 32, some 4), (1, 2048, some 3)], by decide +kernel⟩

/-- The same with `twoView 2` answered `0` and `threeView 3` answered `4`. -/
def eaMeetFour : Ref := ⟨6, simCert ![(-3, -2), (-2, -3), (-5, -1), (-1, -5), (-6, 0), (0, -6)] [.lk 0 1024 (some 2), .lk 1 16 (some 5), .lk 2 16 (some 0), .lk 3 1024 (some 1), .lk 4 1024 (some 1), .lk 5 16 (some 0), .mv 2, .mv 3, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 192 (some 4), .lk 1 768 (some 3), .junk 2, .junk 3, .mv 2, .mv 3, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 32 (some 0), .lk 1 2048 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 2), .lk 1 16 (some 5)] 14 (0, 0) [(0, 1024, some 2), (1, 16, some 5), (2, 16, some 0), (3, 1024, some 1), (4, 1024, some 1), (5, 16, some 0), (0, 192, some 4), (1, 768, some 3), (0, 32, some 0), (1, 2048, some 1)], by decide +kernel⟩

/-- One walker goes round among three pinned particles; four helpers leave. Alternating table, `twoView e`
answered `e + 2` for `e = 0, 2, 4`, `threeView d` answered `d + 1` for `d = 1, 3, 5`. -/
def eaRoundTwo : Ref := ⟨8, simCert ![(-1, 2), (1, 0), (-2, 1), (0, -2), (2, 0), (-3, 2), (0, -3), (-1, 3)] [.lk 0 4 (some 4), .lk 1 1 (some 4), .lk 2 16 (some 0), .lk 3 256 (some 2), .lk 4 64 (some 5), .lk 5 1024 (some 1), .lk 6 4 (some 3), .lk 7 256 (some 0), .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .mv 6, .mv 7, .junk 4, .junk 5, .junk 6, .junk 7, .mv 4, .mv 5, .mv 6, .mv 7, .mv 0, .junk 0, .mv 0, .lk 0 192 (some 4), .junk 2, .mv 2, .mv 0, .junk 0, .mv 0, .lk 0 32 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 3072 (some 0), .junk 3, .mv 3, .mv 0, .junk 0, .mv 0, .lk 0 512 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 12 (some 2), .junk 1, .mv 1, .mv 0, .junk 0, .mv 0, .lk 0 2 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 192 (some 4)] 27 (0, 0) [(0, 4, some 4), (1, 1, some 4), (2, 16, some 0), (3, 256, some 2), (4, 64, some 5), (5, 1024, some 1), (6, 4, some 3), (7, 256, some 0), (0, 192, some 4), (0, 32, some 4), (0, 3072, some 0), (0, 512, some 0), (0, 12, some 2), (0, 2, some 2)], by decide +kernel⟩

/-- The same with `twoView e` answered `e + 4` and `threeView d` answered `d + 5`. -/
def eaRoundFour : Ref := ⟨8, simCert ![(1, -2), (1, 0), (-1, -1), (-2, 2), (2, 0), (-2, 0), (-1, 2), (2, -2)] [.lk 0 1 (some 2), .lk 1 1 (some 2), .lk 2 16 (some 0), .lk 3 1 (some 4), .lk 4 64 (some 5), .lk 5 1024 (some 3), .lk 6 64 (some 1), .lk 7 64 (some 5), .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .mv 6, .mv 7, .junk 4, .junk 5, .junk 6, .junk 7, .mv 4, .mv 5, .mv 6, .mv 7, .mv 0, .junk 0, .mv 0, .lk 0 192 (some 2), .junk 2, .mv 2, .mv 0, .junk 0, .mv 0, .lk 0 512 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 12 (some 0), .junk 3, .mv 3, .mv 0, .junk 0, .mv 0, .lk 0 32 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 3072 (some 4), .junk 1, .mv 1, .mv 0, .junk 0, .mv 0, .lk 0 2 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 192 (some 2)] 27 (0, 0) [(0, 1, some 2), (1, 1, some 2), (2, 16, some 0), (3, 1, some 4), (4, 64, some 5), (5, 1024, some 3), (6, 64, some 1), (7, 64, some 5), (0, 192, some 2), (0, 512, some 2), (0, 12, some 0), (0, 32, some 0), (0, 3072, some 4), (0, 2, some 4)], by decide +kernel⟩

/-- Three sectors turned by 120 degrees, each with two walkers and one pinned particle; nine helpers leave.
Straight table, `twoView 5` answered `2` and `threeView 4` answered `3`. -/
def eaSectors : Ref := ⟨18, simCert ![(2, -5), (2, 2), (-5, 2), (-2, -1), (2, -2), (-1, 2), (0, -4), (3, 0), (-4, 3), (3, -6), (2, 3), (-6, 2), (-3, -1), (3, -3), (-1, 3), (-1, -4), (4, -1), (-4, 4)] [.lk 0 1024 (some 2), .lk 1 4 (some 4), .lk 2 64 (some 0), .lk 3 64 (some 0), .lk 4 1024 (some 2), .lk 5 4 (some 4), .lk 6 64 (some 0), .lk 7 1024 (some 2), .lk 8 4 (some 4), .lk 9 16 (some 5), .lk 10 256 (some 1), .lk 11 1 (some 3), .lk 12 1 (some 3), .lk 13 16 (some 5), .lk 14 256 (some 1), .lk 15 1 (some 3), .lk 16 16 (some 5), .lk 17 256 (some 1), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 12, .mv 13, .mv 14, .mv 15, .mv 16, .mv 17, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 9, .junk 10, .junk 11, .junk 12, .junk 13, .junk 14, .junk 15, .junk 16, .junk 17, .mv 9, .mv 10, .mv 11, .mv 12, .mv 13, .mv 14, .mv 15, .mv 16, .mv 17, .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .lk 0 192 (some 2), .lk 1 3072 (some 4), .lk 2 12 (some 0), .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .mv 6, .mv 7, .mv 8, .mv 0, .mv 1, .mv 2, .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .lk 0 512 (some 1), .lk 1 2 (some 3), .lk 2 32 (some 5), .mv 0, .mv 1, .mv 2, .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .lk 0 16 (some 5), .lk 1 256 (some 1), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 4 (some 4), .lk 5 64 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1024 (some 2), .lk 3 16 (some 5), .lk 4 256 (some 1), .lk 5 1 (some 3), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 192 (some 2), .lk 1 3072 (some 4), .lk 2 12 (some 0)] 69 (0, 0) [(0, 1024, some 2), (1, 4, some 4), (2, 64, some 0), (3, 64, some 0), (4, 1024, some 2), (5, 4, some 4), (6, 64, some 0), (7, 1024, some 2), (8, 4, some 4), (9, 16, some 5), (10, 256, some 1), (11, 1, some 3), (12, 1, some 3), (13, 16, some 5), (14, 256, some 1), (15, 1, some 3), (16, 16, some 5), (17, 256, some 1), (0, 192, some 2), (1, 3072, some 4), (2, 12, some 0), (0, 512, some 1), (1, 2, some 3), (2, 32, some 5), (0, 16, some 5), (1, 256, some 1), (2, 1, some 3), (3, 1024, some 2), (4, 4, some 4), (5, 64, some 0), (0, 4, some 4), (1, 64, some 0), (2, 1024, some 2), (3, 16, some 5), (4, 256, some 1), (5, 1, some 3)], by decide +kernel⟩

/-- The certificates of this file. -/
def eaBank : List Ref := [eaAhead0, eaAhead1, eaAhead3, eaAhead5, eaMeetTwo, eaMeetFour, eaRoundTwo, eaRoundFour, eaSectors]

theorem eaBank_small : ∀ r ∈ eaBank, r.n ≤ 18 := by decide

/-- The certificates with at most twelve particles. -/
def eaBank12 : List Ref := eaBank.take 8

theorem eaBank12_small : ∀ r ∈ eaBank12, r.n ≤ 12 := by decide

/-! ## The alternating table in a frame -/

/-- In the frame `σ` the program follows the alternating table `e + 2` for even `e`, `e + 3` for odd
`e`. -/
def EaTable (P : Program) (σ : LocalOrientation) : Prop :=
  ∀ e, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal (norm e))

/-- Some frame turns an alternating table into the table of `EaTable`. -/
theorem ea_frame : ∀ t c : ZMod 6, (t = 2 ∨ t = 4) → ∃ (r : ZMod 6) (f : Bool), ∀ e,
    LocalOrientation.toGlobal ⟨r, f⟩ (norm e) =
      LocalOrientation.toGlobal ⟨r, f⟩ e + alt t c (LocalOrientation.toGlobal ⟨r, f⟩ e) := by
  decide +kernel

/-- The alternating table, as known answers. -/
def eaTurn : Known := [(obs 1 0, some 2), (obs 1 1, some 4), (obs 1 2, some 4), (obs 1 3, some 0),
  (obs 1 4, some 0), (obs 1 5, some 2)]

theorem ea_turn_fact {P : Program} {σ : LocalOrientation} (h1 : EaTable P σ) :
    ∀ y ∈ eaTurn, Fact P σ y := by
  intro y hy
  simp only [eaTurn, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (fact_iff (by decide)).2 (h1 0)
  · exact (fact_iff (by decide)).2 (h1 1)
  · exact (fact_iff (by decide)).2 (h1 2)
  · exact (fact_iff (by decide)).2 (h1 3)
  · exact (fact_iff (by decide)).2 (h1 4)
  · exact (fact_iff (by decide)).2 (h1 5)

/-- One more known answer. -/
theorem ea_cons {P : Program} {σ : LocalOrientation} {l : Known} {s : Fin 4} {e m : ZMod 6}
    (hs : s ≠ 0) (h : P (singleView s (σ.toGlobal e)) = .expand (σ.toGlobal m))
    (hl : ∀ y ∈ l, Fact P σ y) : ∀ y ∈ (obs s e, some m) :: l, Fact P σ y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff hs).2 h
  · exact hl y hy

/-- Every direction is the image of a local direction in the frame `σ`. -/
theorem ea_local (σ : LocalOrientation) : ∀ g : ZMod 6, ∃ m, g = σ.toGlobal m :=
  fun g => ⟨(inv σ).toGlobal g, (inv_right σ g).symm⟩

/-- **Two answers next to a neighbour that is expanded away** (any program): let `P` scatter all admitted
starts of at most 12 particles and follow the alternating table in the frame `σ`. For `e = 0, 2, 4` in
this frame it answers `e + 2` or `e + 4` on `twoView e`. -/
theorem ea_two_cases (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    {σ : LocalOrientation} (h1 : EaTable P σ) (e : ZMod 6) (he : e = 0 ∨ e = 2 ∨ e = 4) :
    P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 2)) ∨
      P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 4)) := by
  have kill : ∀ m, P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal m) →
      ∀ t : Tree1, t.ok eaBank12 false ((obs 2 e, some m) :: eaTurn) = true → False :=
    fun m hm t ht => Tree1.sound eaBank12_small (by decide) (fun x => by cases x) h t _ ht
      (ea_cons (by decide) hm (ea_turn_fact h1))
  cases hP : P (twoView (σ.toGlobal e)) with
  | stay => exact absurd hP (no_twoView_stay P h _)
  | expand g =>
    obtain ⟨m, rfl⟩ := ea_local σ g
    have hm : ∀ e m : ZMod 6, m = e ∨ m = e + 1 ∨ m = e + 2 ∨ m = e + 3 ∨ m = e + 4 ∨ m = e + 5 := by
      decide
    rcases hm e m with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      rcases he with rfl | rfl | rfl
      · exact kill _ hP (.leaf 0 [4, 0, 9, 2, 7, 11, 7, 9, 0, 11, 4, 2]) (by decide +kernel)
      · exact kill _ hP (.leaf 0 [2, 4, 11, 0, 9, 7, 9, 11, 4, 7, 2, 0]) (by decide +kernel)
      · exact kill _ hP (.leaf 0 [0, 2, 7, 4, 11, 9, 11, 7, 2, 9, 0, 4]) (by decide +kernel)
    · exfalso
      rcases he with rfl | rfl | rfl
      · exact kill _ hP (.leaf 1 [4, 0, 9, 2, 7, 11, 1, 3, 6, 5, 10, 8]) (by decide +kernel)
      · exact kill _ hP (.leaf 1 [2, 4, 11, 0, 9, 7, 5, 1, 8, 3, 6, 10]) (by decide +kernel)
      · exact kill _ hP (.leaf 1 [0, 2, 7, 4, 11, 9, 3, 5, 10, 1, 8, 6]) (by decide +kernel)
    · exact Or.inl rfl
    · exfalso
      rcases he with rfl | rfl | rfl
      · exact kill _ hP (.leaf 2 [1, 3, 6, 5, 10, 8, 7, 9, 0, 11, 4, 2]) (by decide +kernel)
      · exact kill _ hP (.leaf 2 [5, 1, 8, 3, 6, 10, 9, 11, 4, 7, 2, 0]) (by decide +kernel)
      · exact kill _ hP (.leaf 2 [3, 5, 10, 1, 8, 6, 11, 7, 2, 9, 0, 4]) (by decide +kernel)
    · exact Or.inr rfl
    · exfalso
      rcases he with rfl | rfl | rfl
      · exact kill _ hP (.leaf 3 [7, 9, 0, 11, 4, 2, 7, 9, 0, 11, 4, 2]) (by decide +kernel)
      · exact kill _ hP (.leaf 3 [9, 11, 4, 7, 2, 0, 9, 11, 4, 7, 2, 0]) (by decide +kernel)
      · exact kill _ hP (.leaf 3 [11, 7, 2, 9, 0, 4, 11, 7, 2, 9, 0, 4]) (by decide +kernel)

/-- **The next answer** (any program): let `P` scatter all admitted starts of at most 12 particles and
follow the alternating table in the frame `σ`, and let `e = 0, 2, 4` in this frame. If `P` answers `e + 2`
on `twoView e`, it does not answer `e + 4` on `threeView (e + 5)`. If it answers `e + 4` on `twoView e`, it
does not answer `e + 2` on `threeView (e + 1)`. -/
theorem ea_two_three (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    {σ : LocalOrientation} (h1 : EaTable P σ) (e : ZMod 6) (he : e = 0 ∨ e = 2 ∨ e = 4) :
    (P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 2)) →
      P (threeView (σ.toGlobal (e + 5))) ≠ .expand (σ.toGlobal (e + 4))) ∧
    (P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 4)) →
      P (threeView (σ.toGlobal (e + 1))) ≠ .expand (σ.toGlobal (e + 2))) := by
  have kill : ∀ m d k, P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal m) →
      P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal k) → ∀ t : Tree1,
      t.ok eaBank12 false ((obs 3 d, some k) :: (obs 2 e, some m) :: eaTurn) = true → False :=
    fun m d k hm hk t ht => Tree1.sound eaBank12_small (by decide) (fun x => by cases x) h t _ ht
      (ea_cons (by decide) hk (ea_cons (by decide) hm (ea_turn_fact h1)))
  constructor
  · intro a b
    rcases he with rfl | rfl | rfl
    · exact kill _ _ _ a b (.leaf 4 [2, 11, 10, 3, 2, 11]) (by decide +kernel)
    · exact kill _ _ _ a b (.leaf 4 [0, 7, 6, 1, 0, 7]) (by decide +kernel)
    · exact kill _ _ _ a b (.leaf 4 [4, 9, 8, 5, 4, 9]) (by decide +kernel)
  · intro a b
    rcases he with rfl | rfl | rfl
    · exact kill _ _ _ a b (.leaf 5 [2, 11, 10, 3, 3, 10]) (by decide +kernel)
    · exact kill _ _ _ a b (.leaf 5 [0, 7, 6, 1, 1, 6]) (by decide +kernel)
    · exact kill _ _ _ a b (.leaf 5 [4, 9, 8, 5, 5, 8]) (by decide +kernel)

/-- In a frame, `threeView_sideways` reads the same. -/
theorem ea_sideways (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (d : ZMod 6) :
    P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal (d + 1)) ∨
      P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal (d + 5)) := by
  have c : ∀ (r : ZMod 6) (f : Bool) (d : ZMod 6),
      (LocalOrientation.toGlobal ⟨r, f⟩ d + 1 = LocalOrientation.toGlobal ⟨r, f⟩ (d + 1) ∧
        LocalOrientation.toGlobal ⟨r, f⟩ d + 5 = LocalOrientation.toGlobal ⟨r, f⟩ (d + 5)) ∨
      (LocalOrientation.toGlobal ⟨r, f⟩ d + 1 = LocalOrientation.toGlobal ⟨r, f⟩ (d + 5) ∧
        LocalOrientation.toGlobal ⟨r, f⟩ d + 5 = LocalOrientation.toGlobal ⟨r, f⟩ (d + 1)) := by
    decide +kernel
  obtain ⟨r, f⟩ := σ
  have k := threeView_sideways P h (LocalOrientation.toGlobal ⟨r, f⟩ d)
  rcases c r f d with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at k
  · exact k
  · exact k.symm

/-- No program that scatters all admitted starts of at most 18 particles follows the alternating table
in a frame. -/
theorem ea_no_table (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (σ : LocalOrientation) : ¬ EaTable P σ := by
  intro h1
  have h12 : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (by omega)
  have c : ∀ e : ZMod 6, e + 5 + 5 = e + 4 ∧ e + 1 + 1 = e + 2 := by decide
  -- the answer on `twoView e` fixes an answer on `threeView`
  have up : ∀ e : ZMod 6, (e = 0 ∨ e = 2 ∨ e = 4) →
      P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 2)) →
      P (threeView (σ.toGlobal (e + 5))) = .expand (σ.toGlobal (e + 5 + 1)) := by
    intro e he a
    refine (ea_sideways P h σ (e + 5)).resolve_right fun b => (ea_two_three P h12 h1 e he).1 a ?_
    rw [b, (c e).1]
  have down : ∀ e : ZMod 6, (e = 0 ∨ e = 2 ∨ e = 4) →
      P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 4)) →
      P (threeView (σ.toGlobal (e + 1))) = .expand (σ.toGlobal (e + 1 + 5)) := by
    intro e he a
    refine (ea_sideways P h σ (e + 1)).resolve_left fun b => (ea_two_three P h12 h1 e he).2 a ?_
    rw [b, (c e).2]
  -- `e + 4` at `e` and `e' + 2` at `e' = e + 2` contradict each other
  have clash : ∀ d m k : ZMod 6, m ≠ k → P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal m) →
      P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal k) → False := by
    intro d m k hmk a b
    rw [a] at b
    injection b with b
    apply hmk
    rw [← inv_left σ m, ← inv_left σ k, b]
  have o0 : (0 : ZMod 6) = 0 ∨ (0 : ZMod 6) = 2 ∨ (0 : ZMod 6) = 4 := Or.inl rfl
  have o2 : (2 : ZMod 6) = 0 ∨ (2 : ZMod 6) = 2 ∨ (2 : ZMod 6) = 4 := Or.inr (Or.inl rfl)
  have o4 : (4 : ZMod 6) = 0 ∨ (4 : ZMod 6) = 2 ∨ (4 : ZMod 6) = 4 := Or.inr (Or.inr rfl)
  have kill : ∀ l : Known, (∀ y ∈ l, Fact P σ y) → ∀ t : Tree1, t.ok eaBank12 false l = true → False :=
    fun l hl t ht => Tree1.sound eaBank12_small (by decide) (fun x => by cases x) h12 t _ ht hl
  have ht := ea_turn_fact h1
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have n3 : (3 : Fin 4) ≠ 0 := by decide
  rcases ea_two_cases P h12 h1 0 o0 with a0 | a0 <;> rcases ea_two_cases P h12 h1 2 o2 with a2 | a2 <;>
    rcases ea_two_cases P h12 h1 4 o4 with a4 | a4
  · exact kill _ (ea_cons n2 a0 (ea_cons n2 a2 (ea_cons n2 a4 (ea_cons n3 (up 0 o0 a0)
      (ea_cons n3 (up 2 o2 a2) (ea_cons n3 (up 4 o4 a4) ht)))))) (.leaf 6 [0, 6, 6, 6, 1, 1, 1, 0]) (by decide +kernel)
  · exact clash 5 _ _ (by decide) (up 0 o0 a0) (down 4 o4 a4)
  · exact clash 3 _ _ (by decide) (up 4 o4 a4) (down 2 o2 a2)
  · exact clash 5 _ _ (by decide) (up 0 o0 a0) (down 4 o4 a4)
  · exact clash 1 _ _ (by decide) (up 2 o2 a2) (down 0 o0 a0)
  · exact clash 1 _ _ (by decide) (up 2 o2 a2) (down 0 o0 a0)
  · exact clash 3 _ _ (by decide) (up 4 o4 a4) (down 2 o2 a2)
  · exact kill _ (ea_cons n2 a0 (ea_cons n2 a2 (ea_cons n2 a4 (ea_cons n3 (down 0 o0 a0)
      (ea_cons n3 (down 2 o2 a2) (ea_cons n3 (down 4 o4 a4) ht)))))) (.leaf 7 [0, 0, 6, 6, 1, 7, 7, 1]) (by decide +kernel)

/-- **No alternating table next to one contracted neighbour** (any program): a program that scatters all
admitted starts of at most 18 particles follows none of the four alternating tables. -/
theorem ea_no_alternating (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w) :
    ¬ ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + alt t c e) := by
  rintro ⟨t, c, ht, h1⟩
  obtain ⟨r, f, hr⟩ := ea_frame t c ht
  exact ea_no_table P h ⟨r, f⟩ fun e => by rw [h1, hr]

/-! ## The straight table -/

/-- In no frame does a program with the straight table answer `4` on `threeView 5` and `3` on
`twoView 0`. -/
theorem ea_sector_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (σ : LocalOrientation) :
    ¬ (P (threeView (σ.toGlobal 5)) = .expand (σ.toGlobal 4) ∧
      P (twoView (σ.toGlobal 0)) = .expand (σ.toGlobal 3)) := by
  rintro ⟨a, b⟩
  exact Tree1.sound eaBank_small (by decide) (fun x => by cases x) h (o := false) (.leaf 8 [4, 0, 2, 2, 4, 0, 5, 1, 3, 5, 1, 3, 5, 1, 3, 5, 1, 3])
    ((obs 3 5, some 4) :: (obs 2 0, some 3) :: esLine) (by decide +kernel)
    (ea_cons (by decide) a (ea_cons (by decide) b (es_line_fact h1 σ)))

/-- **No straight table next to one contracted neighbour** (any program): a program that scatters all
admitted starts of at most 18 particles does not answer `e + 3` on every `oneView e`. Its other answers,
also those on `threeView` on different sides, are arbitrary. -/
theorem ea_no_straight (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w) :
    ¬ ∀ e, P (oneView e) = .expand (e + 3) := by
  intro h1
  have h12 : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (by omega)
  rcases threeView_sideways P h 0 with a | a
  · rcases es_straight_twoView P h12 h1 5 with b | b
    · exact (es_straight_toward P h12 h1 5 b).1 a
    · exact ea_sector_frame P h h1 ⟨5, true⟩ ⟨a, b⟩
  · rcases es_straight_twoView P h12 h1 1 with b | b
    · exact (es_straight_toward P h12 h1 1 b).2 a
    · exact ea_sector_frame P h h1 ⟨1, false⟩ ⟨a, b⟩

/-! ## The row -/

/-- **No program scatters every start under event-driven activation**: for every program some admitted
start of at most 18 contracted particles is not solved. -/
theorem ea_no_solver (P : Program) :
    ∃ w, model_event_driven.admits P w ∧ w.n ≤ 18 ∧ ¬ model_event_driven.Solves P w := by
  by_contra hno
  have h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w :=
    fun w hw hn => by_contra fun hs => hno ⟨w, hw, hn, hs⟩
  rcases es_oneView_tables P (fun w hw hn => h w hw (by omega)) with h1 | h1
  · exact ea_no_straight P h h1
  · exact ea_no_alternating P h h1

/-- **The row is false over the model**: no program scatters all admitted starts, so the claim of
[Navarra2025Scattering] (Corollary 2, PDF p. 7) does not hold over `model_event_driven`. -/
theorem ea_row_false :
    ¬ Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model := by
  rintro ⟨P, C, _, _, _, _, hs⟩
  obtain ⟨w, hw, _, hn⟩ := ea_no_solver P
  exact hn (hs w ((Covers_finite _ C P w).2 hw))

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenAlternating
