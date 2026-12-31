module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenTables

@[expose] public section

/-!
# Scattering under event-driven activation: sideways answers on the same side

This file continues `Rows/EventDrivenTables.lean` over `model_event_driven` (scheduler
`Silbot.EDAtOnce`). The row `obligation_Navarra2025Scattering_event_driven_0` of
[Navarra2025Scattering] (Theorem 6, Corollary 2, PDF p. 7) asks for one program that scatters every
contracted start. **The row is refuted, in `EventDrivenAlternating` (by name only; not imported here): `ea_row_false` shows `obligation_Navarra2025Scattering_event_driven_0` is false over `model_event_driven`, and `ea_no_solver` shows every program fails on a contracted start of at most 18 particles.** The file removes two whole families
of the programs that `one_neighbour_answers` leaves. The results hold for every program; no symmetry of
the program is assumed. "Solves up to `N`" is the hypothesis that `P` scatters every admitted start
with at most `N` particles.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7): the row | `Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model` | | REFUTED (in `EventDrivenAlternating`, by name only; not proved in this file) |
| no statement of the source: `oneView` is not answered `e + 2` for all `e`, nor `e + 4` for all `e` | `es_no_uniform_turn` | `P` solves up to 12 | PROVED |
| no statement of the source: `oneView` is answered `e + 3` for all `e`, or by one of the 4 alternating tables | `es_oneView_tables` | `P` solves up to 12 | PROVED |
| no statement of the source: `twoView e` is answered `e` or `e + 3`; in particular `P` does not stay | `es_straight_twoView` | `P` solves up to 12; `oneView e` answered `e + 3` for all `e` | PROVED |
| no statement of the source: `twoView e` answered `e` excludes `threeView (e + 1)` answered `e + 2` and `threeView (e + 5)` answered `e + 4` | `es_straight_toward` | the same | PROVED |
| no statement of the source: the `threeView` answers are not all `d + 1` and not all `d + 5` | `es_no_straight_same_side` | the same | PROVED |
| no statement of the source: if the `threeView` answers are all `d + 1` or all `d + 5`, then `oneView` is answered by an alternating table | `es_same_side_alternating` | `P` solves up to 12 | PROVED |

**The mechanism: holding an old decision.** A contracted particle that has looked may keep its decision
for as long as the adversary likes (§2, PDF p. 2: a Move may be delayed). While it does, it is a
contracted neighbour for the others. In `esRing` twelve particles stand in six adjacent pairs and all
hold a decision. One particle of each pair steps out, sees one contracted holder, and steps back; then
the other six do the same. The other certificates combine holders, walkers and pinned particles. Each
run is a finite certificate, checked by the kernel (`Cert.Ok`), and `Cert.defeats` turns it into an
admitted run of `EDAtOnce` that is never scattered.

**What is a computation.** Most loops were found by a search outside Lean (about 26 CPU-minutes, all
attempts included); nothing in this file rests on that search.

**Not covered by this file.** The row itself is refuted in `EventDrivenAlternating` (by name only),
not in this file. The remaining bullets list what this file's restrictions do not rule out.
* The four alternating tables of `oneView` (`e + 3` on one parity class, `e + 2` or `e + 4` on the
  other), also when all `threeView` answers are on the same side.
* The straight table `e + 3` when the `threeView` answers are on different sides.
* Whether a program with an alternating table can stay on `twoView` is settled in
  `Rows/EventDrivenTwoViewStay.lean` (`no_twoView_stay`), not here.
* Views with two or more neighbours: no certificate here uses one.
* Connected starts only: the starts used here are contracted, but not connected; connected starts
  only stay open for general programs.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenSideways

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater (act)
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTables (alt oneView_tables)

/-! ## Certificates -/

/-- The holding ring: six adjacent pairs; in turn, one half steps out and back while the other half
holds its decision. Uses `oneView` only: `e + 2` for unreflected and `e + 4` for reflected frames. -/
def esRing : Ref := ⟨12, simCert ![(-3, 2), (-2, -1), (1, -3), (3, -2), (2, 1), (-1, 3), (-3, 1), (-1, -2), (2, -3), (3, -1), (1, 2), (-2, 3)] [.lk 0 256 (some 0), .lk 1 1024 (some 1), .lk 2 1 (some 2), .lk 3 4 (some 3), .lk 4 16 (some 4), .lk 5 64 (some 5), .lk 6 4 (some 5), .lk 7 16 (some 0), .lk 8 64 (some 1), .lk 9 256 (some 2), .lk 10 1024 (some 3), .lk 11 1 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 3), .lk 1 16 (some 4), .lk 2 64 (some 5), .lk 3 256 (some 0), .lk 4 1024 (some 1), .lk 5 1 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 256 (some 0), .lk 1 1024 (some 1), .lk 2 1 (some 2), .lk 3 4 (some 3), .lk 4 16 (some 4), .lk 5 64 (some 5), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 256 (some 2), .lk 7 1024 (some 3), .lk 8 1 (some 4), .lk 9 4 (some 5), .lk 10 16 (some 0), .lk 11 64 (some 1), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 4 (some 5), .lk 7 16 (some 0), .lk 8 64 (some 1), .lk 9 256 (some 2), .lk 10 1024 (some 3), .lk 11 1 (some 4)] 12 (0, 0) [(0, 256, some 0), (1, 1024, some 1), (2, 1, some 2), (3, 4, some 3), (4, 16, some 4), (5, 64, some 5), (6, 4, some 5), (7, 16, some 0), (8, 64, some 1), (9, 256, some 2), (10, 1024, some 3), (11, 1, some 4), (0, 4, some 3), (1, 16, some 4), (2, 64, some 5), (3, 256, some 0), (4, 1024, some 1), (5, 1, some 2), (6, 256, some 2), (7, 1024, some 3), (8, 1, some 4), (9, 4, some 5), (10, 16, some 0), (11, 64, some 1)], by decide +kernel⟩

/-- Six walkers and six holders. A holder looks only when its walker is expanded away from it, answers stay on
`twoView 0`, and holds that decision until the next visit. Straight table of `oneView`. -/
def esStay : Ref := ⟨12, simCert ![(-2, 4), (-1, -2), (4, -2), (4, -1), (-2, -1), (-1, 4), (-2, 1), (2, -2), (1, -2), (1, 2), (-2, 2), (2, 1)] [.lk 0 1 (some 3), .lk 1 16 (some 5), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 64 (some 0), .lk 6 4 (some 4), .lk 7 64 (some 0), .lk 8 1 (some 3), .lk 9 1024 (some 2), .lk 10 256 (some 1), .lk 11 16 (some 5), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 256 (some 1), .lk 7 1 (some 3), .lk 8 64 (some 0), .lk 9 16 (some 5), .lk 10 4 (some 4), .lk 11 1024 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 2048 none, .lk 1 8 none, .lk 2 32 none, .lk 3 128 none, .lk 4 2 none, .lk 5 512 none, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 4 (some 4), .lk 7 64 (some 0), .lk 8 1 (some 3), .lk 9 1024 (some 2), .lk 10 256 (some 1), .lk 11 16 (some 5), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 64 (some 0), .lk 7 1024 (some 2), .lk 8 256 (some 1), .lk 9 4 (some 4), .lk 10 16 (some 5), .lk 11 1 (some 3), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 2048 none, .lk 1 8 none, .lk 2 32 none, .lk 3 128 none, .lk 4 2 none, .lk 5 512 none, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 1024 (some 2), .lk 7 4 (some 4), .lk 8 16 (some 5), .lk 9 64 (some 0), .lk 10 1 (some 3), .lk 11 256 (some 1), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 4 (some 4), .lk 7 64 (some 0), .lk 8 1 (some 3), .lk 9 1024 (some 2), .lk 10 256 (some 1), .lk 11 16 (some 5)] 84 (0, 0) [(0, 1, some 3), (1, 16, some 5), (2, 4, some 4), (3, 256, some 1), (4, 1024, some 2), (5, 64, some 0), (6, 4, some 4), (7, 64, some 0), (8, 1, some 3), (9, 1024, some 2), (10, 256, some 1), (11, 16, some 5), (6, 256, some 1), (7, 1, some 3), (8, 64, some 0), (9, 16, some 5), (10, 4, some 4), (11, 1024, some 2), (0, 2048, none), (1, 8, none), (2, 32, none), (3, 128, none), (4, 2, none), (5, 512, none), (6, 64, some 0), (7, 1024, some 2), (8, 256, some 1), (9, 4, some 4), (10, 16, some 5), (11, 1, some 3), (6, 1024, some 2), (7, 4, some 4), (8, 16, some 5), (9, 64, some 0), (10, 1, some 3), (11, 256, some 1)], by decide +kernel⟩

/-- Two rings of six. Straight table, `twoView 0` answered `0`, `threeView 1` answered `2`. -/
def esToward : Ref := ⟨12, simCert ![(-3, 1), (-1, -2), (2, -3), (3, -1), (1, 2), (-2, 3), (-3, 2), (-2, -1), (1, -3), (3, -2), (2, 1), (-1, 3)] [.lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 64 (some 0), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 1 (some 3), .lk 6 256 (some 1), .lk 7 1024 (some 2), .lk 8 1 (some 3), .lk 9 4 (some 4), .lk 10 16 (some 5), .lk 11 64 (some 0), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 3 (some 1), .lk 7 12 (some 2), .lk 8 48 (some 3), .lk 9 192 (some 4), .lk 10 768 (some 5), .lk 11 3072 (some 0), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 2048 (some 5), .lk 7 2 (some 0), .lk 8 8 (some 1), .lk 9 32 (some 2), .lk 10 128 (some 3), .lk 11 512 (some 4), .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 16 (some 5), .lk 1 64 (some 0), .lk 2 256 (some 1), .lk 3 1024 (some 2), .lk 4 1 (some 3), .lk 5 4 (some 4), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1024 (some 2), .lk 1 1 (some 3), .lk 2 4 (some 4), .lk 3 16 (some 5), .lk 4 64 (some 0), .lk 5 256 (some 1), .lk 6 1 (some 3), .lk 7 4 (some 4), .lk 8 16 (some 5), .lk 9 64 (some 0), .lk 10 256 (some 1), .lk 11 1024 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 12 (some 0), .lk 1 48 (some 1), .lk 2 192 (some 2), .lk 3 768 (some 3), .lk 4 3072 (some 4), .lk 5 3 (some 5), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 32 (some 2), .lk 1 128 (some 3), .lk 2 512 (some 4), .lk 3 2048 (some 5), .lk 4 2 (some 0), .lk 5 8 (some 1), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 256 (some 1), .lk 1 1024 (some 2), .lk 2 1 (some 3), .lk 3 4 (some 4), .lk 4 16 (some 5), .lk 5 64 (some 0), .lk 6 1 (some 3), .lk 7 4 (some 4), .lk 8 16 (some 5), .lk 9 64 (some 0), .lk 10 256 (some 1), .lk 11 1024 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 64 (some 0), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 1 (some 3), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 6 2048 (some 5), .lk 7 2 (some 0), .lk 8 8 (some 1), .lk 9 32 (some 2), .lk 10 128 (some 3), .lk 11 512 (some 4), .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 64 (some 0), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 1 (some 3), .lk 6 256 (some 1), .lk 7 1024 (some 2), .lk 8 1 (some 3), .lk 9 4 (some 4), .lk 10 16 (some 5), .lk 11 64 (some 0)] 12 (0, 0) [(0, 4, some 4), (1, 16, some 5), (2, 64, some 0), (3, 256, some 1), (4, 1024, some 2), (5, 1, some 3), (6, 256, some 1), (7, 1024, some 2), (8, 1, some 3), (9, 4, some 4), (10, 16, some 5), (11, 64, some 0), (6, 3, some 1), (7, 12, some 2), (8, 48, some 3), (9, 192, some 4), (10, 768, some 5), (11, 3072, some 0), (6, 2048, some 5), (7, 2, some 0), (8, 8, some 1), (9, 32, some 2), (10, 128, some 3), (11, 512, some 4), (0, 16, some 5), (1, 64, some 0), (2, 256, some 1), (3, 1024, some 2), (4, 1, some 3), (5, 4, some 4), (0, 1024, some 2), (1, 1, some 3), (2, 4, some 4), (3, 16, some 5), (4, 64, some 0), (5, 256, some 1), (6, 1, some 3), (7, 4, some 4), (8, 16, some 5), (9, 64, some 0), (10, 256, some 1), (11, 1024, some 2), (0, 12, some 0), (1, 48, some 1), (2, 192, some 2), (3, 768, some 3), (4, 3072, some 4), (5, 3, some 5), (0, 32, some 2), (1, 128, some 3), (2, 512, some 4), (3, 2048, some 5), (4, 2, some 0), (5, 8, some 1), (0, 256, some 1), (1, 1024, some 2), (2, 1, some 3), (3, 4, some 4), (4, 16, some 5), (5, 64, some 0)], by decide +kernel⟩

/-- Two rings of six. Straight table and `twoView 0` answered `1`. -/
def esPlusOne : Ref := ⟨12, simCert ![(3, -3), (3, 0), (0, 3), (-3, 3), (-3, 0), (0, -3), (-3, 2), (-2, -1), (1, -3), (3, -2), (2, 1), (-1, 3)] [.lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 64 (some 0), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 1 (some 3), .lk 6 4 (some 4), .lk 7 16 (some 5), .lk 8 64 (some 0), .lk 9 256 (some 1), .lk 10 1024 (some 2), .lk 11 1 (some 3), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .lk 6 256 (some 1), .lk 7 1024 (some 2), .lk 8 1 (some 3), .lk 9 4 (some 4), .lk 10 16 (some 5), .lk 11 64 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 32 (some 1), .lk 1 128 (some 2), .lk 2 512 (some 3), .lk 3 2048 (some 4), .lk 4 2 (some 5), .lk 5 8 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 64 (some 0), .lk 3 256 (some 1), .lk 4 1024 (some 2), .lk 5 1 (some 3), .lk 6 4 (some 4), .lk 7 16 (some 5), .lk 8 64 (some 0), .lk 9 256 (some 1), .lk 10 1024 (some 2), .lk 11 1 (some 3)] 12 (0, 0) [(0, 4, some 4), (1, 16, some 5), (2, 64, some 0), (3, 256, some 1), (4, 1024, some 2), (5, 1, some 3), (6, 4, some 4), (7, 16, some 5), (8, 64, some 0), (9, 256, some 1), (10, 1024, some 2), (11, 1, some 3), (6, 256, some 1), (7, 1024, some 2), (8, 1, some 3), (9, 4, some 4), (10, 16, some 5), (11, 64, some 0), (0, 32, some 1), (1, 128, some 2), (2, 512, some 3), (3, 2048, some 4), (4, 2, some 5), (5, 8, some 0)], by decide +kernel⟩

/-- Six particles that go on for ever and three that leave. Straight table and `twoView 0` answered `2`. -/
def esPlusTwo : Ref := ⟨9, simCert ![(2, -1), (0, 2), (-1, 0), (-2, 2), (1, -2), (2, 1), (-3, 2), (2, -3), (2, 2)] [.lk 3 64 (some 0), .lk 4 1024 (some 2), .lk 5 4 (some 4), .lk 6 1 (some 3), .lk 7 16 (some 5), .lk 8 256 (some 1), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 64 (some 0), .lk 2 1024 (some 2), .lk 3 1 (some 3), .lk 4 16 (some 5), .lk 5 256 (some 1), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 64 (some 0), .lk 4 1024 (some 2), .lk 5 4 (some 4), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .mv 0, .mv 1, .mv 2, .lk 3 2 (some 4), .lk 4 32 (some 0), .lk 5 512 (some 2), .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .lk 0 256 (some 1), .lk 1 1 (some 3), .lk 2 16 (some 5), .mv 6, .mv 7, .mv 8, .mv 0, .mv 1, .mv 2, .junk 6, .junk 7, .junk 8, .junk 0, .junk 1, .junk 2, .mv 6, .mv 7, .mv 8, .mv 3, .mv 4, .mv 5, .mv 0, .mv 1, .mv 2, .lk 0 8 (some 3), .lk 1 128 (some 5), .lk 2 2048 (some 1), .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 256 (some 1), .lk 4 1 (some 3), .lk 5 16 (some 5), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .mv 0, .mv 1, .mv 2, .lk 3 2 (some 4), .lk 4 32 (some 0), .lk 5 512 (some 2), .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .lk 0 64 (some 0), .lk 1 1024 (some 2), .lk 2 4 (some 4), .mv 0, .mv 1, .mv 2, .junk 0, .junk 1, .junk 2, .mv 3, .mv 4, .mv 5, .mv 0, .mv 1, .mv 2, .lk 0 8 (some 3), .lk 1 128 (some 5), .lk 2 2048 (some 1)] 81 (0, 0) [(3, 64, some 0), (4, 1024, some 2), (5, 4, some 4), (6, 1, some 3), (7, 16, some 5), (8, 256, some 1), (0, 4, some 4), (1, 64, some 0), (2, 1024, some 2), (3, 1, some 3), (4, 16, some 5), (5, 256, some 1), (3, 2, some 4), (4, 32, some 0), (5, 512, some 2), (0, 256, some 1), (1, 1, some 3), (2, 16, some 5), (0, 8, some 3), (1, 128, some 5), (2, 2048, some 1), (3, 256, some 1), (4, 1, some 3), (5, 16, some 5), (0, 64, some 0), (1, 1024, some 2), (2, 4, some 4)], by decide +kernel⟩

/-- Three walkers go round a hexagon among three pinned particles; six further particles leave. Straight
table, `twoView` answered `e + 3` and `threeView (e + 1)` answered `e + 2`, for `e = 0, 2, 4`. -/
def esOpposite : Ref := ⟨12, simCert ![(-1, -1), (2, -1), (-1, 2), (1, -2), (1, 1), (-2, 1), (-2, -1), (3, -2), (-1, 3), (2, -3), (1, 2), (-3, 1)] [.lk 0 64 (some 0), .lk 1 1024 (some 2), .lk 2 4 (some 4), .lk 3 1024 (some 2), .lk 4 4 (some 4), .lk 5 64 (some 0), .lk 6 1 (some 3), .lk 7 16 (some 5), .lk 8 256 (some 1), .lk 9 16 (some 5), .lk 10 256 (some 1), .lk 11 1 (some 3), .mv 0, .mv 1, .mv 2, .mv 6, .mv 7, .mv 8, .mv 3, .mv 4, .mv 5, .mv 9, .mv 10, .mv 11, .junk 6, .junk 7, .junk 8, .junk 3, .junk 4, .junk 5, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 3, .mv 4, .mv 5, .mv 9, .mv 10, .mv 11, .lk 3 192 (some 2), .lk 4 3072 (some 4), .lk 5 12 (some 0), .junk 0, .junk 1, .junk 2, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 512 (some 1), .lk 4 2 (some 3), .lk 5 32 (some 5), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 12 (some 0), .lk 4 192 (some 2), .lk 5 3072 (some 4), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 32 (some 5), .lk 4 512 (some 1), .lk 5 2 (some 3), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 3072 (some 4), .lk 4 12 (some 0), .lk 5 192 (some 2), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 2 (some 3), .lk 4 32 (some 5), .lk 5 512 (some 1), .mv 3, .mv 4, .mv 5, .junk 3, .junk 4, .junk 5, .mv 3, .mv 4, .mv 5, .lk 3 192 (some 2), .lk 4 3072 (some 4), .lk 5 12 (some 0)] 45 (0, 0) [(0, 64, some 0), (1, 1024, some 2), (2, 4, some 4), (3, 1024, some 2), (4, 4, some 4), (5, 64, some 0), (6, 1, some 3), (7, 16, some 5), (8, 256, some 1), (9, 16, some 5), (10, 256, some 1), (11, 1, some 3), (3, 192, some 2), (4, 3072, some 4), (5, 12, some 0), (3, 512, some 1), (4, 2, some 3), (5, 32, some 5), (3, 12, some 0), (4, 192, some 2), (5, 3072, some 4), (3, 32, some 5), (4, 512, some 1), (5, 2, some 3), (3, 3072, some 4), (4, 12, some 0), (5, 192, some 2), (3, 2, some 3), (4, 32, some 5), (5, 512, some 1)], by decide +kernel⟩

/-- The certificates of this file. -/
def esBank : List Ref := [esRing, esStay, esToward, esPlusOne, esPlusTwo, esOpposite]

theorem esBank_small : ∀ r ∈ esBank, r.n ≤ 12 := by decide

/-! ## The uniform turning tables -/

/-- In no frame does the program answer `e + 2` on `oneView e` for all `e`. -/
theorem es_ring_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (σ : LocalOrientation) :
    ¬ ∀ e, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 2)) := by
  intro h1
  refine Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false) (σ := σ)
    (.leaf 0 [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6])
    [(obs 1 0, some 2), (obs 1 1, some 3), (obs 1 2, some 4), (obs 1 3, some 5),
      (obs 1 4, some 0), (obs 1 5, some 1)] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (fact_iff (by decide)).2 (h1 _)

/-- **No uniform turn next to one contracted neighbour** (any program): a program that scatters all
admitted starts of at most 12 particles does not answer `e + 2` on `oneView e` for all `e`, and does
not answer `e + 4` for all `e`. Nothing is assumed about its other answers. -/
theorem es_no_uniform_turn (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w) :
    (¬ ∀ e, P (oneView e) = .expand (e + 2)) ∧ ¬ ∀ e, P (oneView e) = .expand (e + 4) := by
  have c : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨0, false⟩ (e + 2) =
      LocalOrientation.toGlobal ⟨0, false⟩ e + 2 := by decide
  have c' : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨0, true⟩ (e + 2) =
      LocalOrientation.toGlobal ⟨0, true⟩ e + 4 := by decide
  constructor
  · exact fun k => es_ring_frame P h ⟨0, false⟩ fun e => by rw [c]; exact k _
  · exact fun k => es_ring_frame P h ⟨0, true⟩ fun e => by rw [c']; exact k _

/-- **Five tables for one contracted neighbour** (any program): a program that scatters all admitted
starts of at most 12 particles goes straight on for every `oneView e`, or follows an alternating
table. -/
theorem es_oneView_tables (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w) :
    (∀ e, P (oneView e) = .expand (e + 3)) ∨
    ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + alt t c e) := by
  obtain ⟨n2, n4⟩ := es_no_uniform_turn P h
  rcases oneView_tables P (fun w hw hn => h w hw (by omega)) with ⟨t, rfl | rfl | rfl, k⟩ | k
  · exact absurd k n2
  · exact Or.inl k
  · exact absurd k n4
  · exact Or.inr k

/-! ## The straight table -/

/-- The straight table, as known answers in any frame. -/
def esLine : Known := [(obs 1 0, some 3), (obs 1 1, some 4), (obs 1 2, some 5), (obs 1 3, some 0),
  (obs 1 4, some 1), (obs 1 5, some 2)]

theorem es_line_fact {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    (σ : LocalOrientation) : ∀ y ∈ esLine, Fact P σ y := by
  have c : ∀ e : ZMod 6, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 3)) := by
    intro e
    have : σ.toGlobal (e + 3) = σ.toGlobal e + 3 := by
      rcases toGlobal_turn σ e with ⟨_, c, _⟩ | ⟨_, c, _⟩ <;> exact c
    rw [this]; exact h1 _
  intro y hy
  simp only [esLine, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (fact_iff (by decide)).2 (c _)

/-- In no frame does a program with the straight table stay on `twoView 0`, or answer `1` or `2`. -/
theorem es_two_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (σ : LocalOrientation) :
    P (twoView (σ.toGlobal 0)) ≠ .stay ∧ P (twoView (σ.toGlobal 0)) ≠ .expand (σ.toGlobal 1) ∧
      P (twoView (σ.toGlobal 0)) ≠ .expand (σ.toGlobal 2) := by
  have ext : ∀ a : Option (ZMod 6), P (twoView (σ.toGlobal 0)) = act (a.map σ.toGlobal) →
      ∀ y ∈ (obs 2 0, a) :: esLine, Fact P σ y := by
    intro a ha y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (fact_iff (by decide)).2 ha
    · exact es_line_fact h1 σ y hy
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 1 [11, 7, 2, 9, 0, 4, 9, 11, 4, 7, 2, 0]) _ (by decide +kernel) (ext none k)
  · exact Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 3 [8, 9, 10, 11, 6, 7, 5, 0, 1, 2, 3, 4]) _ (by decide +kernel) (ext (some 1) k)
  · exact Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 4 [1, 3, 5, 6, 8, 10, 0, 2, 4]) _ (by decide +kernel) (ext (some 2) k)

/-- **Straight on, then toward or straight on again** (any program): let `P` scatter all admitted starts
of at most 12 particles and answer `e + 3` on every `oneView e`. Then it answers `e` or `e + 3` on every
`twoView e`. In particular it does not stay there. -/
theorem es_straight_twoView (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (e : ZMod 6) :
    P (twoView e) = .expand e ∨ P (twoView e) = .expand (e + 3) := by
  have c : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, false⟩ 0 = e ∧
      LocalOrientation.toGlobal ⟨e, false⟩ 1 = e + 1 ∧
      LocalOrientation.toGlobal ⟨e, false⟩ 2 = e + 2 := by decide
  have c' : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, true⟩ 0 = e ∧
      LocalOrientation.toGlobal ⟨e, true⟩ 1 = e + 5 ∧
      LocalOrientation.toGlobal ⟨e, true⟩ 2 = e + 4 := by decide
  obtain ⟨n0, n1, n2⟩ := es_two_frame P h h1 ⟨e, false⟩
  obtain ⟨_, n5, n4⟩ := es_two_frame P h h1 ⟨e, true⟩
  obtain ⟨x0, x1, x2⟩ := c e
  obtain ⟨y0, y1, y2⟩ := c' e
  rw [x0] at n0
  rw [x0, x1] at n1
  rw [x0, x2] at n2
  rw [y0, y1] at n5
  rw [y0, y2] at n4
  cases hP : P (twoView e) with
  | stay => exact absurd hP n0
  | expand m =>
    have hm : ∀ e m : ZMod 6, m = e ∨ m = e + 1 ∨ m = e + 2 ∨ m = e + 3 ∨ m = e + 4 ∨ m = e + 5 := by
      decide
    rcases hm e m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hP n1
    · exact absurd hP n2
    · exact Or.inr rfl
    · exact absurd hP n4
    · exact absurd hP n5

/-- In no frame does a program with the straight table answer `0` on `twoView 0` and `2` on
`threeView 1`. -/
theorem es_toward_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (σ : LocalOrientation) :
    ¬ (P (twoView (σ.toGlobal 0)) = .expand (σ.toGlobal 0) ∧
      P (threeView (σ.toGlobal 1)) = .expand (σ.toGlobal 2)) := by
  rintro ⟨a, b⟩
  refine Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false) (σ := σ)
    (.leaf 2 [8, 9, 10, 11, 6, 7, 5, 0, 1, 2, 3, 4]) ((obs 2 0, some 0) :: (obs 3 1, some 2) :: esLine) (by decide +kernel) ?_
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff (by decide)).2 a
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff (by decide)).2 b
  · exact es_line_fact h1 σ y hy

/-- **A step toward a neighbour that is expanded away** (any program): let `P` scatter all admitted
starts of at most 12 particles and answer `e + 3` on every `oneView e`. If it answers `e` on
`twoView e`, then it does not answer `e + 2` on `threeView (e + 1)`. The second part is the mirror
image. -/
theorem es_straight_toward (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (e : ZMod 6) (h2 : P (twoView e) = .expand e) :
    P (threeView (e + 1)) ≠ .expand (e + 2) ∧ P (threeView (e + 5)) ≠ .expand (e + 4) := by
  have c : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, false⟩ 0 = e ∧
      LocalOrientation.toGlobal ⟨e, false⟩ 1 = e + 1 ∧
      LocalOrientation.toGlobal ⟨e, false⟩ 2 = e + 2 := by decide
  have c' : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, true⟩ 0 = e ∧
      LocalOrientation.toGlobal ⟨e, true⟩ 1 = e + 5 ∧
      LocalOrientation.toGlobal ⟨e, true⟩ 2 = e + 4 := by decide
  obtain ⟨x0, x1, x2⟩ := c e
  obtain ⟨y0, y1, y2⟩ := c' e
  constructor
  · intro k
    refine es_toward_frame P h h1 ⟨e, false⟩ ?_
    rw [x0, x1, x2]; exact ⟨h2, k⟩
  · intro k
    refine es_toward_frame P h h1 ⟨e, true⟩ ?_
    rw [y0, y1, y2]; exact ⟨h2, k⟩

/-- In no frame does a program with the straight table answer `e + 3` on every `twoView e` and `d + 1` on
every `threeView d`. -/
theorem es_opposite_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (σ : LocalOrientation)
    (h2 : ∀ e, P (twoView (σ.toGlobal e)) = .expand (σ.toGlobal (e + 3)))
    (h3 : ∀ d, P (threeView (σ.toGlobal d)) = .expand (σ.toGlobal (d + 1))) : False := by
  refine Tree1.sound esBank_small (by decide) (fun _ => by decide) h (o := false) (σ := σ)
    (.leaf 5 [7, 9, 11, 6, 8, 10, 0, 2, 4, 0, 2, 4])
    ([(obs 2 0, some 3), (obs 2 2, some 5), (obs 2 4, some 1), (obs 3 1, some 2), (obs 3 3, some 4),
      (obs 3 5, some 0)] ++ esLine) (by decide +kernel) ?_
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (fact_iff (by decide)).2 (h2 _)
    · exact (fact_iff (by decide)).2 (h2 _)
    · exact (fact_iff (by decide)).2 (h2 _)
    · exact (fact_iff (by decide)).2 (h3 _)
    · exact (fact_iff (by decide)).2 (h3 _)
    · exact (fact_iff (by decide)).2 (h3 _)
  · exact es_line_fact h1 σ y hy

/-- **The straight table excludes sideways answers on the same side** (any program): a program that
scatters all admitted starts of at most 12 particles and answers `e + 3` on every `oneView e` does not
answer `d + 1` on every `threeView d`, and does not answer `d + 5` on every `threeView d`. Its
answers on `twoView`, staying included, and on views with more neighbours are arbitrary. -/
theorem es_no_straight_same_side (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) :
    (¬ ∀ d, P (threeView d) = .expand (d + 1)) ∧ ¬ ∀ d, P (threeView d) = .expand (d + 5) := by
  have a1 : ∀ e : ZMod 6, e + 1 + 1 = e + 2 ∧ e + 5 + 5 = e + 4 := by decide
  have c : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨0, false⟩ (e + 3) =
      LocalOrientation.toGlobal ⟨0, false⟩ e + 3 ∧ LocalOrientation.toGlobal ⟨0, false⟩ (e + 1) =
      LocalOrientation.toGlobal ⟨0, false⟩ e + 1 := by decide
  have c' : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨0, true⟩ (e + 3) =
      LocalOrientation.toGlobal ⟨0, true⟩ e + 3 ∧ LocalOrientation.toGlobal ⟨0, true⟩ (e + 1) =
      LocalOrientation.toGlobal ⟨0, true⟩ e + 5 := by decide
  constructor
  · intro h3
    have h2 : ∀ e, P (twoView e) = .expand (e + 3) := fun e =>
      (es_straight_twoView P h h1 e).resolve_left fun k =>
        (es_straight_toward P h h1 e k).1 (by rw [h3, (a1 e).1])
    exact es_opposite_frame P h h1 ⟨0, false⟩ (fun e => by rw [(c e).1]; exact h2 _)
      (fun e => by rw [(c e).2]; exact h3 _)
  · intro h3
    have h2 : ∀ e, P (twoView e) = .expand (e + 3) := fun e =>
      (es_straight_twoView P h h1 e).resolve_left fun k =>
        (es_straight_toward P h h1 e k).2 (by rw [h3, (a1 e).2])
    exact es_opposite_frame P h h1 ⟨0, true⟩ (fun e => by rw [(c' e).1]; exact h2 _)
      (fun e => by rw [(c' e).2]; exact h3 _)

/-! ## Together -/

/-- **Sideways answers on the same side leave only the alternating tables** (any program): if `P`
scatters all admitted starts of at most 12 particles and answers `d + 1` on every `threeView d`, or
`d + 5` on every `threeView d`, then on `oneView` it goes straight on in the directions of one parity
and turns by the same `t` (`2` or `4`) in the others. -/
theorem es_same_side_alternating (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (h3 : (∀ d, P (threeView d) = .expand (d + 1)) ∨ ∀ d, P (threeView d) = .expand (d + 5)) :
    ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + alt t c e) := by
  rcases es_oneView_tables P h with h1 | k
  · obtain ⟨n1, n5⟩ := es_no_straight_same_side P h h1
    exact (h3.elim n1 n5).elim
  · exact k

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenSideways
