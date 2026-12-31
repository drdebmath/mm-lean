module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDriven

@[expose] public section

/-!
# Scattering under event-driven activation: the answers to one neighbour

This file continues `Rows/EventDriven.lean` over `model_event_driven` (scheduler
`Silbot.EDAtOnce`). The row `obligation_Navarra2025Scattering_event_driven_0` of
[Navarra2025Scattering] (Theorem 6, Corollary 2, PDF p. 7) asks for one program that scatters every
contracted start. **The row is refuted, in `EventDrivenAlternating` (by name only; not imported here): `ea_row_false` shows `obligation_Navarra2025Scattering_event_driven_0` is false over `model_event_driven`, and `ea_no_solver` shows every program fails on a contracted start of at most 18 particles.** The file reduces what such a program
may answer when it sees exactly one neighbour. The results hold for every program; no symmetry of the
program is assumed. "Solves up to `N`" is the hypothesis that `P` scatters every admitted start with at
most `N` particles; it is a consequence of the row for `P`.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7): the row | `Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model` | | REFUTED (in `EventDrivenAlternating`, by name only; not proved in this file) |
| no statement of the source: `oneView e` answered `e + 3` excludes `oneView (e + 2)` and `oneView (e + 4)` answered `e` | `no_straight_and_turn` | `P` solves up to 6 | PROVED |
| no statement of the source: `oneView` is answered by one of 7 tables: `e + k` for all `e` with `k = 2, 3, 4`, or `e + 3` on one parity class of directions and `e + t` on the other, `t = 2, 4` | `oneView_tables` | `P` solves up to 6 | PROVED |
| no statement of the source: `threeView d` is answered `d + 1` or `d + 5` | `threeView_sideways` | `P` solves up to 18 | PROVED |
| no statement of the source: no three answers `m, m + 2, m + 4` on `threeView` that turn away (the former step 2 of the open list of #6100) | `no_turn_threeView` | `P` solves up to 18 | PROVED |
| no statement of the source: after a sideways answer on `threeView d`, `twoView` does not lead back in two steps through a meeting | `no_side_meeting` | `P` solves up to 6; `oneView (d + 3)` or `oneView (d + 4)` answered `d + 1` (and the mirror image) | PROVED |
| no statement of the source: the seven `oneView` tables, sideways `threeView` answers and `no_side_return`. The additional `no_side_meeting` restriction is proved separately | `one_neighbour_answers` | `P` solves up to 18 | PROVED |

**The mechanism: meeting a mirror image.** A particle walks round a closed walk. At some nodes it
meets a contracted particle that is its own mirror image in the line half way between them. The mirror
image reads its directions in the mirrored frame, so it sees the same view, gives the mirrored answer
and comes back at the same time. If the mirror lines of all meetings have a common point, finitely many
particles are enough (2 or 6). At the other nodes the walker leaves a pinned neighbour, as in
`Rows/EventDriven.lean`. Each run is a finite certificate, checked by the kernel (`Cert.Ok`), and
`Cert.defeats` turns it into an admitted run of `EDAtOnce` that is never scattered.

**The residual is smaller.** `one_neighbour_answers` contains the conditions `turns_away` and
`no_threeView_stay_or_toward` of `Rows/EventDriven.lean`. It leaves 7 of the `3 ^ 6` tables that
`turns_away` allows for `oneView`, and 2 of the 5 answers that `no_threeView_stay_or_toward` allows for
each `threeView`. The earlier rules on `oneView` (`turns_away`, `no_mixed_oneView`,
`no_mixed_oneView_two`) leave 199 tables, counted by a script; an example that is new here is `e + 3` for
`e ≠ 0` and `e + 4` for `e = 0`.

**What is a computation.** The walks and starts were found by a small search outside Lean (about 27
CPU-minutes in all, most of it on routes that were not used); nothing in this file rests on that search.

**Not covered by this file.**
* The row itself: its refutation is in `EventDrivenAlternating` (by name only), not in this file.
* Staying on `twoView`: that case is settled in `Rows/EventDrivenTwoViewStay.lean`
  (`no_twoView_stay`), not here; `twoView` is restricted here only by `no_side_meeting` (and by
  `no_side_return` in `Rows/EventDriven.lean`).
* Relative to this file's restrictions only: one of the 7 tables on `oneView`, `d + 1` or `d + 5` on
  every `threeView`, and any answers on `twoView` that these rules, `no_pinned_walk` and
  `no_rot_equivariant_solver` allow.
* `no_side_meeting` when the meeting uses `oneView (d + 5)` answered `d + 1` (or the mirror image).
* Views with two or more neighbours.
* Connected starts only: the starts used here are contracted, but not connected; connected starts
  only stay open for general programs.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTables

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven

/-! ## Certificates -/

/-- Six particles, no pinned one: each walks to and fro between two nodes and meets a mirror image of
itself at both. Uses `oneView 1` answered `4` and `oneView 3` answered `1`. -/
def mirror6 : Ref := ⟨6, simCert ![(0, -1), (0, 2), (-1, -1), (-1, 3), (-4, 3), (-4, 2)] [.lk 0 64 (some 1), .lk 1 16 (some 4), .lk 2 1 (some 2), .lk 3 1024 (some 3), .lk 4 256 (some 0), .lk 5 4 (some 5), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 256 (some 1), .lk 2 16 (some 5), .lk 3 64 (some 0), .lk 4 1 (some 3), .lk 5 1024 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 64 (some 1), .lk 1 16 (some 4), .lk 2 1 (some 2), .lk 3 1024 (some 3), .lk 4 256 (some 0), .lk 5 4 (some 5)] 6 (0, 0) [(0, 64, some 1), (1, 16, some 4), (2, 1, some 2), (3, 1024, some 3), (4, 256, some 0), (5, 4, some 5), (0, 4, some 4), (1, 256, some 1), (2, 16, some 5), (3, 64, some 0), (4, 1, some 3), (5, 1024, some 2)], by decide +kernel⟩

/-- Six walkers on triangles; each meets a mirror image of itself at two nodes and leaves a pinned
neighbour at the third one. Uses `threeView 2` answered `0` and the alternating table of `oneView`. -/
def away2 : Ref := ⟨12, simCert ![(0, -1), (0, 2), (1, -2), (1, 2), (4, -1), (4, -2), (-2, 1), (-2, 2), (3, -4), (3, 2), (4, 1), (4, -4)] [.lk 0 1024 (some 2), .lk 1 1 (some 3), .lk 2 16 (some 5), .lk 3 64 (some 0), .lk 4 256 (some 1), .lk 5 4 (some 4), .lk 6 4 (some 5), .lk 7 256 (some 0), .lk 8 1 (some 2), .lk 9 1024 (some 3), .lk 10 16 (some 4), .lk 11 64 (some 1), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 48 (some 0), .lk 1 192 (some 5), .lk 2 3072 (some 1), .lk 3 3 (some 4), .lk 4 12 (some 3), .lk 5 768 (some 2), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 4 (some 4), .lk 1 256 (some 1), .lk 2 1 (some 3), .lk 3 1024 (some 2), .lk 4 16 (some 5), .lk 5 64 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1024 (some 2), .lk 1 1 (some 3), .lk 2 16 (some 5), .lk 3 64 (some 0), .lk 4 256 (some 1), .lk 5 4 (some 4)] 18 (0, 0) [(0, 1024, some 2), (1, 1, some 3), (2, 16, some 5), (3, 64, some 0), (4, 256, some 1), (5, 4, some 4), (6, 4, some 5), (7, 256, some 0), (8, 1, some 2), (9, 1024, some 3), (10, 16, some 4), (11, 64, some 1), (0, 48, some 0), (1, 192, some 5), (2, 3072, some 1), (3, 3, some 4), (4, 12, some 3), (5, 768, some 2), (0, 4, some 4), (1, 256, some 1), (2, 1, some 3), (3, 1024, some 2), (4, 16, some 5), (5, 64, some 0)], by decide +kernel⟩

/-- Six walkers on triangles; each meets a mirror image of itself at two nodes and leaves a pinned
neighbour at the third one. Uses `threeView 3` answered `0` and the alternating table of `oneView`. -/
def away3 : Ref := ⟨12, simCert ![(-1, 1), (1, 1), (-2, 2), (1, 2), (-1, 4), (-2, 4), (-2, 0), (3, 0), (-3, 1), (3, 1), (-2, 6), (-3, 6)] [.lk 0 16 (some 4), .lk 1 4 (some 5), .lk 2 1024 (some 3), .lk 3 256 (some 0), .lk 4 64 (some 1), .lk 5 1 (some 2), .lk 6 16 (some 0), .lk 7 4 (some 3), .lk 8 1024 (some 1), .lk 9 256 (some 2), .lk 10 64 (some 5), .lk 11 1 (some 4), .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 192 (some 0), .lk 1 3 (some 3), .lk 2 768 (some 1), .lk 3 3072 (some 2), .lk 4 48 (some 5), .lk 5 12 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .junk 6, .junk 7, .junk 8, .junk 9, .junk 10, .junk 11, .mv 6, .mv 7, .mv 8, .mv 9, .mv 10, .mv 11, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1 (some 2), .lk 1 64 (some 1), .lk 2 4 (some 5), .lk 3 16 (some 4), .lk 4 1024 (some 3), .lk 5 256 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 16 (some 4), .lk 1 4 (some 5), .lk 2 1024 (some 3), .lk 3 256 (some 0), .lk 4 64 (some 1), .lk 5 1 (some 2)] 18 (0, 0) [(0, 16, some 4), (1, 4, some 5), (2, 1024, some 3), (3, 256, some 0), (4, 64, some 1), (5, 1, some 2), (6, 16, some 0), (7, 4, some 3), (8, 1024, some 1), (9, 256, some 2), (10, 64, some 5), (11, 1, some 4), (0, 192, some 0), (1, 3, some 3), (2, 768, some 1), (3, 3072, some 2), (4, 48, some 5), (5, 12, some 4), (0, 1, some 2), (1, 64, some 1), (2, 4, some 5), (3, 16, some 4), (4, 1024, some 3), (5, 256, some 0)], by decide +kernel⟩

/-- Six walkers on triangles; each meets a mirror image of itself at two nodes and leaves a pinned
neighbour at the third one. Uses `threeView 4` answered `0` and the alternating table of `oneView`. -/
def away4 : Ref := ⟨18, simCert ![(-1, 1), (1, 1), (-2, 2), (1, 2), (-1, 4), (-2, 4), (-1, -1), (0, -2), (3, -1), (4, -2), (-4, 2), (-4, 1), (3, 2), (3, 3), (-1, 6), (-2, 7), (-4, 6), (-5, 7)] [.lk 0 16 (some 4), .lk 1 4 (some 5), .lk 2 1024 (some 3), .lk 3 256 (some 0), .lk 4 64 (some 1), .lk 5 1 (some 2), .lk 6 1024 (some 1), .lk 7 16 (some 4), .lk 8 1024 (some 2), .lk 9 16 (some 4), .lk 10 256 (some 0), .lk 11 4 (some 3), .lk 12 4 (some 3), .lk 13 256 (some 1), .lk 14 16 (some 4), .lk 15 1024 (some 2), .lk 16 16 (some 5), .lk 17 1024 (some 2), .mv 6, .mv 8, .mv 10, .mv 12, .mv 14, .mv 16, .mv 7, .mv 9, .mv 11, .mv 13, .mv 15, .mv 17, .junk 7, .junk 9, .junk 11, .junk 13, .junk 15, .junk 17, .mv 7, .mv 9, .mv 11, .mv 13, .mv 15, .mv 17, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 768 (some 0), .lk 1 3072 (some 3), .lk 2 192 (some 1), .lk 3 3 (some 2), .lk 4 12 (some 5), .lk 5 48 (some 4), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .junk 6, .junk 8, .junk 10, .junk 12, .junk 14, .junk 16, .mv 6, .mv 8, .mv 10, .mv 12, .mv 14, .mv 16, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 1 (some 2), .lk 1 64 (some 1), .lk 2 4 (some 5), .lk 3 16 (some 4), .lk 4 1024 (some 3), .lk 5 256 (some 0), .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .junk 0, .junk 1, .junk 2, .junk 3, .junk 4, .junk 5, .mv 0, .mv 1, .mv 2, .mv 3, .mv 4, .mv 5, .lk 0 16 (some 4), .lk 1 4 (some 5), .lk 2 1024 (some 3), .lk 3 256 (some 0), .lk 4 64 (some 1), .lk 5 1 (some 2)] 42 (0, 0) [(0, 16, some 4), (1, 4, some 5), (2, 1024, some 3), (3, 256, some 0), (4, 64, some 1), (5, 1, some 2), (6, 1024, some 1), (7, 16, some 4), (8, 1024, some 2), (9, 16, some 4), (10, 256, some 0), (11, 4, some 3), (12, 4, some 3), (13, 256, some 1), (14, 16, some 4), (15, 1024, some 2), (16, 16, some 5), (17, 1024, some 2), (0, 768, some 0), (1, 3072, some 3), (2, 192, some 1), (3, 3, some 2), (4, 12, some 5), (5, 48, some 4), (0, 1, some 2), (1, 64, some 1), (2, 4, some 5), (3, 16, some 4), (4, 1024, some 3), (5, 256, some 0)], by decide +kernel⟩

/-- Two walkers and their pinned neighbours: a sideways step off `threeView 0`, then `twoView 1`
answered `3`, then a meeting that uses `oneView 3` answered `1`. -/
def side3 : Ref := ⟨6, simCert ![(0, 0), (-1, 0), (1, 1), (1, 2), (-3, 1), (-4, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 2), .lk 2 4 (some 3), .lk 3 256 (some 2), .lk 4 16 (some 0), .lk 5 1024 (some 1), .mv 2, .mv 4, .mv 3, .mv 5, .junk 3, .junk 5, .mv 3, .mv 5, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 3 (some 5), .lk 1 192 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .junk 2, .junk 4, .mv 2, .mv 4, .mv 0, .mv 1, .lk 0 8 (some 3), .lk 1 32 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 1), .lk 1 1 (some 2)] 14 (0, 0) [(0, 64, some 1), (1, 1, some 2), (2, 4, some 3), (3, 256, some 2), (4, 16, some 0), (5, 1024, some 1), (0, 3, some 5), (1, 192, some 4), (0, 8, some 3), (1, 32, some 0)], by decide +kernel⟩

/-- Two walkers and their pinned neighbours: a sideways step off `threeView 0`, then `twoView 1`
answered `3`, then a meeting that uses `oneView 4` answered `1`. -/
def side4 : Ref := ⟨6, simCert ![(0, 0), (0, -1), (1, 1), (2, 1), (1, -3), (2, -4)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 1024 (some 2), .lk 5 16 (some 5), .mv 2, .mv 4, .mv 3, .mv 5, .junk 3, .junk 5, .mv 3, .mv 5, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 3 (some 5), .lk 1 3072 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .junk 2, .junk 4, .mv 2, .mv 4, .mv 0, .mv 1, .lk 0 8 (some 3), .lk 1 512 (some 2), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 256 (some 1), .lk 1 4 (some 4)] 14 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 1, some 3), (3, 64, some 0), (4, 1024, some 2), (5, 16, some 5), (0, 3, some 5), (1, 3072, some 0), (0, 8, some 3), (1, 512, some 2)], by decide +kernel⟩

/-- The certificates of this file. -/
def bank : List Ref := [mirror6, away2, away3, away4, side3, side4]

theorem bank_small : ∀ r ∈ bank, r.n ≤ 18 := by decide

/-- The certificates with at most six particles. -/
def bank6 : List Ref := [mirror6, side3, side4]

theorem bank6_small : ∀ r ∈ bank6, r.n ≤ 6 := by decide

/-! ## The answers to one contracted neighbour -/

/-- In no frame does the program answer `4` on `oneView 1` and `1` on `oneView 3`. -/
theorem mirror_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (σ : LocalOrientation) :
    ¬ (P (oneView (σ.toGlobal 1)) = .expand (σ.toGlobal 4) ∧
      P (oneView (σ.toGlobal 3)) = .expand (σ.toGlobal 1)) := by
  rintro ⟨a1, a2⟩
  refine Tree1.sound (b := bank6) (σ := σ) (o := false) bank6_small (by decide) (by decide) h
    (.leaf 0 [0, 11, 9, 2, 7, 4]) [(obs 1 1, some 4), (obs 1 3, some 1)] (by decide +kernel) ?_
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff (by decide)).2 a1
  · obtain rfl := List.mem_singleton.1 hy
    exact (fact_iff (by decide)).2 a2

/-- **No straight step beside a turn** (any program): a program that scatters all admitted starts of at
most 6 particles does not expand in direction `e + 3` on `oneView e` and in direction `e` on
`oneView (e + 2)` or on `oneView (e + 4)`. Otherwise six particles walk to and fro for ever, each
between two nodes, and meet at both. -/
theorem no_straight_and_turn (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (e : ZMod 6) :
    ¬ (P (oneView e) = .expand (e + 3) ∧ P (oneView (e + 2)) = .expand e) ∧
    ¬ (P (oneView e) = .expand (e + 3) ∧ P (oneView (e + 4)) = .expand e) := by
  have e1 : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e + 5, false⟩ 1 = e ∧
      LocalOrientation.toGlobal ⟨e + 5, false⟩ 4 = e + 3 ∧
      LocalOrientation.toGlobal ⟨e + 5, false⟩ 3 = e + 2 := by decide
  have e2 : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e + 1, true⟩ 1 = e ∧
      LocalOrientation.toGlobal ⟨e + 1, true⟩ 4 = e + 3 ∧
      LocalOrientation.toGlobal ⟨e + 1, true⟩ 3 = e + 4 := by decide
  constructor
  · obtain ⟨c1, c2, c3⟩ := e1 e
    have := mirror_frame P h ⟨e + 5, false⟩
    rwa [c1, c2, c3] at this
  · obtain ⟨c1, c2, c3⟩ := e2 e
    have := mirror_frame P h ⟨e + 1, true⟩
    rwa [c1, c2, c3] at this

/-- The turn `2`, `3` or `4` with number `k`. -/
def turn (k : Fin 3) : ZMod 6 := if k = 0 then 2 else if k = 1 then 3 else 4

/-- The alternating table: straight on, except that directions with the parity of `c` turn by `t`. -/
def alt (t c e : ZMod 6) : ZMod 6 := if e.val % 2 = c.val % 2 then t else 3

/-- The rules for two directions, for the table with the turns `k`: `no_mixed_oneView`,
`no_mixed_oneView_two` and the two parts of `no_straight_and_turn`. -/
def Rules (k : ZMod 6 → Fin 3) : Prop :=
  ∀ e, ¬ (k e = 0 ∧ k (e + 1) = 2) ∧ ¬ (k e = 0 ∧ k (e + 2) = 2) ∧
    ¬ (k e = 1 ∧ k (e + 2) = 2) ∧ ¬ (k e = 1 ∧ k (e + 4) = 0)

instance (k : ZMod 6 → Fin 3) : Decidable (Rules k) := by unfold Rules; infer_instance

/-- The table is one of the seven. -/
def Seven (k : ZMod 6 → Fin 3) : Prop :=
  (∃ j, ∀ e, k e = j) ∨ ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, turn (k e) = alt t c e

instance (k : ZMod 6 → Fin 3) : Decidable (Seven k) := by unfold Seven; infer_instance

/-- The table with the entries `k0`, …, `k5`. -/
def vec (k0 k1 k2 k3 k4 k5 : Fin 3) : ZMod 6 → Fin 3 :=
  (![k0, k1, k2, k3, k4, k5] : Fin 6 → Fin 3)

/-- The rules for two directions leave seven tables. -/
theorem tables_aux : ∀ k0 k1 k2 k3 k4 k5 : Fin 3,
    Rules (vec k0 k1 k2 k3 k4 k5) → Seven (vec k0 k1 k2 k3 k4 k5) := by
  decide +kernel

/-- **Seven tables for one contracted neighbour** (any program): a program that scatters all admitted
starts of at most 6 particles answers `oneView` by the same turn in all six directions, or goes
straight on in the directions of one parity and turns by the same `t` (`2` or `4`) in the others. -/
theorem oneView_tables (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w) :
    (∃ t : ZMod 6, (t = 2 ∨ t = 3 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + t)) ∨
    ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + alt t c e) := by
  have hs : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (by omega)
  have hk : ∀ e : ZMod 6, ∃ k : Fin 3, P (oneView e) = .expand (e + turn k) := by
    intro e
    rcases turns_away P hs e with q | q | q
    · exact ⟨0, q⟩
    · exact ⟨1, q⟩
    · exact ⟨2, q⟩
  choose k hk using hk
  have q0 : ∀ {e : ZMod 6}, k e = 0 → P (oneView e) = .expand (e + 2) := by
    intro e q; rw [hk e, q]; rfl
  have q1 : ∀ {e : ZMod 6}, k e = 1 → P (oneView e) = .expand (e + 3) := by
    intro e q; rw [hk e, q]; rfl
  have q2 : ∀ {e : ZMod 6}, k e = 2 → P (oneView e) = .expand (e + 4) := by
    intro e q; rw [hk e, q]; rfl
  have r1 : ∀ e : ZMod 6, e + 1 + 4 = e + 5 ∧ e + 2 + 4 = e ∧ e + 4 + 2 = e := by decide
  have hv : vec (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = k := by
    funext e
    fin_cases e <;> rfl
  have key := tables_aux (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)
  rw [hv] at key
  have key := key (by
    intro e
    obtain ⟨s1, s2, s3⟩ := r1 e
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · exact no_mixed_oneView P hs e ⟨q0 a, by rw [← s1]; exact q2 b⟩
    · exact no_mixed_oneView_two P hs e ⟨q0 a, (q2 b).trans (congrArg _ s2)⟩
    · exact (no_straight_and_turn P h e).1 ⟨q1 a, (q2 b).trans (congrArg _ s2)⟩
    · exact (no_straight_and_turn P h e).2 ⟨q1 a, (q0 b).trans (congrArg _ s3)⟩)
  rcases key with ⟨j, hj⟩ | ⟨t, c, ht, hc⟩
  · refine Or.inl ⟨turn j, ?_, fun e => by rw [hk e, hj e]⟩
    have : ∀ j : Fin 3, turn j = 2 ∨ turn j = 3 ∨ turn j = 4 := by decide
    exact this j
  · exact Or.inr ⟨t, c, ht, fun e => by rw [hk e]; exact congrArg (fun x => Action.expand (e + x)) (hc e)⟩

/-! ## The answers to one neighbour that is expanded toward the particle -/

/-- The alternating table in the frame of the certificates: `2` more in even directions. -/
def norm (e : ZMod 6) : ZMod 6 := e + alt 2 0 e

/-- In no frame does the program give the alternating table and answer `0` on `threeView 2`,
`threeView 3` or `threeView 4`. -/
theorem away_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (d : ZMod 6) (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (h1 : ∀ e, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal (norm e))) :
    P (threeView (σ.toGlobal d)) ≠ .expand (σ.toGlobal 0) := by
  intro h3
  have facts : ∀ y ∈ ((obs 3 d, some 0) ::
      [(obs 1 0, some (norm 0)), (obs 1 1, some (norm 1)), (obs 1 2, some (norm 2)),
       (obs 1 3, some (norm 3)), (obs 1 4, some (norm 4)), (obs 1 5, some (norm 5))] : Known),
      Fact P σ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (fact_iff (by decide)).2 h3
    all_goals exact (fact_iff (by decide)).2 (h1 _)
  rcases hd with rfl | rfl | rfl
  · exact Tree1.sound bank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 1 [0, 11, 7, 4, 9, 2, 7, 0, 0, 7, 0, 7]) _ (by decide +kernel) facts
  · exact Tree1.sound bank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 2 [0, 9, 7, 2, 11, 4, 6, 1, 1, 6, 1, 6]) _ (by decide +kernel) facts
  · exact Tree1.sound bank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 3 [0, 9, 7, 2, 11, 4, 1, 0, 0, 4, 0, 3, 1, 9, 0, 10, 1, 4]) _ (by decide +kernel) facts

/-- For an alternating table, an away answer `m` is opposite to an answer of the table, or a frame
turns the table into `norm` and `m` into `0`. -/
theorem alt_cases : ∀ t c d m : ZMod 6, (t = 2 ∨ t = 4) → (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) →
    (∃ u, u + alt t c u = m + 3) ∨
    ∃ (f : Bool) (d' : ZMod 6), (d' = 2 ∨ d' = 3 ∨ d' = 4) ∧
      LocalOrientation.toGlobal ⟨m, f⟩ d' = d ∧ LocalOrientation.toGlobal ⟨m, f⟩ 0 = m ∧
      ∀ e, LocalOrientation.toGlobal ⟨m, f⟩ (norm e) =
        LocalOrientation.toGlobal ⟨m, f⟩ e + alt t c (LocalOrientation.toGlobal ⟨m, f⟩ e) := by
  decide +kernel

/-- **A sideways step next to a neighbour that is expanded toward the particle** (any program): if `P`
scatters all admitted starts of at most 18 particles, then on `threeView d` it expands in direction
`d + 1` or `d + 5`. -/
theorem threeView_sideways (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (d : ZMod 6) :
    P (threeView d) = .expand (d + 1) ∨ P (threeView d) = .expand (d + 5) := by
  have h6 : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (by omega)
  have away : ∀ m : ZMod 6, (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) → P (threeView d) ≠ .expand m := by
    intro m hm h3
    rcases oneView_tables P h6 with ⟨t, _, ht⟩ | ⟨t, c, ht, hc⟩
    · refine no_away_threeView_when_opp P h6 d m (m + 3 - t) hm ?_ h3
      rw [ht, sub_add_cancel]
    · rcases alt_cases t c d m ht hm with ⟨u, hu⟩ | ⟨f, d', hd', c1, c2, c3⟩
      · exact no_away_threeView_when_opp P h6 d m u hm (by rw [hc, hu]) h3
      · refine away_frame P h ⟨m, f⟩ d' hd' (fun e => ?_) (by rw [c1, c2]; exact h3)
        rw [hc, c3]
  obtain ⟨n1, n2⟩ := no_threeView_stay_or_toward P (fun w hw hn => h w hw (by omega)) d
  cases hP : P (threeView d) with
  | stay => exact absurd hP n1
  | expand m =>
    have hm : ∀ d m : ZMod 6, m = d ∨ m = d + 1 ∨ m = d + 5 ∨ m = d + 2 ∨ m = d + 3 ∨ m = d + 4 := by
      decide
    rcases hm d m with rfl | rfl | rfl | hm
    · exact absurd hP n2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hP (away m hm)

/-- **No three away answers at 120 degrees on `threeView`** (any program), for a program that scatters
all admitted starts of at most 18 particles. This settles the former open step 2 of `Rows/EventDriven.lean`. That
the first answer turns away is enough; `threeView_sideways` says more. -/
theorem no_turn_threeView (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (m d0 d1 d2 : ZMod 6) (h0 : m = d0 + 2 ∨ m = d0 + 3 ∨ m = d0 + 4) :
    ¬ (P (threeView d0) = .expand m ∧ P (threeView d1) = .expand (m + 2) ∧
      P (threeView d2) = .expand (m + 4)) := by
  rintro ⟨a, _, _⟩
  have hx : ∀ d m : ZMod 6, (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) → d + 1 ≠ m ∧ d + 5 ≠ m := by decide
  obtain ⟨n1, n2⟩ := hx d0 m h0
  rcases threeView_sideways P h d0 with b | b <;> rw [a] at b <;> injection b with b
  · exact n1 b.symm
  · exact n2 b.symm

/-! ## The answers to one neighbour that is expanded away -/

/-- In no frame does the program answer `5` on `threeView 0`, `3` on `twoView 1` and `1` on
`oneView 3` or `oneView 4`. -/
theorem side_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (e : ZMod 6) (he : e = 3 ∨ e = 4) :
    ¬ (P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal 1) ∧
      P (threeView (σ.toGlobal 0)) = .expand (σ.toGlobal 5) ∧
      P (twoView (σ.toGlobal 1)) = .expand (σ.toGlobal 3)) := by
  rintro ⟨a1, a2, a3⟩
  have facts : ∀ y ∈ ([(obs 1 e, some 1), (obs 3 0, some 5), (obs 2 1, some 3)] : Known),
      Fact P σ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact (fact_iff (by decide)).2 a1
    · exact (fact_iff (by decide)).2 a2
    · exact (fact_iff (by decide)).2 a3
  rcases he with rfl | rfl
  · exact Tree1.sound bank6_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 1 [0, 9, 10, 1, 5, 8]) _ (by decide +kernel) facts
  · exact Tree1.sound bank6_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 2 [0, 11, 2, 5, 1, 4]) _ (by decide +kernel) facts

/-- **No way back through a meeting after a sideways step** (any program): let `P` scatter all admitted
starts of at most 6 particles. If it answers `d + 5` on `threeView d`, and `d + 1` on `oneView (d + 3)`
or on `oneView (d + 4)`, then it does not answer `d + 3` on `twoView (d + 1)`. The second part is the
mirror image. -/
theorem no_side_meeting (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (d : ZMod 6) :
    (P (threeView d) = .expand (d + 5) →
      (P (oneView (d + 3)) = .expand (d + 1) ∨ P (oneView (d + 4)) = .expand (d + 1)) →
      P (twoView (d + 1)) ≠ .expand (d + 3)) ∧
    (P (threeView d) = .expand (d + 1) →
      (P (oneView (d + 3)) = .expand (d + 5) ∨ P (oneView (d + 2)) = .expand (d + 5)) →
      P (twoView (d + 5)) ≠ .expand (d + 3)) := by
  have c : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ 0 = d ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 1 = d + 1 ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 3 = d + 3 ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 4 = d + 4 ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 5 = d + 5 := by decide
  have c' : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, true⟩ 0 = d ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 1 = d + 5 ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 3 = d + 3 ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 4 = d + 2 ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 5 = d + 1 := by decide
  constructor
  · intro h3 h1 h2
    obtain ⟨x0, x1, x3, x4, x5⟩ := c d
    rcases h1 with h1 | h1
    · refine side_frame P h ⟨d, false⟩ 3 (Or.inl rfl) ?_
      rw [x0, x1, x3, x5]; exact ⟨h1, h3, h2⟩
    · refine side_frame P h ⟨d, false⟩ 4 (Or.inr rfl) ?_
      rw [x0, x1, x3, x4, x5]; exact ⟨h1, h3, h2⟩
  · intro h3 h1 h2
    obtain ⟨x0, x1, x3, x4, x5⟩ := c' d
    rcases h1 with h1 | h1
    · refine side_frame P h ⟨d, true⟩ 3 (Or.inl rfl) ?_
      rw [x0, x1, x3, x5]; exact ⟨h1, h3, h2⟩
    · refine side_frame P h ⟨d, true⟩ 4 (Or.inr rfl) ?_
      rw [x0, x1, x3, x4, x5]; exact ⟨h1, h3, h2⟩

/-! ## Together -/

/-- **What a solving program answers to one neighbour** (any program): if `P` scatters all admitted
starts of at most 18 particles, then `oneView` follows one of the seven tables, every `threeView d` is
answered `d + 1` or `d + 5`, and the answer on the `twoView` that follows does not lead straight
back. -/
theorem one_neighbour_answers (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w) :
    ((∃ t : ZMod 6, (t = 2 ∨ t = 3 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + t)) ∨
      ∃ t c : ZMod 6, (t = 2 ∨ t = 4) ∧ ∀ e, P (oneView e) = .expand (e + alt t c e)) ∧
    ∀ d, (P (threeView d) = .expand (d + 1) ∧ P (twoView (d + 5)) ≠ .expand (d + 4)) ∨
      (P (threeView d) = .expand (d + 5) ∧ P (twoView (d + 1)) ≠ .expand (d + 2)) := by
  refine ⟨oneView_tables P fun w hw hn => h w hw (by omega), fun d => ?_⟩
  obtain ⟨n1, n2⟩ := no_side_return P (fun w hw hn => h w hw (by omega)) d
  rcases threeView_sideways P h d with q | q
  · exact Or.inl ⟨q, fun x => n2 ⟨q, x⟩⟩
  · exact Or.inr ⟨q, fun x => n1 ⟨q, x⟩⟩

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTables
