module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenTables

@[expose] public section

/-!
# Scattering under event-driven activation: no stay next to a neighbour that is expanded away

This file continues `Rows/EventDriven.lean` and `Rows/EventDrivenTables.lean` over
`model_event_driven` (one-hop views, no common orientation, scheduler `Silbot.EDAtOnce`: "activated as
soon as it is (or becomes) neighboring", §4.1, PDF p. 6). The row
`obligation_Navarra2025Scattering_event_driven_0` of [Navarra2025Scattering] (Theorem 6, Corollary 2,
PDF p. 7) asks for one program that scatters every contracted start. **The row is refuted, in `EventDrivenAlternating` (by name only; not imported here): `ea_row_false` shows `obligation_Navarra2025Scattering_event_driven_0` is false over `model_event_driven`, and `ea_no_solver` shows every program fails on a contracted start of at most 18 particles.** The results hold for every program; no symmetry or connectivity is assumed. "Solves up
to `N`" is the hypothesis that `P` scatters every admitted start with at most `N` particles; it is a
consequence of the row for `P`.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7): the row | `Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model` | | REFUTED (in `EventDrivenAlternating`, by name only; not proved in this file) |
| no statement of the source: `twoView d` is not answered by a stay, for every `d` (the former step 1 of the open list of #6100) | `no_twoView_stay` | `P` solves up to 12 | PROVED |
| no statement of the source: the case `oneView (d + 5)` answered `d + 1`, and its mirror image, that `no_side_meeting` did not cover | `no_side_meeting_far` | `P` solves up to 6 | PROVED |
| no statement of the source: next to one neighbour, contracted or expanded, `P` always expands | `always_expands` | `P` solves up to 18 | PROVED |

**The mechanism: a wall that keeps itself in place.** Suppose `P` stays on `twoView s`. Put a contracted
particle, the wall, next to a node `y`, in a frame in which `y` is its direction `s`. Another particle,
the ball, comes to `y`, sees one contracted neighbour, the wall, and expands away from it. Then the wall
executes its old decision to stay and looks again. It sees the ball expanded away, which is `twoView s`,
and decides to stay. Then the ball contracts to its next node. So the wall looks once in each visit, always
at `twoView s`, and no pinned neighbour is needed. The ball uses only `oneView`, whose seven tables are
known (`oneView_tables`). For the table `e + 3` it goes to and fro between two walls; for the others it
walks round a triangle with three walls. Up to a reflection these are four certificates. The other
answers on `twoView`, all answers on `threeView` and all views with two or more neighbours are not used.
At the start the walls arrive while the ball is expanded next to them.

**The far meeting.** In `no_side_meeting_far` the walker meets its image under the half turn about the
midpoint of the two nodes, not a mirror image as in `no_side_meeting`.

**What is a computation.** The starts were found by a small search outside Lean. Nothing in this file
rests on that search: each run is a finite certificate, checked by the kernel (`Cert.Ok`), and
`Cert.defeats` turns it into an admitted run of `EDAtOnce` that is never scattered.

**Not covered by this file.**
* The row itself: its refutation is in `EventDrivenAlternating` (by name only), not in this file.
* Relative to this file's restrictions only: one of the seven tables on `oneView`, `d + 1` or
  `d + 5` on every `threeView d`, and on `twoView` any expansions that `no_side_return`,
  `no_side_meeting`, `no_side_meeting_far` and `no_pinned_walk` allow.
* Views with two or more neighbours.
* Connected starts only: the starts used here are contracted, but not connected; connected starts
  only stay open for general programs.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTwoViewStay

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTables

/-! ## Certificates -/

/-- The table `e + 3`: the ball goes to and fro between two walls. -/
def wallStraight : Ref := ⟨10, simCert ![(0, 0), (-2, 2), (-3, 3), (3, -2), (4, -2), (0, 1), (-1, -1), (1, -3), (1, -4), (2, 0)] [.lk 0 4 (some 4), .lk 1 16 (some 5), .lk 2 1024 (some 2), .lk 3 1 (some 3), .lk 4 64 (some 0), .lk 5 256 (some 1), .lk 7 256 (some 1), .lk 8 4 (some 4), .mv 2, .mv 4, .mv 8, .junk 2, .junk 4, .junk 8, .mv 2, .mv 4, .mv 8, .mv 0, .mv 5, .junk 5, .mv 5, .mv 1, .junk 1, .mv 1, .lk 1 2048 none, .junk 0, .mv 0, .lk 0 64 (some 0), .lk 6 1 (some 3), .mv 0, .mv 6, .junk 6, .mv 6, .mv 7, .junk 7, .junk 0, .mv 7, .mv 0, .lk 0 256 (some 1), .lk 7 4 (some 4), .mv 0, .mv 7, .junk 7, .mv 7, .mv 3, .junk 3, .mv 3, .lk 3 32 none, .junk 0, .mv 0, .lk 0 1 (some 3), .lk 9 64 (some 0), .mv 0, .mv 9, .junk 9, .mv 9, .junk 0, .mv 0, .lk 0 16 (some 5), .mv 0, .mv 1, .lk 1 2048 none, .junk 0, .mv 0, .lk 0 1024 (some 2), .mv 0, .mv 3, .lk 3 32 none, .junk 0, .mv 0, .lk 0 16 (some 5)] 59 (0, 0)
  [(0, 4, some 4), (1, 16, some 5), (2, 1024, some 2), (3, 1, some 3), (4, 64, some 0), (5, 256, some 1), (7, 256, some 1), (8, 4, some 4), (1, 2048, none), (0, 64, some 0), (6, 1, some 3), (0, 256, some 1), (7, 4, some 4), (3, 32, none), (0, 1, some 3), (9, 64, some 0), (0, 16, some 5), (0, 1024, some 2)], by decide +kernel⟩

/-- The table `e + 2`: the ball walks round a triangle with three walls. -/
def wallTurn : Ref := ⟨12, simCert ![(0, 1), (-1, -1), (-1, -2), (3, -1), (4, -1), (-1, 3), (-2, 4), (1, 2), (2, 2), (2, -2), (2, -3), (-1, 1)] [.lk 0 64 (some 5), .lk 1 256 (some 0), .lk 2 4 (some 5), .lk 3 1 (some 2), .lk 4 64 (some 5), .lk 5 16 (some 4), .lk 6 1024 (some 3), .lk 7 1 (some 4), .lk 8 64 (some 1), .lk 9 256 (some 2), .lk 10 4 (some 3), .lk 11 1 (some 4), .mv 2, .mv 4, .mv 6, .mv 8, .mv 10, .junk 2, .junk 4, .junk 6, .junk 8, .junk 10, .mv 2, .mv 4, .mv 6, .mv 8, .mv 10, .lk 2 1 (some 4), .lk 10 64 (some 5), .mv 2, .mv 10, .junk 2, .junk 10, .mv 2, .mv 10, .mv 0, .mv 11, .junk 11, .mv 11, .lk 11 256 (some 2), .mv 11, .junk 11, .mv 11, .mv 5, .junk 5, .mv 5, .lk 5 2048 none, .mv 7, .junk 7, .junk 0, .mv 7, .mv 0, .lk 0 4 (some 3), .lk 7 256 (some 2), .mv 0, .mv 7, .junk 7, .mv 7, .lk 7 64 (some 1), .mv 7, .junk 7, .mv 7, .mv 3, .junk 3, .mv 3, .lk 3 128 none, .mv 9, .junk 9, .junk 0, .mv 9, .mv 0, .lk 0 1024 (some 1), .lk 9 16 (some 0), .mv 0, .mv 9, .junk 9, .mv 9, .lk 9 4 (some 5), .mv 9, .junk 9, .mv 9, .mv 1, .junk 1, .mv 1, .lk 1 8 none, .junk 0, .mv 0, .lk 0 16 (some 4), .mv 0, .mv 5, .lk 5 2048 none, .junk 0, .mv 0, .lk 0 256 (some 0), .mv 0, .mv 1, .lk 1 8 none, .junk 0, .mv 0, .lk 0 1 (some 2), .mv 0, .mv 3, .lk 3 128 none, .junk 0, .mv 0, .lk 0 16 (some 4)] 88 (0, 0)
  [(0, 64, some 5), (1, 256, some 0), (2, 4, some 5), (3, 1, some 2), (4, 64, some 5), (5, 16, some 4), (6, 1024, some 3), (7, 1, some 4), (8, 64, some 1), (9, 256, some 2), (10, 4, some 3), (11, 1, some 4), (2, 1, some 4), (10, 64, some 5), (11, 256, some 2), (5, 2048, none), (0, 4, some 3), (7, 256, some 2), (7, 64, some 1), (3, 128, none), (0, 1024, some 1), (9, 16, some 0), (9, 4, some 5), (1, 8, none), (0, 16, some 4), (0, 256, some 0), (0, 1, some 2)], by decide +kernel⟩

/-- The table `e + 2` for even `e`, `e + 3` for odd `e`: a triangle with three walls. -/
def wallAltEven : Ref := ⟨10, simCert ![(1, -1), (-2, 2), (-3, 3), (0, -3), (0, -4), (3, -1), (3, 0), (2, -2), (0, 1), (-1, -1)] [.lk 0 1024 (some 2), .lk 1 16 (some 5), .lk 2 1024 (some 1), .lk 3 256 (some 1), .lk 4 4 (some 3), .lk 5 4 (some 3), .lk 6 256 (some 2), .lk 7 16 (some 5), .mv 2, .mv 4, .mv 6, .junk 2, .junk 4, .junk 6, .mv 2, .mv 4, .mv 6, .mv 0, .mv 7, .junk 7, .mv 7, .mv 5, .junk 5, .mv 5, .lk 5 128 none, .junk 0, .mv 0, .lk 0 4 (some 4), .lk 8 256 (some 1), .mv 0, .mv 8, .junk 8, .mv 8, .mv 1, .junk 1, .mv 1, .lk 1 2048 none, .junk 0, .mv 0, .lk 0 64 (some 0), .lk 9 1 (some 3), .mv 0, .mv 9, .junk 9, .mv 9, .mv 3, .junk 3, .mv 3, .lk 3 8 none, .junk 0, .mv 0, .lk 0 1 (some 2), .mv 0, .mv 5, .lk 5 128 none, .junk 0, .mv 0, .lk 0 16 (some 4), .mv 0, .mv 1, .lk 1 2048 none, .junk 0, .mv 0, .lk 0 256 (some 0), .mv 0, .mv 3, .lk 3 8 none, .junk 0, .mv 0, .lk 0 1 (some 2)] 52 (0, 0)
  [(0, 1024, some 2), (1, 16, some 5), (2, 1024, some 1), (3, 256, some 1), (4, 4, some 3), (5, 4, some 3), (6, 256, some 2), (7, 16, some 5), (5, 128, none), (0, 4, some 4), (8, 256, some 1), (1, 2048, none), (0, 64, some 0), (9, 1, some 3), (3, 8, none), (0, 1, some 2), (0, 16, some 4), (0, 256, some 0)], by decide +kernel⟩

/-- The table `e + 3` for even `e`, `e + 2` for odd `e`: a triangle with three walls. -/
def wallAltOdd : Ref := ⟨10, simCert ![(1, -1), (-1, -1), (-1, -2), (3, -2), (4, -3), (0, 2), (0, 3), (1, -2), (2, 0), (-1, 1)] [.lk 0 256 (some 1), .lk 1 256 (some 1), .lk 2 4 (some 4), .lk 3 1024 (some 3), .lk 4 16 (some 0), .lk 5 4 (some 5), .lk 6 256 (some 1), .lk 7 4 (some 4), .mv 2, .mv 4, .mv 6, .junk 2, .junk 4, .junk 6, .mv 2, .mv 4, .mv 6, .mv 0, .mv 7, .junk 7, .mv 7, .mv 3, .junk 3, .mv 3, .lk 3 32 none, .junk 0, .mv 0, .lk 0 1 (some 3), .lk 8 64 (some 0), .mv 0, .mv 8, .junk 8, .mv 8, .mv 5, .junk 5, .mv 5, .lk 5 512 none, .junk 0, .mv 0, .lk 0 16 (some 5), .lk 9 1024 (some 2), .mv 0, .mv 9, .junk 9, .mv 9, .mv 1, .junk 1, .mv 1, .lk 1 2 none, .junk 0, .mv 0, .lk 0 1024 (some 1), .mv 0, .mv 3, .lk 3 32 none, .junk 0, .mv 0, .lk 0 4 (some 3), .mv 0, .mv 5, .lk 5 512 none, .junk 0, .mv 0, .lk 0 64 (some 5), .mv 0, .mv 1, .lk 1 2 none, .junk 0, .mv 0, .lk 0 1024 (some 1)] 52 (0, 0)
  [(0, 256, some 1), (1, 256, some 1), (2, 4, some 4), (3, 1024, some 3), (4, 16, some 0), (5, 4, some 5), (6, 256, some 1), (7, 4, some 4), (3, 32, none), (0, 1, some 3), (8, 64, some 0), (5, 512, none), (0, 16, some 5), (9, 1024, some 2), (1, 2, none), (0, 1024, some 1), (0, 4, some 3), (0, 64, some 5)], by decide +kernel⟩

/-- Two walkers and two pinned neighbours, exchanged by a half turn. Uses `oneView 5` answered `1`,
`threeView 0` answered `5` and `twoView 1` answered `3`. -/
def halfTurn : Ref := ⟨6, simCert ![(0, -1), (1, -2), (1, 0), (0, -3), (1, 1), (0, -4)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 256 (some 0), .lk 5 4 (some 3), .mv 2, .mv 3, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 3 (some 5), .lk 1 192 (some 2), .mv 0, .mv 1, .junk 0, .junk 1, .junk 2, .junk 3, .mv 2, .mv 3, .mv 0, .mv 1, .lk 0 8 (some 3), .lk 1 512 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 1), .lk 1 16 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 3 (some 5), .lk 1 192 (some 2)] 22 (0, 0)
  [(0, 1024, some 1), (1, 16, some 4), (2, 4, some 3), (3, 256, some 0), (4, 256, some 0), (5, 4, some 3), (0, 3, some 5), (1, 192, some 2), (0, 8, some 3), (1, 512, some 0)], by decide +kernel⟩

/-- The certificates with walls. -/
def wallBank : List Ref := [wallStraight, wallTurn, wallAltEven, wallAltOdd]

theorem wallBank_small : ∀ r ∈ wallBank, r.n ≤ 12 := by decide

/-! ## No stay on `twoView` -/

/-- The turns of the four tables of `oneView` in the frames of the certificates. -/
def wallTab (k : Fin 4) (e : ZMod 6) : ZMod 6 :=
  if k = 0 then 3 else if k = 1 then 2 else if k = 2 then alt 2 0 e else alt 2 1 e

/-- In no frame does the program follow one of the four tables and stay on `twoView 0`. -/
theorem wall_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (k : Fin 4)
    (h1 : ∀ e, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal (e + wallTab k e))) :
    P (twoView (σ.toGlobal 0)) ≠ .stay := by
  intro h2
  have facts : ∀ y ∈ ((obs 2 0, none) ::
      [(obs 1 0, some (0 + wallTab k 0)), (obs 1 1, some (1 + wallTab k 1)),
       (obs 1 2, some (2 + wallTab k 2)), (obs 1 3, some (3 + wallTab k 3)),
       (obs 1 4, some (4 + wallTab k 4)), (obs 1 5, some (5 + wallTab k 5))] : Known),
      Fact P σ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (fact_iff (by decide)).2 h2
    all_goals exact (fact_iff (by decide)).2 (h1 _)
  have hk : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · exact Tree1.sound wallBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 0 [0, 5, 2, 2, 3, 0, 2, 4, 6, 3]) _ (by decide +kernel) facts
  · exact Tree1.sound wallBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 1 [0, 1, 11, 3, 2, 5, 9, 7, 9, 7, 2, 6]) _ (by decide +kernel) facts
  · exact Tree1.sound wallBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 2 [0, 11, 3, 7, 5, 3, 8, 11, 1, 5]) _ (by decide +kernel) facts
  · exact Tree1.sound wallBank_small (by decide) (fun _ => by decide) h (o := false)
      (.leaf 3 [0, 0, 9, 8, 11, 10, 0, 9, 1, 7]) _ (by decide +kernel) facts

/-- A frame with direction `0` at `d` turns a uniform table into one of the four. -/
theorem uniform_cases : ∀ t d : ZMod 6, (t = 2 ∨ t = 3 ∨ t = 4) →
    ∃ (f : Bool) (k : Fin 4), LocalOrientation.toGlobal ⟨d, f⟩ 0 = d ∧
      ∀ e, LocalOrientation.toGlobal ⟨d, f⟩ (e + wallTab k e) =
        LocalOrientation.toGlobal ⟨d, f⟩ e + t := by
  decide +kernel

/-- A frame with direction `0` at `d` turns an alternating table into one of the four. -/
theorem alternating_cases : ∀ t c d : ZMod 6, (t = 2 ∨ t = 4) →
    ∃ (f : Bool) (k : Fin 4), LocalOrientation.toGlobal ⟨d, f⟩ 0 = d ∧
      ∀ e, LocalOrientation.toGlobal ⟨d, f⟩ (e + wallTab k e) =
        LocalOrientation.toGlobal ⟨d, f⟩ e + alt t c (LocalOrientation.toGlobal ⟨d, f⟩ e) := by
  decide +kernel

/-- **No stay on `twoView`** (any program): a program that scatters all admitted starts of at most 12
particles does not stay next to one neighbour that is expanded away from it, in any direction `d`.
Otherwise a ball bounces for ever between two or three particles that stay. -/
theorem no_twoView_stay (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 12 → model_event_driven.Solves P w)
    (d : ZMod 6) : P (twoView d) ≠ .stay := by
  rcases oneView_tables P (fun w hw hn => h w hw (by omega)) with ⟨t, ht, h1⟩ | ⟨t, c, ht, h1⟩
  · obtain ⟨f, k, c0, c1⟩ := uniform_cases t d ht
    have := wall_frame P h ⟨d, f⟩ k (fun e => by rw [h1, c1])
    rwa [c0] at this
  · obtain ⟨f, k, c0, c1⟩ := alternating_cases t c d ht
    have := wall_frame P h ⟨d, f⟩ k (fun e => by rw [h1, c1])
    rwa [c0] at this

/-! ## The meeting that `no_side_meeting` did not cover -/

/-- In no frame does the program answer `1` on `oneView 5`, `5` on `threeView 0` and `3` on
`twoView 1`. -/
theorem far_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (σ : LocalOrientation) :
    ¬ (P (oneView (σ.toGlobal 5)) = .expand (σ.toGlobal 1) ∧
      P (threeView (σ.toGlobal 0)) = .expand (σ.toGlobal 5) ∧
      P (twoView (σ.toGlobal 1)) = .expand (σ.toGlobal 3)) := by
  rintro ⟨a1, a2, a3⟩
  refine Tree1.sound (b := [halfTurn]) (σ := σ) (o := false) (by decide) (by decide)
    (fun _ => by decide) h (.leaf 0 [0, 3, 2, 5, 5, 2])
    [(obs 1 5, some 1), (obs 3 0, some 5), (obs 2 1, some 3)] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact (fact_iff (by decide)).2 a1
  · exact (fact_iff (by decide)).2 a2
  · exact (fact_iff (by decide)).2 a3

/-- **No way back through the far meeting** (any program): let `P` scatter all admitted starts of at
most 6 particles. If it answers `d + 5` on `threeView d` and `d + 1` on `oneView (d + 5)`, then it does
not answer `d + 3` on `twoView (d + 1)`. The second part is the mirror image. This is the case that
`no_side_meeting` does not cover. -/
theorem no_side_meeting_far (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (d : ZMod 6) :
    (P (threeView d) = .expand (d + 5) → P (oneView (d + 5)) = .expand (d + 1) →
      P (twoView (d + 1)) ≠ .expand (d + 3)) ∧
    (P (threeView d) = .expand (d + 1) → P (oneView (d + 1)) = .expand (d + 5) →
      P (twoView (d + 5)) ≠ .expand (d + 3)) := by
  have c : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ 0 = d ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 1 = d + 1 ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 3 = d + 3 ∧
      LocalOrientation.toGlobal ⟨d, false⟩ 5 = d + 5 := by decide
  have c' : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, true⟩ 0 = d ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 1 = d + 5 ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 3 = d + 3 ∧
      LocalOrientation.toGlobal ⟨d, true⟩ 5 = d + 1 := by decide
  constructor
  · intro h3 h1 h2
    obtain ⟨x0, x1, x3, x5⟩ := c d
    refine far_frame P h ⟨d, false⟩ ?_
    rw [x0, x1, x3, x5]; exact ⟨h1, h3, h2⟩
  · intro h3 h1 h2
    obtain ⟨x0, x1, x3, x5⟩ := c' d
    refine far_frame P h ⟨d, true⟩ ?_
    rw [x0, x1, x3, x5]; exact ⟨h1, h3, h2⟩

/-! ## Together -/

/-- **Next to one neighbour a solving program always expands** (any program): if `P` scatters all
admitted starts of at most 18 particles, it does not stay on `oneView`, `twoView` or `threeView`, in any
direction. -/
theorem always_expands (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 18 → model_event_driven.Solves P w)
    (d : ZMod 6) :
    P (oneView d) ≠ .stay ∧ P (twoView d) ≠ .stay ∧ P (threeView d) ≠ .stay := by
  refine ⟨?_, no_twoView_stay P (fun w hw hn => h w hw (by omega)) d,
    (no_threeView_stay_or_toward P (fun w hw hn => h w hw (by omega)) d).1⟩
  rcases turns_away P (fun w hw hn => h w hw (by omega)) d with q | q | q <;> rw [q] <;>
    exact fun x => by cases x

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenTwoViewStay
