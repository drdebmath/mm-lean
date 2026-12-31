module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenConnectedPlusOne

@[expose] public section

/-!
# Scattering under event-driven activation: connected starts, inside the six tables

[Navarra2025Scattering] claims that one program scatters every start (Theorem 6, Corollary 2, PDF p. 7).
This file goes on with connected contracted starts and the **straight table** (every `oneView e` answered
`e + 3`, away from the one contracted neighbour, as in Algorithm A, §4.1, PDF pp. 6-7).
`Rows/EventDrivenConnectedPlusOne.lean` leaves the programs in `EdcpLeft`: six tables for the views with one
neighbour. Seven cases remained there for the answers to corners and forks. Here one of the seven is closed in
full (every corner answered between the two neighbours), and a part of a second one. **The straight table is
not closed in full, and neither is any of the six tables.**

* `edcsCornerView d`, `edcsLineView d`, `edctForkView d`: contracted neighbours in the directions `d, d + 2`;
  `d, d + 3`; `d, d + 2, d + 4`; nothing else. *Between* is the answer `d + 1` to the corner view `d`.
  *Sideways* is an answer `d + 1`, `d + 2`, `d + 4` or `d + 5` to the line view `d`.
* `EdcsFails P N`: `P` fails on an admitted, contracted, connected start of at most `N` particles.
* `EdctLeft P`: `EdcpLeft P`; every corner view `d` is answered `d + 1`, `d + 3`, `d + 4` or `d + 5`, and not
  all of them `d + 1`; no line view is answered sideways; and it does not happen that some corner view is
  answered `d + 3` or `d + 5`, some fork view by staying and some line view by staying.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), for connected contracted starts only | `EventDrivenConnected.EdcConnectedRow` | | STATED ONLY (open) |
| no statement of the source: all corners answered between, at most 30 particles | `edct_between_fails` | `P (oneView e) = e + 3` for all `e`; `P (edcsCornerView d) = d + 1` for all `d` | PROVED |
| no statement of the source: corner away, fork and line by staying, at most 30 particles | `edct_stay_fails` | `P (oneView e) = e + 3` for all `e`; `EdcpLeft P`; one corner view `a` answered `a + 3` or `a + 5`; one fork view and one line view answered by staying | PROVED |
| no statement of the source: the straight table fails outside `EdctLeft`, at most 69 particles | `edct_straight_fails` | `P (oneView e) = e + 3` for all `e`; `¬ EdctLeft P` | PROVED |
| no statement of the source: what is left of the straight table | `edct_straight_table` | `EdcSolves P 69`; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: the same for a witness of `EdcConnectedRow` | `edct_row_straight` | `P` scatters every admitted connected contracted start; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: `EdctLeft` is contained in `EdcpLeft` | `edct_left_sub` | `EdctLeft P` | PROVED |
| no statement of the source: the containment is strict, for each of the six tables and in both cases | `edct_left_strict` | none | PROVED |
| no statement of the source: some program with the straight table is in `EdctLeft`, for each of the six tables | `edct_left_example` | none | PROVED (says nothing about the starts it scatters) |
| helpers: the answers used, from the answers to the views | `edct_fork_code`, `edct_corner_fact`, `edct_corner_three`, `edct_corner_zero`, `edct_corner_stay`, `edct_fork_stay`, `edct_line_stay` | the answer to the one view named | PROVED |
| helper: the group of answers `edctTurnOne` | `edct_turn_one` | `P (twoView d) = d + 3` for all `d`; `P (threeView c) = c + 1` for one `c` | PROVED |
| helpers: programs with given answers | `edct_look_ne` (two looks differ in one direction), `edct_program`, `edct_example` | none | PROVED |
| helpers: the two certificates | `edctRing1_ok`, `edctRing36_ok` | none | PROVED (kernel computation) |

**The argument.** As in the earlier files, every particle may keep its first decision for as long as the
adversary likes, and the adversary chooses the frames.
1. *Rotation.* A program is used only through its answers in some frame (`EdcsHas`). So one certificate that
   uses a `threeView` with the turn `1` serves all six tables: each has a direction `c` with this turn.
2. *`edct_between_fails`.* Next to one contracted neighbour a particle goes away from it; between two
   contracted neighbours 120 degrees apart it goes into the gap. With these two rules alone 18 particles in a ring
   go in and out for ever. The start is a closed chain of 30 particles, each with two neighbours 120
   degrees apart; the other 12 come to rest with no neighbour. No view with an expanded neighbour is used, so
   the case is closed for the whole straight table and not only inside `EdcpLeft`.
3. *`edct_stay_fails`.* Twelve particles inside, six on fork views and six on line views, stay for ever and
   are seen as contracted neighbours. Eighteen particles go round them.
4. *`edct_straight_fails`.* What `EdctLeft` excludes is settled by 2, by 3, by `edcp_straight_fails`, by
   `edcs_straight_fails` (a sideways line and a corner not answered between) and by `edcs_corner_toward` and
   `edcs_corner_stay` (a corner answered toward a neighbour or by staying).

**What is a computation.** The two certificates were found by a search outside Lean, about 22 CPU-minutes by
estimate, failed attempts included. Nothing rests on the search: `EdcsCert.check` is evaluated by the kernel
for both, and `EdcsCert.fails` is the soundness proof.

**Not covered.**
* Programs with the straight table in `EdctLeft`. So the straight table is not excluded as a whole, and none of
  the six tables is. Of the seven corner and fork cases, these are open: some corner view answered `d + 3` or
  `d + 5`, with the fork answered toward a neighbour, between two neighbours, or by staying (the last only if
  no line view is answered by staying); some corner view answered `d + 4`, with each of the three fork
  answers. In all of them no line view is answered sideways. For these cases the search found no start: no
  plan of at most 6 steps to the loop of `EventDrivenAlternating.eaSectors` in the samples tried, and no loop
  from the symmetric starts of 8 to 36 particles tried, many of them cut off at a limit on the number of
  states. This is a remark about a search, not a theorem.
* Whether some program in `EdctLeft` scatters all connected starts, or all those of at most 69 particles.
* A program that satisfies `EdcSolves P 6`: none is given.
* The other 825 tables of `EdcTable`. Nothing is proved about them here.
* `EdcConnectedRow` and its negation.
* Other readings of the scheduler: only `Silbot.EDAtOnce` is treated.
* Particles with a common orientation or a common chirality: the frames are chosen by the adversary.
* Whether 30 or 69 particles are needed: the numbers are not claimed sharp.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedSixTables

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnected
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraight
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraightRest
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedPlusOne

/-! ## Two certificates with 30 particles -/

/-- One neighbour expanded toward the particle in the direction `0`, answered with the turn `1`, and one
neighbour expanded elsewhere, answered straight away in all six directions. -/
def edctTurnOne : List (ℕ × ℕ) := [(3, 1), (2, 3), (8, 4), (32, 5), (128, 0), (512, 1), (2048, 2)]

/-- A start of 30 particles, a closed chain: only the straight table and corner views answered between the
two neighbours are used. -/
def edctRing1 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (13, 17), (13, 21), (14, 16), (14, 21), (14, 15), (14, 22),
    (15, 14), (15, 22), (16, 14), (16, 21), (17, 13), (17, 21), (18, 13), (18, 20), (19, 12), (19, 20), (20,
    12), (20, 19), (20, 13), (20, 18), (21, 13), (21, 17), (21, 14), (21, 16), (22, 14), (22, 15)]
  a := [8224200, 2061201, 8224204, 2179202, 546203, 2061205, 8224208, 2179206, 546207, 2061209, 137210,
    8708211, 8708212, 137213, 137214, 8708215, 8708216, 137217, 137218, 8708219, 546220, 2061222, 8224223,
    2179221, 546224, 2061226, 8224227, 2179225, 546228, 2179229, 0, 3, 6, 9, 10, 13, 16, 19, 20, 23, 26, 29,
    100, 103, 106, 109, 110, 113, 116, 119, 120, 123, 126, 129, 0, 3, 6, 9, 10, 13, 16, 19, 20, 23, 26, 29,
    2179200, 2061203, 8224206, 546209, 8708210, 8708213, 137216, 137219, 2061220, 2179223, 546226, 8224229,
    2, 7, 12, 17, 22, 27, 102, 107, 112, 117, 122, 127, 2, 7, 12, 17, 22, 27, 8194202, 2049207, 11212,
    512217, 36222, 133227, 2, 0, 7, 10, 9, 12, 17, 20, 19, 22, 29, 27, 102, 100, 107, 110, 109, 112, 117,
    120, 119, 122, 129, 127, 2, 0, 7, 10, 9, 12, 17, 20, 19, 22, 29, 27, 546200, 11202, 8194207, 137209,
    2179210, 36212, 2049217, 8224219, 8708220, 133222, 512227, 2061229, 2, 1, 4, 5, 7, 8, 12, 11, 14, 15,
    18, 17, 21, 22, 24, 25, 28, 27, 102, 101, 104, 105, 107, 108, 112, 111, 114, 115, 118, 117, 121, 122,
    124, 125, 128, 127, 2, 1, 4, 5, 7, 8, 12, 11, 14, 15, 18, 17, 21, 22, 24, 25, 28, 27, 512201, 2049208,
    133211, 8194218, 36221, 11228, 3, 6, 13, 16, 23, 26, 103, 106, 113, 116, 123, 126, 3, 6, 13, 16, 23, 26,
    2049204, 2061203, 512205, 8224206, 8708213, 8194214, 133215, 137216, 2179223, 11224, 546226, 36225, 0,
    3, 6, 9, 10, 13, 16, 19, 20, 23, 26, 29, 100, 103, 106, 109, 110, 113, 116, 119, 120, 123, 126, 129, 0,
    3, 6, 9, 10, 13, 16, 19, 20, 23, 26, 29, 546203, 2179206, 137213, 8708216, 8224223, 2061226]
  b := [3, 6, 16, 26, 23, 13, 103, 106, 116, 126, 123, 113, 3, 6, 16, 26, 23, 13, 2061203, 8224206, 137216,
    546226, 2179223, 8708213, 1, 8, 18, 28, 21, 11, 4, 14, 24, 25, 15, 5, 101, 108, 118, 128, 121, 111, 104,
    114, 124, 125, 115, 105, 1, 8, 18, 28, 21, 11, 4, 14, 24, 25, 15, 5, 2179201, 8708208, 2061218, 8224228,
    137221, 546211, 36204, 133214, 512224, 2049225, 8194215, 11205, 1, 8, 18, 28, 21, 11, 101, 108, 118,
    128, 121, 111, 1, 8, 18, 28, 21, 11, 8224201, 137208, 546218, 2179228, 8708221, 2061211, 4, 14, 24, 25,
    15, 5, 104, 114, 124, 125, 115, 105, 4, 14, 24, 25, 15, 5, 2049204, 8194214, 11224, 36225, 133215,
    512205, 3, 6, 16, 26, 23, 13, 103, 106, 116, 126, 123, 113, 3, 6, 16, 26, 23, 13, 546203, 2179206,
    8708216, 2061226, 8224223, 137213]
  w := []
  ks := [edcrCorners]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
    0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
    0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem edctRing1_ok : edctRing1.check = true := EdcsCert.check_of_fast (by decide +kernel)

/-- A start of 30 particles: the corner view with the code 17 answered 3, the fork view and the line view
answered by staying, and one neighbour expanded toward the particle answered with the turn 1. Twelve
particles inside never move. -/
def edctRing36 : EdcsCert where
  s := [(12, 18), (12, 19), (13, 19), (14, 18), (15, 17), (16, 17), (15, 16), (16, 18), (17, 16), (14, 16),
    (16, 15), (16, 19), (18, 16), (17, 15), (13, 16), (16, 14), (15, 20), (19, 16), (18, 14), (13, 15), (16,
    13), (14, 20), (19, 17), (19, 13), (14, 14), (17, 12), (18, 18), (20, 13), (18, 12), (20, 14)]
  a := [36200, 133224, 512228, 2049229, 8194226, 11221, 2059201, 8228219, 141225, 544227, 2177222, 8706216,
    2059214, 8228220, 141223, 544217, 2177211, 8706202, 526209, 2086215, 8326218, 526212, 2086207, 8326203,
    8742206, 2190210, 8742213, 2190208, 8742205, 2190204, 0, 24, 28, 29, 26, 21, 100, 124, 128, 129, 126,
    121, 0, 24, 28, 29, 26, 21, 8194200, 11224, 36228, 133229, 512226, 2049221, 1, 19, 25, 27, 22, 16, 14,
    20, 23, 17, 11, 2, 101, 119, 125, 127, 122, 116, 114, 120, 123, 117, 111, 102, 1, 19, 25, 27, 22, 16,
    14, 20, 23, 17, 11, 2, 36214, 133220, 512223, 2049217, 8194211, 11202, 9, 15, 18, 12, 7, 3, 11209,
    36215, 133218, 512212, 2049207, 8194203, 14, 20, 23, 17, 11, 2, 9, 15, 18, 12, 7, 3, 114, 120, 123, 117,
    111, 102, 109, 115, 118, 112, 107, 103, 14, 20, 23, 17, 11, 2, 9, 15, 18, 12, 7, 3, 36201, 133219,
    512225, 2049227, 8194222, 11216, 8194214, 11220, 36223, 133217, 512211, 2049202, 133209, 512215,
    2049218, 8194212, 11207, 36203, 1, 19, 25, 27, 22, 16, 0, 24, 28, 29, 26, 21, 14, 20, 23, 17, 11, 2,
    100, 124, 128, 129, 126, 121, 114, 120, 123, 117, 111, 102, 0, 24, 28, 29, 26, 21, 14, 20, 23, 17, 11,
    2, 96200, 385224, 1538228, 6147229, 24580226, 29221]
  b := [0, 24, 28, 29, 26, 21, 100, 124, 128, 129, 126, 121, 0, 24, 28, 29, 26, 21, 261200, 1024224,
    4097228, 16386229, 19226, 68221, 0, 24, 28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 100, 124, 128, 129, 126,
    121, 109, 115, 118, 112, 107, 103, 0, 24, 28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 36200, 133224, 512228,
    2049229, 8194226, 11221, 8194209, 11215, 36218, 133212, 512207, 2049203, 0, 24, 28, 29, 26, 21, 100,
    124, 128, 129, 126, 121, 0, 24, 28, 29, 26, 21, 8194200, 11224, 36228, 133229, 512226, 2049221, 0, 24,
    28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 100, 124, 128, 129, 126, 121, 109, 115, 118, 112, 107, 103, 0, 24,
    28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 8194200, 11224, 36228, 133229, 512226, 2049221, 133209, 512215,
    2049218, 8194212, 11207, 36203, 0, 24, 28, 29, 26, 21, 100, 124, 128, 129, 126, 121, 0, 24, 28, 29, 26,
    21, 96200, 385224, 1538228, 6147229, 24580226, 29221, 0, 24, 28, 29, 26, 21, 100, 124, 128, 129, 126,
    121, 0, 24, 28, 29, 26, 21, 261200, 1024224, 4097228, 16386229, 19226, 68221, 9, 15, 18, 12, 7, 3, 109,
    115, 118, 112, 107, 103, 9, 15, 18, 12, 7, 3, 2049209, 8194215, 11218, 36212, 133207, 512203, 0, 24, 28,
    29, 26, 21, 100, 124, 128, 129, 126, 121, 0, 24, 28, 29, 26, 21, 36200, 133224, 512228, 2049229,
    8194226, 11221, 0, 24, 28, 29, 26, 21, 100, 124, 128, 129, 126, 121, 0, 24, 28, 29, 26, 21, 8194200,
    11224, 36228, 133229, 512226, 2049221, 0, 24, 28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 100, 124, 128, 129,
    126, 121, 109, 115, 118, 112, 107, 103, 0, 24, 28, 29, 26, 21, 9, 15, 18, 12, 7, 3, 11209, 36215,
    133218, 512212, 2049207, 8194203, 6, 10, 13, 8, 5, 4, 8742206, 2190210, 8742213, 2190208, 8742205,
    2190204, 9, 15, 18, 12, 7, 3, 109, 115, 118, 112, 107, 103, 9, 15, 18, 12, 7, 3, 8194200, 11224, 36228,
    133229, 512226, 2049221, 133209, 512215, 2049218, 8194212, 11207, 36203, 0, 24, 28, 29, 26, 21, 100,
    124, 128, 129, 126, 121, 0, 24, 28, 29, 26, 21, 96200, 385224, 1538228, 6147229, 24580226, 29221, 101,
    1, 119, 19, 125, 25, 127, 27, 122, 22, 116, 16]
  w := []
  ks := [[(17, 3)], [(273, 6)], [(65, 6)], edctTurnOne]
  fr := [(3, 7), (0, 6), (0, 11), (2, 2), (1, 0), (1, 1), (1, 1), (2, 1), (1, 0), (2, 0), (1, 0), (0, 10),
    (2, 0), (1, 1), (0, 6), (2, 1), (0, 11), (0, 9), (2, 2), (0, 7), (0, 7), (3, 6), (0, 10), (0, 8), (3,
    8), (0, 8), (3, 11), (0, 9), (3, 9), (3, 10)]

theorem edctRing36_ok : edctRing36.check = true := EdcsCert.check_of_fast (by decide +kernel)

/-! ## The answers used, in terms of the views -/

/-- The view with contracted neighbours in the directions `d`, `d + 2` and `d + 4`, and nothing else. -/
def edctForkView (d : ZMod 6) : View := mkLook fun x => if x = d ∨ x = d + 2 ∨ x = d + 4 then 1 else 0

theorem edct_fork_code (d : ZMod 6) :
    mkLook (Look.map ⟨d, false⟩ (code 273)) = edctForkView d := by
  have h : ∀ (a x : ZMod 6), Look.map ⟨a, false⟩ (code 273) x =
      if x = a ∨ x = a + 2 ∨ x = a + 4 then 1 else 0 := by decide
  unfold edctForkView
  congr 1; funext x; exact h d x

/-- The answer `d + t` to the corner view `d`, in the frame turned by `d`. -/
theorem edct_corner_fact {P : Program} {d t : ZMod 6} (h : P (edcsCornerView d) = .expand (d + t)) :
    RowsEventDriven.Fact P ⟨d, false⟩ (17, some t) := by
  have e : ∀ d t : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ t = d + t := by decide
  unfold RowsEventDriven.Fact
  simp only [edcs_corner_code]
  exact h.trans (congrArg Action.expand (e d t).symm)

/-- A corner view answered straight away from one of the two neighbours. -/
theorem edct_corner_three {P : Program} {d : ZMod 6}
    (h : P (edcsCornerView d) = .expand (d + 3) ∨ P (edcsCornerView d) = .expand (d + 5)) :
    EdcsOne P 17 3 := by
  rcases h with h | h
  · exact .of 0 (edct_corner_fact h) (by decide) (by decide)
  · exact .of 8 (edct_corner_fact h) (by decide) (by decide)

/-- A corner view answered toward one of the two neighbours. -/
theorem edct_corner_zero {P : Program} {d : ZMod 6}
    (h : P (edcsCornerView d) = .expand (d + 0) ∨ P (edcsCornerView d) = .expand (d + 2)) :
    EdcsOne P 17 0 := by
  rcases h with h | h
  · exact .of 0 (edct_corner_fact h) (by decide) (by decide)
  · exact .of 8 (edct_corner_fact h) (by decide) (by decide)

theorem edct_corner_stay {P : Program} {d : ZMod 6} (h : P (edcsCornerView d) = .stay) :
    EdcsOne P 17 6 := by
  have ha : RowsEventDriven.Fact P ⟨d, false⟩ (17, none) := by
    unfold RowsEventDriven.Fact
    simp only [edcs_corner_code]
    exact h
  exact .of 0 ha (by decide) (by decide)

theorem edct_fork_stay {P : Program} {d : ZMod 6} (h : P (edctForkView d) = .stay) :
    EdcsOne P 273 6 := by
  have ha : RowsEventDriven.Fact P ⟨d, false⟩ (273, none) := by
    unfold RowsEventDriven.Fact
    simp only [edct_fork_code]
    exact h
  exact .of 0 ha (by decide) (by decide)

theorem edct_line_stay {P : Program} {d : ZMod 6} (h : P (edcsLineView d) = .stay) :
    EdcsOne P 65 6 := by
  have e : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ 0 = d := by decide
  have ha : RowsEventDriven.Fact P ⟨d, false⟩ (65, none) := by
    unfold RowsEventDriven.Fact
    simp only [edcs_line_code, e]
    exact h
  exact .of 0 ha (by decide) (by decide)

/-- The answers of `edctTurnOne`, from one `threeView` with the turn `1` and `twoView` straight away. -/
theorem edct_turn_one {P : Program} (h2 : ∀ d, P (twoView d) = .expand (d + 3)) {c : ZMod 6}
    (h3 : P (threeView c) = .expand (c + 1)) : EdcsHas P edctTurnOne := by
  have e : ∀ c d : ZMod 6, LocalOrientation.toGlobal ⟨c, false⟩ d = c + d := by decide
  have w2 : ∀ d r : ZMod 6, r = d + 3 → P (singleView 2 (LocalOrientation.toGlobal ⟨c, false⟩ d)) =
      .expand (LocalOrientation.toGlobal ⟨c, false⟩ r) := by
    rintro d r rfl
    rw [e, e, ← add_assoc]; exact h2 _
  refine ⟨⟨c, false⟩, fun y hy => ?_⟩
  simp only [edctTurnOne, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact edcr_fact (s := 3) (e := 0) (r := 1) (by decide) (by rw [e, e, add_zero]; exact h3)
  · exact edcr_fact (s := 2) (e := 0) (r := 3) (by decide) (w2 _ _ (by decide))
  · exact edcr_fact (s := 2) (e := 1) (r := 4) (by decide) (w2 _ _ (by decide))
  · exact edcr_fact (s := 2) (e := 2) (r := 5) (by decide) (w2 _ _ (by decide))
  · exact edcr_fact (s := 2) (e := 3) (r := 0) (by decide) (w2 _ _ (by decide))
  · exact edcr_fact (s := 2) (e := 4) (r := 1) (by decide) (w2 _ _ (by decide))
  · exact edcr_fact (s := 2) (e := 5) (r := 2) (by decide) (w2 _ _ (by decide))

/-! ## The two cases -/

/-- **Corners answered between the two neighbours.** A program with the straight table that answers every
corner view between the two neighbours fails on a connected start of 30 particles, whatever it answers to
all other views, those with an expanded neighbour included. -/
theorem edct_between_fails {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    (hV : ∀ d, P (edcsCornerView d) = .expand (d + 1)) : EdcsFails P 30 := by
  refine (EdcsCert.fails edctRing1_ok (by decide) h1 fun K hK => ?_).mono (by decide)
  obtain rfl := List.mem_singleton.1 hK
  exact ⟨⟨0, false⟩, edcr_corners hV _⟩

/-- **A corner answered straight away from one neighbour, a fork and a line answered by staying.** Such a
program in `EdcpLeft` with the straight table fails on a connected start of 30 particles. -/
theorem edct_stay_fails {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (h : EdcpLeft P)
    {a b c : ZMod 6}
    (hV : P (edcsCornerView a) = .expand (a + 3) ∨ P (edcsCornerView a) = .expand (a + 5))
    (hY : P (edctForkView b) = .stay) (hL : P (edcsLineView c) = .stay) : EdcsFails P 30 := by
  obtain ⟨h2, d, h3⟩ := h
  have t : ∀ d : ZMod 6, d + edcpTurn d d = d + 1 := by decide
  have hT := edct_turn_one h2 ((h3 d).trans (congrArg Action.expand (t d)))
  exact (EdcsCert.fails edctRing36_ok (by decide) h1
    (edcs_ks4 (edct_corner_three hV) (edct_fork_stay hY) (edct_line_stay hL) hT)).mono (by decide)

/-! ## What is left of the straight table -/

/-- What is left of the straight table on connected starts. The program is in `EdcpLeft`; every corner view
`d` is answered `d + 1`, `d + 3`, `d + 4` or `d + 5`, and not all of them `d + 1`; no line view is answered
sideways; and corners answered `d + 3` or `d + 5`, forks that stay and lines that stay do not all occur. -/
def EdctLeft (P : Program) : Prop :=
  EdcpLeft P ∧
  (∀ d, P (edcsCornerView d) = .expand (d + 1) ∨ P (edcsCornerView d) = .expand (d + 3) ∨
    P (edcsCornerView d) = .expand (d + 4) ∨ P (edcsCornerView d) = .expand (d + 5)) ∧
  (∃ d, P (edcsCornerView d) ≠ .expand (d + 1)) ∧
  (∀ d, P (edcsLineView d) = .stay ∨ P (edcsLineView d) = .expand d ∨
    P (edcsLineView d) = .expand (d + 3)) ∧
  ((∀ d, P (edcsCornerView d) ≠ .expand (d + 3) ∧ P (edcsCornerView d) ≠ .expand (d + 5)) ∨
    (∀ d, P (edctForkView d) ≠ .stay) ∨ ∀ d, P (edcsLineView d) ≠ .stay)

/-- **The straight table fails on connected starts outside `EdctLeft`**: at most 69 particles are enough. -/
theorem edct_straight_fails {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    (h : ¬ EdctLeft P) : EdcsFails P 69 := by
  by_contra hno
  have small : ∀ {N : ℕ}, N ≤ 69 → ¬ EdcsFails P N := fun hN q => hno (q.mono hN)
  have hP : EdcpLeft P := by
    by_contra q
    exact small (by decide) (edcp_straight_fails h1 q)
  have hE : ∃ d, P (edcsCornerView d) ≠ .expand (d + 1) := by
    by_contra q
    exact small (by decide) (edct_between_fails h1 fun d => not_not.1 fun e => q ⟨d, e⟩)
  have hC : ∀ d, P (edcsCornerView d) = .expand (d + 1) ∨ P (edcsCornerView d) = .expand (d + 3) ∨
      P (edcsCornerView d) = .expand (d + 4) ∨ P (edcsCornerView d) = .expand (d + 5) := by
    intro d
    have six : ∀ d a : ZMod 6, a = d + 0 ∨ a = d + 2 ∨ a = d + 1 ∨ a = d + 3 ∨ a = d + 4 ∨ a = d + 5 := by
      decide
    cases hd : P (edcsCornerView d) with
    | stay => exact absurd (edcs_corner_stay (edct_corner_stay hd)) (small (by decide))
    | expand a =>
      rcases six d a with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (edcs_corner_toward (edct_corner_zero (Or.inl hd))) (small (by decide))
      · exact absurd (edcs_corner_toward (edct_corner_zero (Or.inr hd))) (small (by decide))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hL : ∀ d, P (edcsLineView d) = .stay ∨ P (edcsLineView d) = .expand d ∨
      P (edcsLineView d) = .expand (d + 3) := by
    intro d
    have six : ∀ d a : ZMod 6, a = d ∨ a = d + 3 ∨
        ∃ t : ZMod 6, (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5) ∧ a = d + t := by decide
    obtain ⟨d', hV⟩ := hE
    cases hd : P (edcsLineView d) with
    | stay => exact Or.inl rfl
    | expand a =>
      rcases six d a with rfl | rfl | ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd (edcs_straight_fails h1 ht hd hV) hno
  refine h ⟨hP, hC, hE, hL, ?_⟩
  by_contra q
  rw [not_or, not_or] at q
  obtain ⟨qV, qY, qL⟩ := q
  obtain ⟨a, qV⟩ := not_forall.1 qV
  obtain ⟨b, qY⟩ := not_forall.1 qY
  obtain ⟨c, qL⟩ := not_forall.1 qL
  exact small (by decide) (edct_stay_fails h1 hP (by rwa [not_and_or, not_not, not_not] at qV)
    (not_not.1 qY) (not_not.1 qL))

/-- The same for a program that scatters all connected contracted starts of at most 69 particles. -/
theorem edct_straight_table {P : Program} (h : EdcSolves P 69)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) : EdctLeft P := by
  by_contra hno
  obtain ⟨w, a, b, c, d, e⟩ := edct_straight_fails h1 hno
  exact e (h w a b c d)

/-- What is left, for a witness of the row restricted to connected contracted starts. -/
theorem edct_row_straight {P : Program} (h : ∀ w, model_event_driven.admits P w →
      (∀ i, (w.init i).tail = none) → ConnectedShape w.occupied → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) : EdctLeft P :=
  edct_straight_table (fun w a b c _ => h w a b c) h1

/-! ## The new residual is smaller, and not empty -/

/-- What is left here was left before. -/
theorem edct_left_sub {P : Program} (h : EdctLeft P) : EdcpLeft P := h.1

theorem edct_look_ne {o o' : Look} (h : ∃ d, symCell (o d) ≠ symCell (o' d)) : mkLook o ≠ mkLook o' := by
  obtain ⟨d, hd⟩ := h
  intro e
  exact hd (congrFun (congrArg View.near e) d)

/-- A program with given answers to the views with one neighbour, which answers every corner view `d` with
`d + a` and stays on lines and forks. -/
theorem edct_program (f : Fin 4 → ZMod 6 → ZMod 6) (a : ZMod 6) : ∃ P : Program,
    (∀ s : Fin 4, s ≠ 0 → ∀ d : ZMod 6, P (singleView s d) = .expand (f s d)) ∧
    (∀ d, P (edcsCornerView d) = .expand (d + a)) ∧ (∀ d, P (edcsLineView d) = .stay) ∧
    ∀ d, P (edctForkView d) = .stay := by
  classical
  have n1 : ∀ (d : ZMod 6) (p : Fin 4 × ZMod 6), edcsCornerView d ≠ singleView p.1 p.2 := fun d p =>
    edct_look_ne ((by decide : ∀ (d : ZMod 6) (s : Fin 4) (e : ZMod 6), ∃ x : ZMod 6,
      symCell (if x = d ∨ x = d + 2 then 1 else 0) ≠ symCell (if x = e then s else 0)) d p.1 p.2)
  have n2 : ∀ (d : ZMod 6) (p : Fin 4 × ZMod 6), edcsLineView d ≠ singleView p.1 p.2 := fun d p =>
    edct_look_ne ((by decide : ∀ (d : ZMod 6) (s : Fin 4) (e : ZMod 6), ∃ x : ZMod 6,
      symCell (if x = d ∨ x = d + 3 then 1 else 0) ≠ symCell (if x = e then s else 0)) d p.1 p.2)
  have n3 : ∀ (d : ZMod 6) (p : Fin 4 × ZMod 6), edctForkView d ≠ singleView p.1 p.2 := fun d p =>
    edct_look_ne ((by decide : ∀ (d : ZMod 6) (s : Fin 4) (e : ZMod 6), ∃ x : ZMod 6,
      symCell (if x = d ∨ x = d + 2 ∨ x = d + 4 then 1 else 0) ≠ symCell (if x = e then s else 0)) d p.1 p.2)
  have n4 : ∀ d e : ZMod 6, edcsLineView d ≠ edcsCornerView e := fun d e =>
    edct_look_ne ((by decide : ∀ d e : ZMod 6, ∃ x : ZMod 6,
      symCell (if x = d ∨ x = d + 3 then 1 else 0) ≠ symCell (if x = e ∨ x = e + 2 then 1 else 0)) d e)
  have n5 : ∀ d e : ZMod 6, edctForkView d ≠ edcsCornerView e := fun d e =>
    edct_look_ne ((by decide : ∀ d e : ZMod 6, ∃ x : ZMod 6, symCell (if x = d ∨ x = d + 2 ∨ x = d + 4 then 1
      else 0) ≠ symCell (if x = e ∨ x = e + 2 then 1 else 0)) d e)
  have n6 : ∀ d e : ZMod 6, d ≠ e → edcsCornerView d ≠ edcsCornerView e := fun d e h =>
    edct_look_ne ((by decide : ∀ d e : ZMod 6, d ≠ e → ∃ x : ZMod 6,
      symCell (if x = d ∨ x = d + 2 then 1 else 0) ≠ symCell (if x = e ∨ x = e + 2 then 1 else 0)) d e h)
  refine ⟨fun v => if h : ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ v = singleView p.1 p.2 then
    .expand (f h.choose.1 h.choose.2) else if h : ∃ d, v = edcsCornerView d then .expand (h.choose + a)
      else .stay, fun s hs d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have h : ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ singleView s d = singleView p.1 p.2 := ⟨(s, d), hs, rfl⟩
    obtain ⟨e1, e2⟩ := edcr_view_inj hs h.choose_spec.2
    simp only [dite_eq_left h, ← e1, ← e2]
  · have h : ∃ e, edcsCornerView d = edcsCornerView e := ⟨d, rfl⟩
    have e1 : d = h.choose := not_not.1 fun q => n6 _ _ q h.choose_spec
    have h0 : ¬ ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ edcsCornerView d = singleView p.1 p.2 :=
      fun ⟨p, _, q⟩ => n1 d p q
    simp only [dite_eq_right h0, dite_eq_left h, ← e1]
  · have h0 : ¬ ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ edcsLineView d = singleView p.1 p.2 :=
      fun ⟨p, _, q⟩ => n2 d p q
    have h : ¬ ∃ e, edcsLineView d = edcsCornerView e := fun ⟨e, q⟩ => n4 d e q
    simp only [dite_eq_right h0, dite_eq_right h]
  · have h0 : ¬ ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ edctForkView d = singleView p.1 p.2 :=
      fun ⟨p, _, q⟩ => n3 d p q
    have h : ¬ ∃ e, edctForkView d = edcsCornerView e := fun ⟨e, q⟩ => n5 d e q
    simp only [dite_eq_right h0, dite_eq_right h]

/-- For each of the six tables `c` of `EdcpLeft` and each `a`, a program with this table and every corner
view `d` answered `d + a`, which stays on lines and forks. -/
theorem edct_example (c a : ZMod 6) : ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧
    EdcpLeft P ∧ (∀ d, P (threeView d) = .expand (d + edcpTurn c d)) ∧
    (∀ d, P (edcsCornerView d) = .expand (d + a)) ∧ (∀ d, P (edcsLineView d) = .stay) ∧
    ∀ d, P (edctForkView d) = .stay := by
  obtain ⟨P, h, hV, hL, hY⟩ :=
    edct_program ![fun d => d, fun d => d + 3, fun d => d + 3, fun d => d + edcpTurn c d] a
  have h3 : ∀ d, P (threeView d) = .expand (d + edcpTurn c d) := fun d => h 3 (by decide) d
  exact ⟨P, fun e => h 1 (by decide) e, ⟨fun d => h 2 (by decide) d, c, h3⟩, h3, hV, hL, hY⟩

/-- **The new residual is strictly smaller, in each of the two cases**: programs with the straight table that
are in `EdcpLeft` and not in `EdctLeft`, one with all corners answered between, one of the case
`edct_stay_fails`. Both fail on a connected start of at most 30 particles. -/
theorem edct_left_strict (c : ZMod 6) :
    (∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧ EdcpLeft P ∧ ¬ EdctLeft P ∧
      (∀ d, P (threeView d) = .expand (d + edcpTurn c d)) ∧
      (∀ d, P (edcsCornerView d) = .expand (d + 1)) ∧ EdcsFails P 30) ∧
    ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧ EdcpLeft P ∧ ¬ EdctLeft P ∧
      (∀ d, P (threeView d) = .expand (d + edcpTurn c d)) ∧
      (∀ d, P (edcsCornerView d) = .expand (d + 3)) ∧ EdcsFails P 30 := by
  constructor
  · obtain ⟨P, h1, h, h3, hV, -, -⟩ := edct_example c 1
    exact ⟨P, h1, h, fun ⟨_, _, ⟨d, q⟩, _⟩ => q (hV d), h3, hV, edct_between_fails h1 hV⟩
  · obtain ⟨P, h1, h, h3, hV, hL, hY⟩ := edct_example c 3
    refine ⟨P, h1, h, ?_, h3, hV, edct_stay_fails h1 h (Or.inl (hV 0)) (hY 0) (hL 0)⟩
    rintro ⟨-, -, -, -, q | q | q⟩
    · exact (q 0).1 (hV 0)
    · exact q 0 (hY 0)
    · exact q 0 (hL 0)

/-- For each of the six tables some program with the straight table is in `EdctLeft`. Nothing is claimed about
which starts such a program scatters. -/
theorem edct_left_example (c : ZMod 6) : ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧
    EdctLeft P ∧ ∀ d, P (threeView d) = .expand (d + edcpTurn c d) := by
  obtain ⟨P, h1, h, h3, hV, hL, hY⟩ := edct_example c 4
  have n : ∀ d : ZMod 6, d + 4 ≠ d + 1 ∧ d + 4 ≠ d + 3 ∧ d + 4 ≠ d + 5 := by decide
  have ne : ∀ {d x : ZMod 6}, d + 4 ≠ x → P (edcsCornerView d) ≠ .expand x := fun hx q =>
    hx (edcp_expand_inj ((hV _).symm.trans q))
  exact ⟨P, h1, ⟨h, fun d => Or.inr (Or.inr (Or.inl (hV d))), ⟨0, ne (n 0).1⟩, fun d => Or.inl (hL d),
    Or.inl fun d => ⟨ne (n d).2.1, ne (n d).2.2⟩⟩, h3⟩

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedSixTables
