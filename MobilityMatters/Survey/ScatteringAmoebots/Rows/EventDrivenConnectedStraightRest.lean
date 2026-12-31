module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDrivenConnectedStraight

@[expose] public section

/-!
# Scattering under event-driven activation: connected starts, what is left of the straight table

[Navarra2025Scattering] claims that one program scatters every start (Theorem 6, Corollary 2, PDF p. 7).
`Rows/EventDrivenConnectedStraight.lean` treats connected contracted starts and the **straight table** (every
`oneView e` answered `e + 3`, away from the one contracted neighbour, as in Algorithm A, §4.1, PDF pp. 6-7).
It leaves two cases: (A) every corner view is answered between its two neighbours; (B) no line view is
answered sideways and some corner view is not answered between. This file takes both cases together. A
program with the straight table fails on a connected start of at most 34 particles, **whatever it answers to
corners, forks and lines**, unless its answers to two other views are of a special form, `EdcrLeft`. These
are the views with one *expanded* neighbour. **Neither case is closed in full.**

* `threeView d`: one neighbour, in direction `d`, expanded toward the particle.
* `twoView d`: one neighbour, in direction `d`, expanded, but not toward the particle.
* `edcsCornerView c`: contracted neighbours in the directions `c` and `c + 2`; *between* is the answer `c + 1`.
* `EdcrLeft P`: there are turns `s d`, each `1` or `5`, such that
  1. `threeView d` is answered `d + s d`, for all `d`;
  2. `twoView d` is answered `d + 1`, `d + 3` or `d + 5`, for all `d`;
  3. `twoView (d - s d)` is not answered with the turn `- s d`, for all `d`;
  4. every corner view is answered between its neighbours, or for no `d` with `s (d + 3) = s d` are
     `twoView (d - s d)` and `twoView (d + 3 - s d)` both answered straight away.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), for connected contracted starts only | `EventDrivenConnected.EdcConnectedRow` | | STATED ONLY (open) |
| no statement of the source: the straight table fails outside `EdcrLeft` | `edcr_straight_fails` | `P (oneView e) = e + 3` for all `e`; `¬ EdcrLeft P` | PROVED |
| no statement of the source: what is left of the straight table | `edcr_straight_table` | `EdcSolves P 34`; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: the same for a witness of `EdcConnectedRow` | `edcr_row_straight` | `P` scatters every admitted connected contracted start; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: what is left with the earlier file | `edcr_straight_both` | `EdcSolves P 69`; `P (oneView e) = e + 3` for all `e` | PROVED |
| no statement of the source: programs that treat all directions alike | `edcr_uniform` | `EdcSolves P 34`; `P (oneView e) = e + 3`, `P (threeView d) = d + s`, `P (twoView d) = d + b` for all `e`, `d` | PROVED |
| no statement of the source: condition 1 | `edcr_toward` | `P (oneView e) = e + 3` for all `e`; `P (threeView d)` is neither `d + 1` nor `d + 5`, for one `d` | PROVED |
| no statement of the source: condition 2 | `edcr_elsewhere` | `P (oneView e) = e + 3` for all `e`; `P (twoView d)` is none of `d + 1`, `d + 3`, `d + 5`, for one `d` | PROVED |
| no statement of the source: condition 3 | `edcr_pair` | `P (oneView e) = e + 3` for all `e`; `s` is `1` or `5`; `P (threeView d) = d + s`; `P (twoView (d - s)) = d - s - s` | PROVED |
| no statement of the source: condition 4 | `edcr_lap` | `P (oneView e) = e + 3` for all `e`; `P (edcsCornerView c) ≠ c + 1` for one `c`; `s` is `1` or `5`; `P (threeView d) = d + s`; `P (threeView (d + 3)) = d + 3 + s`; `twoView (d - s)` and `twoView (d + 3 - s)` answered straight away | PROVED |
| no statement of the source: the hypotheses of `edcr_straight_fails` can be met | `edcr_fails_example` | none | PROVED |
| no statement of the source: some program with the straight table is in `EdcrLeft` | `edcr_left_example` | none | PROVED (says nothing about the starts it scatters) |

**The argument.** As in the earlier file, every particle may keep its first decision for as long as the
adversary likes, so for a view with two or three neighbours one known answer is enough. Three points are new.
1. *Glue without lines.* A zigzag chain, in which every inner particle sees a corner view, breaks up in one
   step, both when corners are answered outward and when they are answered between the neighbours. So no line
   view occurs in any start here, and nothing is assumed about lines. Such starts lie on a honeycomb. Forks
   (three neighbours at 120 degrees) are used only if some corner is not answered between; then all
   three answers to a fork are covered (`edcr_six`).
2. *Corners between.* If all corner views are answered between, the answer is the same in every frame, so a
   particle may see corners again and again (`edcr_corners`), and one certificate without forks is enough
   (`edcr_one`).
3. *Small loops.* The loops have two to four particles. In `edcr_lap` one particle runs round the four nodes
   between two particles that are expanded and blocked: each time one of these tries to contract, the
   running particle stands on its target.

**What is a computation.** The 62 certificates were found by a search outside Lean, about 30 CPU-minutes in
all, failed attempts included. The loop of `edcr_lap` was found by hand. Nothing rests on the search:
`EdcsCert.check` is evaluated by the kernel for each certificate, and `EdcsCert.fails` is the soundness proof.

**Not covered.**
* Programs with the straight table in `EdcrLeft`. So case (A) and case (B) are not excluded as a whole, and
  neither is the straight table. Of the programs that treat all directions alike, `b = s` is left in both
  cases, and `b = 3` is left in case (A) (`edcr_uniform`).
* Condition 4 of `EdcrLeft` when every corner view is answered between the neighbours: no connected
  start for the loop of `edcr_lap` was found in that case.
* Whether some program in `EdcrLeft` scatters all connected starts, or all those of at most 34 particles.
* A program that satisfies `EdcSolves P 6`: none is given.
* The other 825 tables of `EdcTable`. Nothing is proved about them here.
* `EdcConnectedRow` and its negation.
* Other readings of the scheduler: only `Silbot.EDAtOnce` is treated.
* Particles with a common orientation or a common chirality: the frames are chosen by the adversary.
* Whether 34 particles are needed: the number is not claimed sharp.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraightRest

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater (act)
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnected
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraight

/-! ## Corner views answered between the two neighbours, in every frame -/

/-- The six corner views with the answer between the two neighbours, as codes. -/
def edcrCorners : List (ℕ × ℕ) := [(17, 1), (68, 2), (272, 3), (1088, 4), (257, 5), (1028, 0)]

/-- The groups of answers `Ks`, each with the six corner answers added, and the corner answers alone. -/
def edcrBetween (Ks : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  edcrCorners :: Ks.map (edcrCorners ++ ·)

theorem edcr_corner_codes : ∀ y ∈ edcrCorners, ∀ (a : ZMod 6) (b : Bool), ∃ d : ZMod 6,
    (∀ x, Look.map ⟨a, b⟩ (code y.1) x = if x = d ∨ x = d + 2 then 1 else 0) ∧
      (edcsAns y.2).map (LocalOrientation.toGlobal ⟨a, b⟩) = some (d + 1) := by
  decide +kernel

/-- If every corner view is answered between the two neighbours, all six answers hold in every frame. -/
theorem edcr_corners {P : Program} (hV : ∀ d, P (edcsCornerView d) = .expand (d + 1))
    (σ : LocalOrientation) : ∀ y ∈ edcrCorners, RowsEventDriven.Fact P σ (y.1, edcsAns y.2) := by
  intro y hy
  obtain ⟨a, b⟩ := σ
  obtain ⟨d, h1, h2⟩ := edcr_corner_codes y hy a b
  unfold RowsEventDriven.Fact
  have h3 : Look.map ⟨a, b⟩ (code y.1) = fun x => if x = d ∨ x = d + 2 then 1 else 0 := funext h1
  simp only [h3, h2]
  exact hV d

theorem edcr_with {P : Program} (hV : ∀ d, P (edcsCornerView d) = .expand (d + 1))
    {K : List (ℕ × ℕ)} (h : EdcsHas P K) : EdcsHas P (edcrCorners ++ K) := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ, fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact edcr_corners hV σ y hy
  · exact h y hy

/-! ## Seven certificates defeat a program, whatever it answers to corners, forks and lines -/

/-- A checked certificate with at most 34 particles that uses the groups of answers `ks`. -/
def EdcrGood (C : EdcsCert) (ks : List (List (ℕ × ℕ))) : Prop :=
  C.check = true ∧ 0 < C.s.length ∧ C.s.length ≤ 34 ∧ C.ks = ks

theorem EdcrGood.fails {C : EdcsCert} {ks : List (List (ℕ × ℕ))} (h : EdcrGood C ks) {P : Program}
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) (hK : ∀ K ∈ ks, EdcsHas P K) : EdcsFails P 34 := by
  obtain ⟨a, b, c, rfl⟩ := h
  exact (EdcsCert.fails a b h1 hK).mono c

/-- Some corner view is not answered between its two neighbours: six certificates, for the two answers
`3`, `4` to a corner view and the three answers to a fork. -/
theorem edcr_six {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    {d : ZMod 6} (hV : P (edcsCornerView d) ≠ .expand (d + 1))
    {Ks : List (List (ℕ × ℕ))} (hK : ∀ K ∈ Ks, EdcsHas P K) {C30 C31 C36 C40 C41 C46 : EdcsCert}
    (c30 : EdcrGood C30 ([(17, 3)] :: [(273, 0)] :: Ks)) (c31 : EdcrGood C31 ([(17, 3)] :: [(273, 1)] :: Ks))
    (c36 : EdcrGood C36 ([(17, 3)] :: [(273, 6)] :: Ks)) (c40 : EdcrGood C40 ([(17, 4)] :: [(273, 0)] :: Ks))
    (c41 : EdcrGood C41 ([(17, 4)] :: [(273, 1)] :: Ks)) (c46 : EdcrGood C46 ([(17, 4)] :: [(273, 6)] :: Ks)) :
    EdcsFails P 34 := by
  have all : ∀ {a b : List (ℕ × ℕ)}, EdcsHas P a → EdcsHas P b → ∀ K ∈ a :: b :: Ks, EdcsHas P K := by
    intro a b ha hb K h
    rcases List.mem_cons.1 h with rfl | h
    · exact ha
    · rcases List.mem_cons.1 h with rfl | h
      · exact hb
      · exact hK K h
  rcases edcs_corner_cases hV with h | h | h | h
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact c30.fails h1 (all h hY)
    · exact c31.fails h1 (all h hY)
    · exact c36.fails h1 (all h hY)
  · rcases edcs_fork_cases P with hY | hY | hY
    · exact c40.fails h1 (all h hY)
    · exact c41.fails h1 (all h hY)
    · exact c46.fails h1 (all h hY)
  · exact (edcs_corner_toward h).mono (by decide)
  · exact (edcs_corner_stay h).mono (by decide)

/-- Every corner view is answered between its two neighbours: one certificate. -/
theorem edcr_one {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    (hV : ∀ d, P (edcsCornerView d) = .expand (d + 1)) {Ks : List (List (ℕ × ℕ))}
    (hK : ∀ K ∈ Ks, EdcsHas P K) {C : EdcsCert} (c : EdcrGood C (edcrBetween Ks)) : EdcsFails P 34 := by
  refine c.fails h1 fun K h => ?_
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨⟨0, false⟩, edcr_corners hV _⟩
  · obtain ⟨K', h', rfl⟩ := List.mem_map.1 h
    exact edcr_with hV (hK K' h')

/-- Both cases together: nothing is assumed about corners, forks and lines. -/
theorem edcr_seven {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    {Ks : List (List (ℕ × ℕ))} (hK : ∀ K ∈ Ks, EdcsHas P K) {C C30 C31 C36 C40 C41 C46 : EdcsCert}
    (c : EdcrGood C (edcrBetween Ks))
    (c30 : EdcrGood C30 ([(17, 3)] :: [(273, 0)] :: Ks)) (c31 : EdcrGood C31 ([(17, 3)] :: [(273, 1)] :: Ks))
    (c36 : EdcrGood C36 ([(17, 3)] :: [(273, 6)] :: Ks)) (c40 : EdcrGood C40 ([(17, 4)] :: [(273, 0)] :: Ks))
    (c41 : EdcrGood C41 ([(17, 4)] :: [(273, 1)] :: Ks)) (c46 : EdcrGood C46 ([(17, 4)] :: [(273, 6)] :: Ks)) :
    EdcsFails P 34 := by
  by_cases hV : ∀ d, P (edcsCornerView d) = .expand (d + 1)
  · exact edcr_one h1 hV hK c
  · obtain ⟨d, hV⟩ := not_forall.1 hV
    exact edcr_six h1 hV hK c30 c31 c36 c40 c41 c46

/-! ## The certificates -/

/-- A start of 9 particles: one neighbour expanded toward the particle is answered toward it; corner views
answered between the two neighbours, no fork. -/
def edcrToward1 : EdcsCert where
  s := [(12, 18), (12, 19), (13, 17), (13, 16), (14, 15), (14, 14), (15, 13), (16, 13), (17, 12)]
  a := [8224200, 2049201, 2179202, 8224203, 2179204, 8224205, 137206, 8708207, 133208, 0, 2, 5, 7, 8, 100,
    102, 105, 107, 108, 0, 2, 5, 7, 8, 133200, 8194202, 2179205, 133207, 1, 3, 0, 4, 6, 5, 7, 101, 103, 100,
    104, 106, 105, 107, 1, 3, 0, 4, 5, 6, 7, 2049200, 36203, 8194204, 137205, 512206, 11207, 512208, 2, 4,
    0, 6, 7, 8, 102, 104, 100, 106, 107, 108, 2, 4, 0, 6, 7, 8, 5, 3, 105, 5, 97205]
  b := [5, 97205, 103, 3]
  w := []
  ks := edcrBetween [[(3, 0)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0)]

theorem edcrToward1_ok : EdcrGood edcrToward1 (edcrBetween [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 15 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrToward30 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 13), (13, 17), (14, 15), (14, 12), (14, 17), (15, 12),
    (14, 18), (15, 18), (13, 19), (16, 17), (16, 16)]
  a := [8228200, 2059201, 2181202, 8741203, 8228204, 2059205, 133206, 141207, 544208, 512209, 2184210,
    8706211, 8194212, 2177213, 36214, 0, 4, 3, 5, 12, 7, 6, 8, 11, 14, 13, 100, 104, 103, 105, 112, 107,
    106, 108, 111, 114, 113, 0, 4, 5, 12, 7, 6, 3, 8, 11, 14, 13, 11200, 8194203, 2049205, 133206, 36207,
    133208, 2049211, 5, 2, 10, 11, 7, 9, 6, 8, 105, 102, 110, 111, 107, 109, 106, 108, 5, 2, 10, 11, 7, 9,
    6, 8, 2049206, 2049208, 36209, 11210, 512213, 36214, 0, 1, 3, 10, 9, 8, 13, 100, 101, 103, 110, 109,
    108, 113, 0, 1, 3, 10, 9, 8, 13, 6, 14, 106, 6, 97206]
  b := [6, 97206, 114, 14]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 0)]]
  fr := [(0, 7), (0, 6), (0, 2), (1, 5), (0, 7), (0, 6), (2, 1), (0, 8), (0, 9), (0, 0), (1, 0), (0, 11),
    (0, 0), (0, 10), (0, 0)]

theorem edcrToward30_ok : EdcrGood edcrToward30 ([(17, 3)] :: [(273, 0)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 3, the fork answered between two neighbours. -/
def edcrToward31 : EdcsCert where
  s := [(12, 21), (13, 21), (13, 22), (14, 20), (14, 22), (15, 20), (14, 19), (15, 21), (15, 18), (15, 17),
    (16, 16), (16, 15), (15, 15), (17, 14), (17, 13), (16, 13), (16, 12), (15, 12), (14, 13), (14, 14), (13,
    15)]
  a := [11200, 8736201, 2059202, 2189203, 8706204, 544205, 8226206, 2181207, 2181208, 8226209, 2181210,
    8736211, 11212, 2181213, 548214, 2057215, 548216, 139217, 8226218, 2177219, 8194220, 20, 1, 2, 18, 3, 4,
    17, 12, 8, 5, 15, 10, 14, 13, 120, 101, 102, 118, 103, 104, 117, 112, 108, 105, 115, 110, 114, 113, 20,
    1, 2, 18, 3, 4, 17, 12, 8, 5, 15, 10, 14, 13, 11201, 2049202, 512203, 133205, 512208, 512210, 2049212,
    512214, 36215, 11218, 2, 19, 12, 1, 9, 3, 16, 11, 5, 14, 10, 102, 119, 112, 101, 109, 103, 116, 111,
    105, 114, 110, 2, 12, 19, 1, 9, 3, 16, 5, 14, 10, 11, 512201, 11202, 11203, 512204, 512205, 36209,
    512210, 11211, 2049212, 2049213, 36214, 36219, 0, 2, 18, 1, 4, 19, 6, 7, 15, 8, 3, 11, 5, 14, 13, 10,
    100, 102, 118, 101, 104, 119, 106, 107, 115, 108, 103, 111, 105, 114, 113, 110, 0, 2, 18, 1, 4, 19, 6,
    7, 15, 8, 3, 11, 5, 14, 13, 10, 12, 9, 112, 12, 97212]
  b := [12, 97212, 109, 9]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 0)]]
  fr := [(0, 0), (1, 5), (0, 6), (1, 4), (0, 11), (0, 9), (0, 5), (0, 2), (0, 2), (0, 5), (0, 2), (1, 5),
    (2, 1), (0, 2), (0, 1), (0, 4), (0, 1), (0, 0), (0, 5), (0, 10), (0, 0)]

theorem edcrToward31_ok : EdcrGood edcrToward31 ([(17, 3)] :: [(273, 1)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 12 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 3, the fork answered by staying. -/
def edcrToward36 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 13), (13, 17), (14, 12), (14, 17), (15, 12), (15, 16),
    (15, 13), (15, 15)]
  a := [8226200, 2057201, 2181202, 548203, 8226204, 2057205, 139206, 8704207, 544208, 2177209, 2049210,
    36211, 1, 4, 2, 5, 6, 7, 8, 11, 101, 104, 102, 105, 106, 107, 108, 111, 1, 4, 2, 5, 6, 7, 8, 11,
    8194201, 11202, 36204, 2049207, 133208, 2049211, 4, 0, 1, 3, 10, 11, 9, 7, 104, 100, 101, 103, 110, 111,
    109, 107, 4, 0, 1, 3, 11, 10, 7, 9, 8194204, 133206, 2049207, 36209, 36210, 2049211, 4, 6, 2, 10, 7, 8,
    104, 106, 102, 110, 107, 108, 4, 6, 2, 10, 7, 8, 11, 9, 111, 11, 97211]
  b := [11, 97211, 109, 9]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 0)]]
  fr := [(0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (0, 0), (0, 3), (0, 9), (0, 10), (0, 0), (2, 1)]

theorem edcrToward36_ok : EdcrGood edcrToward36 ([(17, 3)] :: [(273, 6)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 15 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrToward40 : EdcsCert where
  s := [(12, 20), (13, 19), (14, 19), (15, 18), (15, 17), (14, 17), (16, 16), (14, 16), (16, 15), (17, 14),
    (17, 13), (16, 13), (16, 12), (15, 12), (14, 13)]
  a := [8194200, 140201, 8705202, 2176203, 8741204, 2058205, 2176206, 36207, 8227208, 2176209, 549210,
    2058211, 549212, 140213, 8194214, 14, 7, 5, 4, 8, 6, 114, 107, 105, 104, 108, 106, 14, 7, 5, 8, 6, 4,
    11204, 36205, 512206, 11207, 512208, 5, 1, 7, 3, 4, 105, 101, 107, 103, 104, 5, 1, 7, 3, 4, 2049201,
    2049204, 36205, 2049207, 36214, 0, 14, 1, 2, 13, 8, 4, 12, 11, 10, 9, 6, 100, 114, 101, 102, 113, 108,
    104, 112, 111, 110, 109, 106, 0, 14, 1, 2, 13, 8, 4, 12, 11, 10, 9, 6, 7, 5, 107, 7, 97207]
  b := [7, 97207, 105, 5]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 0)]]
  fr := [(0, 0), (0, 0), (0, 3), (0, 2), (1, 5), (0, 4), (0, 2), (2, 1), (0, 5), (0, 2), (0, 1), (0, 4), (0,
    1), (0, 0), (0, 0)]

theorem edcrToward40_ok : EdcrGood edcrToward40 ([(17, 4)] :: [(273, 0)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 13 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 4, the fork answered between two neighbours. -/
def edcrToward41 : EdcsCert where
  s := [(12, 13), (13, 12), (14, 12), (14, 13), (15, 13), (13, 14), (15, 14), (14, 15), (14, 16), (15, 16),
    (13, 17), (13, 18), (12, 17)]
  a := [8194200, 140201, 549202, 2187203, 549204, 8194205, 2176206, 8227207, 2187208, 512209, 8738210,
    2049211, 11212, 12, 5, 10, 7, 112, 105, 110, 107, 12, 5, 10, 7, 11205, 512207, 11210, 0, 5, 10, 1, 8, 4,
    9, 100, 105, 110, 101, 108, 104, 109, 0, 5, 10, 1, 8, 4, 9, 36200, 2049205, 2049208, 2049210, 36212, 0,
    10, 7, 8, 11, 2, 3, 6, 100, 110, 107, 108, 111, 102, 103, 106, 0, 10, 7, 8, 11, 2, 3, 6, 5, 12, 105, 5,
    97205]
  b := [5, 97205, 112, 12]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 0)]]
  fr := [(0, 0), (0, 0), (0, 1), (1, 2), (0, 1), (2, 1), (0, 2), (0, 5), (1, 2), (0, 0), (1, 1), (0, 0), (0,
    0)]

theorem edcrToward41_ok : EdcrGood edcrToward41 ([(17, 4)] :: [(273, 1)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 22 particles: one neighbour expanded toward the particle is answered toward it; the corner
view with the code 17 answered 4, the fork answered by staying. -/
def edcrToward46 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (14, 16), (13, 15), (13, 19), (14, 14), (14, 19), (15, 14),
    (14, 13), (14, 20), (15, 18), (15, 12), (15, 20), (16, 19), (17, 19), (18, 18), (18, 17), (19, 16), (19,
    15), (20, 14)]
  a := [8227200, 2058201, 2190202, 549203, 512204, 8227205, 2058206, 2190207, 8742208, 512209, 8227210,
    2058211, 133212, 133213, 8705214, 140215, 8705216, 2176217, 8227218, 2176219, 8227220, 133221, 0, 1, 3,
    6, 4, 12, 15, 16, 20, 19, 100, 101, 103, 106, 104, 112, 115, 116, 120, 119, 0, 1, 3, 6, 4, 12, 15, 16,
    20, 19, 8, 8194203, 133204, 36208, 36212, 2049215, 8, 11, 9, 4, 14, 15, 18, 108, 111, 109, 104, 114,
    115, 118, 8, 11, 9, 4, 14, 15, 18, 2049204, 2049208, 36209, 512218, 5, 10, 3, 8, 13, 9, 18, 17, 21, 105,
    110, 103, 108, 113, 109, 118, 117, 121, 5, 10, 3, 8, 13, 9, 18, 17, 21, 2, 7, 4, 12, 104, 4, 97204]
  b := [4, 97204, 112, 12]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 0)]]
  fr := [(0, 5), (0, 4), (1, 0), (0, 1), (2, 1), (0, 5), (0, 4), (1, 0), (1, 1), (0, 0), (0, 5), (0, 4), (0,
    0), (0, 0), (0, 3), (0, 0), (0, 3), (0, 2), (0, 5), (0, 2), (0, 5), (0, 0)]

theorem edcrToward46_ok : EdcrGood edcrToward46 ([(17, 4)] :: [(273, 6)] :: [[(3, 0)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 13 particles: one neighbour expanded toward the particle is answered two directions away from
it; corner views answered between the two neighbours, no fork. -/
def edcrTurn1 : EdcsCert where
  s := [(12, 21), (13, 20), (14, 20), (15, 19), (16, 19), (17, 18), (18, 18), (19, 17), (19, 16), (20, 15),
    (20, 14), (21, 13), (21, 12)]
  a := [8194200, 137201, 8708202, 137203, 8708204, 137205, 8708206, 2179207, 8224208, 2179209, 8224210,
    2179211, 36212, 2, 3, 4, 6, 8, 10, 9, 102, 103, 104, 106, 108, 110, 109, 2, 3, 4, 6, 8, 10, 9, 133202,
    11204, 137206, 133208, 2049210, 1, 4, 5, 6, 7, 11, 10, 101, 104, 105, 106, 107, 111, 110, 1, 4, 5, 6, 7,
    11, 10, 512201, 133204, 8194205, 2179206, 36207, 133210, 8194211, 1, 2, 4, 5, 6, 11, 8, 10, 101, 102,
    104, 105, 106, 111, 108, 110, 1, 4, 2, 5, 6, 11, 10, 8, 8194201, 8194202, 137203, 133204, 512205,
    8194206, 8194208, 2049209, 133210, 36211, 0, 1, 2, 3, 5, 6, 7, 11, 9, 12, 10, 100, 101, 102, 103, 105,
    106, 107, 111, 109, 112, 110, 0, 1, 2, 3, 5, 6, 7, 11, 9, 12, 10, 11207, 512209, 7, 9, 107, 109, 7, 9,
    4, 8]
  b := [104, 108, 384207, 24579209, 4, 8, 7, 9, 107, 109, 7, 9, 11207, 512209, 7, 9, 107, 109, 7, 9]
  w := []
  ks := edcrBetween [[(3, 2)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (0, 0), (1, 11), (0, 0), (0, 0),
    (0, 0)]

theorem edcrTurn1_ok : EdcrGood edcrTurn1 (edcrBetween [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 29 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrTurn30 : EdcsCert where
  s := [(12, 15), (13, 15), (13, 16), (14, 14), (14, 16), (14, 17), (15, 15), (13, 18), (16, 15), (13, 19),
    (14, 19), (14, 20), (15, 20), (13, 21), (16, 19), (17, 19), (18, 18), (19, 18), (18, 17), (20, 17), (20,
    16), (21, 15), (21, 14), (20, 14), (19, 15), (20, 13), (19, 13), (19, 12), (18, 12)]
  a := [11200, 8741201, 2059202, 133203, 8739204, 2181205, 141206, 8226207, 512208, 2057209, 548210,
    2184211, 8706212, 8194213, 141214, 8706215, 2186216, 8706217, 36218, 2177219, 8226220, 2177221, 544222,
    2184223, 8194224, 544225, 2059226, 544227, 11228, 0, 1, 2, 7, 13, 3, 6, 14, 15, 18, 27, 26, 17, 19, 22,
    100, 101, 102, 107, 113, 103, 106, 114, 115, 118, 127, 126, 117, 119, 122, 0, 2, 7, 13, 3, 1, 6, 14, 15,
    18, 27, 26, 17, 19, 22, 8194201, 133203, 36206, 11207, 11214, 512215, 2049217, 8194218, 133222, 2049226,
    36227, 9, 1, 10, 3, 12, 8, 15, 28, 26, 18, 25, 23, 21, 22, 109, 101, 110, 103, 112, 108, 115, 128, 126,
    118, 125, 123, 121, 122, 9, 1, 10, 3, 12, 8, 15, 28, 26, 18, 25, 23, 21, 22, 133201, 8194202, 11203,
    8194208, 11209, 2049210, 2049212, 8194215, 36218, 512221, 2049223, 36225, 133226, 512228, 2, 7, 1, 9, 4,
    10, 11, 12, 3, 6, 28, 8, 18, 14, 15, 26, 16, 17, 27, 20, 25, 23, 21, 102, 107, 101, 109, 104, 110, 111,
    112, 103, 106, 128, 108, 118, 114, 115, 126, 116, 117, 127, 120, 125, 123, 121, 2, 7, 1, 9, 4, 10, 11,
    12, 3, 6, 28, 8, 18, 14, 15, 26, 16, 17, 27, 20, 25, 23, 21, 11208, 512218, 8, 18, 108, 118, 8, 18, 5,
    24]
  b := [105, 124, 384208, 24579218, 5, 24, 8, 18, 108, 118, 8, 18, 11208, 512218, 8, 18, 108, 118, 8, 18]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 2)]]
  fr := [(0, 0), (1, 5), (0, 6), (0, 0), (1, 3), (0, 2), (0, 8), (0, 5), (2, 8), (0, 4), (0, 1), (1, 0), (0,
    11), (0, 0), (0, 8), (0, 11), (1, 2), (0, 11), (2, 11), (0, 10), (0, 5), (0, 10), (0, 9), (1, 0), (0,
    0), (0, 9), (0, 6), (0, 9), (0, 0)]

theorem edcrTurn30_ok : EdcrGood edcrTurn30 ([(17, 3)] :: [(273, 0)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 31 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 3, the fork answered between two neighbours. -/
def edcrTurn31 : EdcsCert where
  s := [(12, 19), (13, 18), (14, 18), (13, 17), (14, 19), (15, 17), (14, 16), (15, 19), (14, 15), (15, 20),
    (15, 14), (16, 20), (14, 21), (16, 14), (16, 21), (16, 15), (17, 21), (18, 20), (18, 19), (19, 18), (20,
    18), (19, 17), (21, 17), (18, 17), (22, 17), (23, 16), (23, 15), (24, 14), (24, 13), (23, 13), (23, 12)]
  a := [8194200, 2187201, 8740202, 8228203, 2059204, 133205, 2181206, 544207, 8228208, 2187209, 141210,
    544211, 8194212, 544213, 2059214, 2049215, 8704216, 2181217, 8228218, 2189219, 8704220, 548221, 141222,
    11223, 8704224, 2181225, 8228226, 2181227, 548228, 2059229, 36230, 3, 1, 8, 12, 10, 7, 9, 15, 14, 21,
    29, 103, 101, 108, 112, 110, 107, 109, 115, 114, 121, 129, 3, 1, 8, 12, 10, 7, 9, 15, 14, 21, 29, 36201,
    11203, 36207, 2049209, 36210, 8194214, 133215, 133221, 8194229, 1, 0, 6, 2, 4, 14, 13, 15, 7, 23, 21,
    20, 29, 24, 30, 26, 25, 28, 27, 101, 100, 106, 102, 104, 114, 113, 115, 107, 123, 121, 120, 129, 124,
    130, 126, 125, 128, 127, 1, 0, 6, 2, 4, 14, 13, 15, 7, 23, 21, 20, 29, 24, 30, 26, 25, 28, 27, 8194201,
    11202, 8194207, 11212, 36213, 512214, 2049215, 2049220, 8194221, 133223, 133229, 1, 3, 12, 2, 9, 14, 10,
    7, 11, 13, 15, 23, 16, 18, 17, 19, 29, 22, 20, 101, 103, 112, 102, 109, 114, 110, 107, 111, 113, 115,
    123, 116, 118, 117, 119, 129, 122, 120, 1, 3, 12, 2, 9, 14, 10, 7, 11, 13, 15, 23, 16, 18, 17, 19, 29,
    22, 20, 11215, 512223, 15, 23, 115, 123, 15, 23, 5, 21]
  b := [105, 121, 384215, 24579223, 5, 21, 15, 23, 115, 123, 15, 23, 11215, 512223, 15, 23, 115, 123, 15,
    23]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 2)]]
  fr := [(0, 0), (1, 2), (1, 3), (0, 7), (0, 6), (0, 0), (0, 2), (0, 9), (0, 7), (1, 2), (0, 8), (0, 9), (0,
    0), (0, 9), (0, 6), (2, 8), (0, 3), (0, 2), (0, 7), (1, 4), (0, 3), (0, 1), (0, 8), (2, 11), (0, 3), (0,
    2), (0, 7), (0, 2), (0, 1), (0, 6), (0, 0)]

theorem edcrTurn31_ok : EdcrGood edcrTurn31 ([(17, 3)] :: [(273, 1)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 27 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 3, the fork answered by staying. -/
def edcrTurn36 : EdcsCert where
  s := [(12, 15), (13, 15), (13, 16), (14, 14), (14, 16), (15, 14), (14, 17), (16, 13), (13, 18), (17, 13),
    (13, 19), (18, 12), (14, 19), (14, 20), (15, 20), (16, 19), (17, 19), (18, 18), (19, 18), (18, 17), (20,
    17), (20, 16), (21, 15), (21, 14), (20, 14), (19, 15), (18, 15)]
  a := [11200, 8742201, 2059202, 141203, 548204, 8704205, 2181206, 141207, 8226208, 8704209, 2057210,
    133211, 548212, 2057213, 8704214, 141215, 8704216, 2190217, 8704218, 36219, 2181220, 8226221, 2181222,
    544223, 141224, 8706225, 11226, 0, 8, 10, 3, 12, 7, 15, 9, 16, 26, 19, 18, 24, 20, 22, 100, 108, 110,
    103, 112, 107, 115, 109, 116, 126, 119, 118, 124, 120, 122, 0, 8, 10, 3, 12, 7, 15, 9, 16, 26, 19, 18,
    24, 20, 22, 1, 36201, 36203, 11207, 2049209, 11210, 2049212, 11215, 2049216, 8194219, 512220, 512222,
    36224, 2, 10, 7, 9, 19, 21, 24, 23, 22, 102, 110, 107, 109, 119, 121, 124, 123, 122, 2, 10, 7, 9, 19,
    21, 24, 22, 23, 8194202, 133207, 36208, 133209, 2049210, 36219, 133221, 512222, 11223, 8194226, 2, 8,
    10, 1, 4, 12, 13, 3, 5, 14, 7, 26, 19, 15, 11, 9, 16, 21, 20, 23, 22, 102, 108, 110, 101, 104, 112, 113,
    103, 105, 114, 107, 126, 119, 115, 111, 109, 116, 121, 120, 123, 122, 2, 8, 10, 1, 4, 12, 13, 3, 5, 14,
    7, 26, 19, 15, 11, 9, 16, 21, 20, 23, 22, 17, 512219, 11226, 26, 19, 126, 119, 26, 19, 6, 25]
  b := [106, 125, 384226, 24579219, 6, 25, 26, 19, 126, 119, 26, 19, 11226, 512219, 26, 19, 126, 119, 26,
    19]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 2)]]
  fr := [(0, 0), (1, 1), (0, 6), (0, 8), (0, 1), (0, 3), (0, 2), (0, 8), (0, 5), (0, 3), (0, 4), (0, 0), (0,
    1), (0, 4), (0, 3), (0, 8), (0, 3), (1, 0), (0, 3), (2, 11), (0, 2), (0, 5), (0, 2), (0, 9), (0, 8), (0,
    11), (2, 8)]

theorem edcrTurn36_ok : EdcrGood edcrTurn36 ([(17, 3)] :: [(273, 6)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 23 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrTurn40 : EdcsCert where
  s := [(12, 19), (13, 19), (14, 18), (15, 18), (14, 17), (15, 19), (16, 17), (13, 17), (16, 19), (17, 18),
    (18, 18), (19, 17), (20, 17), (19, 16), (21, 16), (21, 15), (22, 14), (23, 14), (22, 13), (24, 13), (21,
    13), (23, 12), (21, 12)]
  a := [11200, 8705201, 2188202, 8737203, 549204, 2058205, 133206, 11207, 8705208, 140209, 8705210, 2186211,
    8705212, 36213, 2176214, 8227215, 2184216, 8705217, 8739218, 133219, 2058220, 133221, 36222, 7, 3, 5, 6,
    8, 9, 10, 13, 11, 22, 15, 14, 17, 19, 107, 103, 105, 106, 108, 109, 110, 113, 111, 122, 115, 114, 117,
    119, 7, 5, 3, 6, 8, 9, 10, 13, 11, 22, 15, 14, 17, 19, 133203, 8194205, 36206, 2049209, 2049210, 36211,
    11213, 8194214, 512215, 133217, 1, 4, 2, 3, 6, 11, 13, 15, 20, 18, 16, 14, 101, 104, 102, 103, 106, 111,
    113, 115, 120, 118, 116, 114, 1, 4, 2, 3, 6, 11, 13, 15, 20, 18, 16, 14, 11201, 8194202, 8194203,
    133204, 11206, 512211, 512213, 512214, 36216, 133218, 8194220, 0, 1, 2, 5, 3, 9, 11, 10, 12, 18, 14, 21,
    16, 17, 100, 101, 102, 105, 103, 109, 111, 110, 112, 118, 114, 121, 116, 117, 0, 1, 2, 5, 3, 9, 11, 10,
    12, 18, 14, 21, 16, 17, 6, 13, 106, 113, 6, 13, 4, 20]
  b := [104, 120, 384206, 24579213, 4, 20, 6, 13, 106, 113, 6, 13, 11206, 512213, 6, 13, 106, 113, 6, 13]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 2)]]
  fr := [(0, 0), (0, 3), (1, 4), (1, 1), (0, 1), (0, 4), (2, 8), (0, 0), (0, 3), (0, 0), (0, 3), (1, 2), (0,
    3), (2, 11), (0, 2), (0, 5), (1, 0), (0, 3), (1, 3), (0, 0), (0, 4), (0, 0), (0, 0)]

theorem edcrTurn40_ok : EdcrGood edcrTurn40 ([(17, 4)] :: [(273, 0)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 30 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 4, the fork answered between two neighbours. -/
def edcrTurn41 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (13, 17), (13, 21), (14, 19), (14, 16), (14, 21), (14, 15),
    (15, 20), (15, 14), (16, 20), (16, 14), (16, 15), (17, 13), (18, 13), (19, 12), (20, 12), (20, 13), (21,
    13), (19, 14), (22, 12), (23, 12), (23, 13), (24, 13), (22, 14), (24, 14), (23, 15), (23, 16)]
  a := [8227200, 2058201, 2176202, 8736203, 8227204, 2058205, 133206, 2176207, 8705208, 8227209, 140210,
    140211, 512212, 8736213, 2049214, 140215, 8705216, 140217, 549218, 2189219, 8705220, 8194221, 140222,
    549223, 2185224, 549225, 8194226, 2176227, 8227228, 2049229, 1, 5, 9, 7, 6, 10, 14, 16, 21, 18, 22, 26,
    28, 29, 25, 101, 105, 109, 107, 106, 110, 114, 116, 121, 118, 122, 126, 128, 129, 125, 1, 5, 9, 7, 6,
    10, 14, 16, 21, 18, 22, 26, 28, 29, 25, 36206, 11207, 2049210, 512214, 36216, 11218, 2049221, 512222,
    11226, 512228, 4, 2, 7, 6, 10, 13, 14, 12, 15, 21, 18, 20, 26, 22, 28, 104, 102, 107, 106, 110, 113,
    114, 112, 115, 121, 118, 120, 126, 122, 128, 4, 2, 7, 6, 10, 13, 14, 12, 15, 21, 18, 20, 26, 22, 28,
    8194202, 133206, 133210, 11213, 11214, 133218, 133220, 512221, 36222, 8194226, 8194228, 0, 3, 2, 8, 11,
    10, 13, 16, 17, 18, 19, 20, 22, 23, 24, 28, 27, 100, 103, 102, 108, 111, 110, 113, 116, 117, 118, 119,
    120, 122, 123, 124, 128, 127, 0, 3, 2, 8, 11, 10, 13, 16, 17, 18, 19, 20, 22, 23, 24, 28, 27, 14, 21,
    114, 121, 14, 21, 6, 26]
  b := [106, 126, 384214, 24579221, 6, 26, 14, 21, 114, 121, 14, 21, 11214, 512221, 14, 21, 114, 121, 14,
    21]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 2)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 5), (0, 5), (0, 4), (0, 0), (0, 2), (0, 3), (0, 5), (0, 0), (0, 0), (0,
    0), (1, 5), (2, 8), (0, 0), (0, 3), (0, 0), (0, 1), (1, 4), (0, 3), (2, 11), (0, 0), (0, 1), (1, 0), (0,
    1), (0, 0), (0, 2), (0, 5), (0, 0)]

theorem edcrTurn41_ok : EdcrGood edcrTurn41 ([(17, 4)] :: [(273, 1)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: one neighbour expanded toward the particle is answered two directions away from
it; the corner view with the code 17 answered 4, the fork answered by staying. -/
def edcrTurn46 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (13, 17), (13, 21), (14, 19), (14, 16), (14, 21), (14, 15),
    (15, 20), (15, 14), (16, 20), (16, 14), (17, 19), (16, 15), (17, 13), (18, 13), (19, 12), (20, 12), (20,
    13), (21, 13), (19, 14), (21, 14), (20, 15)]
  a := [8227200, 2058201, 2176202, 8742203, 8227204, 2058205, 133206, 2176207, 8705208, 8227209, 140210,
    140211, 8705212, 8742213, 133214, 2049215, 140216, 8705217, 140218, 549219, 2190220, 549221, 8194222,
    2176223, 8194224, 0, 5, 7, 6, 11, 10, 15, 17, 22, 19, 21, 100, 105, 107, 106, 111, 110, 115, 117, 122,
    119, 121, 0, 5, 7, 6, 11, 10, 15, 17, 22, 19, 21, 3, 512203, 36206, 11207, 2049210, 512215, 36217,
    2049222, 1, 4, 2, 9, 7, 6, 10, 15, 12, 16, 14, 22, 101, 104, 102, 109, 107, 106, 110, 115, 112, 116,
    114, 122, 1, 4, 2, 9, 7, 6, 10, 15, 12, 16, 14, 22, 20, 8194202, 133206, 133210, 11215, 512222, 3, 2, 8,
    10, 17, 18, 23, 103, 102, 108, 110, 117, 118, 123, 3, 2, 8, 10, 17, 18, 23, 13, 15, 22, 115, 122, 15,
    22, 6, 24]
  b := [106, 124, 384215, 24579222, 6, 24, 15, 22, 115, 122, 15, 22, 11215, 512222, 15, 22, 115, 122, 15,
    22]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 2)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 1), (0, 5), (0, 4), (0, 0), (0, 2), (0, 3), (0, 5), (0, 0), (0, 0), (0,
    3), (1, 1), (0, 0), (2, 8), (0, 0), (0, 3), (0, 0), (0, 1), (1, 0), (0, 1), (2, 11), (0, 2), (0, 0)]

theorem edcrTurn46_ok : EdcrGood edcrTurn46 ([(17, 4)] :: [(273, 6)] :: [[(3, 2)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 15 particles: one neighbour expanded toward the particle is answered straight away; corner
views answered between the two neighbours, no fork. -/
def edcrAway1 : EdcsCert where
  s := [(12, 13), (13, 13), (14, 12), (15, 12), (15, 13), (16, 13), (16, 14), (17, 14), (17, 15), (16, 16),
    (16, 17), (15, 18), (14, 18), (13, 19), (12, 19)]
  a := [11200, 8708201, 137202, 546203, 2061204, 546205, 2061206, 546207, 2179208, 8224209, 2179210,
    8708211, 137212, 8708213, 11214, 0, 1, 13, 12, 3, 6, 9, 10, 7, 100, 101, 113, 112, 103, 106, 109, 110,
    107, 0, 1, 13, 12, 3, 6, 9, 10, 7, 11201, 2061203, 512206, 11207, 2049209, 36210, 8194212, 133213, 13,
    2, 3, 4, 5, 7, 8, 113, 102, 103, 104, 105, 107, 108, 13, 3, 2, 4, 5, 7, 8, 8194202, 137203, 512204,
    36205, 2061207, 512208, 11213, 1, 2, 13, 12, 5, 7, 10, 11, 4, 8, 9, 101, 102, 113, 112, 105, 107, 110,
    111, 104, 108, 109, 1, 2, 13, 12, 5, 7, 10, 11, 4, 8, 9, 8194200, 133201, 36204, 2049205, 8194207,
    36210, 2049211, 0, 1, 14, 11, 4, 6, 100, 101, 114, 111, 104, 106, 0, 1, 14, 11, 4, 6, 5, 10, 7, 107, 7,
    100207, 105, 5, 36205, 5, 3, 105, 5, 6145205]
  b := [5, 105, 110, 5, 10, 36205, 5, 7, 105, 103, 5, 3, 6145205, 110, 107, 10, 7, 2049207, 7, 103, 107, 3,
    7, 100207]
  w := []
  ks := edcrBetween [[(3, 3)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0,
    0), (0, 0), (0, 0)]

theorem edcrAway1_ok : EdcrGood edcrAway1 (edcrBetween [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrAway30 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (14, 17), (12, 18), (14, 18), (15, 18), (15, 19),
    (16, 19), (17, 18), (18, 18), (17, 17), (19, 17), (20, 17), (19, 16), (21, 16), (22, 16), (23, 15), (23,
    14), (22, 14), (22, 13), (21, 13), (23, 12)]
  a := [8226200, 2057201, 133202, 548203, 2186204, 548205, 8194206, 2059207, 548208, 2057209, 8704210,
    2188211, 8704212, 36213, 2188214, 8704215, 36216, 141217, 8704218, 2181219, 548220, 2059221, 8741222,
    11223, 133224, 1, 6, 2, 3, 5, 7, 8, 9, 10, 12, 16, 14, 23, 17, 21, 18, 24, 20, 101, 106, 102, 103, 105,
    107, 108, 109, 110, 112, 116, 114, 123, 117, 121, 118, 124, 120, 1, 6, 2, 3, 5, 7, 8, 9, 10, 12, 16, 14,
    23, 17, 21, 18, 24, 20, 11201, 512203, 133205, 2049207, 2049210, 8194212, 2049214, 36216, 11217,
    2049218, 512220, 8194221, 0, 1, 3, 4, 7, 5, 13, 11, 16, 14, 12, 15, 21, 22, 17, 20, 19, 18, 100, 101,
    103, 104, 107, 105, 113, 111, 116, 114, 112, 115, 121, 122, 117, 120, 119, 118, 0, 1, 3, 4, 7, 5, 13,
    11, 16, 14, 12, 15, 21, 22, 17, 20, 19, 18, 36200, 2049201, 11203, 133204, 512205, 8194206, 2049211,
    512212, 36213, 8194216, 512217, 2049219, 36220, 11221, 8194222, 133223, 133224, 0, 1, 6, 4, 3, 13, 11,
    10, 12, 16, 23, 17, 22, 24, 20, 19, 100, 101, 106, 104, 103, 113, 111, 110, 112, 116, 123, 117, 122,
    124, 120, 119, 0, 1, 6, 4, 3, 13, 11, 10, 12, 16, 23, 17, 22, 24, 20, 19, 11213, 512216, 13, 16, 113,
    116, 13, 16, 5, 21]
  b := [105, 121, 1536213, 27216, 5, 21, 13, 16, 113, 116, 13, 16, 11213, 512216, 13, 16, 113, 116, 13, 16]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 3)]]
  fr := [(0, 5), (0, 4), (0, 0), (0, 1), (1, 2), (0, 1), (0, 0), (0, 6), (0, 1), (0, 4), (0, 3), (1, 4), (0,
    3), (2, 3), (1, 4), (0, 3), (2, 0), (0, 8), (0, 3), (0, 2), (0, 1), (0, 6), (1, 5), (0, 0), (0, 0)]

theorem edcrAway30_ok : EdcrGood edcrAway30 ([(17, 3)] :: [(273, 0)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 20 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 3, the fork answered between two neighbours. -/
def edcrAway31 : EdcsCert where
  s := [(12, 13), (12, 14), (13, 14), (13, 15), (14, 13), (15, 13), (15, 14), (16, 12), (17, 12), (17, 13),
    (18, 13), (18, 14), (19, 14), (17, 15), (20, 13), (16, 15), (21, 13), (15, 16), (21, 14), (14, 16)]
  a := [36200, 2059201, 8738202, 2049203, 139204, 8740205, 2049206, 141207, 544208, 2059209, 544210,
    2185211, 8704212, 8704213, 141214, 139215, 548216, 8704217, 2049218, 11219, 1, 2, 4, 19, 5, 17, 13, 10,
    12, 14, 18, 101, 102, 104, 119, 105, 117, 113, 110, 112, 114, 118, 1, 2, 4, 19, 5, 17, 13, 10, 12, 14,
    18, 8194201, 11202, 512204, 11205, 133210, 8194212, 2049213, 36214, 2049217, 2049219, 1, 2, 3, 19, 5, 6,
    17, 11, 13, 14, 16, 101, 102, 103, 119, 105, 106, 117, 111, 113, 114, 116, 1, 2, 19, 3, 5, 6, 17, 13,
    11, 14, 16, 11201, 512202, 36203, 133205, 11206, 36211, 2049213, 36214, 2049216, 2049219, 1, 0, 4, 3,
    19, 5, 6, 7, 8, 9, 11, 13, 10, 12, 14, 16, 101, 100, 104, 103, 119, 105, 106, 107, 108, 109, 111, 113,
    110, 112, 114, 116, 1, 0, 4, 3, 19, 5, 6, 7, 8, 9, 11, 13, 10, 12, 14, 16, 11203, 512206, 3, 6, 103,
    106, 3, 6, 2, 15]
  b := [102, 115, 1536203, 27206, 2, 15, 3, 6, 103, 106, 3, 6, 11203, 512206, 3, 6, 103, 106, 3, 6]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 3)]]
  fr := [(0, 0), (0, 6), (1, 1), (2, 3), (0, 0), (1, 3), (2, 0), (0, 8), (0, 9), (0, 6), (0, 9), (1, 0), (0,
    3), (0, 3), (0, 8), (0, 0), (0, 1), (0, 3), (0, 0), (0, 0)]

theorem edcrAway31_ok : EdcrGood edcrAway31 ([(17, 3)] :: [(273, 1)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 18 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 3, the fork answered by staying. -/
def edcrAway36 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 13), (14, 15), (14, 12), (15, 12), (15, 13), (16, 13),
    (16, 14), (17, 12), (18, 12), (18, 13), (19, 13), (19, 14), (18, 15), (17, 15)]
  a := [8228200, 2057201, 2177202, 8704203, 8228204, 133205, 141206, 544207, 2059208, 8742209, 2049210,
    141211, 544212, 2057213, 548214, 2177215, 8706216, 11217, 0, 1, 2, 3, 6, 11, 13, 16, 14, 15, 100, 101,
    102, 103, 106, 111, 113, 116, 114, 115, 0, 1, 2, 3, 6, 11, 13, 16, 14, 15, 8194200, 11202, 2049203,
    36206, 36211, 133213, 512214, 2049216, 0, 4, 2, 5, 7, 8, 10, 12, 14, 100, 104, 102, 105, 107, 108, 110,
    112, 114, 0, 4, 2, 5, 7, 8, 10, 14, 12, 11200, 512202, 8194205, 36207, 11210, 11212, 512214, 0, 3, 6, 5,
    7, 10, 16, 11, 13, 12, 14, 100, 103, 106, 105, 107, 110, 116, 111, 113, 112, 114, 0, 3, 6, 5, 7, 10, 16,
    11, 13, 12, 14, 9, 11205, 512210, 5, 10, 105, 110, 5, 10, 2, 17]
  b := [102, 117, 1536205, 27210, 2, 17, 5, 10, 105, 110, 5, 10, 11205, 512210, 5, 10, 105, 110, 5, 10]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 3)]]
  fr := [(0, 7), (0, 4), (0, 10), (0, 3), (0, 7), (2, 3), (0, 8), (0, 9), (0, 6), (1, 1), (2, 0), (0, 8),
    (0, 9), (0, 4), (0, 1), (0, 10), (0, 11), (0, 0)]

theorem edcrAway36_ok : EdcrGood edcrAway36 ([(17, 3)] :: [(273, 6)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 26 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrAway40 : EdcsCert where
  s := [(12, 18), (13, 18), (14, 17), (15, 17), (14, 16), (15, 18), (13, 16), (15, 15), (16, 18), (16, 15),
    (15, 14), (16, 19), (14, 14), (16, 13), (17, 19), (16, 12), (18, 18), (19, 18), (20, 17), (21, 17), (20,
    16), (22, 16), (19, 16), (23, 16), (24, 15), (24, 14)]
  a := [11200, 8705201, 2186202, 549203, 8741204, 2058205, 11206, 2184207, 549208, 512209, 8741210, 2058211,
    11212, 2176213, 8705214, 36215, 140216, 8705217, 2184218, 8705219, 549220, 140221, 11222, 8705223,
    2176224, 36225, 0, 1, 12, 10, 3, 5, 15, 13, 9, 8, 14, 22, 20, 18, 19, 21, 25, 100, 101, 112, 110, 103,
    105, 115, 113, 109, 108, 114, 122, 120, 118, 119, 121, 125, 0, 1, 12, 3, 5, 15, 13, 10, 9, 8, 14, 22,
    20, 19, 18, 21, 25, 11201, 8194203, 512205, 8194208, 133209, 11210, 512213, 36218, 2049219, 11220,
    512221, 133222, 4, 2, 5, 7, 3, 13, 9, 17, 18, 19, 21, 23, 24, 104, 102, 105, 107, 103, 113, 109, 117,
    118, 119, 121, 123, 124, 2, 5, 7, 4, 3, 13, 9, 17, 18, 19, 21, 23, 24, 36202, 11204, 11205, 512207,
    2049209, 36213, 2049218, 6, 2, 1, 4, 5, 10, 11, 8, 13, 9, 22, 16, 18, 106, 102, 101, 104, 105, 110, 111,
    108, 113, 109, 122, 116, 118, 6, 2, 1, 4, 5, 10, 11, 8, 13, 9, 22, 16, 18, 11209, 512222, 9, 22, 109,
    122, 9, 22, 7, 20]
  b := [107, 120, 1536209, 27222, 7, 20, 9, 22, 109, 122, 9, 22, 11209, 512222, 9, 22, 109, 122, 9, 22]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 3)]]
  fr := [(0, 0), (0, 3), (1, 2), (0, 1), (1, 5), (0, 4), (0, 0), (1, 0), (0, 1), (2, 3), (1, 5), (0, 4), (0,
    0), (0, 2), (0, 3), (0, 0), (0, 0), (0, 3), (1, 0), (0, 3), (0, 1), (0, 0), (2, 0), (0, 3), (0, 2), (0,
    0)]

theorem edcrAway40_ok : EdcrGood edcrAway40 ([(17, 4)] :: [(273, 0)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 4, the fork answered between two neighbours. -/
def edcrAway41 : EdcsCert where
  s := [(12, 17), (13, 17), (13, 18), (14, 16), (14, 18), (15, 16), (14, 15), (14, 19), (15, 14), (15, 19),
    (16, 14), (15, 13), (15, 20), (16, 18), (17, 13), (18, 13), (19, 12), (20, 12), (20, 13), (21, 13), (19,
    14), (21, 14), (22, 14), (22, 15), (23, 15)]
  a := [11200, 8738201, 2058202, 2185203, 549204, 512205, 8227206, 2058207, 2187208, 8736209, 8705210,
    36211, 2049212, 133213, 140214, 8705215, 140216, 549217, 2185218, 549219, 8194220, 2058221, 549222,
    2058223, 512224, 0, 1, 2, 6, 4, 7, 11, 8, 9, 10, 13, 15, 16, 20, 18, 19, 21, 100, 101, 102, 106, 104,
    107, 111, 108, 109, 110, 113, 115, 116, 120, 118, 119, 121, 0, 1, 2, 6, 4, 7, 11, 8, 9, 10, 13, 15, 16,
    20, 18, 19, 21, 36201, 2049202, 2049204, 8194206, 133208, 133209, 133210, 36215, 36218, 2049220,
    2049221, 2, 6, 8, 3, 4, 9, 15, 18, 21, 23, 102, 106, 108, 103, 104, 109, 115, 118, 121, 123, 2, 6, 8, 3,
    4, 9, 15, 18, 21, 23, 8194200, 11202, 8194203, 133206, 512207, 2049208, 2049209, 36211, 36213, 512215,
    2049218, 11221, 512223, 0, 6, 1, 2, 7, 3, 11, 8, 12, 10, 14, 13, 9, 15, 20, 17, 18, 23, 22, 24, 100,
    106, 101, 102, 107, 103, 111, 108, 112, 110, 114, 113, 109, 115, 120, 117, 118, 123, 122, 124, 0, 6, 1,
    2, 7, 3, 11, 8, 12, 10, 14, 13, 9, 15, 20, 17, 18, 23, 22, 24, 11213, 512220, 13, 20, 113, 120, 13, 20,
    5, 21]
  b := [105, 121, 1536213, 27220, 5, 21, 13, 20, 113, 120, 13, 20, 11213, 512220, 13, 20, 113, 120, 13, 20]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 3)]]
  fr := [(0, 0), (1, 1), (0, 4), (1, 0), (0, 1), (0, 0), (0, 5), (0, 4), (1, 2), (1, 5), (0, 3), (0, 0), (0,
    0), (2, 3), (0, 0), (0, 3), (0, 0), (0, 1), (1, 0), (0, 1), (2, 0), (0, 4), (0, 1), (0, 4), (0, 0)]

theorem edcrAway41_ok : EdcrGood edcrAway41 ([(17, 4)] :: [(273, 1)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: one neighbour expanded toward the particle is answered straight away; the
corner view with the code 17 answered 4, the fork answered by staying. -/
def edcrAway46 : EdcsCert where
  s := [(12, 13), (13, 13), (13, 14), (14, 12), (14, 14), (14, 15), (15, 15), (15, 16), (16, 14), (16, 16),
    (16, 17), (17, 17), (18, 16), (19, 16), (20, 15), (21, 15), (20, 14), (22, 14), (19, 14), (21, 13), (21,
    12)]
  a := [11200, 8742201, 2058202, 133203, 549204, 2058205, 8742206, 2058207, 133208, 549209, 2058210,
    8705211, 140212, 8705213, 2190214, 8705215, 8742216, 133217, 11218, 2176219, 36220, 2, 3, 7, 12, 18, 13,
    19, 15, 17, 102, 103, 107, 112, 118, 113, 119, 115, 117, 2, 3, 7, 12, 18, 13, 19, 15, 17, 1, 16, 512201,
    2049212, 36216, 512217, 36218, 11219, 0, 1, 4, 8, 9, 11, 12, 16, 20, 19, 100, 101, 104, 108, 109, 111,
    112, 116, 120, 119, 0, 1, 4, 8, 9, 11, 12, 16, 20, 19, 11201, 512204, 8194209, 11216, 512219, 1, 5, 10,
    9, 18, 19, 17, 101, 105, 110, 109, 118, 119, 117, 1, 5, 10, 9, 18, 19, 17, 6, 14, 11208, 512218, 8, 18,
    108, 118, 8, 18, 4, 16]
  b := [104, 116, 1536208, 27218, 4, 16, 8, 18, 108, 118, 8, 18, 11208, 512218, 8, 18, 108, 118, 8, 18]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 3)]]
  fr := [(0, 0), (1, 1), (0, 4), (0, 0), (0, 1), (0, 4), (1, 1), (0, 4), (2, 3), (0, 1), (0, 4), (0, 3), (0,
    0), (0, 3), (1, 0), (0, 3), (1, 1), (0, 0), (2, 0), (0, 2), (0, 0)]

theorem edcrAway46_ok : EdcrGood edcrAway46 ([(17, 4)] :: [(273, 6)] :: [[(3, 3)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 9 particles: one neighbour expanded toward the particle is answered by staying; corner views
answered between the two neighbours, no fork. -/
def edcrWait1 : EdcsCert where
  s := [(12, 18), (12, 19), (13, 17), (13, 16), (14, 15), (14, 14), (15, 13), (16, 13), (17, 12)]
  a := [8224200, 2049201, 2179202, 8224203, 2179204, 8224205, 137206, 8708207, 133208, 0, 2, 5, 7, 8, 100,
    102, 105, 107, 108, 0, 2, 5, 7, 8, 133200, 8194202, 2179205, 133207, 1, 3, 0, 4, 6, 5, 7, 101, 103, 100,
    104, 106, 105, 107, 1, 3, 0, 4, 5, 6, 7, 2049200, 36203, 8194204, 137205, 512206, 11207, 512208, 2, 4,
    0, 6, 7, 8, 102, 104, 100, 106, 107, 108, 2, 4, 0, 6, 7, 8, 5, 3, 105, 5, 102205]
  b := [5, 102205, 103, 3]
  w := []
  ks := edcrBetween [[(3, 6)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0)]

theorem edcrWait1_ok : EdcrGood edcrWait1 (edcrBetween [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 15 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrWait30 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 13), (13, 17), (14, 15), (14, 12), (14, 17), (15, 12),
    (14, 18), (15, 18), (13, 19), (16, 17), (16, 16)]
  a := [8228200, 2059201, 2181202, 8741203, 8228204, 2059205, 133206, 141207, 544208, 512209, 2184210,
    8706211, 8194212, 2177213, 36214, 0, 4, 3, 5, 12, 7, 6, 8, 11, 14, 13, 100, 104, 103, 105, 112, 107,
    106, 108, 111, 114, 113, 0, 4, 5, 12, 7, 6, 3, 8, 11, 14, 13, 11200, 8194203, 2049205, 133206, 36207,
    133208, 2049211, 5, 2, 10, 11, 7, 9, 6, 8, 105, 102, 110, 111, 107, 109, 106, 108, 5, 2, 10, 11, 7, 9,
    6, 8, 2049206, 2049208, 36209, 11210, 512213, 36214, 0, 1, 3, 10, 9, 8, 13, 100, 101, 103, 110, 109,
    108, 113, 0, 1, 3, 10, 9, 8, 13, 6, 14, 106, 6, 102206]
  b := [6, 102206, 114, 14]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 6)]]
  fr := [(0, 7), (0, 6), (0, 2), (1, 5), (0, 7), (0, 6), (2, 1), (0, 8), (0, 9), (0, 0), (1, 0), (0, 11),
    (0, 0), (0, 10), (0, 0)]

theorem edcrWait30_ok : EdcrGood edcrWait30 ([(17, 3)] :: [(273, 0)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 3, the fork answered between two neighbours. -/
def edcrWait31 : EdcsCert where
  s := [(12, 21), (13, 21), (13, 22), (14, 20), (14, 22), (15, 20), (14, 19), (15, 21), (15, 18), (15, 17),
    (16, 16), (16, 15), (15, 15), (17, 14), (17, 13), (16, 13), (16, 12), (15, 12), (14, 13), (14, 14), (13,
    15)]
  a := [11200, 8736201, 2059202, 2189203, 8706204, 544205, 8226206, 2181207, 2181208, 8226209, 2181210,
    8736211, 11212, 2181213, 548214, 2057215, 548216, 139217, 8226218, 2177219, 8194220, 20, 1, 2, 18, 3, 4,
    17, 12, 8, 5, 15, 10, 14, 13, 120, 101, 102, 118, 103, 104, 117, 112, 108, 105, 115, 110, 114, 113, 20,
    1, 2, 18, 3, 4, 17, 12, 8, 5, 15, 10, 14, 13, 11201, 2049202, 512203, 133205, 512208, 512210, 2049212,
    512214, 36215, 11218, 2, 19, 12, 1, 9, 3, 16, 11, 5, 14, 10, 102, 119, 112, 101, 109, 103, 116, 111,
    105, 114, 110, 2, 12, 19, 1, 9, 3, 16, 5, 14, 10, 11, 512201, 11202, 11203, 512204, 512205, 36209,
    512210, 11211, 2049212, 2049213, 36214, 36219, 0, 2, 18, 1, 4, 19, 6, 7, 15, 8, 3, 11, 5, 14, 13, 10,
    100, 102, 118, 101, 104, 119, 106, 107, 115, 108, 103, 111, 105, 114, 113, 110, 0, 2, 18, 1, 4, 19, 6,
    7, 15, 8, 3, 11, 5, 14, 13, 10, 12, 9, 112, 12, 102212]
  b := [12, 102212, 109, 9]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 6)]]
  fr := [(0, 0), (1, 5), (0, 6), (1, 4), (0, 11), (0, 9), (0, 5), (0, 2), (0, 2), (0, 5), (0, 2), (1, 5),
    (2, 1), (0, 2), (0, 1), (0, 4), (0, 1), (0, 0), (0, 5), (0, 10), (0, 0)]

theorem edcrWait31_ok : EdcrGood edcrWait31 ([(17, 3)] :: [(273, 1)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 12 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 3, the fork answered by staying. -/
def edcrWait36 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (13, 13), (13, 17), (14, 12), (14, 17), (15, 12), (15, 16),
    (15, 13), (15, 15)]
  a := [8226200, 2057201, 2181202, 548203, 8226204, 2057205, 139206, 8704207, 544208, 2177209, 2049210,
    36211, 1, 4, 2, 5, 6, 7, 8, 11, 101, 104, 102, 105, 106, 107, 108, 111, 1, 4, 2, 5, 6, 7, 8, 11,
    8194201, 11202, 36204, 2049207, 133208, 2049211, 4, 0, 1, 3, 10, 11, 9, 7, 104, 100, 101, 103, 110, 111,
    109, 107, 4, 0, 1, 3, 11, 10, 7, 9, 8194204, 133206, 2049207, 36209, 36210, 2049211, 4, 6, 2, 10, 7, 8,
    104, 106, 102, 110, 107, 108, 4, 6, 2, 10, 7, 8, 11, 9, 111, 11, 102211]
  b := [11, 102211, 109, 9]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 6)]]
  fr := [(0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (0, 0), (0, 3), (0, 9), (0, 10), (0, 0), (2, 1)]

theorem edcrWait36_ok : EdcrGood edcrWait36 ([(17, 3)] :: [(273, 6)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 15 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrWait40 : EdcsCert where
  s := [(12, 20), (13, 19), (14, 19), (15, 18), (15, 17), (14, 17), (16, 16), (14, 16), (16, 15), (17, 14),
    (17, 13), (16, 13), (16, 12), (15, 12), (14, 13)]
  a := [8194200, 140201, 8705202, 2176203, 8741204, 2058205, 2176206, 36207, 8227208, 2176209, 549210,
    2058211, 549212, 140213, 8194214, 14, 7, 5, 4, 8, 6, 114, 107, 105, 104, 108, 106, 14, 7, 5, 8, 6, 4,
    11204, 36205, 512206, 11207, 512208, 5, 1, 7, 3, 4, 105, 101, 107, 103, 104, 5, 1, 7, 3, 4, 2049201,
    2049204, 36205, 2049207, 36214, 0, 14, 1, 2, 13, 8, 4, 12, 11, 10, 9, 6, 100, 114, 101, 102, 113, 108,
    104, 112, 111, 110, 109, 106, 0, 14, 1, 2, 13, 8, 4, 12, 11, 10, 9, 6, 7, 5, 107, 7, 102207]
  b := [7, 102207, 105, 5]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 6)]]
  fr := [(0, 0), (0, 0), (0, 3), (0, 2), (1, 5), (0, 4), (0, 2), (2, 1), (0, 5), (0, 2), (0, 1), (0, 4), (0,
    1), (0, 0), (0, 0)]

theorem edcrWait40_ok : EdcrGood edcrWait40 ([(17, 4)] :: [(273, 0)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 13 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 4, the fork answered between two neighbours. -/
def edcrWait41 : EdcsCert where
  s := [(12, 13), (13, 12), (14, 12), (14, 13), (15, 13), (13, 14), (15, 14), (14, 15), (14, 16), (15, 16),
    (13, 17), (13, 18), (12, 17)]
  a := [8194200, 140201, 549202, 2187203, 549204, 8194205, 2176206, 8227207, 2187208, 512209, 8738210,
    2049211, 11212, 12, 5, 10, 7, 112, 105, 110, 107, 12, 5, 10, 7, 11205, 512207, 11210, 0, 5, 10, 1, 8, 4,
    9, 100, 105, 110, 101, 108, 104, 109, 0, 5, 10, 1, 8, 4, 9, 36200, 2049205, 2049208, 2049210, 36212, 0,
    10, 7, 8, 11, 2, 3, 6, 100, 110, 107, 108, 111, 102, 103, 106, 0, 10, 7, 8, 11, 2, 3, 6, 5, 12, 105, 5,
    102205]
  b := [5, 102205, 112, 12]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 6)]]
  fr := [(0, 0), (0, 0), (0, 1), (1, 2), (0, 1), (2, 1), (0, 2), (0, 5), (1, 2), (0, 0), (1, 1), (0, 0), (0,
    0)]

theorem edcrWait41_ok : EdcrGood edcrWait41 ([(17, 4)] :: [(273, 1)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 22 particles: one neighbour expanded toward the particle is answered by staying; the corner
view with the code 17 answered 4, the fork answered by staying. -/
def edcrWait46 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (14, 16), (13, 15), (13, 19), (14, 14), (14, 19), (15, 14),
    (14, 13), (14, 20), (15, 18), (15, 12), (15, 20), (16, 19), (17, 19), (18, 18), (18, 17), (19, 16), (19,
    15), (20, 14)]
  a := [8227200, 2058201, 2190202, 549203, 512204, 8227205, 2058206, 2190207, 8742208, 512209, 8227210,
    2058211, 133212, 133213, 8705214, 140215, 8705216, 2176217, 8227218, 2176219, 8227220, 133221, 0, 1, 3,
    6, 4, 12, 15, 16, 20, 19, 100, 101, 103, 106, 104, 112, 115, 116, 120, 119, 0, 1, 3, 6, 4, 12, 15, 16,
    20, 19, 8, 8194203, 133204, 36208, 36212, 2049215, 8, 11, 9, 4, 14, 15, 18, 108, 111, 109, 104, 114,
    115, 118, 8, 11, 9, 4, 14, 15, 18, 2049204, 2049208, 36209, 512218, 5, 10, 3, 8, 13, 9, 18, 17, 21, 105,
    110, 103, 108, 113, 109, 118, 117, 121, 5, 10, 3, 8, 13, 9, 18, 17, 21, 2, 7, 4, 12, 104, 4, 102204]
  b := [4, 102204, 112, 12]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 6)]]
  fr := [(0, 5), (0, 4), (1, 0), (0, 1), (2, 1), (0, 5), (0, 4), (1, 0), (1, 1), (0, 0), (0, 5), (0, 4), (0,
    0), (0, 0), (0, 3), (0, 0), (0, 3), (0, 2), (0, 5), (0, 2), (0, 5), (0, 0)]

theorem edcrWait46_ok : EdcrGood edcrWait46 ([(17, 4)] :: [(273, 6)] :: [[(3, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 8 particles: one neighbour expanded elsewhere is answered two directions away from it; corner
views answered between the two neighbours, no fork. -/
def edcrBodyTurn1 : EdcsCert where
  s := [(16, 12), (16, 13), (15, 14), (15, 15), (14, 16), (14, 17), (13, 18), (12, 18)]
  a := [36200, 2179201, 8224202, 2179203, 8224204, 2179205, 8708206, 11207, 1, 2, 3, 4, 6, 101, 102, 103,
    104, 106, 1, 2, 3, 4, 6, 8194201, 133204, 137206, 0, 1, 7, 4, 100, 101, 107, 104, 0, 1, 7, 4, 36201,
    36202, 2049203, 2049204, 1, 2, 6, 4, 5, 101, 102, 106, 104, 105, 1, 2, 6, 4, 5, 36205, 2049206, 5, 3,
    105, 5, 16385205, 5, 103, 3, 1025203]
  b := [6, 3, 105, 106, 5, 6, 16385205, 5, 105, 5, 36205, 2049206, 5, 105, 5, 16385205, 5, 103, 3, 1025203]
  w := [3, 5, 6]
  ks := edcrBetween [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (0, 0), (0, 0), (2, 8), (0, 0), (2, 0), (0, 0), (0, 0)]

theorem edcrBodyTurn1_ok : EdcrGood edcrBodyTurn1 (edcrBetween [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 16 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrBodyTurn30 : EdcsCert where
  s := [(14, 13), (15, 13), (15, 14), (16, 12), (14, 15), (17, 12), (14, 16), (17, 13), (13, 17), (15, 16),
    (13, 18), (12, 19), (12, 20), (13, 20), (13, 21), (14, 19)]
  a := [11200, 8741201, 2181202, 139203, 8226204, 548205, 2188206, 2049207, 8226208, 512209, 2181210,
    8226211, 2057212, 8741213, 2049214, 133215, 0, 3, 5, 2, 4, 7, 8, 11, 12, 15, 14, 100, 103, 105, 102,
    104, 107, 108, 111, 112, 115, 114, 0, 3, 5, 2, 4, 7, 8, 11, 12, 15, 14, 512202, 36203, 11204, 11208,
    8194212, 3, 1, 2, 4, 8, 13, 12, 103, 101, 102, 104, 108, 113, 112, 3, 1, 2, 4, 8, 13, 12, 8194201,
    36202, 133205, 2049207, 8194213, 133215, 5, 1, 2, 6, 9, 10, 15, 13, 105, 101, 102, 106, 109, 110, 115,
    113, 5, 1, 2, 6, 9, 10, 15, 13, 36209, 2049215, 9, 7, 109, 9, 16385209, 9, 107, 7, 1025207]
  b := [15, 7, 109, 115, 9, 15, 16385209, 9, 109, 9, 36209, 2049215, 9, 109, 9, 16385209, 9, 107, 7,
    1025207]
  w := [7, 9, 15]
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (1, 5), (0, 2), (0, 0), (0, 5), (0, 1), (1, 4), (3, 8), (0, 5), (3, 0), (0, 2), (0, 5), (0,
    4), (1, 5), (0, 0), (0, 0)]

theorem edcrBodyTurn30_ok : EdcrGood edcrBodyTurn30 ([(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 12 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 3, the fork answered between two neighbours. -/
def edcrBodyTurn31 : EdcsCert where
  s := [(14, 12), (14, 13), (13, 14), (15, 13), (15, 14), (14, 15), (16, 14), (14, 16), (16, 15), (13, 17),
    (15, 16), (12, 17)]
  a := [36200, 2187201, 8194202, 548203, 2185204, 8228205, 548206, 2185207, 2181208, 8706209, 8704210,
    11211, 1, 2, 3, 11, 6, 7, 9, 8, 101, 102, 103, 111, 106, 107, 109, 108, 1, 2, 3, 11, 6, 7, 9, 8,
    8194201, 512203, 133206, 8194207, 1, 3, 7, 101, 103, 107, 1, 3, 7, 36201, 2049202, 36203, 512207, 11209,
    0, 1, 3, 6, 4, 5, 9, 10, 7, 100, 101, 103, 106, 104, 105, 109, 110, 107, 0, 1, 3, 6, 4, 5, 9, 10, 7,
    2049209, 36211, 11, 2, 111, 11, 16385211, 11, 102, 2, 1025202]
  b := [9, 2, 111, 109, 11, 9, 16385211, 11, 111, 11, 36211, 2049209, 11, 111, 11, 16385211, 11, 102, 2,
    1025202]
  w := [2, 9, 11]
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (1, 2), (3, 8), (0, 1), (1, 0), (0, 7), (0, 1), (1, 0), (0, 2), (0, 11), (0, 3), (3, 0)]

theorem edcrBodyTurn31_ok : EdcrGood edcrBodyTurn31 ([(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 3, the fork answered by staying. -/
def edcrBodyTurn36 : EdcsCert where
  s := [(15, 13), (14, 14), (16, 13), (14, 15), (17, 12), (13, 16), (18, 12), (13, 17), (18, 13), (12, 18),
    (17, 14), (19, 13), (12, 19), (17, 15), (19, 14), (13, 19), (20, 14), (13, 20), (20, 15), (14, 20), (19,
    16), (14, 21), (18, 16), (13, 22), (12, 22)]
  a := [139200, 8226201, 8706202, 2177203, 139204, 8226205, 548206, 2177207, 2190208, 8226209, 8228210,
    544211, 2057212, 2049213, 2057214, 544215, 544216, 2057217, 2177218, 548219, 8706220, 2177221, 11222,
    8706223, 11224, 6, 17, 22, 19, 18, 21, 23, 106, 117, 122, 119, 118, 121, 123, 6, 17, 22, 19, 18, 21, 23,
    133206, 133217, 512218, 512219, 2049222, 2049223, 6, 11, 14, 22, 19, 16, 17, 24, 20, 18, 106, 111, 114,
    122, 119, 116, 117, 124, 120, 118, 6, 11, 14, 22, 19, 16, 17, 24, 20, 18, 8, 133208, 8194217, 133219,
    512220, 11222, 0, 1, 4, 2, 3, 5, 7, 9, 8, 10, 12, 15, 22, 19, 17, 20, 23, 100, 101, 104, 102, 103, 105,
    107, 109, 108, 110, 112, 115, 122, 119, 117, 120, 123, 0, 1, 4, 2, 3, 5, 7, 9, 8, 10, 12, 15, 22, 19,
    17, 20, 23, 2049219, 36222, 22, 13, 122, 22, 16385222, 22, 113, 13, 1025213]
  b := [19, 13, 122, 119, 22, 19, 16385222, 22, 122, 22, 36222, 2049219, 22, 122, 22, 16385222, 22, 113, 13,
    1025213]
  w := [13, 19, 22]
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (0, 5), (0, 11), (0, 10), (0, 0), (0, 5), (0, 1), (0, 10), (1, 0), (0, 5), (0, 7), (0, 9),
    (0, 4), (3, 8), (0, 4), (0, 9), (0, 9), (0, 4), (0, 10), (0, 1), (0, 11), (0, 10), (3, 0), (0, 11), (0,
    0)]

theorem edcrBodyTurn36_ok : EdcrGood edcrBodyTurn36 ([(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrBodyTurn40 : EdcsCert where
  s := [(14, 14), (13, 15), (15, 14), (13, 16), (16, 13), (12, 17), (17, 13), (12, 18), (18, 12), (13, 18),
    (19, 12), (13, 19), (19, 13), (14, 19), (18, 14), (20, 13), (15, 18), (20, 14), (21, 14), (21, 15), (20,
    16), (20, 17), (19, 18), (19, 19), (18, 18)]
  a := [140200, 8227201, 8705202, 2176203, 140204, 8227205, 8705206, 2058207, 140208, 549209, 549210,
    2058211, 2188212, 8705213, 8194214, 549215, 133216, 2058217, 549218, 2176219, 8227220, 2176221, 8739222,
    2049223, 11224, 1, 2, 3, 5, 8, 6, 10, 12, 14, 15, 16, 13, 17, 18, 20, 24, 21, 22, 101, 102, 103, 105,
    108, 106, 110, 112, 114, 115, 116, 113, 117, 118, 120, 124, 121, 122, 1, 2, 3, 5, 8, 6, 10, 12, 14, 15,
    16, 13, 17, 18, 20, 24, 21, 22, 133202, 8194203, 36206, 133210, 8194212, 2049214, 36217, 2049220,
    512222, 11224, 0, 4, 2, 3, 7, 12, 11, 17, 20, 100, 104, 102, 103, 107, 112, 111, 117, 120, 0, 4, 2, 3,
    7, 12, 11, 17, 20, 11202, 36203, 133212, 133220, 2, 3, 10, 12, 6, 9, 24, 19, 20, 22, 23, 102, 103, 110,
    112, 106, 109, 124, 119, 120, 122, 123, 2, 3, 10, 12, 6, 9, 24, 19, 20, 22, 23, 36216, 2049224, 16, 14,
    116, 16, 16385216, 16, 114, 14, 1025214]
  b := [24, 14, 116, 124, 16, 24, 16385216, 16, 116, 16, 36216, 2049224, 16, 116, 16, 16385216, 16, 114, 14,
    1025214]
  w := [14, 16, 24]
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (0, 5), (0, 3), (0, 2), (0, 0), (0, 5), (0, 3), (0, 4), (0, 0), (0, 1), (0, 1), (0, 4), (1,
    4), (0, 3), (3, 8), (0, 1), (3, 0), (0, 4), (0, 1), (0, 2), (0, 5), (0, 2), (1, 3), (0, 0), (0, 0)]

theorem edcrBodyTurn40_ok : EdcrGood edcrBodyTurn40 ([(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 12 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 4, the fork answered between two neighbours. -/
def edcrBodyTurn41 : EdcsCert where
  s := [(15, 12), (15, 13), (14, 14), (16, 13), (13, 14), (12, 15), (12, 16), (13, 16), (13, 17), (14, 17),
    (14, 18), (15, 16)]
  a := [36200, 2189201, 8705202, 512203, 140204, 8227205, 2058206, 549207, 2058208, 8736209, 2049210,
    133211, 1, 3, 7, 101, 103, 107, 1, 3, 7, 512201, 2049207, 1, 2, 7, 8, 11, 9, 101, 102, 107, 108, 111,
    109, 1, 7, 2, 8, 11, 9, 36201, 36202, 2049203, 2049207, 133209, 0, 4, 5, 6, 1, 2, 7, 9, 10, 100, 104,
    105, 106, 101, 102, 107, 109, 110, 0, 4, 5, 6, 1, 2, 7, 9, 10, 2049209, 36211, 11, 3, 111, 11, 16385211,
    11, 103, 3, 1025203]
  b := [9, 3, 111, 109, 11, 9, 16385211, 11, 111, 11, 36211, 2049209, 11, 111, 11, 16385211, 11, 103, 3,
    1025203]
  w := [3, 9, 11]
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (1, 4), (0, 3), (3, 8), (0, 0), (0, 5), (0, 4), (0, 1), (0, 4), (1, 5), (0, 0), (3, 0)]

theorem edcrBodyTurn41_ok : EdcrGood edcrBodyTurn41 ([(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 16 particles: one neighbour expanded elsewhere is answered two directions away from it; the
corner view with the code 17 answered 4, the fork answered by staying. -/
def edcrBodyTurn46 : EdcsCert where
  s := [(16, 13), (15, 14), (17, 13), (15, 15), (18, 12), (14, 16), (16, 15), (14, 17), (13, 18), (15, 17),
    (13, 19), (12, 20), (14, 19), (12, 21), (13, 21), (13, 22)]
  a := [140200, 8227201, 8705202, 2190203, 133204, 8227205, 512206, 2190207, 8227208, 512209, 2190210,
    8227211, 512212, 2058213, 549214, 2049215, 0, 2, 8, 11, 12, 100, 102, 108, 111, 112, 0, 2, 8, 11, 12,
    133202, 1, 6, 13, 14, 15, 101, 106, 113, 114, 115, 1, 6, 13, 14, 15, 3, 133203, 2049206, 133212,
    8194214, 4, 3, 5, 2, 9, 12, 14, 104, 103, 105, 102, 109, 112, 114, 4, 3, 5, 2, 9, 12, 14, 7, 10, 36209,
    2049212, 9, 6, 109, 9, 16385209, 9, 106, 6, 1025206]
  b := [12, 6, 109, 112, 9, 12, 16385209, 9, 109, 9, 36209, 2049212, 9, 109, 9, 16385209, 9, 106, 6,
    1025206]
  w := [6, 9, 12]
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 1)]]
  fr := [(0, 0), (0, 5), (0, 3), (1, 0), (0, 0), (0, 5), (3, 8), (1, 0), (0, 5), (3, 0), (1, 0), (0, 5), (0,
    0), (0, 4), (0, 1), (0, 0)]

theorem edcrBodyTurn46_ok : EdcrGood edcrBodyTurn46 ([(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 9 particles: one neighbour expanded elsewhere is answered toward it; corner views answered
between the two neighbours, no fork. -/
def edcrBodyToward1 : EdcsCert where
  s := [(16, 12), (16, 13), (15, 14), (15, 15), (14, 16), (14, 17), (13, 18), (13, 19), (12, 20)]
  a := [36200, 2179201, 8224202, 2179203, 8224204, 2179205, 8224206, 2179207, 8194208, 1, 2, 3, 4, 6, 7,
    101, 102, 103, 104, 106, 107, 1, 2, 3, 4, 6, 7, 8194201, 133204, 2049206, 36207, 0, 1, 4, 5, 7, 8, 100,
    101, 104, 105, 107, 108, 0, 1, 4, 5, 7, 8, 36201, 36202, 2049203, 2049204, 133205, 8194207, 1, 2, 5, 7,
    4, 101, 102, 105, 107, 104, 1, 2, 5, 7, 4, 2049205, 6, 5, 105, 5, 65205, 3, 5, 103, 3, 65203]
  b := [106, 6, 105, 5, 2049206, 36205, 6, 5, 105, 5, 2049205, 3, 5, 103, 105, 3, 5, 65205, 5, 103, 3,
    65203]
  w := [3, 5, 6]
  ks := edcrBetween [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0)]

theorem edcrBodyToward1_ok : EdcrGood edcrBodyToward1 (edcrBetween [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 19 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrBodyToward30 : EdcsCert where
  s := [(12, 13), (13, 13), (13, 14), (14, 12), (15, 12), (15, 13), (16, 13), (16, 14), (15, 15), (17, 14),
    (17, 15), (18, 15), (18, 16), (17, 17), (17, 18), (16, 19), (15, 19), (15, 18), (14, 18)]
  a := [11200, 8737201, 2049202, 139203, 548204, 2059205, 548206, 2186207, 8194208, 548209, 2059210, 548211,
    2177212, 8228213, 2177214, 8706215, 2057216, 548217, 11218, 0, 1, 2, 7, 8, 18, 15, 100, 101, 102, 107,
    108, 118, 115, 0, 2, 1, 8, 7, 18, 15, 36201, 2049202, 133207, 8194208, 2049215, 4, 1, 6, 7, 8, 17, 16,
    14, 15, 104, 101, 106, 107, 108, 117, 116, 114, 115, 4, 1, 6, 7, 8, 17, 14, 15, 16, 8194201, 133204,
    133206, 11207, 36208, 2049215, 36216, 2049218, 4, 3, 1, 6, 5, 7, 8, 9, 10, 11, 12, 13, 16, 15, 104, 103,
    101, 106, 105, 107, 108, 109, 110, 111, 112, 113, 116, 115, 4, 3, 1, 6, 5, 7, 8, 9, 10, 11, 12, 13, 16,
    15, 2049208, 18, 8, 108, 8, 65208, 2, 8, 102, 2, 65202]
  b := [118, 18, 108, 8, 2049218, 36208, 18, 8, 108, 8, 2049208, 2, 8, 102, 108, 2, 8, 65208, 8, 102, 2,
    65202]
  w := [2, 8, 18]
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (1, 1), (3, 2), (0, 0), (0, 1), (0, 6), (0, 1), (1, 2), (3, 2), (0, 1), (0, 6), (0, 1), (0,
    10), (0, 7), (0, 10), (0, 11), (0, 4), (0, 1), (0, 0)]

theorem edcrBodyToward30_ok : EdcrGood edcrBodyToward30 ([(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 22 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 3, the fork answered between two neighbours. -/
def edcrBodyToward31 : EdcsCert where
  s := [(15, 13), (14, 14), (16, 13), (14, 15), (16, 14), (17, 12), (13, 16), (18, 12), (13, 17), (18, 13),
    (12, 18), (19, 13), (19, 14), (20, 14), (20, 15), (19, 16), (19, 17), (18, 18), (18, 19), (17, 18), (17,
    17), (16, 17)]
  a := [139200, 8226201, 8740202, 2177203, 2049204, 141205, 8226206, 544207, 2177208, 2059209, 8194210,
    548211, 2057212, 544213, 2177214, 8228215, 2177216, 8740217, 2049218, 2059219, 548220, 11221, 5, 2, 4,
    8, 9, 11, 12, 13, 20, 14, 19, 16, 17, 105, 102, 104, 108, 109, 111, 112, 113, 120, 114, 119, 116, 117,
    5, 2, 4, 8, 9, 11, 12, 13, 20, 14, 19, 16, 17, 133202, 36205, 512208, 8194209, 512211, 36212, 512214,
    133216, 8194217, 2049219, 133220, 2, 1, 3, 6, 7, 9, 10, 11, 8, 21, 12, 15, 17, 16, 18, 102, 101, 103,
    106, 107, 109, 110, 111, 108, 121, 112, 115, 117, 116, 118, 2, 1, 3, 6, 9, 10, 11, 7, 8, 21, 12, 15, 17,
    16, 18, 11202, 2049204, 11207, 8194208, 36209, 512211, 36212, 2049215, 2049216, 512217, 133221, 2, 0, 5,
    9, 7, 11, 21, 8, 12, 20, 15, 17, 14, 16, 102, 100, 105, 109, 107, 111, 121, 108, 112, 120, 115, 117,
    114, 116, 2, 0, 5, 9, 7, 11, 21, 8, 12, 20, 15, 17, 14, 16, 2049221, 19, 21, 121, 21, 65221, 4, 21, 104,
    4, 65204]
  b := [119, 19, 121, 21, 2049219, 36221, 19, 21, 121, 21, 2049221, 4, 21, 104, 121, 4, 21, 65221, 21, 104,
    4, 65204]
  w := [4, 19, 21]
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (0, 5), (1, 3), (0, 10), (3, 2), (0, 8), (0, 5), (0, 9), (0, 10), (0, 6), (0, 0), (0, 1),
    (0, 4), (0, 9), (0, 10), (0, 7), (0, 10), (1, 3), (0, 0), (0, 6), (0, 1), (3, 2)]

theorem edcrBodyToward31_ok : EdcrGood edcrBodyToward31 ([(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 23 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 3, the fork answered by staying. -/
def edcrBodyToward36 : EdcsCert where
  s := [(14, 15), (13, 16), (15, 15), (13, 17), (16, 14), (12, 18), (17, 14), (12, 19), (17, 15), (18, 13),
    (13, 19), (19, 13), (13, 20), (19, 14), (20, 12), (14, 20), (20, 14), (14, 21), (15, 19), (20, 15), (16,
    19), (21, 15), (17, 18)]
  a := [141200, 8228201, 8706202, 2177203, 141204, 8228205, 8742206, 2057207, 2049208, 141209, 544210,
    8742211, 2057212, 2057213, 133214, 8742215, 544216, 2049217, 141218, 2057219, 8704220, 512221, 133222,
    4, 9, 14, 8, 13, 12, 16, 18, 19, 20, 17, 104, 109, 114, 108, 113, 112, 116, 118, 119, 120, 117, 4, 9,
    14, 8, 13, 12, 16, 18, 19, 20, 17, 6, 15, 36204, 2049206, 36209, 8194212, 133215, 36216, 11218, 8194219,
    2049220, 0, 1, 9, 6, 18, 15, 16, 22, 19, 100, 101, 109, 106, 118, 115, 116, 122, 119, 0, 1, 9, 6, 18,
    15, 16, 22, 19, 36200, 36206, 2049208, 2049215, 36218, 512219, 11222, 0, 4, 2, 3, 5, 7, 6, 10, 18, 15,
    12, 22, 21, 19, 100, 104, 102, 103, 105, 107, 106, 110, 118, 115, 112, 122, 121, 119, 0, 4, 2, 3, 5, 7,
    6, 10, 18, 15, 12, 22, 21, 19, 11, 2049222, 20, 22, 122, 22, 65222, 8, 22, 108, 8, 65208]
  b := [120, 20, 122, 22, 2049220, 36222, 20, 22, 122, 22, 2049222, 8, 22, 108, 122, 8, 22, 65222, 22, 108,
    8, 65208]
  w := [8, 20, 22]
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 8), (0, 7), (0, 11), (0, 10), (0, 8), (0, 7), (1, 1), (0, 4), (3, 2), (0, 8), (0, 9), (1, 1),
    (0, 4), (0, 4), (0, 0), (1, 1), (0, 9), (0, 0), (0, 8), (0, 4), (0, 3), (0, 0), (3, 2)]

theorem edcrBodyToward36_ok : EdcrGood edcrBodyToward36 ([(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 17 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrBodyToward40 : EdcsCert where
  s := [(13, 13), (12, 14), (14, 13), (12, 15), (15, 12), (16, 12), (16, 13), (15, 14), (17, 13), (17, 14),
    (18, 14), (18, 15), (17, 16), (17, 17), (16, 16), (16, 18), (15, 18)]
  a := [140200, 8227201, 8705202, 2049203, 140204, 549205, 2184206, 8194207, 549208, 2058209, 549210,
    2176211, 8739212, 2176213, 11214, 8705215, 11216, 1, 4, 6, 8, 9, 14, 11, 13, 101, 104, 106, 108, 109,
    114, 111, 113, 1, 4, 8, 6, 9, 14, 11, 13, 8194206, 133208, 133209, 8194214, 0, 2, 5, 7, 8, 6, 14, 10,
    16, 100, 102, 105, 107, 108, 106, 114, 110, 116, 0, 2, 5, 7, 8, 6, 14, 10, 16, 36202, 36206, 2049207,
    36214, 2049216, 3, 2, 6, 9, 14, 12, 15, 103, 102, 106, 109, 114, 112, 115, 3, 2, 6, 9, 14, 12, 15,
    2049214, 16, 14, 114, 14, 65214, 7, 14, 107, 7, 65207]
  b := [116, 16, 114, 14, 2049216, 36214, 16, 14, 114, 14, 2049214, 7, 14, 107, 114, 7, 14, 65214, 14, 107,
    7, 65207]
  w := [7, 14, 16]
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (0, 5), (0, 3), (0, 0), (0, 0), (0, 1), (1, 0), (3, 2), (0, 1), (0, 4), (0, 1), (0, 2), (1,
    3), (0, 2), (3, 2), (0, 3), (0, 0)]

theorem edcrBodyToward40_ok : EdcrGood edcrBodyToward40 ([(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 13 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 4, the fork answered between two neighbours. -/
def edcrBodyToward41 : EdcsCert where
  s := [(14, 12), (14, 13), (13, 14), (15, 13), (13, 15), (12, 16), (12, 17), (13, 17), (13, 18), (14, 16),
    (14, 18), (14, 19), (15, 17)]
  a := [36200, 2189201, 8227202, 512203, 2176204, 8227205, 2058206, 8740207, 2058208, 133209, 8740210,
    2049211, 133212, 1, 2, 3, 4, 9, 101, 102, 103, 104, 109, 1, 2, 3, 4, 9, 512201, 11204, 512209, 1, 4, 9,
    12, 101, 104, 109, 112, 1, 4, 9, 12, 36201, 2049203, 133204, 36209, 2049212, 0, 1, 4, 5, 6, 7, 9, 8, 10,
    11, 100, 101, 104, 105, 106, 107, 109, 108, 110, 111, 0, 1, 4, 5, 6, 7, 9, 8, 10, 11, 2049209, 12, 9,
    109, 9, 65209, 3, 9, 103, 3, 65203]
  b := [112, 12, 109, 9, 2049212, 36209, 12, 9, 109, 9, 2049209, 3, 9, 103, 109, 3, 9, 65209, 9, 103, 3,
    65203]
  w := [3, 9, 12]
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (1, 4), (0, 5), (3, 2), (0, 2), (0, 5), (0, 4), (1, 3), (0, 4), (3, 2), (1, 3), (0, 0), (0,
    0)]

theorem edcrBodyToward41_ok : EdcrGood edcrBodyToward41 ([(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 16 particles: one neighbour expanded elsewhere is answered toward it; the corner view with
the code 17 answered 4, the fork answered by staying. -/
def edcrBodyToward46 : EdcsCert where
  s := [(14, 12), (14, 13), (13, 14), (15, 13), (12, 14), (15, 14), (14, 15), (16, 14), (16, 15), (17, 15),
    (17, 16), (16, 17), (16, 18), (15, 17), (15, 19), (14, 19)]
  a := [36200, 2190201, 8705202, 549203, 11204, 2190205, 8194206, 549207, 2058208, 549209, 2176210, 8742211,
    2176212, 11213, 8705214, 11215, 0, 2, 6, 8, 13, 10, 12, 100, 102, 106, 108, 113, 110, 112, 0, 2, 6, 8,
    13, 10, 12, 1, 11201, 36202, 2049206, 133208, 8194213, 4, 2, 7, 13, 15, 14, 104, 102, 107, 113, 115,
    114, 4, 2, 7, 13, 15, 14, 8194202, 36213, 2049215, 1, 2, 3, 8, 13, 9, 101, 102, 103, 108, 113, 109, 1,
    2, 3, 8, 13, 9, 5, 11, 2049213, 15, 13, 113, 13, 65213, 6, 13, 106, 6, 65206]
  b := [115, 15, 113, 13, 2049215, 36213, 15, 13, 113, 13, 2049213, 6, 13, 106, 113, 6, 13, 65213, 13, 106,
    6, 65206]
  w := [6, 13, 15]
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 5)]]
  fr := [(0, 0), (1, 0), (0, 3), (0, 1), (0, 0), (1, 0), (3, 2), (0, 1), (0, 4), (0, 1), (0, 2), (1, 1), (0,
    2), (3, 2), (0, 3), (0, 0)]

theorem edcrBodyToward46_ok : EdcrGood edcrBodyToward46 ([(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 5)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 13 particles: one neighbour expanded elsewhere is answered by staying; corner views answered
between the two neighbours, no fork. -/
def edcrBodyWait1 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 20), (14, 19), (15, 19), (16, 18), (17, 18), (18, 17), (18, 16), (19, 15),
    (19, 14), (20, 13), (20, 12)]
  a := [36200, 2061201, 8708202, 137203, 8708204, 137205, 8708206, 2179207, 8224208, 2179209, 8224210,
    2179211, 36212, 5, 8, 9, 105, 108, 109, 5, 8, 9, 8708205, 133208, 8194209, 0, 1, 3, 4, 6, 9, 10, 8, 11,
    100, 101, 103, 104, 106, 109, 110, 108, 111, 0, 1, 3, 4, 6, 9, 10, 8, 11, 36201, 512203, 2061206,
    2049208, 36209, 36210, 8194211, 1, 2, 5, 9, 6, 11, 10, 101, 102, 105, 109, 106, 111, 110, 1, 2, 5, 9, 6,
    11, 10, 11200, 546201, 2049202, 11204, 512205, 36206, 8194209, 2049210, 133211, 0, 1, 2, 3, 4, 9, 6, 12,
    10, 8, 100, 101, 102, 103, 104, 109, 106, 112, 110, 108, 0, 1, 2, 3, 4, 9, 6, 12, 10, 8, 2049206, 7, 5,
    105, 5, 16390205, 6, 11, 106, 111, 6, 11, 70206]
  b := [107, 7, 8224207, 7, 107, 7, 2179207, 7, 5, 16390205, 5, 6, 16390205, 70206]
  w := []
  ks := edcrBetween [[(3, 1)], [(2048, 6)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
    0)]

theorem edcrBodyWait1_ok : EdcrGood edcrBodyWait1 (edcrBetween [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 30 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 3, the fork answered toward a neighbour. -/
def edcrBodyWait30 : EdcsCert where
  s := [(12, 16), (13, 16), (13, 17), (14, 17), (14, 18), (15, 16), (15, 18), (16, 16), (15, 15), (15, 19),
    (16, 14), (16, 19), (17, 14), (17, 18), (18, 13), (18, 18), (19, 13), (18, 19), (20, 12), (17, 20), (21,
    12), (17, 21), (21, 13), (18, 21), (22, 13), (22, 14), (21, 15), (21, 16), (22, 16), (20, 17)]
  a := [11200, 548201, 2059202, 8739203, 2059204, 2184205, 544206, 512207, 8226208, 2057209, 139210,
    8706211, 8706212, 139213, 141214, 548215, 8706216, 2177217, 141218, 8226219, 544220, 2057221, 2059222,
    512223, 544224, 2177225, 8228226, 2186227, 512228, 8194229, 1, 2, 4, 5, 9, 10, 7, 19, 15, 17, 23, 29,
    27, 28, 101, 102, 104, 105, 109, 110, 107, 119, 115, 117, 123, 129, 127, 128, 1, 2, 4, 9, 10, 7, 5, 19,
    15, 17, 23, 29, 27, 28, 133201, 2049202, 8194204, 11205, 512207, 8194209, 36210, 133215, 133217, 11219,
    133227, 8194229, 0, 2, 1, 8, 9, 19, 12, 7, 15, 17, 29, 27, 100, 102, 101, 108, 109, 119, 112, 107, 115,
    117, 129, 127, 0, 2, 1, 8, 9, 19, 12, 7, 15, 17, 29, 27, 11201, 11202, 11207, 36208, 11209, 36212,
    512215, 512217, 512219, 2049227, 11229, 2, 4, 1, 8, 3, 9, 10, 6, 19, 12, 5, 11, 21, 14, 16, 15, 17, 18,
    20, 22, 26, 27, 24, 25, 102, 104, 101, 108, 103, 109, 110, 106, 119, 112, 105, 111, 121, 114, 116, 115,
    117, 118, 120, 122, 126, 127, 124, 125, 2, 4, 1, 8, 3, 9, 10, 6, 19, 12, 5, 11, 21, 14, 16, 15, 17, 18,
    20, 22, 26, 27, 24, 25, 11206, 6, 13, 29, 106, 129, 6, 29, 4102229, 113, 13, 11206, 512213, 13, 113, 13,
    36213, 13, 113, 13, 8194213, 13, 7, 107, 7, 70207, 113, 13, 512213, 6, 13, 106, 113, 6, 13, 36213]
  b := [13, 29, 4102229, 113, 13, 2049213, 13, 7, 70207, 113, 13, 36213]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 0), (0, 1), (0, 6), (1, 3), (0, 6), (1, 0), (0, 9), (3, 2), (0, 5), (0, 4), (0, 0), (0, 11),
    (0, 11), (0, 0), (0, 8), (0, 1), (0, 11), (0, 10), (0, 8), (0, 5), (0, 9), (0, 4), (0, 6), (0, 0), (0,
    9), (0, 10), (0, 7), (1, 2), (0, 0), (3, 5)]

theorem edcrBodyWait30_ok : EdcrGood edcrBodyWait30 ([(17, 3)] :: [(273, 0)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 3, the fork answered between two neighbours. -/
def edcrBodyWait31 : EdcsCert where
  s := [(12, 16), (13, 15), (14, 15), (14, 16), (15, 14), (16, 14), (16, 15), (17, 13), (18, 13), (19, 12),
    (20, 12), (20, 13), (19, 14), (19, 15), (20, 15), (18, 16), (18, 17), (17, 16), (19, 17), (16, 17), (16,
    18)]
  a := [8194200, 139201, 8738202, 2049203, 141204, 8740205, 2049206, 141207, 8706208, 141209, 544210,
    2177211, 8228212, 2185213, 512214, 8738215, 2057216, 141217, 512218, 8226219, 2049220, 1, 2, 3, 4, 6,
    19, 7, 8, 16, 101, 102, 103, 104, 106, 119, 107, 108, 116, 1, 2, 3, 4, 6, 19, 7, 8, 16, 36201, 512202,
    36204, 11206, 11207, 512208, 8194216, 11219, 2, 4, 20, 8, 7, 16, 14, 102, 104, 120, 108, 107, 116, 114,
    2, 4, 20, 8, 7, 16, 14, 36202, 2049203, 11204, 512207, 11208, 512216, 11220, 1, 0, 2, 3, 4, 5, 7, 17,
    16, 8, 15, 9, 12, 13, 18, 10, 11, 101, 100, 102, 103, 104, 105, 107, 117, 116, 108, 115, 109, 112, 113,
    118, 110, 111, 1, 0, 2, 3, 4, 5, 7, 17, 16, 8, 15, 9, 12, 13, 18, 10, 11, 11203, 3, 19, 20, 103, 120, 3,
    20, 4102220, 119, 19, 11203, 512219, 19, 119, 19, 36219, 19, 119, 19, 8194219, 19, 6, 106, 6, 70206,
    119, 19, 512219, 3, 19, 103, 119, 3, 19, 36219]
  b := [19, 20, 4102220, 119, 19, 2049219, 19, 6, 70206, 119, 19, 36219]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 0), (0, 0), (1, 1), (0, 0), (0, 8), (1, 3), (3, 2), (0, 8), (0, 11), (0, 8), (0, 9), (0, 10),
    (0, 7), (1, 0), (0, 0), (1, 1), (0, 4), (0, 8), (0, 0), (0, 5), (3, 5)]

theorem edcrBodyWait31_ok : EdcrGood edcrBodyWait31 ([(17, 3)] :: [(273, 1)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 24 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 3, the fork answered by staying. -/
def edcrBodyWait36 : EdcsCert where
  s := [(12, 15), (12, 16), (13, 14), (13, 16), (14, 14), (13, 17), (14, 17), (14, 18), (15, 16), (15, 18),
    (15, 15), (15, 19), (16, 14), (16, 19), (16, 13), (17, 18), (17, 12), (18, 18), (18, 12), (19, 17), (18,
    13), (20, 17), (21, 16), (21, 15)]
  a := [8228200, 2059201, 141202, 548203, 512204, 2059205, 8742206, 2057207, 2181208, 544209, 8226210,
    2057211, 2177212, 8704213, 8228214, 141215, 141216, 8704217, 544218, 141219, 2049220, 8704221, 2181222,
    36223, 1, 5, 7, 11, 14, 16, 15, 18, 17, 21, 23, 22, 101, 105, 107, 111, 114, 116, 115, 118, 117, 121,
    123, 122, 1, 5, 7, 11, 14, 16, 15, 18, 17, 21, 23, 22, 8194201, 8194205, 8194207, 8194211, 11215,
    2049217, 133218, 0, 2, 3, 7, 9, 13, 15, 17, 100, 102, 103, 107, 109, 113, 115, 117, 0, 2, 3, 7, 9, 13,
    15, 17, 6, 36202, 8194203, 8194206, 8194209, 133215, 1, 5, 3, 2, 6, 10, 8, 11, 9, 15, 18, 19, 101, 105,
    103, 102, 106, 110, 108, 111, 109, 115, 118, 119, 1, 5, 3, 2, 6, 10, 8, 11, 9, 15, 18, 19, 2049208, 12,
    8, 4, 108, 104, 8, 4, 22204, 112, 12, 36212, 2049208, 12, 112, 12, 512212, 12, 112, 12, 8194212, 12, 20,
    120, 20, 1030220, 112, 12, 36212, 12, 8, 112, 108, 12, 8, 512212]
  b := [12, 4, 22204, 112, 12, 11212, 12, 20, 1030220, 112, 12, 512212]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 7), (0, 6), (0, 8), (0, 1), (3, 1), (0, 6), (1, 1), (0, 4), (0, 2), (0, 9), (0, 5), (0, 4), (0,
    10), (0, 3), (0, 7), (0, 8), (0, 8), (0, 3), (0, 9), (0, 8), (3, 4), (0, 3), (0, 2), (0, 0)]

theorem edcrBodyWait36_ok : EdcrGood edcrBodyWait36 ([(17, 3)] :: [(273, 6)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 34 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 4, the fork answered toward a neighbour. -/
def edcrBodyWait40 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (13, 15), (13, 19), (14, 17), (14, 19), (14, 20), (15, 18),
    (15, 20), (13, 21), (15, 21), (16, 19), (12, 21), (16, 21), (17, 20), (18, 20), (18, 21), (19, 19), (20,
    19), (21, 18), (21, 17), (22, 16), (22, 15), (23, 14), (23, 13), (22, 13), (22, 12), (21, 12), (20, 13),
    (20, 14), (19, 13), (18, 14)]
  a := [8227200, 2058201, 2176202, 8739203, 36204, 2058205, 133206, 8741207, 2186208, 133209, 8741210,
    8705211, 2058212, 133213, 11214, 8705215, 140216, 8737217, 2049218, 140219, 8705220, 2176221, 8227222,
    2176223, 8227224, 2176225, 549226, 2058227, 549228, 140229, 8739230, 2049231, 140232, 8194233, 0, 1, 2,
    3, 5, 11, 7, 9, 12, 13, 15, 16, 33, 18, 32, 19, 30, 31, 29, 22, 21, 28, 24, 23, 26, 100, 101, 102, 103,
    105, 111, 107, 109, 112, 113, 115, 116, 133, 118, 132, 119, 130, 131, 129, 122, 121, 128, 124, 123, 126,
    0, 1, 2, 3, 5, 11, 9, 7, 12, 13, 15, 16, 33, 18, 32, 19, 30, 31, 29, 22, 21, 28, 24, 23, 26, 8194201,
    36202, 133203, 36205, 8194207, 133209, 11211, 512212, 36213, 2049216, 8194219, 133222, 512224, 2049230,
    11231, 36232, 11, 6, 12, 10, 9, 16, 17, 32, 30, 19, 31, 22, 20, 111, 106, 112, 110, 109, 116, 117, 132,
    130, 119, 131, 122, 120, 11, 6, 12, 10, 9, 16, 17, 32, 30, 19, 31, 22, 20, 512206, 2049209, 8194210,
    2049211, 11212, 512215, 8194216, 36217, 2049218, 133219, 2049222, 36230, 2049231, 36233, 1, 3, 5, 14,
    11, 4, 2, 8, 7, 12, 10, 15, 33, 13, 16, 19, 17, 18, 30, 24, 22, 27, 25, 101, 103, 105, 114, 111, 104,
    102, 108, 107, 112, 110, 115, 133, 113, 116, 119, 117, 118, 130, 124, 122, 127, 125, 1, 3, 5, 14, 11, 4,
    2, 8, 7, 12, 10, 15, 33, 13, 16, 19, 17, 18, 30, 24, 22, 27, 25, 2049213, 9, 13, 6, 113, 106, 13, 6,
    22206, 109, 9, 36209, 2049213, 9, 109, 9, 512209, 9, 109, 9, 8194209, 9, 31, 131, 31, 1030231, 109, 9,
    36209, 9, 13, 109, 113, 9, 13, 512209]
  b := [9, 6, 22206, 109, 9, 11209, 9, 31, 1030231, 109, 9, 512209]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 3), (0, 0), (0, 4), (3, 1), (1, 5), (1, 2), (0, 0), (1, 5), (0, 3), (0,
    4), (0, 0), (0, 0), (0, 3), (0, 0), (1, 1), (0, 0), (0, 0), (0, 3), (0, 2), (0, 5), (0, 2), (0, 5), (0,
    2), (0, 1), (0, 4), (0, 1), (0, 0), (1, 3), (3, 4), (0, 0), (0, 0)]

theorem edcrBodyWait40_ok : EdcrGood edcrBodyWait40 ([(17, 4)] :: [(273, 0)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 33 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 4, the fork answered between two neighbours. -/
def edcrBodyWait41 : EdcsCert where
  s := [(12, 18), (13, 17), (14, 17), (13, 16), (14, 18), (15, 16), (15, 18), (15, 15), (15, 19), (16, 14),
    (16, 19), (16, 13), (16, 20), (17, 12), (17, 20), (15, 21), (18, 12), (15, 22), (14, 21), (18, 13), (16,
    22), (19, 13), (16, 23), (19, 14), (17, 23), (20, 14), (18, 22), (20, 15), (19, 22), (19, 16), (19, 17),
    (18, 16), (20, 17)]
  a := [8194200, 2187201, 8738202, 36203, 2058204, 2176205, 549206, 8227207, 2058208, 2176209, 549210,
    8227211, 2185212, 140213, 512214, 8738215, 549216, 2058217, 11218, 2058219, 549220, 549221, 2058222,
    2058223, 8705224, 549225, 140226, 2176227, 512228, 8736229, 2058230, 11231, 512232, 3, 1, 4, 18, 5, 8,
    15, 9, 10, 13, 14, 31, 26, 21, 29, 30, 28, 27, 32, 103, 101, 104, 118, 105, 108, 115, 109, 110, 113,
    114, 131, 126, 121, 129, 130, 128, 127, 132, 3, 1, 4, 18, 5, 8, 15, 9, 10, 13, 14, 31, 26, 21, 29, 30,
    28, 27, 32, 36201, 11205, 133208, 8194209, 11210, 36214, 11215, 8194218, 2049226, 133227, 8194229,
    512230, 512231, 0, 18, 2, 8, 15, 7, 20, 9, 16, 30, 26, 23, 25, 29, 27, 100, 118, 102, 108, 115, 107,
    120, 109, 116, 130, 126, 123, 125, 129, 127, 0, 18, 2, 8, 15, 7, 20, 9, 16, 30, 26, 23, 25, 29, 27,
    36202, 11203, 2049204, 512207, 2049208, 36209, 512215, 11218, 8194220, 133223, 133226, 36229, 2049230,
    1, 4, 15, 7, 6, 11, 22, 31, 20, 19, 23, 14, 29, 30, 101, 104, 115, 107, 106, 111, 122, 131, 120, 119,
    123, 114, 129, 130, 1, 4, 15, 7, 6, 11, 22, 31, 20, 19, 23, 14, 29, 30, 8194201, 2049206, 11207, 11214,
    11215, 133219, 512220, 512229, 512230, 11231, 1, 18, 3, 2, 15, 7, 8, 17, 9, 5, 6, 12, 20, 19, 24, 26,
    29, 30, 101, 118, 103, 102, 115, 107, 108, 117, 109, 105, 106, 112, 120, 119, 124, 126, 129, 130, 1, 18,
    3, 2, 15, 7, 8, 17, 9, 5, 6, 12, 20, 19, 24, 26, 29, 30, 11206, 6, 10, 14, 106, 114, 6, 14, 4102214,
    110, 10, 11206, 512210, 10, 110, 10, 36210, 10, 110, 10, 8194210, 10, 31, 131, 31, 70231, 110, 10,
    512210, 6, 10, 106, 110, 6, 10, 36210]
  b := [10, 14, 4102214, 110, 10, 2049210, 10, 31, 70231, 110, 10, 36210]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 0), (1, 2), (1, 1), (0, 0), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (1,
    0), (0, 0), (3, 5), (1, 1), (0, 1), (0, 4), (0, 0), (0, 4), (0, 1), (0, 1), (0, 4), (0, 4), (0, 3), (0,
    1), (0, 0), (0, 2), (0, 0), (1, 5), (0, 4), (3, 2), (0, 0)]

theorem edcrBodyWait41_ok : EdcrGood edcrBodyWait41 ([(17, 4)] :: [(273, 1)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 32 particles: one neighbour expanded elsewhere is answered by staying; the corner view with
the code 17 answered 4, the fork answered by staying. -/
def edcrBodyWait46 : EdcsCert where
  s := [(12, 18), (12, 19), (13, 17), (13, 19), (13, 16), (13, 20), (14, 15), (14, 20), (14, 14), (14, 21),
    (15, 21), (15, 22), (16, 20), (16, 22), (17, 21), (18, 21), (19, 20), (19, 19), (20, 18), (20, 17), (19,
    17), (21, 16), (21, 15), (20, 15), (22, 14), (22, 13), (21, 13), (21, 12), (20, 12), (19, 13), (18, 13),
    (17, 14)]
  a := [8227200, 2058201, 2176202, 549203, 8227204, 2058205, 2176206, 549207, 36208, 2058209, 8742210,
    2058211, 133212, 8705213, 140214, 8705215, 2176216, 8227217, 2176218, 8742219, 11220, 2176221, 8742222,
    11223, 2176224, 549225, 2058226, 549227, 140228, 8705229, 140230, 8194231, 0, 1, 2, 3, 5, 7, 9, 12, 13,
    30, 29, 20, 16, 23, 21, 24, 100, 101, 102, 103, 105, 107, 109, 112, 113, 130, 129, 120, 116, 123, 121,
    124, 0, 1, 2, 3, 5, 7, 9, 12, 13, 30, 29, 20, 16, 23, 21, 24, 10, 19, 36202, 2049203, 36210, 36219,
    2049223, 36229, 4, 8, 6, 10, 31, 14, 15, 29, 19, 25, 104, 108, 106, 110, 131, 114, 115, 129, 119, 125,
    4, 8, 6, 10, 31, 14, 15, 29, 19, 25, 11206, 36207, 2049210, 36212, 2049214, 8194219, 8194229, 512231, 2,
    3, 10, 11, 31, 29, 19, 18, 27, 26, 102, 103, 110, 111, 131, 129, 119, 118, 127, 126, 2, 3, 10, 11, 31,
    29, 19, 18, 27, 26, 8194202, 11203, 512219, 11220, 133226, 133229, 8194231, 2, 3, 6, 7, 12, 14, 29, 19,
    17, 28, 26, 102, 103, 106, 107, 112, 114, 129, 119, 117, 128, 126, 2, 3, 6, 7, 12, 14, 29, 19, 17, 28,
    26, 22, 8194212, 20, 120, 20, 36220, 20, 120, 20, 2049220, 31, 20, 131, 31, 22231, 120, 20, 36220, 20,
    120, 20, 512220, 31, 20, 22231, 120, 20, 8194220, 23, 20, 123, 23, 1030223, 120, 20, 36220, 20, 12, 120,
    112, 20, 12, 512220]
  b := [31, 20, 22231, 120, 20, 11220, 23, 20, 1030223, 120, 20, 512220]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 6)]]
  fr := [(0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (0, 2), (0, 1), (0, 0), (0, 4), (1, 1), (0, 4), (0,
    0), (0, 3), (0, 0), (0, 3), (0, 2), (0, 5), (0, 2), (1, 1), (0, 0), (0, 2), (1, 1), (3, 4), (0, 2), (0,
    1), (0, 4), (0, 1), (0, 0), (0, 3), (0, 0), (3, 1)]

theorem edcrBodyWait46_ok : EdcrGood edcrBodyWait46 ([(17, 4)] :: [(273, 6)] :: [[(3, 1)], [(2048, 6)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 8 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; corner views answered between
the two neighbours, no fork. -/
def edcrPair1 : EdcsCert where
  s := [(12, 18), (13, 17), (13, 16), (14, 15), (14, 14), (15, 13), (16, 13), (17, 12)]
  a := [8194200, 2179201, 8224202, 2179203, 8224204, 137205, 8708206, 133207, 0, 2, 1, 6, 7, 100, 102, 101,
    106, 107, 0, 2, 1, 6, 7, 2049202, 133206, 4, 3, 6, 104, 103, 106, 4, 3, 6, 2049204, 11206, 512207, 4, 6,
    7, 104, 106, 107, 4, 6, 7, 133204, 4, 5, 105, 5, 64205, 2, 5, 102, 104, 2, 4, 1538204]
  b := [4, 105, 5, 104, 4, 4101204, 4, 104, 4, 1538204]
  w := []
  ks := edcrBetween [[(3, 1), (2048, 4)]]
  fr := [(0, 0), (0, 0), (0, 0), (0, 0), (1, 9), (1, 2), (0, 0), (0, 0)]

theorem edcrPair1_ok : EdcrGood edcrPair1 (edcrBetween [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 29 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 3, the fork answered toward a neighbour. -/
def edcrPair30 : EdcsCert where
  s := [(12, 17), (13, 17), (13, 18), (14, 16), (14, 18), (14, 19), (15, 19), (15, 20), (16, 20), (17, 19),
    (18, 19), (19, 18), (20, 18), (21, 17), (21, 16), (20, 16), (20, 15), (19, 15), (19, 14), (18, 14), (20,
    13), (18, 13), (17, 13), (16, 14), (17, 12), (16, 15), (16, 12), (15, 13), (14, 13)]
  a := [11200, 8737201, 2059202, 133203, 548204, 2059205, 544206, 2057207, 8704208, 139209, 8704210, 139211,
    8704212, 2181213, 548214, 2057215, 548216, 2057217, 8741218, 2057219, 133220, 544221, 2188222, 8228223,
    544224, 2049225, 139226, 8706227, 11228, 0, 2, 3, 4, 27, 7, 26, 23, 25, 8, 24, 9, 21, 19, 17, 11, 20,
    16, 15, 12, 13, 100, 102, 103, 104, 127, 107, 126, 123, 125, 108, 124, 109, 121, 119, 117, 111, 120,
    116, 115, 112, 113, 0, 2, 3, 4, 27, 7, 26, 23, 25, 8, 24, 9, 21, 19, 17, 11, 20, 16, 15, 12, 13,
    8194202, 512204, 8194208, 512209, 36211, 512213, 8194215, 512216, 8194219, 36221, 11223, 133224, 133226,
    2049227, 2, 1, 27, 4, 5, 6, 9, 8, 11, 10, 21, 18, 16, 15, 14, 13, 102, 101, 127, 104, 105, 106, 109,
    108, 111, 110, 121, 118, 116, 115, 114, 113, 2, 1, 27, 4, 5, 9, 6, 8, 11, 10, 21, 18, 16, 15, 14, 13,
    36201, 512203, 8194204, 2049205, 11206, 11207, 512208, 512209, 2049210, 8194211, 2049214, 36215, 36216,
    133217, 8194218, 133220, 512221, 133225, 11227, 1, 5, 28, 27, 26, 4, 7, 23, 6, 8, 22, 9, 24, 19, 11, 21,
    17, 15, 10, 18, 20, 16, 14, 101, 105, 128, 127, 126, 104, 107, 123, 106, 108, 122, 109, 124, 119, 111,
    121, 117, 115, 110, 118, 120, 116, 114, 1, 5, 28, 27, 26, 4, 7, 23, 6, 8, 22, 9, 24, 19, 11, 21, 17, 15,
    10, 18, 20, 16, 14, 512219, 25, 3, 103, 3, 64203, 19, 3, 119, 125, 19, 25, 1538225]
  b := [25, 103, 3, 125, 25, 4101225, 25, 125, 25, 1538225]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 0), (1, 1), (0, 6), (2, 2), (0, 1), (0, 6), (0, 9), (0, 4), (0, 3), (0, 0), (0, 3), (0, 0), (0,
    3), (0, 2), (0, 1), (0, 4), (0, 1), (0, 4), (1, 5), (0, 4), (0, 0), (0, 9), (1, 4), (0, 7), (0, 9), (2,
    9), (0, 0), (0, 11), (0, 0)]

theorem edcrPair30_ok : EdcrGood edcrPair30 ([(17, 3)] :: [(273, 0)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 18 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 3, the fork answered between two neighbours. -/
def edcrPair31 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (13, 15), (13, 19), (14, 17), (14, 14), (14, 19), (14, 13),
    (14, 20), (15, 18), (15, 12), (15, 20), (16, 12), (16, 19), (16, 13), (17, 19)]
  a := [8226200, 2057201, 2181202, 8738203, 8228204, 2057205, 133206, 2181207, 8740208, 8228209, 2057210,
    133211, 141212, 8704213, 544214, 141215, 2049216, 512217, 1, 4, 2, 5, 9, 6, 8, 12, 11, 14, 16, 101, 104,
    102, 105, 109, 106, 108, 112, 111, 114, 116, 1, 4, 2, 5, 9, 6, 8, 12, 11, 14, 16, 8194201, 2049202,
    11204, 11205, 512208, 1, 3, 7, 2, 8, 15, 101, 103, 107, 102, 108, 115, 1, 3, 7, 2, 8, 15, 8194201,
    11202, 133203, 512206, 8194208, 133211, 36215, 1, 0, 3, 4, 5, 2, 10, 8, 13, 15, 17, 101, 100, 103, 104,
    105, 102, 110, 108, 113, 115, 117, 1, 0, 3, 4, 5, 2, 10, 8, 13, 15, 17, 512215, 11, 6, 106, 6, 64206,
    15, 6, 115, 111, 15, 11, 1538211]
  b := [11, 106, 6, 111, 11, 4101211, 11, 111, 11, 1538211]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 1), (0, 7), (0, 4), (2, 2), (0, 2), (1, 3), (0, 7), (0, 4), (2, 9), (0,
    8), (0, 3), (0, 9), (0, 8), (0, 0), (0, 0)]

theorem edcrPair31_ok : EdcrGood edcrPair31 ([(17, 3)] :: [(273, 1)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 24 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 3, the fork answered by staying. -/
def edcrPair36 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (13, 15), (13, 19), (14, 17), (14, 14), (14, 19), (14, 20),
    (15, 20), (16, 19), (17, 19), (18, 18), (18, 17), (17, 17), (19, 16), (19, 15), (20, 14), (20, 13), (19,
    13), (19, 12), (18, 12), (17, 13)]
  a := [8226200, 2057201, 2181202, 8742203, 8228204, 2057205, 133206, 133207, 548208, 2057209, 8704210,
    141211, 8704212, 2181213, 8742214, 11215, 2181216, 8228217, 2181218, 548219, 2059220, 548221, 139222,
    8194223, 0, 1, 4, 2, 5, 6, 8, 10, 23, 15, 12, 22, 13, 21, 16, 19, 18, 100, 101, 104, 102, 105, 106, 108,
    110, 123, 115, 112, 122, 113, 121, 116, 119, 118, 0, 1, 4, 2, 5, 6, 8, 10, 23, 15, 12, 22, 13, 21, 16,
    19, 18, 14, 8194201, 2049202, 11204, 11205, 512208, 2049210, 512213, 11214, 512216, 133219, 5, 7, 2, 8,
    9, 11, 17, 16, 105, 107, 102, 108, 109, 111, 117, 116, 5, 7, 2, 8, 9, 11, 17, 16, 11202, 2049205,
    512206, 8194208, 8194211, 133215, 2049217, 1, 5, 4, 2, 8, 10, 11, 14, 20, 17, 13, 19, 101, 105, 104,
    102, 108, 110, 111, 114, 120, 117, 113, 119, 1, 5, 4, 2, 8, 10, 11, 14, 20, 17, 13, 19, 3, 512214, 15,
    6, 106, 6, 64206, 14, 6, 114, 115, 14, 15, 1538215]
  b := [15, 106, 6, 115, 15, 4101215, 15, 115, 15, 1538215]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 1), (0, 7), (0, 4), (2, 2), (0, 0), (0, 1), (0, 4), (0, 3), (0, 8), (0,
    3), (0, 2), (1, 1), (2, 9), (0, 2), (0, 7), (0, 2), (0, 1), (0, 6), (0, 1), (0, 0), (0, 0)]

theorem edcrPair36_ok : EdcrGood edcrPair36 ([(17, 3)] :: [(273, 6)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 27 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 4, the fork answered toward a neighbour. -/
def edcrPair40 : EdcsCert where
  s := [(12, 17), (12, 18), (13, 16), (13, 18), (13, 15), (13, 19), (14, 17), (14, 14), (14, 19), (15, 14),
    (14, 20), (15, 18), (16, 13), (15, 20), (17, 13), (15, 21), (16, 19), (18, 12), (16, 21), (19, 12), (17,
    20), (19, 13), (18, 20), (19, 19), (19, 18), (20, 17), (21, 17)]
  a := [8227200, 2058201, 2176202, 8741203, 8227204, 2058205, 133206, 140207, 8741208, 8705209, 2058210,
    133211, 140212, 8739213, 8705214, 2058215, 133216, 140217, 8705218, 549219, 140220, 2049221, 8705222,
    2176223, 8227224, 140225, 512226, 0, 1, 2, 7, 6, 8, 10, 11, 13, 12, 16, 20, 22, 19, 25, 100, 101, 102,
    107, 106, 108, 110, 111, 113, 112, 116, 120, 122, 119, 125, 0, 1, 2, 7, 6, 10, 11, 8, 13, 12, 16, 20,
    22, 19, 25, 11202, 512206, 8194208, 8194210, 133211, 133213, 36216, 2049220, 4, 3, 10, 2, 13, 9, 15, 18,
    20, 17, 24, 26, 104, 103, 110, 102, 113, 109, 115, 118, 120, 117, 124, 126, 4, 3, 10, 2, 13, 9, 15, 18,
    20, 17, 24, 26, 8194203, 36209, 2049213, 512224, 5, 3, 9, 8, 13, 14, 16, 24, 21, 23, 105, 103, 109, 108,
    113, 114, 116, 124, 121, 123, 5, 3, 9, 8, 13, 14, 16, 24, 21, 23, 512216, 11, 6, 106, 6, 64206, 16, 6,
    116, 111, 16, 11, 1538211]
  b := [11, 106, 6, 111, 11, 4101211, 11, 111, 11, 1538211]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 5), (0, 4), (0, 2), (1, 5), (0, 5), (0, 4), (2, 2), (0, 0), (1, 5), (0, 3), (0, 4), (2, 9), (0,
    0), (1, 3), (0, 3), (0, 4), (0, 0), (0, 0), (0, 3), (0, 1), (0, 0), (0, 0), (0, 3), (0, 2), (0, 5), (0,
    0), (0, 0)]

theorem edcrPair40_ok : EdcrGood edcrPair40 ([(17, 4)] :: [(273, 0)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 22 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 4, the fork answered between two neighbours. -/
def edcrPair41 : EdcsCert where
  s := [(12, 16), (13, 16), (13, 17), (14, 15), (14, 17), (12, 18), (14, 14), (14, 18), (13, 14), (15, 13),
    (15, 18), (16, 13), (15, 12), (15, 19), (16, 14), (17, 12), (16, 19), (14, 20), (16, 20), (17, 18), (18,
    18), (17, 17)]
  a := [11200, 8740201, 2187202, 2176203, 549204, 8194205, 8740206, 2058207, 11208, 2189209, 549210,
    8736211, 36212, 2185213, 2049214, 133215, 8736216, 8194217, 2049218, 2189219, 512220, 36221, 0, 5, 3,
    17, 14, 15, 100, 105, 103, 117, 114, 115, 0, 5, 3, 17, 14, 15, 11203, 512214, 8, 6, 4, 12, 9, 3, 10, 11,
    18, 21, 19, 108, 106, 104, 112, 109, 103, 110, 111, 118, 121, 119, 8, 6, 4, 12, 9, 3, 10, 11, 18, 21,
    19, 133203, 8194204, 8194210, 36219, 133221, 1, 2, 3, 7, 4, 13, 10, 16, 19, 20, 101, 102, 103, 107, 104,
    113, 110, 116, 119, 120, 1, 2, 3, 7, 4, 13, 10, 16, 19, 20, 512219, 21, 14, 114, 14, 64214, 19, 14, 119,
    121, 19, 21, 1538221]
  b := [21, 114, 14, 121, 21, 4101221, 21, 121, 21, 1538221]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 0), (1, 3), (1, 2), (0, 2), (0, 1), (0, 0), (1, 3), (0, 4), (0, 0), (1, 4), (0, 1), (1, 5), (0,
    0), (1, 0), (2, 2), (0, 0), (1, 5), (0, 0), (0, 0), (1, 4), (0, 0), (2, 9)]

theorem edcrPair41_ok : EdcrGood edcrPair41 ([(17, 4)] :: [(273, 1)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 25 particles: the answers `(3, 1)` and `(2048, 4)` in one frame; the corner view with the
code 17 answered 4, the fork answered by staying. -/
def edcrPair46 : EdcsCert where
  s := [(12, 16), (12, 17), (13, 15), (13, 17), (13, 14), (13, 18), (14, 13), (14, 18), (15, 13), (14, 19),
    (15, 14), (16, 12), (15, 19), (17, 12), (15, 20), (17, 13), (16, 20), (18, 13), (17, 19), (18, 14), (18,
    19), (17, 15), (19, 18), (19, 17), (18, 17)]
  a := [8227200, 2058201, 2176202, 549203, 8227204, 2058205, 140206, 549207, 8742208, 2058209, 2049210,
    140211, 549212, 549213, 2058214, 2058215, 8705216, 549217, 140218, 2176219, 8705220, 8194221, 2176222,
    549223, 11224, 1, 2, 5, 7, 9, 10, 14, 16, 13, 17, 20, 101, 102, 105, 107, 109, 110, 114, 116, 113, 117,
    120, 1, 2, 5, 7, 9, 10, 14, 16, 13, 17, 20, 11202, 512210, 0, 4, 3, 6, 2, 15, 21, 18, 24, 23, 100, 104,
    103, 106, 102, 115, 121, 118, 124, 123, 0, 4, 3, 6, 2, 15, 21, 18, 24, 23, 8194203, 8194207, 133215,
    2049218, 133221, 36224, 3, 7, 12, 11, 15, 24, 18, 19, 22, 103, 107, 112, 111, 115, 124, 118, 119, 122,
    3, 7, 12, 11, 15, 24, 18, 19, 22, 8, 512224, 21, 10, 110, 10, 64210, 24, 10, 124, 121, 24, 21, 1538221]
  b := [21, 110, 10, 121, 21, 4101221, 21, 121, 21, 1538221]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 1), (2048, 4)]]
  fr := [(0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (0, 0), (0, 1), (1, 1), (0, 4), (2, 2), (0, 0), (0,
    1), (0, 1), (0, 4), (0, 4), (0, 3), (0, 1), (0, 0), (0, 2), (0, 3), (2, 9), (0, 2), (0, 1), (0, 0)]

theorem edcrPair46_ok : EdcrGood edcrPair46 ([(17, 4)] :: [(273, 6)] :: [[(3, 1), (2048, 4)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 3, the fork answered toward a
neighbour. -/
def edcrLap30 : EdcsCert where
  s := [(12, 19), (12, 20), (13, 18), (13, 20), (13, 17), (13, 21), (14, 16), (14, 21), (14, 15), (14, 22),
    (15, 20), (13, 15), (15, 14), (16, 20), (16, 14), (17, 19), (16, 15), (17, 13), (17, 15), (18, 13), (19,
    12)]
  a := [8226200, 2057201, 2177202, 544203, 8228204, 2057205, 2177206, 8741207, 8741208, 2049209, 141210,
    11211, 139212, 8704213, 8741214, 133215, 2057216, 139217, 512218, 8704219, 133220, 11, 4, 6, 7, 9, 12,
    10, 14, 13, 17, 15, 19, 111, 104, 106, 107, 109, 112, 110, 114, 113, 117, 115, 119, 11, 4, 6, 9, 12, 10,
    7, 13, 17, 14, 15, 19, 8194204, 133206, 8194207, 133210, 36212, 512214, 11217, 2049219, 4, 6, 7, 17, 16,
    10, 18, 19, 104, 106, 107, 117, 116, 110, 118, 119, 4, 6, 7, 17, 16, 10, 18, 19, 11206, 512207, 11210,
    512215, 512216, 133217, 8194218, 133219, 0, 1, 2, 3, 5, 12, 8, 7, 17, 6, 14, 15, 20, 19, 100, 101, 102,
    103, 105, 112, 108, 107, 117, 106, 114, 115, 120, 119, 0, 1, 2, 3, 5, 12, 8, 7, 17, 6, 14, 15, 20, 19,
    16, 10, 18, 118, 18, 1538218]
  b := [116, 16, 18, 118, 18, 4097218, 18, 118, 18, 29218, 110, 10, 18, 118, 18, 68218, 18, 118, 18,
    1538218]
  w := []
  ks := [(17, 3)] :: [(273, 0)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 5), (0, 4), (0, 10), (0, 9), (0, 7), (0, 4), (0, 10), (1, 5), (1, 5), (0, 0), (0, 8), (0, 0),
    (0, 0), (0, 3), (1, 5), (0, 0), (0, 4), (0, 0), (2, 0), (0, 3), (0, 0)]

theorem edcrLap30_ok : EdcrGood edcrLap30 ([(17, 3)] :: [(273, 0)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 16 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 3, the fork answered between two
neighbours. -/
def edcrLap31 : EdcsCert where
  s := [(12, 16), (12, 17), (13, 15), (13, 17), (13, 14), (13, 18), (14, 13), (14, 18), (15, 13), (14, 19),
    (15, 17), (16, 12), (15, 19), (15, 16), (16, 18), (17, 18)]
  a := [8228200, 2059201, 2181202, 548203, 8228204, 2059205, 141206, 8736207, 8704208, 2057209, 2181210,
    133211, 8704212, 36213, 139214, 512215, 1, 5, 7, 9, 8, 13, 10, 12, 15, 101, 105, 107, 109, 108, 113,
    110, 112, 115, 1, 5, 7, 9, 8, 13, 10, 12, 15, 8194201, 8194205, 11207, 2049208, 2049212, 1, 4, 2, 3, 6,
    7, 11, 8, 14, 12, 101, 104, 102, 103, 106, 107, 111, 108, 114, 112, 1, 4, 2, 3, 6, 7, 11, 8, 14, 12,
    512203, 11207, 133208, 8194213, 512214, 0, 5, 14, 8, 100, 105, 114, 108, 0, 5, 14, 8, 3, 7, 13, 113, 13,
    1538213]
  b := [103, 3, 13, 113, 13, 4097213, 13, 113, 13, 29213, 107, 7, 13, 113, 13, 68213, 13, 113, 13, 1538213]
  w := []
  ks := [(17, 3)] :: [(273, 1)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 7), (0, 6), (0, 2), (0, 1), (0, 7), (0, 6), (0, 8), (1, 5), (0, 3), (0, 4), (0, 2), (0, 0), (0,
    3), (2, 0), (0, 0), (0, 0)]

theorem edcrLap31_ok : EdcrGood edcrLap31 ([(17, 3)] :: [(273, 1)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 21 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 3, the fork answered by staying. -/
def edcrLap36 : EdcsCert where
  s := [(12, 17), (13, 16), (13, 15), (14, 14), (14, 13), (15, 12), (16, 12), (16, 13), (17, 13), (17, 14),
    (18, 14), (18, 15), (19, 15), (19, 16), (18, 17), (18, 18), (17, 19), (16, 19), (16, 18), (15, 18), (15,
    17)]
  a := [8194200, 2177201, 8226202, 2177203, 8226204, 139205, 548206, 2059207, 548208, 2057209, 548210,
    2057211, 548212, 2181213, 8226214, 2177215, 8706216, 2059217, 548218, 2057219, 36220, 2, 1, 4, 5, 19, 6,
    18, 9, 16, 10, 14, 15, 12, 13, 102, 101, 104, 105, 119, 106, 118, 109, 116, 110, 114, 115, 112, 113, 2,
    1, 4, 5, 19, 6, 18, 9, 16, 10, 14, 15, 12, 13, 512201, 36202, 11204, 11209, 512210, 133212, 133214,
    2049216, 512218, 11219, 2, 0, 4, 3, 20, 19, 18, 17, 16, 9, 14, 10, 102, 100, 104, 103, 120, 119, 118,
    117, 116, 109, 114, 110, 2, 0, 4, 3, 20, 19, 18, 17, 16, 9, 14, 10, 2049202, 36204, 133209, 36210,
    512214, 512217, 11218, 11219, 8194220, 4, 2, 17, 7, 9, 8, 18, 11, 14, 10, 12, 104, 102, 117, 107, 109,
    108, 118, 111, 114, 110, 112, 4, 2, 17, 7, 9, 8, 18, 11, 14, 10, 12, 1, 19, 20, 120, 20, 1538220]
  b := [101, 1, 20, 120, 20, 4097220, 20, 120, 20, 29220, 119, 19, 20, 120, 20, 68220, 20, 120, 20, 1538220]
  w := []
  ks := [(17, 3)] :: [(273, 6)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 0), (0, 10), (0, 5), (0, 10), (0, 5), (0, 0), (0, 1), (0, 6), (0, 1), (0, 4), (0, 1), (0, 4),
    (0, 1), (0, 2), (0, 5), (0, 10), (0, 11), (0, 6), (0, 1), (0, 4), (2, 0)]

theorem edcrLap36_ok : EdcrGood edcrLap36 ([(17, 3)] :: [(273, 6)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 27 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 4, the fork answered toward a
neighbour. -/
def edcrLap40 : EdcsCert where
  s := [(12, 20), (12, 21), (13, 19), (13, 21), (13, 18), (13, 22), (14, 17), (14, 22), (15, 17), (14, 16),
    (14, 23), (15, 21), (15, 15), (15, 14), (16, 13), (17, 13), (18, 12), (19, 12), (19, 13), (20, 13), (20,
    14), (21, 14), (21, 15), (20, 16), (20, 17), (19, 16), (21, 17)]
  a := [8227200, 2058201, 2176202, 549203, 8227204, 2058205, 2184206, 8741207, 512208, 8227209, 2049210,
    133211, 2176212, 8227213, 140214, 8705215, 140216, 549217, 2058218, 549219, 2058220, 549221, 2176222,
    8737223, 2058224, 11225, 512226, 0, 2, 3, 9, 6, 7, 10, 13, 8, 11, 15, 16, 17, 18, 25, 19, 20, 23, 24,
    21, 22, 26, 100, 102, 103, 109, 106, 107, 110, 113, 108, 111, 115, 116, 117, 118, 125, 119, 120, 123,
    124, 121, 122, 126, 0, 2, 3, 9, 10, 13, 8, 6, 11, 7, 15, 16, 17, 18, 25, 19, 20, 24, 23, 21, 22, 26,
    36202, 2049203, 11206, 8194207, 512208, 133211, 11215, 512218, 133220, 133223, 8194224, 8194225, 4, 5,
    2, 3, 14, 11, 15, 18, 24, 23, 104, 105, 102, 103, 114, 111, 115, 118, 124, 123, 4, 5, 2, 3, 14, 11, 15,
    18, 24, 23, 8194202, 11203, 11211, 133215, 36218, 133222, 8194223, 512224, 1, 2, 3, 12, 6, 7, 15, 24,
    18, 20, 23, 22, 101, 102, 103, 112, 106, 107, 115, 124, 118, 120, 123, 122, 1, 2, 3, 12, 6, 7, 15, 24,
    18, 20, 23, 22, 8, 11, 25, 125, 25, 1538225]
  b := [108, 8, 25, 125, 25, 4097225, 25, 125, 25, 29225, 111, 11, 25, 125, 25, 68225, 25, 125, 25, 1538225]
  w := []
  ks := [(17, 4)] :: [(273, 0)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 4), (1, 0), (1, 5), (0, 0), (0, 5), (0, 0), (0, 0), (0,
    2), (0, 5), (0, 0), (0, 3), (0, 0), (0, 1), (0, 4), (0, 1), (0, 4), (0, 1), (0, 2), (1, 1), (0, 4), (2,
    0), (0, 0)]

theorem edcrLap40_ok : EdcrGood edcrLap40 ([(17, 4)] :: [(273, 0)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 22 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 4, the fork answered between two
neighbours. -/
def edcrLap41 : EdcsCert where
  s := [(12, 16), (13, 15), (14, 15), (13, 14), (14, 13), (15, 13), (16, 12), (17, 12), (17, 13), (18, 13),
    (18, 14), (19, 14), (19, 15), (18, 16), (18, 17), (17, 18), (16, 18), (15, 19), (15, 20), (14, 21), (14,
    22), (13, 21)]
  a := [8194200, 2185201, 512202, 8227203, 140204, 8705205, 140206, 549207, 2058208, 549209, 2058210,
    549211, 2176212, 8227213, 2176214, 8705215, 140216, 8227217, 2176218, 8740219, 2049220, 11221, 21, 4, 2,
    19, 17, 18, 6, 16, 8, 15, 9, 13, 11, 12, 121, 104, 102, 119, 117, 118, 106, 116, 108, 115, 109, 113,
    111, 112, 21, 4, 2, 19, 17, 18, 6, 16, 8, 15, 9, 13, 11, 12, 8194202, 133208, 133213, 133215, 8194216,
    36217, 8194218, 2049219, 1, 17, 5, 8, 16, 18, 7, 13, 15, 101, 117, 105, 108, 116, 118, 107, 113, 115, 1,
    17, 5, 8, 16, 18, 7, 13, 15, 512201, 36205, 2049213, 2049215, 512216, 11217, 133218, 0, 3, 19, 20, 5,
    16, 18, 10, 13, 14, 15, 100, 103, 119, 120, 105, 116, 118, 110, 113, 114, 115, 0, 3, 19, 20, 5, 16, 18,
    10, 13, 14, 15, 1, 17, 2, 102, 2, 1538202]
  b := [101, 1, 2, 102, 2, 4097202, 2, 102, 2, 29202, 117, 17, 2, 102, 2, 68202, 2, 102, 2, 1538202]
  w := []
  ks := [(17, 4)] :: [(273, 1)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 0), (1, 0), (2, 0), (0, 5), (0, 0), (0, 3), (0, 0), (0, 1), (0, 4), (0, 1), (0, 4), (0, 1), (0,
    2), (0, 5), (0, 2), (0, 3), (0, 0), (0, 5), (0, 2), (1, 3), (0, 0), (0, 0)]

theorem edcrLap41_ok : EdcrGood edcrLap41 ([(17, 4)] :: [(273, 1)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-- A start of 23 particles: two neighbours in opposite directions, expanded toward the particle, are
answered with the same turn; the corner view with the code 17 answered 4, the fork answered by staying. -/
def edcrLap46 : EdcsCert where
  s := [(12, 16), (13, 15), (13, 14), (14, 13), (15, 13), (15, 14), (16, 12), (17, 12), (17, 13), (18, 13),
    (18, 14), (19, 14), (19, 15), (18, 16), (18, 17), (17, 18), (16, 18), (15, 19), (15, 20), (14, 19), (13,
    20), (13, 21), (12, 22)]
  a := [8194200, 2176201, 8227202, 140203, 8742204, 2049205, 140206, 549207, 2058208, 549209, 2058210,
    549211, 2176212, 8227213, 2176214, 8705215, 140216, 8742217, 2049218, 140219, 8227220, 2176221, 8194222,
    1, 20, 18, 6, 16, 13, 12, 101, 120, 118, 106, 116, 113, 112, 1, 20, 18, 6, 16, 13, 12, 17, 8194201,
    133213, 8194216, 512217, 2, 21, 3, 1, 19, 5, 17, 16, 8, 13, 9, 11, 102, 121, 103, 101, 119, 105, 117,
    116, 108, 113, 109, 111, 2, 21, 3, 1, 19, 5, 17, 16, 8, 13, 9, 11, 4, 512201, 8194205, 133208, 2049213,
    512216, 8194217, 512218, 11219, 11221, 0, 22, 21, 16, 18, 8, 17, 7, 15, 10, 13, 14, 100, 122, 121, 116,
    118, 108, 117, 107, 115, 110, 113, 114, 0, 22, 21, 16, 18, 8, 17, 7, 15, 10, 13, 14, 1, 19, 5, 105, 5,
    1538205]
  b := [101, 1, 5, 105, 5, 4097205, 5, 105, 5, 29205, 119, 19, 5, 105, 5, 68205, 5, 105, 5, 1538205]
  w := []
  ks := [(17, 4)] :: [(273, 6)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]
  fr := [(0, 0), (0, 2), (0, 5), (0, 0), (1, 1), (2, 0), (0, 0), (0, 1), (0, 4), (0, 1), (0, 4), (0, 1), (0,
    2), (0, 5), (0, 2), (0, 3), (0, 0), (1, 1), (0, 0), (0, 0), (0, 5), (0, 2), (0, 0)]

theorem edcrLap46_ok : EdcrGood edcrLap46 ([(17, 4)] :: [(273, 6)] :: [[(3, 5), (192, 2), (8, 4), (512, 1)]]) :=
  ⟨EdcsCert.check_of_fast (by decide +kernel), by decide, by decide, rfl⟩

/-! ## The two views with one expanded neighbour -/

theorem edcr_list1 {P : Program} {a : List (ℕ × ℕ)} (ha : EdcsHas P a) : ∀ K ∈ [a], EdcsHas P K := by
  intro K hK
  obtain rfl := List.mem_singleton.1 hK
  exact ha

theorem edcr_list2 {P : Program} {a b : List (ℕ × ℕ)} (ha : EdcsHas P a) (hb : EdcsHas P b) :
    ∀ K ∈ [a, b], EdcsHas P K := by
  intro K hK
  rcases List.mem_cons.1 hK with rfl | hK
  · exact ha
  · exact edcr_list1 hb K hK

/-- An answer to a view with one neighbour, as an answer to its code in a frame. -/
theorem edcr_fact {P : Program} {σ : LocalOrientation} {c : ℕ} {s : Fin 4} {e r : ZMod 6}
    (hc : singleDecode c = some (s, e))
    (h : P (singleView s (σ.toGlobal e)) = .expand (σ.toGlobal r)) :
    RowsEventDriven.Fact P σ (c, some r) := by
  unfold RowsEventDriven.Fact
  simp only [map_singleDecode σ hc]
  exact h

/-- Conversely. -/
theorem edcr_view {P : Program} {σ : LocalOrientation} {c : ℕ} {s : Fin 4} {e r : ZMod 6}
    (hc : singleDecode c = some (s, e)) (h : RowsEventDriven.Fact P σ (c, some r)) :
    P (singleView s (σ.toGlobal e)) = .expand (σ.toGlobal r) := by
  unfold RowsEventDriven.Fact at h
  simp only [map_singleDecode σ hc] at h
  exact h

/-- One neighbour, expanded toward the particle, in direction `d`: a program with the straight table that
does not answer `d + 1` or `d + 5` fails on a connected start of at most 34 particles. -/
theorem edcr_toward {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) {d : ZMod 6}
    (ha : P (threeView d) ≠ .expand (d + 1)) (hb : P (threeView d) ≠ .expand (d + 5)) :
    EdcsFails P 34 := by
  have g : ∀ d r : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ r = d + r := by decide
  have back : ∀ r, RowsEventDriven.Fact P ⟨d, false⟩ (3, some r) → P (threeView d) = .expand (d + r) := by
    intro r h
    have h := edcr_view (s := 3) (e := 0) (by decide) h
    rwa [g, g, add_zero] at h
  have k0 : EdcsOne P 3 0 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list1 h)
    edcrToward1_ok edcrToward30_ok edcrToward31_ok edcrToward36_ok edcrToward40_ok edcrToward41_ok
    edcrToward46_ok
  have k2 : EdcsOne P 3 2 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list1 h)
    edcrTurn1_ok edcrTurn30_ok edcrTurn31_ok edcrTurn36_ok edcrTurn40_ok edcrTurn41_ok edcrTurn46_ok
  have k3 : EdcsOne P 3 3 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list1 h)
    edcrAway1_ok edcrAway30_ok edcrAway31_ok edcrAway36_ok edcrAway40_ok edcrAway41_ok edcrAway46_ok
  have k6 : EdcsOne P 3 6 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list1 h)
    edcrWait1_ok edcrWait30_ok edcrWait31_ok edcrWait36_ok edcrWait40_ok edcrWait41_ok edcrWait46_ok
  obtain ⟨a, h⟩ := edcs_ask P ⟨d, false⟩ 3
  cases a with
  | none => exact k6 (.of 0 h (by decide) (by decide))
  | some a =>
    rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0 (.of 0 h (by decide) (by decide))
    · exact absurd (back _ h) ha
    · exact k2 (.of 0 h (by decide) (by decide))
    · exact k3 (.of 0 h (by decide) (by decide))
    · exact k2 (.of 6 h (by decide) (by decide))
    · exact absurd (back _ h) hb

/-- An answer beside a neighbour that is expanded toward the particle, up to the frame. -/
theorem edcr_turn {P : Program} {d : ZMod 6}
    (h : P (threeView d) = .expand (d + 1) ∨ P (threeView d) = .expand (d + 5)) : EdcsOne P 3 1 := by
  have g : ∀ d r : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ r = d + r := by decide
  rcases h with h | h
  · exact .of (σ := ⟨d, false⟩) (c := 3) (a := some 1) 0
      (edcr_fact (s := 3) (e := 0) (by decide) (by rw [g, g, add_zero]; exact h)) (by decide) (by decide)
  · exact .of (σ := ⟨d, false⟩) (c := 3) (a := some 5) 6
      (edcr_fact (s := 3) (e := 0) (by decide) (by rw [g, g, add_zero]; exact h)) (by decide) (by decide)

/-- One neighbour, expanded but not toward the particle, in direction `d`: a program with the straight
table that does not answer `d + 1`, `d + 3` or `d + 5` fails on a connected start of at most 34 particles. -/
theorem edcr_elsewhere {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) {d : ZMod 6}
    (ha : P (twoView d) ≠ .expand (d + 1)) (hb : P (twoView d) ≠ .expand (d + 3))
    (hc : P (twoView d) ≠ .expand (d + 5)) : EdcsFails P 34 := by
  by_cases ht : P (threeView 0) = .expand (0 + 1) ∨ P (threeView 0) = .expand (0 + 5)
  swap
  · rw [not_or] at ht
    exact edcr_toward h1 ht.1 ht.2
  have ht := edcr_turn ht
  have g5 : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d + 1, false⟩ 5 = d := by decide
  have g : ∀ d r : ZMod 6, LocalOrientation.toGlobal ⟨d + 1, false⟩ r = d + (1 + r) := by decide
  have back : ∀ r, RowsEventDriven.Fact P ⟨d + 1, false⟩ (2048, some r) →
      P (twoView d) = .expand (d + (1 + r)) := by
    intro r h
    have h := edcr_view (s := 2) (e := 5) (by decide) h
    rwa [g5, g] at h
  have k1 : EdcsOne P 2048 1 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list2 ht h)
    edcrBodyTurn1_ok edcrBodyTurn30_ok edcrBodyTurn31_ok edcrBodyTurn36_ok edcrBodyTurn40_ok
    edcrBodyTurn41_ok edcrBodyTurn46_ok
  have k5 : EdcsOne P 2048 5 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list2 ht h)
    edcrBodyToward1_ok edcrBodyToward30_ok edcrBodyToward31_ok edcrBodyToward36_ok edcrBodyToward40_ok
    edcrBodyToward41_ok edcrBodyToward46_ok
  have k6 : EdcsOne P 2048 6 → EdcsFails P 34 := fun h => edcr_seven h1 (edcr_list2 ht h)
    edcrBodyWait1_ok edcrBodyWait30_ok edcrBodyWait31_ok edcrBodyWait36_ok edcrBodyWait40_ok
    edcrBodyWait41_ok edcrBodyWait46_ok
  obtain ⟨a, h⟩ := edcs_ask P ⟨d + 1, false⟩ 2048
  cases a with
  | none => exact k6 (.of 0 h (by decide) (by decide))
  | some a =>
    rcases edcs_six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (back _ h) ha
    · exact k1 (.of 0 h (by decide) (by decide))
    · exact absurd (back _ h) hb
    · exact k1 (.of 10 h (by decide) (by decide))
    · exact absurd (back _ h) hc
    · exact k5 (.of 0 h (by decide) (by decide))

/-- The frame in which the turn `s` reads as `1`. -/
theorem edcr_frame : ∀ d s : ZMod 6, s = 1 ∨ s = 5 → ∃ σ : LocalOrientation, σ.toGlobal 0 = d ∧
    σ.toGlobal 1 = d + s ∧ σ.toGlobal 2 = d - s + 3 ∧ σ.toGlobal 3 = d + 3 ∧ σ.toGlobal 4 = d - s - s ∧
    σ.toGlobal 5 = d - s := by
  have h : ∀ d s : ZMod 6, s = 1 ∨ s = 5 → ∃ (a : ZMod 6) (b : Bool),
      LocalOrientation.toGlobal ⟨a, b⟩ 0 = d ∧ LocalOrientation.toGlobal ⟨a, b⟩ 1 = d + s ∧
      LocalOrientation.toGlobal ⟨a, b⟩ 2 = d - s + 3 ∧ LocalOrientation.toGlobal ⟨a, b⟩ 3 = d + 3 ∧
      LocalOrientation.toGlobal ⟨a, b⟩ 4 = d - s - s ∧ LocalOrientation.toGlobal ⟨a, b⟩ 5 = d - s := by
    decide
  intro d s hs
  obtain ⟨a, b, r⟩ := h d s hs
  exact ⟨⟨a, b⟩, r⟩

/-- **The two views together**: next to a neighbour expanded toward it in direction `d` the particle turns
by `s`, and next to one expanded elsewhere in direction `d - s` it turns by `- s`. A program with the
straight table and these two answers fails on a connected start of at most 34 particles. -/
theorem edcr_pair {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3)) {d s : ZMod 6}
    (hs : s = 1 ∨ s = 5) (h3 : P (threeView d) = .expand (d + s))
    (h2 : P (twoView (d - s)) = .expand (d - s - s)) : EdcsFails P 34 := by
  obtain ⟨σ, e0, e1, -, -, e4, e5⟩ := edcr_frame d s hs
  have h : EdcsHas P [(3, 1), (2048, 4)] := by
    refine ⟨σ, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact edcr_fact (s := 3) (e := 0) (r := 1) (by decide) (by rw [e0, e1]; exact h3)
    · obtain rfl := List.mem_singleton.1 hy
      exact edcr_fact (s := 2) (e := 5) (r := 4) (by decide) (by rw [e5, e4]; exact h2)
  exact edcr_seven h1 (edcr_list1 h) edcrPair1_ok edcrPair30_ok edcrPair31_ok edcrPair36_ok edcrPair40_ok
    edcrPair41_ok edcrPair46_ok

/-- **Three particles run round two walls**: next to neighbours expanded toward it in the opposite
directions `d` and `d + 3` the particle turns by the same `s`, and next to one expanded elsewhere, in
direction `d - s` or `d + 3 - s`, it goes straight away. If also some corner view is not answered between
its two neighbours, a program with the straight table fails on a connected start of at most 34 particles. -/
theorem edcr_lap {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    {c : ZMod 6} (hV : P (edcsCornerView c) ≠ .expand (c + 1)) {d s : ZMod 6} (hs : s = 1 ∨ s = 5)
    (h3 : P (threeView d) = .expand (d + s)) (h3' : P (threeView (d + 3)) = .expand (d + 3 + s))
    (h2 : P (twoView (d - s)) = .expand (d - s + 3))
    (h2' : P (twoView (d + 3 - s)) = .expand (d + 3 - s + 3)) : EdcsFails P 34 := by
  have t : ∀ d s : ZMod 6, s = 1 ∨ s = 5 → (- s = 1 ∨ - s = 5) ∧ ∃ σ : ZMod 6 × Bool,
      LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 0 = d ∧ LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 5 = d + s ∧
      LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 3 = d + 3 ∧ LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 2 = d + 3 + s ∧
      LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 1 = d - s ∧ LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 4 = d - s + 3 ∧
      LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 4 = d + 3 - s ∧
      LocalOrientation.toGlobal ⟨σ.1, σ.2⟩ 1 = d + 3 - s + 3 := by decide
  obtain ⟨-, σ, e0, e5, e3, e2, e1, e4, e4', e1'⟩ := t d s hs
  have h : EdcsHas P [(3, 5), (192, 2), (8, 4), (512, 1)] := by
    refine ⟨⟨σ.1, σ.2⟩, fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact edcr_fact (s := 3) (e := 0) (r := 5) (by decide) (by rw [e0, e5]; exact h3)
    · exact edcr_fact (s := 3) (e := 3) (r := 2) (by decide) (by rw [e3, e2]; exact h3')
    · exact edcr_fact (s := 2) (e := 1) (r := 4) (by decide) (by rw [e1, e4]; exact h2)
    · exact edcr_fact (s := 2) (e := 4) (r := 1) (by decide) (by rw [e4', e1']; exact h2')
  exact edcr_six h1 hV (edcr_list1 h) edcrLap30_ok edcrLap31_ok edcrLap36_ok edcrLap40_ok edcrLap41_ok
    edcrLap46_ok

/-! ## What is left of the straight table -/

/-- What is left of the straight table on connected starts. Next to one neighbour expanded toward it, in
direction `d`, the particle turns by `s d`, one of `1` and `5`. Next to one neighbour expanded elsewhere it
goes straight away or turns by `1` or `5`, but in direction `d - s d` it does not turn by `- s d`. And if
some corner view is not answered between its two neighbours, then for no `d` with `s (d + 3) = s d` both
directions `d - s d` and `d + 3 - s d` are answered straight away. -/
def EdcrLeft (P : Program) : Prop :=
  ∃ s : ZMod 6 → ZMod 6, (∀ d, (s d = 1 ∨ s d = 5) ∧ P (threeView d) = .expand (d + s d)) ∧
    (∀ d, P (twoView d) = .expand (d + 1) ∨ P (twoView d) = .expand (d + 3) ∨
      P (twoView d) = .expand (d + 5)) ∧
    (∀ d, P (twoView (d - s d)) ≠ .expand (d - s d - s d)) ∧
    ((∀ c, P (edcsCornerView c) = .expand (c + 1)) ∨
      ∀ d, s (d + 3) = s d → P (twoView (d - s d)) = .expand (d - s d + 3) →
        P (twoView (d + 3 - s d)) ≠ .expand (d + 3 - s d + 3))

/-- **The straight table fails on connected starts outside `EdcrLeft`**, whatever the program answers to
corners, forks, lines and all other views: at most 34 particles are enough. -/
theorem edcr_straight_fails {P : Program} (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    (h : ¬ EdcrLeft P) : EdcsFails P 34 := by
  classical
  by_contra hno
  have a3 : ∀ d, P (threeView d) = .expand (d + 1) ∨ P (threeView d) = .expand (d + 5) := by
    intro d
    by_contra hd
    rw [not_or] at hd
    exact hno (edcr_toward h1 hd.1 hd.2)
  have a2 : ∀ d, P (twoView d) = .expand (d + 1) ∨ P (twoView d) = .expand (d + 3) ∨
      P (twoView d) = .expand (d + 5) := by
    intro d
    by_contra hd
    rw [not_or, not_or] at hd
    exact hno (edcr_elsewhere h1 hd.1 hd.2.1 hd.2.2)
  have ex : ∀ d, ∃ s : ZMod 6, (s = 1 ∨ s = 5) ∧ P (threeView d) = .expand (d + s) := by
    intro d
    rcases a3 d with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨5, Or.inr rfl, h⟩
  choose s hs using ex
  refine h ⟨s, hs, a2, fun d hd => hno (edcr_pair h1 (hs d).1 (hs d).2 hd), ?_⟩
  by_cases hV : ∀ c, P (edcsCornerView c) = .expand (c + 1)
  · exact Or.inl hV
  · obtain ⟨c, hV⟩ := not_forall.1 hV
    refine Or.inr fun d e h2 h2' => hno (edcr_lap h1 hV (hs d).1 (hs d).2 ?_ h2 h2')
    have := (hs (d + 3)).2
    rwa [e] at this

/-- The same for a program that scatters all connected contracted starts of at most 34 particles. -/
theorem edcr_straight_table {P : Program} (h : EdcSolves P 34)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) : EdcrLeft P := by
  by_contra hno
  obtain ⟨w, a, b, c, d, e⟩ := edcr_straight_fails h1 hno
  exact e (h w a b c d)

/-- **What is left with both files**: a program with the straight table that scatters all connected
contracted starts of at most 69 particles is in `EdcrLeft`, and it answers no line view sideways or every
corner view between the two neighbours. -/
theorem edcr_straight_both {P : Program} (h : EdcSolves P 69)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) : EdcrLeft P ∧
      ((∀ d, P (edcsLineView d) = .stay ∨ P (edcsLineView d) = .expand d ∨
          P (edcsLineView d) = .expand (d + 3)) ∨
        ∀ d, P (edcsCornerView d) = .expand (d + 1)) :=
  ⟨edcr_straight_table (h.mono (by decide)) h1, edcs_straight_table h h1⟩

/-- What is left, for a witness of the row restricted to connected contracted starts. -/
theorem edcr_row_straight {P : Program} (h : ∀ w, model_event_driven.admits P w →
      (∀ i, (w.init i).tail = none) → ConnectedShape w.occupied → model_event_driven.Solves P w)
    (h1 : ∀ e, P (oneView e) = .expand (e + 3)) : EdcrLeft P :=
  edcr_straight_table (fun w a b c _ => h w a b c) h1

/-- **Programs that treat all directions alike**: the straight table, `threeView d` answered `d + s` and
`twoView d` answered `d + b` for all `d`. If such a program scatters the connected contracted starts of at
most 34 particles, then `s` is `1` or `5`, and either `b = s`, or `b = 3` and every corner view is answered
between its two neighbours. -/
theorem edcr_uniform {P : Program} (h : EdcSolves P 34) (h1 : ∀ e, P (oneView e) = .expand (e + 3))
    {s b : ZMod 6} (h3 : ∀ d, P (threeView d) = .expand (d + s))
    (h2 : ∀ d, P (twoView d) = .expand (d + b)) :
    (s = 1 ∨ s = 5) ∧ (b = s ∨ b = 3 ∧ ∀ c, P (edcsCornerView c) = .expand (c + 1)) := by
  obtain ⟨t, a, a2, a4, a5⟩ := edcr_straight_table h h1
  have inj : ∀ {x y : ZMod 6}, (Action.expand x : Action) = .expand y → x = y := fun h => by
    injection h
  have ts : ∀ d, t d = s := fun d => (add_left_cancel (inj ((h3 d).symm.trans (a d).2))).symm
  have hs : s = 1 ∨ s = 5 := ts 0 ▸ (a 0).1
  have hb : b = 1 ∨ b = 3 ∨ b = 5 := by
    rcases a2 0 with q | q | q
    · exact Or.inl (add_left_cancel (inj ((h2 0).symm.trans q)))
    · exact Or.inr (Or.inl (add_left_cancel (inj ((h2 0).symm.trans q))))
    · exact Or.inr (Or.inr (add_left_cancel (inj ((h2 0).symm.trans q))))
  have hn : b ≠ - s := by
    rintro rfl
    refine a4 0 ?_
    rw [ts, h2, sub_eq_add_neg (0 - s) s]
  refine ⟨hs, ?_⟩
  by_cases e : b = 3
  · subst e
    rcases a5 with a5 | a5
    · exact Or.inr ⟨rfl, a5⟩
    · exact absurd (h2 _) (a5 0 (by rw [ts, ts]) (h2 _))
  · have key : ∀ s b : ZMod 6, (s = 1 ∨ s = 5) → (b = 1 ∨ b = 3 ∨ b = 5) → b ≠ - s → b ≠ 3 → b = s := by
      decide
    exact Or.inl (key s b hs hb hn e)

/-! ## The hypotheses can be met, and what is left is not empty -/

theorem edcr_view_inj {s t : Fin 4} (hs : s ≠ 0) {d e : ZMod 6} (h : singleView s d = singleView t e) :
    s = t ∧ d = e := by
  have h1 : ∀ x, symCell (if x = d then s else 0) = symCell (if x = e then t else 0) :=
    fun x => congrFun (congrArg View.near h) x
  have h2 : ∀ x, decide ((if x = d then s else 0) = 3) = decide ((if x = e then t else 0) = 3) :=
    fun x => congrFun (congrArg View.nearEdge h) x
  have key : ∀ a b : Fin 4, symCell a = symCell b → decide (a = 3) = decide (b = 3) → a = b := by decide
  have h3 := key _ _ (h1 d) (h2 d)
  rw [ite_eq_left rfl] at h3
  by_cases e' : d = e
  · rw [ite_eq_left e'] at h3
    exact ⟨h3, e'⟩
  · rw [ite_eq_right e'] at h3
    exact absurd h3 hs

/-- A program that treats all directions alike on views with one neighbour, and stays otherwise. -/
theorem edcr_program (f : Fin 4 → Option (ZMod 6)) : ∃ P : Program, ∀ s : Fin 4, s ≠ 0 → ∀ d : ZMod 6,
    P (singleView s d) = act ((f s).map (d + ·)) := by
  classical
  refine ⟨fun v => if h : ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ v = singleView p.1 p.2 then
    act ((f h.choose.1).map (h.choose.2 + ·)) else .stay, fun s hs d => ?_⟩
  have h : ∃ p : Fin 4 × ZMod 6, p.1 ≠ 0 ∧ singleView s d = singleView p.1 p.2 := ⟨(s, d), hs, rfl⟩
  obtain ⟨e1, e2⟩ := edcr_view_inj hs h.choose_spec.2
  simp only [dite_eq_left h, ← e1, ← e2]

/-- Some program with the straight table is not in `EdcrLeft`: the hypotheses of `edcr_straight_fails` can
be met. -/
theorem edcr_fails_example : ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧ ¬ EdcrLeft P := by
  obtain ⟨P, h⟩ := edcr_program ![none, some 3, some 3, none]
  refine ⟨P, fun e => h 1 (by decide) e, ?_⟩
  rintro ⟨s, a, -⟩
  have h3 := (h 3 (by decide) 0).symm.trans (a 0).2
  exact Action.noConfusion h3

/-- Some program with the straight table is in `EdcrLeft`: it turns by `1` next to one expanded neighbour.
Nothing is claimed about which starts it scatters. -/
theorem edcr_left_example : ∃ P : Program, (∀ e, P (oneView e) = .expand (e + 3)) ∧ EdcrLeft P := by
  obtain ⟨P, h⟩ := edcr_program ![none, some 3, some 1, some 1]
  have h2 : ∀ d, P (twoView d) = .expand (d + 1) := fun d => h 2 (by decide) d
  have inj : ∀ {x y : ZMod 6}, (Action.expand x : Action) = .expand y → x = y := fun h => by
    injection h
  have n1 : ∀ d : ZMod 6, d - 1 + 1 ≠ d - 1 - 1 := by decide
  have n3 : ∀ d : ZMod 6, d - 1 + 1 ≠ d - 1 + 3 := by decide
  refine ⟨P, fun e => h 1 (by decide) e, fun _ => 1, fun d => ⟨Or.inl rfl, h 3 (by decide) d⟩,
    fun d => Or.inl (h2 d), fun d q => ?_, Or.inr fun d _ q => ?_⟩
  · exact n1 d (inj ((h2 _).symm.trans q))
  · exact absurd (inj ((h2 _).symm.trans q)) (n3 d)

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnectedStraightRest
