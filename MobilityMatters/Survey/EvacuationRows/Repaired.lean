module

public import MobilityMatters.Techniques.LineSearch.DoublingPlans
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.EvacuationRows.Polygons
public import MobilityMatters.Survey.Evacuation.Models.DiskSearchByzantine
public import MobilityMatters.Survey.Evacuation.Models.DiskSearchCrash
public import MobilityMatters.Survey.Evacuation.Models.LineTwoSpeedsF2f
public import MobilityMatters.Survey.Evacuation.Models.LineTwoSpeedsWireless
public import MobilityMatters.Survey.Evacuation.Models.TriangleBoundaryManyWireless
public import MobilityMatters.Survey.Evacuation.Models.TriangleTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeByzantine

@[expose] public section

/-!
# The rows the repaired search assembler makes faithful and reachable

The assembler `Assemble/Search.lean` was repaired on 5 November 2026 (the tracker
`verify/survey/evacuation-tracker.md`, group A):

* the evacuation goal `search` is a task (a non-faulty robot reaches the hidden point),
  where it used to be `False`;
* the faults reach the communication (`CommOkF`): the adversary's choice of the faulty
  robots is not known, a crashed robot is silent, and a Byzantine claim is news only as a
  message the robots cannot tell from a true report;
* the triangle of the value `triangle-boundary` is the unit equilateral one;
* the speeds with `speeds = distinct` are the instance's (`SearchInstance.speeds`,
  `SpeedProfile`), and the distinct-speed line deadline is normalised by the slowest
  robot (`taskDeadline`).

The rows below are the generated obligations whose measure the generator could not read
off (`Claim … Bound.finite …`): "some admissible algorithm solves every instance it
admits".  They say **less** than the survey's bounds and are recorded as
`PROVED (WEAKENED …)`.

| row | algorithm |
|---|---|
| `disk-search-crash`, `disk-search-byzantine` | the disk tour of two robots (one of them is not faulty) |
| `disk-three-byzantine` | the disk tour of three robots |
| `triangle-boundary-many-wireless` | the triangle tour from the boundary start (`triangle-two-wireless`: `TriangleEquilateral.lean`, hub task 389) |
| `line-two-speeds-f2f`, `line-two-speeds-wireless` | the mimicry strategy at the instance's speeds `1` and `v ≤ 1` |
-/

namespace MobilityMatters.Survey.EvacuationRows.Repaired

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationRows.Tour
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Polyline
open MobilityMatters.Survey.LinearSearch.Proofs

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The goal `search` of the disk -/

/-- **One of two robots is not faulty** when the adversary makes at most one faulty. -/
theorem exists_nonfaulty_of_card_le {w : SearchInstance} {k : ℕ} (hk : 2 ≤ k)
    (hcard : w.faulty.card ≤ 1) : ∃ i : Fin k, i.val ∉ w.faulty := by
  rcases exists_reliable_of_card_le_one (w := w) (i := 0) (j := 1) (by decide) hcard with
    h | h
  · exact ⟨⟨0, by omega⟩, h⟩
  · exact ⟨⟨1, by omega⟩, h⟩

/-- **The disk tour meets the goal `search`**: a robot the adversary has not made faulty is
at the hidden point by `1 + 2π`.  The variant must leave a non-faulty robot in every
instance of the team (`hgood`). -/
theorem tour_solves_search {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.Search.meaning)
    {k : ℕ} (hk : P.robots.ok k) (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hgood : ∀ w : SearchInstance, WellFormed P w → w.k = k → ∃ i : Fin k, i.val ∉ w.faulty)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World)
    (hadm : (assemble axes evacuationGoal P).admits ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w) :
    (assemble axes evacuationGoal P).Solves ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w := by
  have hwk : w.1.k = k := hadm
  obtain ⟨i, hi⟩ := hgood w.1 w.2 hwk
  obtain ⟨-, -, -, hS⟩ := disk_facts hd he w.2
  obtain ⟨t, ht0, htT, hwalk⟩ := walkPos_hits hS
  change P.movement.constrain P.domain.closedFence (tour k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tour k) (P.goal.deadline P.domain P.speeds (tour k) w.1)) w.1)
  rw [hmv, hd, hg]
  exact ⟨i, t, hi, ht0, htT, hwalk⟩

/-- In the search variants of the disk, a team of `k ≥ 2` robots keeps a robot that is not
faulty (the budget is `1`). -/
theorem search_good {P : Parts} (hb : P.budget = 1) {k : ℕ} (hk : 2 ≤ k) :
    ∀ w : SearchInstance, WellFormed P w → w.k = k → ∃ i : Fin k, i.val ∉ w.faulty := by
  intro w hw _
  have hc := hw.card_faulty
  rw [hb] at hc
  exact exists_nonfaulty_of_card_le hk hc

/-- `disk-search-crash`, [Georgiou2023OptimalCircle] Theorem 2 — **weakened**: the
generated obligation leaves the time unconstrained (the survey's `1 + 2π(f+1)/k`). -/
-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
theorem Georgiou2023OptimalCircle_disk_search_crash_0_weakened :
    Claim Models.model_disk_search_crash Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨tour 2, tour_admissible (P := Models.parts_disk_search_crash) (k := 2) rfl rfl
      (show 1 ≤ 2 by norm_num) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, trivial, trivial,
    trivial, trivial, admits_instanceOf_one _ _ _ .disk (show 1 ≤ 2 by norm_num) (show 1 ≤ 2 by norm_num)
      rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h),
    fun w hw => tour_solves_search (P := Models.parts_disk_search_crash)
      rfl rfl rfl (show 1 ≤ 2 by norm_num) rfl (search_good rfl le_rfl) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree) w hw⟩

/-- With at most one faulty robot in a team of `k ≥ 3`, there are two distinct non-faulty
robots. -/
private theorem exists_two_nonfaulty {k : ℕ} (hk : 3 ≤ k) {F : Finset ℕ} (hF : F.card ≤ 1) :
    ∃ i j : Fin k, i ≠ j ∧ i.val ∉ F ∧ j.val ∉ F := by
  by_cases h0 : (0 : ℕ) ∈ F
  · have h1 : (1 : ℕ) ∉ F := fun h1 => by
      have := Finset.card_le_one.mp hF 1 h1 0 h0; omega
    have h2 : (2 : ℕ) ∉ F := fun h2 => by
      have := Finset.card_le_one.mp hF 2 h2 0 h0; omega
    exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], h1, h2⟩
  · by_cases h1 : (1 : ℕ) ∈ F
    · have h2 : (2 : ℕ) ∉ F := fun h2 => by
        have := Finset.card_le_one.mp hF 2 h2 1 h1; omega
      exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], h0, h2⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], h0, h1⟩

/-- If two distinct non-faulty robots both stand on `w.hidden` at time `t ≥ 0` and at most one
robot is faulty, then `Certified D 1 true alg w t` holds: in any consistent alternative `w'` with
at most one faulty robot, at least one of those two robots is also non-faulty in `w'`, so its
announcement `some w.hidden` forces `w'.hidden = w.hidden`. -/
private theorem certified_of_two_nonfaulty_at {D : Family.Domain.Meaning} {alg : SearchStrategy}
    {w : SearchInstance} {t : ℝ} (ht0 : 0 ≤ t) {i j : Fin alg.k} (hij : i ≠ j)
    (hi : i.val ∉ w.faulty) (hj : j.val ∉ w.faulty)
    (hγi : alg.γ w alg.coins i t = w.hidden) (hγj : alg.γ w alg.coins j t = w.hidden) :
    Family.Evacuation.Goal.CertifiedSearch.Certified D 1 true alg w t := by
  intro w' _ hw'f hcons
  have hpick : (i.val ∉ w'.faulty ∧ alg.γ w alg.coins i t = w.hidden ∧ i.val ∉ w.faulty) ∨
      (j.val ∉ w'.faulty ∧ alg.γ w alg.coins j t = w.hidden ∧ j.val ∉ w.faulty) := by
    by_cases hi' : i.val ∈ w'.faulty
    · right
      refine ⟨fun hj' => hij (Fin.ext (Finset.card_le_one.mp hw'f _ hi' _ hj')), hγj, hj⟩
    · left
      exact ⟨hi', hγi, hi⟩
  rcases hpick with ⟨hr', hγr, hr⟩ | ⟨hr', hγr, hr⟩
  · have hmsg := hcons.2.1 i t ht0 le_rfl
    simp only [Family.Evacuation.Goal.CertifiedSearch.msg, hr, hr', ↓reduceIte, hγr] at hmsg
    split_ifs at hmsg with h
    · exact Option.some.inj hmsg
  · have hmsg := hcons.2.1 j t ht0 le_rfl
    simp only [Family.Evacuation.Goal.CertifiedSearch.msg, hr, hr', ↓reduceIte, hγr] at hmsg
    split_ifs at hmsg with h
    · exact Option.some.inj hmsg

/-- The tour of `k ≥ 3` robots solves `Models.model_disk_search_byzantine` (goal `CertifiedSearch`,
hub task 373 2b): every robot walks the same boundary tour, so at the exit at least two non-faulty
robots announce `some w.hidden` simultaneously, certifying the exit against one liar. -/
theorem tour_solves_certified_disk_byzantine (k : ℕ) (hk : 3 ≤ k)
    (w : Models.model_disk_search_byzantine.World)
    (hadm : Models.model_disk_search_byzantine.admits
      ⟨tour k, tour_admissible (P := Models.parts_disk_search_byzantine) (k := k) rfl rfl
        (show 1 ≤ k by omega) rfl (by first | exact Or.inl rfl | exact Or.inr rfl)
        (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩ w) :
    Models.model_disk_search_byzantine.Solves
      ⟨tour k, tour_admissible (P := Models.parts_disk_search_byzantine) (k := k) rfl rfl
        (show 1 ≤ k by omega) rfl (by first | exact Or.inl rfl | exact Or.inr rfl)
        (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩ w := by
  have hc : w.1.faulty.card ≤ 1 := w.2.card_faulty
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_nonfaulty hk hc
  obtain ⟨-, -, -, hS⟩ := disk_facts (P := Models.parts_disk_search_byzantine) rfl rfl w.2
  obtain ⟨t, ht0, htT, hwalk⟩ := walkPos_hits hS
  refine ⟨⟨i, t, hi, ht0, htT, hwalk⟩, t, ht0, htT, ?_⟩
  exact certified_of_two_nonfaulty_at ht0 hij hi hj hwalk hwalk

/-- `disk-search-byzantine`, [Georgiou2023OptimalCircle] Theorem 3 — **weakened**: the
generated obligation leaves the time unconstrained (the survey's `1 + 4π/k`).  Since hub task 373
2b (3 Dec 2026), `Models.model_disk_search_byzantine` uses `CertifiedSearch`, which requires
`k ≥ 3` at `f = 1`; `tour 3` meets it (all three robots walk together around the boundary). -/
-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (`3 ≤ k`, `1 + 4π/k`) is STATED ONLY.
theorem Georgiou2023OptimalCircle_disk_search_byzantine_0_weakened :
    Claim Models.model_disk_search_byzantine Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨tour 3, tour_admissible (P := Models.parts_disk_search_byzantine) (k := 3) rfl rfl
      (show 1 ≤ 3 by norm_num) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, trivial, trivial,
    trivial, trivial, admits_instanceOf_one _ _ _ .disk (show 1 ≤ 3 by norm_num) (show 1 ≤ 3 by norm_num)
      rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h),
    fun w hw => tour_solves_certified_disk_byzantine 3 le_rfl w hw⟩

/-- The search rows hold for every team `k ≥ 2` under crash faults (`k = 1` may fail) and for
every team `k ≥ 3` under Byzantine `CertifiedSearch` (`f = 1`; with `k = 2` no algorithm can
certify to an outside observer). -/
theorem disk_search_all_teams (k : ℕ) (hk : 2 ≤ k) :
    (∃ A : Models.model_disk_search_crash.Algo, Models.model_disk_search_crash.agents A = k ∧
      ∀ w, Models.model_disk_search_crash.admits A w → Models.model_disk_search_crash.Solves A w) ∧
    (3 ≤ k → ∃ A : Models.model_disk_search_byzantine.Algo,
      Models.model_disk_search_byzantine.agents A = k ∧
      ∀ w, Models.model_disk_search_byzantine.admits A w →
        Models.model_disk_search_byzantine.Solves A w) :=
  ⟨⟨⟨tour k, tour_admissible (P := Models.parts_disk_search_crash) (k := k) rfl rfl
        (show 1 ≤ k by omega) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, rfl, fun w hw =>
      tour_solves_search (P := Models.parts_disk_search_crash) rfl rfl rfl
        (show 1 ≤ k by omega) rfl (search_good rfl hk) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree) w hw⟩,
    fun hk3 => ⟨⟨tour k, tour_admissible (P := Models.parts_disk_search_byzantine) (k := k) rfl rfl
        (show 1 ≤ k by omega) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, rfl, fun w hw =>
      tour_solves_certified_disk_byzantine k hk3 w hw⟩⟩

/-! ## Three wireless robots, one Byzantine -/

/-- `disk-three-byzantine`, [Czyzowicz2017Faulty] Theorem 2 — **weakened**: the statement the
generated obligation had until 6 Nov 2026, written out (every measure unconstrained).  Since
then the generator reads the survey's `1 + 4π/3 + √3 ≈ 6.921` (a closed form followed by its
approximation, `proof/generator-dropped-bounds-2026-11-06.md`), so the generated obligation is an
`RClaim` with that bound, which this proof does not meet: the tour of three robots brings every
non-faulty robot to the exit by `1 + 2π`. -/
theorem Czyzowicz2017Faulty_disk_three_byzantine_0_weakened :
    Claim Models.model_disk_three_byzantine Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  claim_finite_all (k := 3) rfl rfl rfl (show 3 = 3 from rfl) (by norm_num) rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)

/-! ## The triangle, start on the boundary -/

/-- For a well-formed instance of a triangle-boundary domain, the start lies in the unit equilateral triangle, the instance domain is that triangle, and the start is a legal point for the triangle's boundary legs `triLegs`. -/
theorem tb_facts {P : Parts} (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.start ∈ unitTriangle ∧ w.domain = unitTriangle ∧ Legal w.start triLegs := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hTB, -, hD⟩ := hdom
  have hs : w.start ∈ w.domain := hTB.start_mem
  rw [hD] at hs
  exact ⟨hs, hD, triLegs_legal hs⟩

/-- For a well-formed instance of a triangle-boundary domain, the hidden point is one of the exits, and the boundary walk `poly w.start triLegs` reaches it at some time `t` with `0 ≤ t ≤ 4`. -/
theorem tb_cover {P : Parts} (hd : P.domain = Family.Domain.TriangleBoundary.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.hidden ∈ w.exits ∧ ∃ t, 0 ≤ t ∧ t ≤ 4 ∧ poly w.start triLegs t = w.hidden := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨⟨-, hs, he⟩, hmem, hD⟩ := hdom
  rw [hD] at hs he
  exact ⟨hmem, triLegs_cover (isClosed_unitTriangle.frontier_subset hs) he⟩

/-- **The instance of the boundary of the triangle meets its domain condition.** -/
theorem tb_ok_instanceOf (k : ℕ) :
    Family.Domain.TriangleBoundary.meaning.ok (instanceOf .triangleBoundary .one k) := by
  refine ⟨⟨⟨!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2], ?_, rfl⟩,
    vertex_mem_frontier_unitTriangle, vertex_mem_frontier_unitTriangle⟩, mem_exitsOf _ _, rfl⟩
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold NondegenerateTriangle
  show ((1 : ℝ) - 0) * (Real.sqrt 3 / 2 - 0) - (0 - 0) * (1 / 2 - 0) ≠ 0
  intro h
  linarith

/-- **The triangle tour of every team `k ≥ 1`** solves every instance of
`triangle-boundary-many-wireless` it admits, from every start on the boundary. -/
theorem triangle_boundary_tour_all_teams (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Models.model_triangle_boundary_many_wireless.Algo,
      Models.model_triangle_boundary_many_wireless.agents A = k ∧ ∀ w,
        Models.model_triangle_boundary_many_wireless.admits A w →
          Models.model_triangle_boundary_many_wireless.Solves A w :=
  ⟨⟨polyTour k triLegs 4, polyTour_admissible
      (P := Models.parts_triangle_boundary_many_wireless) rfl hk
      triLegs 4 convex_unitTriangle triLegs_mem (tb_facts rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w _ => polyTour_solves_all (P := Models.parts_triangle_boundary_many_wireless)
      rfl rfl rfl rfl hk convex_unitTriangle triLegs_mem (tb_facts rfl)
      (tb_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- `triangle-boundary-many-wireless`, [Czyzowicz2015Wireless] Theorems 1 and 3 —
**weakened**: the generated obligation leaves the time unconstrained (the survey's
`3/2 + y`). -/
theorem Czyzowicz2015Wireless_triangle_boundary_many_wireless_0_weakened :
    Claim Models.model_triangle_boundary_many_wireless Bound.finite Bound.finite Bound.finite
      Bound.finite := by
  obtain ⟨A, hAk, hA⟩ := triangle_boundary_tour_all_teams 1 le_rfl
  exact ⟨A, trivial, trivial, trivial, trivial,
    admits_instanceOf_one _ _ _ .triangleBoundary (show 1 ≤ A.1.k by have : A.1.k = 1 := hAk; omega)
      (show 1 ≤ A.1.k by have : A.1.k = 1 := hAk; omega) rfl (tb_ok_instanceOf _) trivial
      (fun h => nomatch h), hA⟩

/-! ## The line, two robots of different speeds -/

/-- **The mimicry strategy evacuates the line** with the instance's speeds `1` and
`v ≤ 1`: both robots reach the exit within the deadline `9 · |x| / v`, the ratio `9` in
the normalisation by the slowest robot [Bampas2019Speeds, Section 2]. -/
theorem mimicry_evacuates {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Line.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hsp : P.speeds = Model.Speeds.Distinct.meaning) (hr : P.robots = Family.Robots.Two.meaning)
    (hf : P.faults = Model.Faults.None.meaning)
    (hrand : P.algorithm = Model.Algorithm.Deterministic.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves
      ⟨mimicrySearchStrategy, mimicrySearchStrategy_admissible_gen P hr hf hsp
        (Or.inl hrand) hd (by rw [hg]; rfl)⟩ w := by
  obtain ⟨h0, hv0, hv1⟩ := line_speeds_of_wellFormed w.2 hsp hd
  have hdom := w.2.2.2.1
  rw [hd] at hdom
  obtain ⟨hh1, hlex, -, hstart, hmem⟩ := hdom
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  have hmin : min (w.1.speeds 0) (w.1.speeds 1) = w.1.speeds 1 := by
    rw [h0]; exact min_eq_right hv1
  change P.movement.constrain P.domain.closedFence mimicrySearchStrategy w.1
    (P.goal.within P.algorithm (withDeadline mimicrySearchStrategy
      (P.goal.deadline P.domain P.speeds mimicrySearchStrategy w.1)) w.1)
  rw [hmv, hd, hg, hsp]
  intro i _
  obtain ⟨t, ht0, ht1, ht2⟩ := mimicryPlan_reaches w.1 i hstart hh1 hx hv0 hv1
  refine ⟨t, ht0, ?_, w.1.hidden, hmem, ht2⟩
  show t ≤ 9 * dist w.1.start w.1.hidden / min (w.1.speeds 0) (w.1.speeds 1)
  rw [hmin, mul_div_right_comm]
  exact ht1

/-- `line-two-speeds-f2f`, [Bampas2019Speeds] Theorem 3.11 — the row's statement before
11 Nov 2026, when the generator left the ratio unconstrained: the mimicry strategy captures,
with ratio `9` for every `v`.  The restored row (`(1+3v)/(1-v)`, `9v`) is proved by the
algorithm `A*` in `LinearSearch/TwoSpeedsBampas.lean`. -/
theorem Bampas2019Speeds_line_two_speeds_f2f_0_weakened :
    Claim Models.model_line_two_speeds_f2f Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨mimicrySearchStrategy, mimicrySearchStrategy_admissible_gen Models.parts_line_two_speeds_f2f rfl rfl rfl (Or.inl rfl)
      rfl rfl⟩, trivial, trivial, trivial, trivial,
    admits_line_instance _ _ _ rfl (show 1 ≤ 2 by norm_num) rfl rfl
      (show (∀ _ : ℕ, (0 : ℝ) < 1) ∧ ((1 : ℝ) = 1 ∧ (1 : ℝ) ≤ 1 ∧ ∀ i : ℕ, 2 ≤ i → (1 : ℝ) = 1) from
        ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
      (fun h => nomatch h),
    fun w _ => mimicry_evacuates (P := Models.parts_line_two_speeds_f2f) rfl rfl rfl rfl rfl
      rfl rfl w⟩

/-- `line-two-speeds-wireless`, [Bampas2019Speeds] Theorem 4.8 — the row's statement before
11 Nov 2026, when the generator left the ratio unconstrained (the restored row is STATED ONLY). -/
theorem Bampas2019Speeds_line_two_speeds_wireless_0_weakened :
    Claim Models.model_line_two_speeds_wireless Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  ⟨⟨mimicrySearchStrategy, mimicrySearchStrategy_admissible_gen Models.parts_line_two_speeds_wireless rfl rfl rfl (Or.inl rfl)
      rfl rfl⟩, trivial, trivial, trivial, trivial,
    admits_line_instance _ _ _ rfl (show 1 ≤ 2 by norm_num) rfl rfl
      (show (∀ _ : ℕ, (0 : ℝ) < 1) ∧ ((1 : ℝ) = 1 ∧ (1 : ℝ) ≤ 1 ∧ ∀ i : ℕ, 2 ≤ i → (1 : ℝ) = 1) from
        ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
      (fun h => nomatch h),
    fun w _ => mimicry_evacuates (P := Models.parts_line_two_speeds_wireless) rfl rfl rfl rfl
      rfl rfl rfl w⟩

#print axioms Georgiou2023OptimalCircle_disk_search_crash_0_weakened
#print axioms Georgiou2023OptimalCircle_disk_search_byzantine_0_weakened
#print axioms disk_search_all_teams
#print axioms Czyzowicz2017Faulty_disk_three_byzantine_0_weakened
#print axioms Czyzowicz2015Wireless_triangle_boundary_many_wireless_0_weakened
#print axioms triangle_boundary_tour_all_teams
#print axioms Bampas2019Speeds_line_two_speeds_f2f_0_weakened
#print axioms Bampas2019Speeds_line_two_speeds_wireless_0_weakened

end MobilityMatters.Survey.EvacuationRows.Repaired
