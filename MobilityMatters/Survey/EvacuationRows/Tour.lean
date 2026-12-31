module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationDisk
public import MobilityMatters.Survey.Evacuation.Models.DiskByzantineF2f
public import MobilityMatters.Survey.Evacuation.Models.DiskByzantineWireless
public import MobilityMatters.Survey.Evacuation.Models.DiskCrashF2f
public import MobilityMatters.Survey.Evacuation.Models.DiskManyWireless
public import MobilityMatters.Survey.Evacuation.Models.DiskPriority
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoSpeeds
public import MobilityMatters.Survey.Evacuation.Models.FetchTwoF2f
public import MobilityMatters.Survey.Evacuation.Models.FetchTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.FetchTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSpeeds
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.FetchTwoF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskPriority
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskByzantineWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskByzantineF2f

@[expose] public section

/-!
# The disk tour over the generated models of `evacuation`

The **tour** of the disk: every robot of a team of `k` walks from the centre to the
boundary point `(1, 0)` and then once around the circle, at unit speed, whatever the
exit is (`EvacuationDisk.walkPos`).  It visits every point of the unit circle by the
time `1 + 2π`.  It is the trivial algorithm of the family (the survey compares the
Byzantine algorithms of [Behrouz2025Byzantine] with it), and it is admissible in every
generated model whose domain is the disk with one exit, **for every team `k ≥ 1`**, every
communication model, every fault model and both speed models
(`tour_admissible`): its trajectory does not depend on the exit, so the generated
causality condition `CommOk` holds trivially, and its reports are those of a reliable
robot.

The rows it discharges are the generated obligations whose measure the generator could
not read off (`Claim … Bound.finite …`): the generated statement is "some admissible
algorithm solves every instance it admits", which says **less** than the survey's bound.
They are recorded as `PROVED (WEAKENED …)`.  Two of them are degenerate and are
flagged in the tracker:

* `fetch-two-*`: the generated instance has one exit, and the treasure is that exit
  (`Family.Domain.Disk.meaning.ok` puts the hidden point among the exits), so search-and-fetch is
  plain evacuation; since 26 December 2026 the rows are bound to the models of `FetchModel.lean`
  with two hidden points, and the theorems here are no longer the rows;
* `disk-two-speeds`: until 5 November 2026 the speeds belonged to the strategy; they are
  now the instance's (`1` and `v ≥ 1`, `SpeedProfile`), and the tour moves at speed `1`,
  which every robot may.

For the variants with `robots = any` the tour is proved for **every** team
(`*_all_teams`), so the discharge is not restricted to one team.
-/

namespace MobilityMatters.Survey.EvacuationRows.Tour

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The walk to `(1, 0)` and around the circle visits every point of the circle by
`1 + 2π`. -/
theorem walkPos_hits {p : E} (hp : p ∈ Metric.sphere (0 : E) 1) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 + 2 * Real.pi ∧ walkPos t = p := by
  obtain ⟨t, ht0, htT, e, he, het⟩ := walkStrategy_solves ⟨⟨p, hp⟩⟩ (0 : Fin 1)
  have he' : e = ⟨p, hp⟩ := by simpa [OneExit.exits] using he
  subst he'
  exact ⟨t, ht0, htT, het⟩

/-- The **tour** of a team of `k` robots. -/
noncomputable def tour (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ _ _ t => walkPos t
  T := 1 + 2 * Real.pi
  reports := fun w _ t => if walkPos t = w.hidden then some w.hidden else none

/-- The facts of a well-formed instance of a disk variant with one exit. -/
theorem disk_facts {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning) (he : P.exits = Family.Exits.One.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧
      w.hidden ∈ Metric.sphere (0 : E) 1 := by
  obtain ⟨-, hex, hdom, -, -, -⟩ := hw
  rw [he] at hex
  rw [hd] at hdom
  obtain ⟨hD, hdomeq, hstart, hmem⟩ := hdom
  have hcard : w.exits.card = 1 := hex
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a = w.hidden := by
    rw [ha] at hmem
    exact (Finset.mem_singleton.mp hmem).symm
  exact ⟨by rw [ha, ha'], hstart, hdomeq, hD⟩

/-- In a fault-free variant the adversary makes no robot faulty. -/
theorem faulty_empty {P : Parts} (hf : P.budget = 0)
    {w : SearchInstance} (hw : WellFormed P w) : w.faulty = ∅ := by
  have h : w.faulty.card ≤ P.budget := hw.card_faulty
  rw [hf] at h
  exact Finset.card_eq_zero.mp (by omega)

/-- **The tour is admissible** in every disk variant with one exit, for every team the
variant admits. -/
theorem tour_admissible {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) {k : ℕ} (hk : P.robots.ok k)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (tour k) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun _ t => walkPos t : Fin k → ℝ → E) w.hidden
        (fun _ t => if walkPos t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  have hsp : ∀ (w : SearchInstance) (i : Fin k),
      SpeedBounded 1 ((tour k).γ w (tour k).coins i) := by
    intro w i s t hs hst
    have := dist_walkPos_le hs hst
    show dist (walkPos s) (walkPos t) ≤ 1 * (t - s)
    linarith
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    show walkPos 0 = w.start
    rw [walkPos_zero, (disk_facts hd he hw).2.1]
  · intro w hw
    exact speedOk_of_unit hspeeds (hsp w) (fun hs i => one_le_speeds_disk hw hd hs i)
  · intro w hw r i t ht
    show walkPos t ∈ w.domain
    rw [(disk_facts hd he hw).2.2.1, unitDisk, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact norm_walkPos_le ht
  · intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · intro w hw
    rcases hfaults with h | h | h <;> rw [h]
    · intro i; exact hrel w i
    · refine ⟨fun i _ => hrel w i, ?_⟩
      intro i _ t y hy
      exact (hrel w i).2 t y hy
    · intro i _; exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rcases hspeeds with hs | hs <;> rw [hs]
    · intro _ i
      rfl
    · intro h
      cases h

/-- The tour meets the goal `all` with its deadline `1 + 2π`: every robot (faulty or
not) is at the exit at some time `t ≤ 1 + 2π`. -/
theorem tour_all {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning) (he : P.exits = Family.Exits.One.meaning)
    {k : ℕ} {w : SearchInstance} (hw : WellFormed P w) (i : Fin k) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 + 2 * Real.pi ∧ ∃ e ∈ w.exits, (tour k).γ w (tour k).coins i t = e := by
  obtain ⟨hex, -, -, hS⟩ := disk_facts hd he hw
  obtain ⟨t, ht0, htT, hwalk⟩ := walkPos_hits hS
  exact ⟨t, ht0, htT, w.hidden, by rw [hex]; exact Finset.mem_singleton_self _, hwalk⟩

/-! ## The variants with the goal `all` -/

/-- A disk variant with the goal `all`, as the generated model reads it. -/
theorem tour_solves_all {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    {k : ℕ} (hk : P.robots.ok k)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w := by
  change P.movement.constrain P.domain.closedFence (tour k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tour k) (P.goal.deadline P.domain P.speeds (tour k) w.1)) w.1)
  rw [hmv, hd, hg]
  intro i _
  exact tour_all hd he w.2 i

/-- **Every team `k ≥ 1`** of a disk variant with the goal `all` and any number of robots
has an admissible algorithm of exactly `k` robots that solves every instance it admits. -/
theorem all_teams_all {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hr : P.robots = Family.Robots.Any.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning) (k : ℕ) (hk : 1 ≤ k)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    ∃ A : (assemble axes evacuationGoal P).Algo, (assemble axes evacuationGoal P).agents A = k ∧
      ∀ w, (assemble axes evacuationGoal P).admits A w →
        (assemble axes evacuationGoal P).Solves A w := by
  have hk' : P.robots.ok k := by rw [hr]; exact hk
  exact ⟨⟨tour k, tour_admissible hd he hk' hstart hspeeds hfaults hcoins⟩, rfl,
    fun w _ => tour_solves_all hd he hg hk' hmv hstart hspeeds hfaults hcoins w⟩

/-- The weakened claim (`Claim` with every bound `finite`) of a disk variant with the goal
`all`, from the tour of a team the variant admits. -/
theorem claim_finite_all {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    {k : ℕ} (hk : P.robots.ok k) (hk1 : 1 ≤ k)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (hs1 : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1)) :
    Claim (assemble axes evacuationGoal P) Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩, trivial, trivial, trivial, trivial,
    admits_instanceOf_one _ _ _ .disk hk hk1 he (by rw [hd]; exact disk_ok_instanceOf _ _) hs1
      (by rw [hg]; exact fun h => nomatch h),
    fun w _ => tour_solves_all hd he hg hk hmv hstart hspeeds hfaults hcoins w⟩

-- `disk-byzantine-wireless`, [Behrouz2025Byzantine] Theorem 1: the row is NOT STATED since hub
-- task 219 (ruling of 19 Nov 2026, SE-budget); its former weakened proof (`Claim … Bound.finite`)
-- is the same statement as `Leonardos2023Symmetric_disk_byzantine_wireless_0_weakened` below.

-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
/-- `disk-byzantine-wireless`, [Leonardos2023Symmetric] Theorem 3 — **weakened**. The statement has no hypotheses: its conclusion is `Claim Models.model_disk_byzantine_wireless Bound.finite Bound.finite Bound.finite Bound.finite`. In that model (`axes_disk_byzantine_wireless`, `parts_disk_byzantine_wireless`) the domain is the disk with one exit, the goal is `all`, communication is wireless, speeds are equal, the algorithm is deterministic, and the fault budget is `1` Byzantine robot. Since every bound is `Bound.finite`, `Claim` imposes no constraint on the number of agents, colours, bits or time; it only asserts some admissible algorithm admits at least one instance and `Solves` every instance it admits. The proof exhibits the one-robot tour (`tour 1`, via `claim_finite_all`), so this is a solvability statement only: it does not prove the survey bound in the team `k`, which is STATED ONLY. -/
theorem Leonardos2023Symmetric_disk_byzantine_wireless_0_weakened :
    Claim Models.model_disk_byzantine_wireless Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_all (k := 1) rfl rfl rfl (show 1 ≤ 1 from le_rfl) le_rfl rfl rfl
    (Or.inl rfl)
    (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    Model.Algorithm.Deterministic.admitsCoinFree trivial

-- `disk-byzantine-f2f`, [Behrouz2025Byzantine] Theorem 2: the row is NOT STATED since hub task 219
-- (ruling of 19 Nov 2026, SE-budget); its former weakened proof (`Claim … Bound.finite`) is the
-- same statement as `Leonardos2023Symmetric_disk_byzantine_f2f_0_weakened` below.

-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
/-- `disk-byzantine-f2f`, [Leonardos2023Symmetric] Theorem 6 — **weakened**. The statement has no hypotheses: its conclusion is `Claim Models.model_disk_byzantine_f2f Bound.finite Bound.finite Bound.finite Bound.finite`. In that model (`axes_disk_byzantine_f2f`, `parts_disk_byzantine_f2f`) the domain is the disk with one exit, the goal is `all`, communication is face-to-face (`f2f`), speeds are equal, the algorithm is deterministic, and the fault budget is `1` Byzantine robot. Since every bound is `Bound.finite`, `Claim` imposes no constraint on the number of agents, colours, bits or time; it only asserts some admissible algorithm admits at least one instance and `Solves` every instance it admits. The proof exhibits the one-robot tour (`tour 1`, via `claim_finite_all`), so this is a solvability statement only: it does not prove the survey bound in the team `k`, which is STATED ONLY. -/
theorem Leonardos2023Symmetric_disk_byzantine_f2f_0_weakened :
    Claim Models.model_disk_byzantine_f2f Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_all (k := 1) rfl rfl rfl (show 1 ≤ 1 from le_rfl) le_rfl rfl rfl
    (Or.inl rfl)
    (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    Model.Algorithm.Deterministic.admitsCoinFree trivial

-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
/-- `disk-crash-f2f`, [Leonardos2023Symmetric] Theorem 5 — **weakened**. The statement has no hypotheses: its conclusion is `Claim Models.model_disk_crash_f2f Bound.finite Bound.finite Bound.finite Bound.finite`. In that model (`axes_disk_crash_f2f`, `parts_disk_crash_f2f`) the domain is the disk with one exit, the goal is `all`, communication is face-to-face (`f2f`), speeds are equal, the algorithm is deterministic, and the fault budget is `1` crash fault. Since every bound is `Bound.finite`, `Claim` imposes no constraint on the number of agents, colours, bits or time; it only asserts some admissible algorithm admits at least one instance and `Solves` every instance it admits. The proof exhibits the one-robot tour (`tour 1`, via `claim_finite_all`), so this is a solvability statement only: it does not prove the survey bound in the team `k`, which is STATED ONLY. -/
theorem Leonardos2023Symmetric_disk_crash_f2f_0_weakened :
    Claim Models.model_disk_crash_f2f Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_all (k := 1) rfl rfl rfl (show 1 ≤ 1 from le_rfl) le_rfl rfl rfl
    (Or.inl rfl)
    (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    Model.Algorithm.Deterministic.admitsCoinFree trivial

-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
/-- `disk-many-wireless`, [Czyzowicz2014Evacuating] — **weakened**. The statement has no hypotheses: its conclusion is `Claim Models.model_disk_many_wireless Bound.finite Bound.finite Bound.finite Bound.finite`. In that model (`axes_disk_many_wireless`, `parts_disk_many_wireless`) the domain is the disk with one exit, the goal is `all`, communication is wireless, speeds are equal, the algorithm is deterministic, and the fault budget is `0` (no faults). Since every bound is `Bound.finite`, `Claim` imposes no constraint on the number of agents, colours, bits or time; it only asserts some admissible algorithm admits at least one instance and `Solves` every instance it admits. The proof exhibits the one-robot tour (`tour 1`, via `claim_finite_all`), so this is a solvability statement only: it does not prove the survey bound in the team `k`, which is STATED ONLY. -/
theorem Czyzowicz2014Evacuating_disk_many_wireless_0_weakened :
    Claim Models.model_disk_many_wireless Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_all (k := 1) rfl rfl rfl (show 1 ≤ 1 from le_rfl) le_rfl rfl rfl
    (Or.inl rfl)
    (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    Model.Algorithm.Deterministic.admitsCoinFree trivial

/- `Tour.Lamprou2020Fast_disk_two_speeds_0` is retired (hub task 224, 19 Nov 2026): the row is
restated per value of the fast robot's speed (`∀ V ≥ 2`, Half-Chord time of [Lamprou2020Fast]
Thm 5 on the slice `v = V`), which the unit tour does not meet; the row is STATED ONLY. -/

/-- `disk-two-speeds`, [Lamprou2020Fast] — **weakened**, a solvability lemma (the time
unconstrained), not a proof of the row: the speeds are the instance's (`1` and `v ≥ 1`), and the
tour moves both robots at speed `1`. -/
theorem Lamprou2020Fast_disk_two_speeds_0_weakened :
    Claim Models.model_disk_two_speeds Bound.finite Bound.finite Bound.finite Bound.finite :=
  claim_finite_all (k := 2) rfl rfl rfl (show 2 = 2 from rfl) (by norm_num) rfl rfl
    (Or.inr rfl) (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree
    ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩

/-- The weakened rows of the variants with `robots = any` hold for **every** team. -/
theorem disk_any_all_teams (k : ℕ) (hk : 1 ≤ k) :
    (∃ A : Models.model_disk_byzantine_wireless.Algo,
      Models.model_disk_byzantine_wireless.agents A = k ∧ ∀ w,
        Models.model_disk_byzantine_wireless.admits A w →
          Models.model_disk_byzantine_wireless.Solves A w) ∧
    (∃ A : Models.model_disk_byzantine_f2f.Algo,
      Models.model_disk_byzantine_f2f.agents A = k ∧ ∀ w,
        Models.model_disk_byzantine_f2f.admits A w →
          Models.model_disk_byzantine_f2f.Solves A w) ∧
    (∃ A : Models.model_disk_crash_f2f.Algo,
      Models.model_disk_crash_f2f.agents A = k ∧ ∀ w,
        Models.model_disk_crash_f2f.admits A w → Models.model_disk_crash_f2f.Solves A w) ∧
    (∃ A : Models.model_disk_many_wireless.Algo,
      Models.model_disk_many_wireless.agents A = k ∧ ∀ w,
        Models.model_disk_many_wireless.admits A w →
          Models.model_disk_many_wireless.Solves A w) :=
  ⟨all_teams_all rfl rfl rfl rfl rfl k hk rfl (Or.inl rfl)
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree, all_teams_all rfl rfl rfl rfl rfl k hk rfl (Or.inl rfl)
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree,
    all_teams_all rfl rfl rfl rfl rfl k hk rfl (Or.inl rfl)
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree, all_teams_all rfl rfl rfl rfl rfl k hk rfl (Or.inl rfl)
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree⟩

/-! ## The goals `queen` and `fetch` -/

/-- A disk variant with the goal `queen` (priority evacuation): the queen, a robot of the
team, is at the exit by `1 + 2π`. -/
theorem tour_solves_queen {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.Queen.meaning)
    {k : ℕ} (hk : P.robots.ok k)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World)
    (hadm : (assemble axes evacuationGoal P).admits ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w) :
    (assemble axes evacuationGoal P).Solves ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w := by
  have hwk : w.1.k = k := hadm
  have hq : w.1.queen < k := hwk ▸ w.2.2.2.2.1
  obtain ⟨t, ht0, htT, e, hemem, het⟩ := tour_all hd he w.2 (⟨w.1.queen, hq⟩ : Fin k)
  change P.movement.constrain P.domain.closedFence (tour k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tour k) (P.goal.deadline P.domain P.speeds (tour k) w.1)) w.1)
  rw [hmv, hd, hg]
  exact ⟨⟨w.1.queen, hq⟩, t, rfl, ht0, htT, e, hemem, het⟩

/-- A disk variant with the goal `fetch`, fault-free: robot `0` reaches the treasure and
an exit by `1 + 2π`.  **Degenerate**: the generated instance has one exit and the
treasure is that exit, so the two times coincide. -/
theorem tour_solves_fetch {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hg : P.goal = Family.Evacuation.Goal.Fetch.meaning)
    (hf : P.budget = 0)
    {k : ℕ} (hk : P.robots.ok k) (hk1 : 1 ≤ k)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves ⟨tour k, tour_admissible hd he hk hstart hspeeds hfaults hcoins⟩ w := by
  have hempty : w.1.faulty = ∅ := faulty_empty hf w.2
  obtain ⟨hex, -, -, hS⟩ := disk_facts hd he w.2
  obtain ⟨t, ht0, htT, hwalk⟩ := walkPos_hits hS
  change P.movement.constrain P.domain.closedFence (tour k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tour k) (P.goal.deadline P.domain P.speeds (tour k) w.1)) w.1)
  rw [hmv, hd, hg]
  refine ⟨⟨0, hk1⟩, t, t, by rw [hempty]; simp, ht0, le_rfl, htT, hwalk, w.1.hidden, ?_, hwalk⟩
  rw [hex]; exact Finset.mem_singleton_self _

/- `Tour.Czyzowicz2018Priority_disk_priority_0` is retired (hub task 221, 19 Nov 2026): the row
is restated in the team (`σ` of [Czyzowicz2018Priority] is the number of servants, `k ≥ 5`, time
`2 + 4(√2 − 1)π/(k − 1)`), which the unit tour does not meet; the row is STATED ONLY. -/

/-- `disk-priority` for **every** team `k ≥ 1`: a solvability lemma (some algorithm evacuates the
queen; no time bound), not a proof of the [Czyzowicz2018Priority] row. -/
theorem disk_priority_all_teams (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Models.model_disk_priority.Algo, Models.model_disk_priority.agents A = k ∧
      ∀ w, Models.model_disk_priority.admits A w → Models.model_disk_priority.Solves A w :=
  ⟨⟨tour k, tour_admissible (P := Models.parts_disk_priority) (k := k) rfl rfl hk rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w hw => tour_solves_queen (P := Models.parts_disk_priority) rfl rfl rfl hk rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree w hw⟩

/-- `fetch-two-wireless`, [Georgiou2019SearchFetch] — **weakened and degenerate** (the
treasure is the exit). -/
theorem Georgiou2019SearchFetch_fetch_two_wireless_0_weakened :
    Claim Models.model_fetch_two_wireless Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨tour 2, tour_admissible (P := Models.parts_fetch_two_wireless) (k := 2) rfl rfl (show 2 = 2 from rfl) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree⟩, trivial, trivial,
    trivial, trivial, admits_instanceOf_one Models.axes_fetch_two_wireless Models.familyGoal _ .disk (show 2 = 2 from rfl)
      (show 1 ≤ 2 by norm_num) rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h), fun w _ => tour_solves_fetch (P := Models.parts_fetch_two_wireless) rfl rfl rfl rfl (show 2 = 2 from rfl) (by norm_num) rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- `fetch-two-f2f`, [Georgiou2019SearchFetch] — **weakened and degenerate**. -/
theorem Georgiou2019SearchFetch_fetch_two_f2f_0_weakened :
    Claim Models.model_fetch_two_f2f Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨⟨tour 2, tour_admissible (P := Models.parts_fetch_two_f2f) (k := 2) rfl rfl (show 2 = 2 from rfl) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree⟩, trivial, trivial,
    trivial, trivial, admits_instanceOf_one Models.axes_fetch_two_f2f Models.familyGoal _ .disk (show 2 = 2 from rfl)
      (show 1 ≤ 2 by norm_num) rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h), fun w _ => tour_solves_fetch (P := Models.parts_fetch_two_f2f) rfl rfl rfl rfl (show 2 = 2 from rfl) (by norm_num) rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) Model.Algorithm.Deterministic.admitsCoinFree w⟩

end MobilityMatters.Survey.EvacuationRows.Tour
