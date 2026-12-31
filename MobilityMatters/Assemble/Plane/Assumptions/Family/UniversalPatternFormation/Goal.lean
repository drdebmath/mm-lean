module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Uniform
public import MobilityMatters.Survey.UniversalPatternFormation.Goal

@[expose] public section

/-!
# The goal of the family `universal-pattern-formation`

The plane goal reading of **UPF\*** ([Flocchini2026Universal], §2.3, p.5): from any start, the
robots form the set pattern of the instance -- the set `Q(t)` of the points they occupy is
similar to it -- and **stop**.  Hub task 716 (follow-up G0 of the audit #326, coordinator ruling
of 23 Nov 2026, item (4)).

**The pattern is a set.**  A pattern of [Flocchini2026Universal] is "a set of distinct points"
(§2.3, p.5); the instances of the plane assembler carry a `Multiset P`, so the start condition
asks the pattern to have no repeated point (`Multiset.Nodup`) and the goal reads it as the
finite set `w.2.pattern.toFinset` (for a `Finset` `S` given as `S.val`, this is `S` itself:
`holdsRun_finset`).

**The start condition** is the instance condition of UPF\*: the pattern has more than one point
(the case `|P̂| > 1`, p.5; the single point is gathering, which needs weak multiplicity detection,
Theorem 4, p.20) and at most `n` points, `n` the number of robots.  The start configuration is
**arbitrary**, multiplicities included (abstract, p.1): no injectivity is asked.

**The goal on a run** is `Survey.UniversalPatternFormation.InstanceGoalUPFStar` on the positions
of the robots, with the run's own start: the run stops (`∀ t ≥ T, c t = c T`) at a
configuration whose occupied set is similar to the pattern (`SimilarToSet`).  No definition of
`Survey/UniversalPatternFormation/Goal.lean` is restated: the reading applies it.  The goal from
the time `T` on (`upfStarFrom`) is its witness at `T` (`upfStar_iff_exists_from`).  The family is
fault-free in its only variant (`sequential`); both readings of `ifNone` are the same goal.

| source | Lean name | status |
|---|---|---|
| [Flocchini2026Universal] §2.3 p.5, UPF\* | `upfStar`, `meaning` (`holdsRun`, `holdsEv`) | DEFINED |
| §2.3 p.5, the goal from a time on | `upfStarFrom`, `meaning` (`holdsRunFrom`, `holdsEvFrom`) | DEFINED |
| §2.3 p.5, set pattern of `2..n` points; abstract p.1, arbitrary start | `meaning` (`start`) | DEFINED |
| bridge to `InstanceGoalUPFStar` on the run of a world | `holdsRun_iff`, `holdsRun_finset`, `holdsEv_iff` | PROVED |
| the goal from a time on gives the goal | `upfStar_iff_exists_from` | PROVED |
| sanity S1: the idle program on start = pattern, `n = 2` | `start_twoRobots`, `idle_meets_twoRobots` | PROVED |
| sanity S2: the idle program on all robots at `p`, pattern `{p, q}` | `start_allAt_pair`, `idle_fails_allAt`, `exists_run_allAt` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniversalPatternFormation
  (InstanceGoalUPFStar SimilarToSet allAt not_similarToSet_allAt_pair occupied_twoRobots)

noncomputable section

/-- **UPF\*** on the positions `pos` of `k` robots, for the pattern `pat` of the instance read as
a set: `InstanceGoalUPFStar` with the run's own start. -/
def upfStar {k : ℕ} (pos : ℕ → Config k) (pat : Multiset P) : Prop :=
  InstanceGoalUPFStar (pos 0) pat.toFinset pos

/-- **UPF\* from the time `T` on**: the pattern has `2..k` points, the robots no longer move from
`T` on, and their occupied set at `T` is similar to the pattern. -/
def upfStarFrom {k : ℕ} (pos : ℕ → Config k) (pat : Multiset P) (T : ℕ) : Prop :=
  1 < pat.toFinset.card ∧ pat.toFinset.card ≤ k ∧ (∀ t ≥ T, pos t = pos T) ∧
    SimilarToSet (pos T) pat.toFinset

/-- The goal holds when it holds from some time on. -/
theorem upfStar_iff_exists_from {k : ℕ} (pos : ℕ → Config k) (pat : Multiset P) :
    upfStar pos pat ↔ ∃ T, upfStarFrom pos pat T := by
  constructor
  · rintro ⟨-, h1, h2, T, hT, hS⟩
    exact ⟨T, h1, h2, hT, hS⟩
  · rintro ⟨T, h1, h2, hT, hS⟩
    exact ⟨rfl, h1, h2, T, hT, hS⟩

/-- **The goal of the family `universal-pattern-formation`** (UPF\*), for the goal record
`_goal`. -/
def meaning (_goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := w.2.pattern.Nodup ∧ 1 < Multiset.card w.2.pattern ∧
    Multiset.card w.2.pattern ≤ w.1
  holdsRun F {_} {k} {_} e pat :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (upfStar pos pat) (upfStar pos pat)
  holdsRunFrom F {_} {k} {_} e pat T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (upfStarFrom pos pat T) (upfStarFrom pos pat T)
  holdsEv F {_} pos _ _ pat :=
    F.ifNone (upfStar pos pat) (upfStar pos pat)
  holdsEvFrom F {_} pos _ _ pat T :=
    F.ifNone (upfStarFrom pos pat T) (upfStarFrom pos pat T)

/-! ## The bridge to `InstanceGoalUPFStar` -/

/-- **Bridge.**  On a fault-free run of a world `w` -- a run that starts at the instance's
configuration -- the reading is `InstanceGoalUPFStar` of the instance's start and set pattern
on the positions of the run. -/
theorem holdsRun_iff (goal : PlaneGoal) {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (w : PlaneInstance k) (e : PlaneRun axes alg)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes alg rfl w) :
    (meaning goal).holdsRun Model.Faults.None.meaning e w.pattern ↔
      InstanceGoalUPFStar w.start w.pattern.toFinset (fun t i => (e.conf t i).1.1) := by
  have hs : (fun i => (e.conf 0 i).1.1) = w.start := by
    funext i
    rw [h0]
    rfl
  change InstanceGoalUPFStar (fun i => (e.conf 0 i).1.1) w.pattern.toFinset
    (fun t i => (e.conf t i).1.1) ↔ _
  rw [hs]

/-- **Bridge, for a set pattern.**  When the instance's pattern is the set `S`, the reading is
`InstanceGoalUPFStar w.start S` on the positions of the run. -/
theorem holdsRun_finset (goal : PlaneGoal) {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (w : PlaneInstance k) (S : Finset P) (hS : w.pattern = S.val) (e : PlaneRun axes alg)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes alg rfl w) :
    (meaning goal).holdsRun Model.Faults.None.meaning e w.pattern ↔
      InstanceGoalUPFStar w.start S (fun t i => (e.conf t i).1.1) := by
  rw [holdsRun_iff goal w e h0, hS, Finset.val_toFinset]

/-- **Bridge on an event run**: the reading of the positions `pos` is `InstanceGoalUPFStar` of
their start. -/
theorem holdsEv_iff (goal : PlaneGoal) {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k))
    (tm : Fin k → ℕ) (pat : Multiset P) :
    (meaning goal).holdsEv Model.Faults.None.meaning pos cr tm pat ↔
      InstanceGoalUPFStar (pos 0) pat.toFinset pos :=
  Iff.rfl

/-! ## The idle program keeps the robots where they are -/

/-- On a fault-free run of the idle program, every robot stays where it started. -/
theorem idle_pos (axes : PlaneAxes) {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k))
    (he : NoFaults e) (t : ℕ) : (fun i => (e.conf t i).1.1) = fun i => (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      rw [he t i]
      by_cases hi : i ∈ e.sched t
      · rw [step_active_position _ _ _ _ _ hi, Compose.idlePlaneAlgo_stay]
        exact congrFun ih i
      · rw [step_inactive _ _ _ _ _ hi]
        exact congrFun ih i

/-! ## Sanity of the reading -/

/-- The instance of S1: two robots at `p` and `q`, pattern `{p, q}`. -/
def twoWorld (p q : P) : PlaneInstance 2 :=
  ⟨Survey.PatternFormation.twoRobots p q, ({p, q} : Finset P).val⟩

/-- The instance of S2: two robots at `p`, pattern `{p, q}`. -/
def allAtWorld (p q : P) : PlaneInstance 2 :=
  ⟨allAt p, ({p, q} : Finset P).val⟩

/-- The instance of S1 meets the start condition. -/
theorem start_twoRobots (goal : PlaneGoal) (axes : PlaneAxes) (V : Model.Visibility.Meaning)
    {p q : P} (hpq : p ≠ q) : (meaning goal).start axes V ⟨2, twoWorld p q⟩ := by
  refine ⟨show (({p, q} : Finset P).val).Nodup from Finset.nodup _, ?_, ?_⟩ <;>
    simp only [twoWorld, Finset.card_val, Finset.card_pair hpq] <;> norm_num

/-- The instance of S2 meets the start condition. -/
theorem start_allAt_pair (goal : PlaneGoal) (axes : PlaneAxes) (V : Model.Visibility.Meaning)
    {p q : P} (hpq : p ≠ q) : (meaning goal).start axes V ⟨2, allAtWorld p q⟩ := by
  refine ⟨show (({p, q} : Finset P).val).Nodup from Finset.nodup _, ?_, ?_⟩ <;>
    simp only [allAtWorld, Finset.card_val, Finset.card_pair hpq] <;> norm_num

/-- **Sanity (S1): some program meets the reading on some instance.**  Every fault-free run of
the idle program from two robots at distinct points `p`, `q` meets UPF\* for the pattern
`{p, q}`. -/
theorem idle_meets_twoRobots (goal : PlaneGoal) (axes : PlaneAxes) {p q : P} (hpq : p ≠ q)
    (e : PlaneRun axes (idlePlaneAlgo axes 2)) (he : NoFaults e)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes _ rfl (twoWorld p q)) :
    (meaning goal).holdsRun Model.Faults.None.meaning e (twoWorld p q).pattern := by
  rw [holdsRun_finset goal (twoWorld p q) {p, q} rfl e h0]
  have hpos := idle_pos axes e he
  have hs : (fun i => (e.conf 0 i).1.1) = Survey.PatternFormation.twoRobots p q := by
    funext i
    rw [h0]
    rfl
  have hc : ({p, q} : Finset P).card = 2 := Finset.card_pair hpq
  refine ⟨hs, by omega, by omega, 0, fun t _ => hpos t, id, ⟨1, by norm_num, by intro x y; simp⟩,
    ?_⟩
  rw [Finset.image_id]
  change Survey.UniversalPatternFormation.Occupied (fun i => (e.conf 0 i).1.1) = _
  rw [hs]
  exact occupied_twoRobots p q

/-- **Sanity (S2): not every program meets the reading.**  No fault-free run of the idle program
from two robots at one point `p` meets UPF\* for the pattern `{p, q}`, `q ≠ p`. -/
theorem idle_fails_allAt (goal : PlaneGoal) (axes : PlaneAxes) {p q : P} (hpq : p ≠ q)
    (e : PlaneRun axes (idlePlaneAlgo axes 2)) (he : NoFaults e)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes _ rfl (allAtWorld p q)) :
    ¬ (meaning goal).holdsRun Model.Faults.None.meaning e (allAtWorld p q).pattern := by
  rw [holdsRun_finset goal (allAtWorld p q) {p, q} rfl e h0]
  rintro ⟨-, -, -, T, -, hT⟩
  have hs : (fun i => (e.conf 0 i).1.1) = (allAt p : Config 2) := by
    funext i
    rw [h0]
    rfl
  have hc : (fun i => (e.conf T i).1.1) = (allAt p : Config 2) := (idle_pos axes e he T).trans hs
  change SimilarToSet (fun i => (e.conf T i).1.1) _ at hT
  rw [hc] at hT
  exact not_similarToSet_allAt_pair hpq hT

/-- The run of S2 exists: the run in which no robot is ever activated is fault-free and starts
at the instance (so `idle_fails_allAt` is not vacuous). -/
theorem exists_run_allAt (axes : PlaneAxes) (p q : P) :
    ∃ e : PlaneRun axes (idlePlaneAlgo axes 2), NoFaults e ∧
      e.conf 0 = PlaneInstance.initialConf axes _ rfl (allAtWorld p q) := by
  refine ⟨⟨fun _ => PlaneInstance.initialConf axes _ rfl (allAtWorld p q), fun _ => ∅,
    fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 2)⟩, ?_, rfl⟩
  intro t i
  exact (step_inactive _ _ _ _ _ (Set.notMem_empty i)).symm

/-- The run of S1 exists likewise. -/
theorem exists_run_twoRobots (axes : PlaneAxes) (p q : P) :
    ∃ e : PlaneRun axes (idlePlaneAlgo axes 2), NoFaults e ∧
      e.conf 0 = PlaneInstance.initialConf axes _ rfl (twoWorld p q) := by
  refine ⟨⟨fun _ => PlaneInstance.initialConf axes _ rfl (twoWorld p q), fun _ => ∅,
    fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 2)⟩, ?_, rfl⟩
  intro t i
  exact (step_inactive _ _ _ _ _ (Set.notMem_empty i)).symm

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal

