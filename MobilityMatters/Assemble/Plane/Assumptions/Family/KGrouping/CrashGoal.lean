module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Survey.KGrouping.Goal

@[expose] public section

/-!
# The crash goal of the variant `k-grouping/equal-groups`

[Efrima2009Partition] `Partition(n, k)` with crash faults (hub task 391; the reading ruled in
audit #270 and the coordinator's rulings of 6 and 8 Dec 2026).  A **leaf** module: the family goal
`Family.KGrouping.Goal.meaning` (reverse closure 618 modules) is not edited; the generated model
of `equal-groups` will set its parts' `goal := meaningCrash goal_equal_groups` and import this
file only (generator step 2b).

**The start.**  The family start (non-overlap, the pattern is `k` copies of the origin, with
`k = groups pattern`) and the paper's standing assumption "We assume that n is divisible by k"
([Efrima2009Partition] p. 1357): `0 < groups pat ∧ groups pat ∣ n`.  The no-compass variant
keeps `k ∣ n` in its instance class `ManyGroups` (hub task 122); its goal is not changed.

**The goal.**  Fault-free branch of `ifNone`: `partition`, the family goal, unchanged.  Crash
branch: for every crash witness within the budget, `GoalPartitionFaulty k (n / k) C` on the
correct robots `C` ([Efrima2009Partition] p. 1357, the crash requirement, read as
`m - f ≤ |S_i ∩ correct| ≤ m` with `f = n - |correct|`, the ruled reading of #270: the paper's
strict `>` cannot hold when `f = 0`); on an event run the correct robots are
`correctRobots Fs`.  A convergence: the goal from a time `T` on is the same goal.

**Owed item (coordinator ruling, 8 Dec 2026).**  `PartsOf.goalOf (.kGrouping)` still names
`Family.KGrouping.Goal.meaning`, so the facts proved over `SplitCheck.partsOf` do not describe
`equal-groups` until the batched `PartsOf` edit.

| source | Lean name | status |
|---|---|---|
| [Efrima2009Partition] p. 1357, non-overlap, input `k`, `k ∣ n` | `meaningCrash` (`start`), `meaningCrash_start_iff` | DEFINED |
| [Efrima2009Partition] p. 1357, `Partition(n, k)` with crashes (ruled reading of #270) | `meaningCrash` (`holdsRun`, `holdsRunFrom`, `holdsEv`, `holdsEvFrom`) | DEFINED |
| unfolding, crash branch | `holdsRun_crash`, `holdsRunFrom_crash`, `holdsEv_crash`, `holdsEvFrom_crash` | PROVED |
| unfolding, fault-free branch = the family goal `partition` | `holdsRun_none`, `holdsRunFrom_none`, `holdsEv_none`, `holdsEvFrom_none`, `*_iff_meaning` | PROVED |
| the start implies the family start | `meaningCrash_start_imp` | PROVED |
| full partition implies the crash goal | `holdsRun_crash_of_partition` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal (groups partition)

noncomputable section

/-- **The goal of `k-grouping/equal-groups`, with crashes**: the family start with `k ∣ n`; the
family goal `partition` in the fault-free branch, `GoalPartitionFaulty` on the correct robots in
the crash branch. -/
def meaningCrash (_goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start ∧
    w.2.pattern = Multiset.replicate (Multiset.card w.2.pattern) 0 ∧
    0 < groups w.2.pattern ∧ groups w.2.pattern ∣ w.1
  holdsRun F {_} {k} {_} e pat :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (partition pos pat)
      (F.correctly e
        (fun C => Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) C pos)
        (partition pos pat))
  holdsRunFrom F {_} {k} {_} e pat _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (partition pos pat)
      (F.correctly e
        (fun C => Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) C pos)
        (partition pos pat))
  holdsEv F {k} pos Fs _ pat :=
    F.ifNone (partition pos pat)
      (Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) (correctRobots Fs) pos)
  holdsEvFrom F {k} pos Fs _ pat _ :=
    F.ifNone (partition pos pat)
      (Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) (correctRobots Fs) pos)

variable (g : PlaneGoal)

theorem meaningCrash_start_iff (axes : PlaneAxes) (vis : Model.Visibility.Meaning)
    (w : PlaneWorld) :
    (meaningCrash g).start axes vis w ↔ Function.Injective w.2.start ∧
      w.2.pattern = Multiset.replicate (Multiset.card w.2.pattern) 0 ∧
      0 < groups w.2.pattern ∧ groups w.2.pattern ∣ w.1 := Iff.rfl

theorem meaningCrash_start_imp (axes : PlaneAxes) (vis : Model.Visibility.Meaning)
    (w : PlaneWorld) (h : (meaningCrash g).start axes vis w) :
    (Goal.meaning g).start axes vis w := ⟨h.1, h.2.1⟩

section Runs
variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

theorem holdsRun_crash (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningCrash g).holdsRun Model.Faults.Crash.meaning e pat ↔
      ∀ d : CrashData e, AtMostFaulty (Model.Faults.crashBudget axes k) d.crashed →
        Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat)
          (correctRobots d.crashed) (fun t i => (e.conf t i).1.1) := Iff.rfl

theorem holdsRunFrom_crash (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsRunFrom Model.Faults.Crash.meaning e pat T ↔
      ∀ d : CrashData e, AtMostFaulty (Model.Faults.crashBudget axes k) d.crashed →
        Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat)
          (correctRobots d.crashed) (fun t i => (e.conf t i).1.1) := Iff.rfl

theorem holdsRun_none (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningCrash g).holdsRun Model.Faults.None.meaning e pat ↔
      partition (fun t i => (e.conf t i).1.1) pat := Iff.rfl

theorem holdsRunFrom_none (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsRunFrom Model.Faults.None.meaning e pat T ↔
      partition (fun t i => (e.conf t i).1.1) pat := Iff.rfl

theorem holdsRun_iff_meaning (F : Model.Faults.Meaning) (hF : ∀ p q : Prop, F.ifNone p q ↔ p)
    (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningCrash g).holdsRun F e pat ↔ (Goal.meaning g).holdsRun F e pat :=
  (hF _ _).trans (hF _ _).symm

theorem holdsRunFrom_iff_meaning (F : Model.Faults.Meaning)
    (hF : ∀ p q : Prop, F.ifNone p q ↔ p) (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsRunFrom F e pat T ↔ (Goal.meaning g).holdsRunFrom F e pat T :=
  (hF _ _).trans (hF _ _).symm

theorem holdsRun_crash_of_partition (e : PlaneRun axes alg) (pat : Multiset P)
    (h : partition (fun t i => (e.conf t i).1.1) pat) :
    (meaningCrash g).holdsRun Model.Faults.Crash.meaning e pat :=
  fun _ _ => Survey.KGrouping.goalPartition_imp_faulty _ h

end Runs

section Events
variable {k : ℕ}

theorem holdsEv_crash (pos : ℕ → Config k) (Fs : Set (Fin k)) (at_ : Fin k → ℕ)
    (pat : Multiset P) :
    (meaningCrash g).holdsEv Model.Faults.Crash.meaning pos Fs at_ pat ↔
      Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) (correctRobots Fs) pos :=
  Iff.rfl

theorem holdsEvFrom_crash (pos : ℕ → Config k) (Fs : Set (Fin k)) (at_ : Fin k → ℕ)
    (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsEvFrom Model.Faults.Crash.meaning pos Fs at_ pat T ↔
      Survey.KGrouping.GoalPartitionFaulty (groups pat) (k / groups pat) (correctRobots Fs) pos :=
  Iff.rfl

theorem holdsEv_none (pos : ℕ → Config k) (Fs : Set (Fin k)) (at_ : Fin k → ℕ)
    (pat : Multiset P) :
    (meaningCrash g).holdsEv Model.Faults.None.meaning pos Fs at_ pat ↔ partition pos pat :=
  Iff.rfl

theorem holdsEvFrom_none (pos : ℕ → Config k) (Fs : Set (Fin k)) (at_ : Fin k → ℕ)
    (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsEvFrom Model.Faults.None.meaning pos Fs at_ pat T ↔
      partition pos pat := Iff.rfl

theorem holdsEv_iff_meaning (F : Model.Faults.Meaning) (hF : ∀ p q : Prop, F.ifNone p q ↔ p)
    (pos : ℕ → Config k) (Fs : Set (Fin k)) (at_ : Fin k → ℕ) (pat : Multiset P) :
    (meaningCrash g).holdsEv F pos Fs at_ pat ↔ (Goal.meaning g).holdsEv F pos Fs at_ pat :=
  (hF _ _).trans (hF _ _).symm

theorem holdsEvFrom_iff_meaning (F : Model.Faults.Meaning)
    (hF : ∀ p q : Prop, F.ifNone p q ↔ p) (pos : ℕ → Config k) (Fs : Set (Fin k))
    (at_ : Fin k → ℕ) (pat : Multiset P) (T : ℕ) :
    (meaningCrash g).holdsEvFrom F pos Fs at_ pat T ↔
      (Goal.meaning g).holdsEvFrom F pos Fs at_ pat T :=
  (hF _ _).trans (hF _ _).symm

end Events

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal
