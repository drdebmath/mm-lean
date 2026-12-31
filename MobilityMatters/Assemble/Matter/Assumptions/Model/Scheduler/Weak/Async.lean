module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import MobilityMatters.Common.Async

@[expose] public section

/-!
# Programmable matter: the asynchronous bridge of the scheduler `weak`

The run of the `weak` scheduler is the trace, at the round boundaries, of a **fair**
asynchronous execution of the shared bridge (`MobilityMatters.Common.Async`); the frozen
execution is not admitted; fair round schedules are special cases.  Moved verbatim (full names
unchanged) from `Assemble/Matter.lean` on 13 Nov 2026 (the split of the engine by assumption):
it is the meaning of the value `weak` (`Assumptions/Model/Scheduler/Weak.lean`), and the old
engine reads it too.
-/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The asynchronous semantics -/

/-- The **asynchronous** constraint on a run of the amoebot model: the run is the
trace, at the round boundaries, of a **fair** asynchronous execution.

The semantics is the one of the shared bridge (`MobilityMatters.Common.Async`):
an asynchronous execution is a sequence of atomic events -- *Look*, *Compute* and
*Move*, the *Move* applying the action the particle computed from its last
snapshot, which may be **stale** -- and it is **fair** when every particle
completes infinitely many cycles.  The round-based executions are special cases
of the asynchronous model: the expansion of a round execution is an asynchronous
execution with the same configurations at the round boundaries
(`Execution.toAsync_conf`), and the expansion of a **fair** round schedule is a
**fair** asynchronous execution (`Execution.toAsync_fair`).

The two conditions are the ones the model needs.  The first -- the fairness of
the round schedule, that is, every particle is activated in infinitely many
rounds -- is what rules out the *frozen* execution, in which nobody is ever
activated (`MatterAsync.frozen_not_admitted`): the empty schedule is not fair.
The second says that the run is the trace of a fair asynchronous execution, that
is, that the semantics of the variant is the asynchronous one and not the
round-based one. -/
def MatterAsync.holdsRun {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  e.sched.Fair ∧
    ∃ (ae : Async.AsyncExecution (amoebaSystem (Fin n)) alg),
      ae.Fair ∧
        (∀ t, (ae.state (Async.roundStart (ι := Fin n) t)).conf = e.conf t)

/-- The asynchronous constraint of the matter model is the **shared** one: the run
is the trace of a fair asynchronous execution (`Async.IsFairTrace`), and the round
schedule is fair.  The two conditions are the ones of `MatterAsync.holdsRun`. -/
theorem MatterAsync.holdsRun_iff {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) :
    MatterAsync.holdsRun e ↔ e.sched.Fair ∧ Async.IsFairTrace alg e.conf :=
  Iff.rfl

/-- The **events** of an asynchronous execution in which every particle acts: the
events alternate *Look*, *Compute* and *Move*, particle by particle, so that the
particle `i` acts in the rounds `i, i + n, i + 2n, …`. -/
def matterAsyncEvents (n : ℕ) (hn : 0 < n) : ℕ → Async.Event (Fin n) :=
  fun t => match t % 3 with
    | 0 => .look ⟨(t / 3) % n, Nat.mod_lt _ hn⟩
    | 1 => .compute ⟨(t / 3) % n, Nat.mod_lt _ hn⟩
    | _ => .move ⟨(t / 3) % n, Nat.mod_lt _ hn⟩

/-- The events of the matter model are the **shared** round-robin events
(`Async.roundRobin`): the two copies of the generator are the same function. -/
theorem matterAsyncEvents_eq_roundRobin {n : ℕ} (hn : 0 < n) :
    matterAsyncEvents n hn = Async.roundRobin n hn := rfl

/-- The **asynchronous execution** in which every particle acts: the events are
those of `matterAsyncEvents`, and the adversary's choice is the same at every
event -- every particle labels the local direction `0` as east, and none of them
is reflected. -/
def matterAsyncExecution {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (hn : 0 < n) (c₀ : Configuration (amoebaSystem (Fin n)) S) :
    Async.AsyncExecution (amoebaSystem (Fin n)) alg where
  c₀ := c₀
  ev := matterAsyncEvents n hn
  adv := fun _ => fun _ => ⟨0, false⟩

/-- The particle `i` **looks** at the event `3 * m`. -/
theorem matterAsyncEvents_look {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : matterAsyncEvents n hn (3 * m) = .look i := by
  have hmod : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp only [matterAsyncEvents, hmod, hdiv, hm]

/-- The particle `i` **computes** at the event `3 * m + 1`. -/
theorem matterAsyncEvents_compute {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : matterAsyncEvents n hn (3 * m + 1) = .compute i := by
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp only [matterAsyncEvents, hmod, hdiv, hm]

/-- The particle `i` **moves** at the event `3 * m + 2`. -/
theorem matterAsyncEvents_move {n : ℕ} (hn : 0 < n) (i : Fin n) (m : ℕ)
    (hm : m % n = i.val) : matterAsyncEvents n hn (3 * m + 2) = .move i := by
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp only [matterAsyncEvents, hmod, hdiv, hm]

/-- The particle `i` **acts infinitely often** in the events of
`matterAsyncEvents`: it looks, computes and moves at infinitely many events. -/
theorem matterAsyncEvents_acts_often {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∀ T, ∃ t ≥ T, matterAsyncEvents n hn t = .look i) ∧
      (∀ T, ∃ t ≥ T, matterAsyncEvents n hn t = .compute i) ∧
      (∀ T, ∃ t ≥ T, matterAsyncEvents n hn t = .move i) := by
  have hil : i.val < n := i.isLt
  have hk1 : 1 ≤ n := by omega
  have hstep : ∀ T : ℕ, ∃ m : ℕ, T ≤ m ∧ m % n = i.val := by
    intro T
    have h2 : T ≤ n * T := by
      have := Nat.mul_le_mul_right T hk1
      simpa using this
    have h3 : T ≤ i.val + T * n := by linarith
    refine ⟨i.val + T * n, by linarith, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m, by omega, matterAsyncEvents_look hn i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 1, by omega, matterAsyncEvents_compute hn i m hm'⟩
  · intro T
    obtain ⟨m, hm, hm'⟩ := hstep T
    refine ⟨3 * m + 2, by omega, matterAsyncEvents_move hn i m hm'⟩

/-- The execution of `matterAsyncExecution` is **fair**: every particle looks,
computes and moves infinitely often.  This is the fairness of the asynchronous
model: no particle is starved. -/
theorem matterAsyncExecution_fair {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) :
    (matterAsyncExecution (alg := alg) hn c₀).Fair := by
  intro i
  obtain ⟨hl, hc, hm⟩ := matterAsyncEvents_acts_often hn i
  exact ⟨hl, hc, hm⟩

/-- **An asynchronous execution in which every particle acts exists**: the
execution of `matterAsyncExecution` is fair, so every particle looks, computes
and moves infinitely often.

What it rules out: that the asynchronous semantics of programmable matter is
vacuous -- that there is no execution at all in which the particles act, and that
the *frozen* execution, in which nobody is ever activated, is the only one the
model admits (`MatterAsync.frozen_not_admitted`). -/
theorem matterAsync_execution_exists {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) :
    ∃ (ae : Async.AsyncExecution (amoebaSystem (Fin n)) alg),
      ae.Fair ∧ (∀ i, ∃ t, ae.ev t = .move i) := by
  refine ⟨matterAsyncExecution (alg := alg) hn c₀, matterAsyncExecution_fair hn c₀, ?_⟩
  intro i
  refine ⟨3 * i.val + 2, ?_⟩
  exact matterAsyncEvents_move hn i i.val (Nat.mod_eq_of_lt i.isLt)

/-- **The frozen execution is not admitted**: a run in which nobody is ever
activated -- the schedule is empty in every round -- does not satisfy the
asynchronous constraint of the model.

What it rules out: that the `weak` value of the scheduler axis admits the
*frozen* execution, in which the configuration never changes.  Such a run is
admitted by the round-based executions with an unconstrained schedule, and it is
what makes a claim of the form "the particles elect a leader" vacuous: a program
that starts already elected and never moves would satisfy it.  The fairness of
the round schedule rules it out: the empty schedule is not fair. -/
theorem MatterAsync.frozen_not_admitted {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg)
    (hfrozen : e.sched = fun _ => ∅) : ¬ MatterAsync.holdsRun e := by
  intro h
  have hfair : e.sched.Fair := h.1
  obtain ⟨t', ht', hmem⟩ := hfair ⟨0, Nat.zero_lt_of_lt hn⟩ 0
  rw [hfrozen] at hmem
  simp at hmem

/-- **A fair round schedule is admitted by the asynchronous semantics**: the
expansion of the run is a fair asynchronous execution, and it has the same
configurations at the round boundaries (`Execution.toAsync_conf`,
`Execution.toAsync_fair`).  This is the bridge of `Common/Async.lean`: the
round-based executions are special cases of the asynchronous model. -/
theorem MatterAsync.holdsRun_of_fair {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg)
    (h : e.sched.Fair) : MatterAsync.holdsRun e := by
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hn⟩⟩
  refine ⟨h, e.toAsync, e.toAsync_fair h, ?_⟩
  intro t
  by_cases ht : t = 0
  · subst ht
    simp [Execution.toAsync, Async.AsyncExecution.state, Async.roundStart]
  · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [ht']
    exact e.toAsync_conf t'

/-- **The asynchronous semantics of the model is not vacuous**: there is a run
that satisfies it -- the sequential one, whose schedule is fair -- and so the
`weak` value of the scheduler axis is not an empty constraint.

What it rules out: that the asynchronous semantics of programmable matter has no
run at all, in which case every asynchronous obligation of the model would be
vacuously true. -/
theorem matterAsync_run_exists {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (c₀ : Configuration (amoebaSystem (Fin n)) S) :
    ∃ (e : Execution (amoebaSystem (Fin n)) alg), MatterAsync.holdsRun e := by
  refine ⟨execOf alg (sequentialSched n hn) (fun _ _ => ⟨0, false⟩) c₀, ?_⟩
  exact MatterAsync.holdsRun_of_fair hn _
    (sequentialSched_isSequential n hn).2
end MobilityMatters.Assemble.Matter
