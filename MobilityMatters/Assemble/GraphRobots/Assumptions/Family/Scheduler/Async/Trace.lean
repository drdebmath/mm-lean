module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Common.Async

@[expose] public section

/-!
# The robots on graphs: a round execution as the trace of an asynchronous one

`AsyncRun`, `AsyncRun_iff`, `toAsync_trace` and `AsyncRun.of_fair`: a fair round execution is the
trace of a fair asynchronous execution.  Moved verbatim from `Assemble/GraphRobots/Axes.lean` on
13 Nov 2026 (full names unchanged).  They are what the value `async` of the scheduler uses
(`Scheduler/Async.lean`, `admitsFSync`), and the old engine's `Scheduler.holds` reads `AsyncRun`;
keeping them in their own file means that a change of the meaning of `async` does not rebuild the
old engine.

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split-2/`).
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common

/-- The **asynchronous constraint** on an execution: the execution is the trace,
at the round boundaries, of a **fair** asynchronous execution.

The semantics is the one of the shared bridge (`MobilityMatters/Common/Async.lean`):
an asynchronous execution is a sequence of atomic events -- *Look*, *Compute* and
*Move*, the *Move* applying the action the robot computed from its last
snapshot, which may be stale -- and it is **fair** when every robot completes
infinitely many cycles.  The round-based executions are special cases of the
asynchronous model: the expansion of a round execution is an asynchronous
execution with the same configurations at the round boundaries
(`Execution.toAsync_conf`), and the expansion of a **fair** round schedule is a
**fair** asynchronous execution (`Execution.toAsync_fair`).

This is what the `async` value of the scheduler axis asks for, and it is what
rules out the *frozen* execution: the frozen execution is not the trace of a fair
asynchronous execution, since nobody ever acts in it. -/
def AsyncRun {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : Prop :=
  ∃ (ae : Async.AsyncExecution sys alg),
    ae.Fair ∧ (∀ t, (ae.state (Async.roundStart (ι := ι) t)).conf = e.conf t)

/-- The asynchronous constraint of the graph robots is the **shared** one: the
execution is the trace of a fair asynchronous execution (`Async.IsFairTrace`).
The fairness of the round schedule is the other half of the `async` value of the
scheduler axis, and it is stated in `Scheduler.holds`. -/
theorem AsyncRun_iff {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) :
    AsyncRun e ↔ Async.IsFairTrace alg e.conf :=
  Iff.rfl

/-- The asynchronous expansion of a round execution has the same configurations
at the round boundaries: the execution is the trace of the expansion
(`Execution.toAsync_conf`). -/
theorem toAsync_trace {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) :
    ∀ t, (Async.AsyncExecution.state e.toAsync (Async.roundStart (ι := ι) t)).conf = e.conf t := by
  intro t
  cases t with
  | zero => simp [Execution.toAsync, Async.AsyncExecution.state, Async.roundStart]
  | succ t => exact e.toAsync_conf t

/-- **A fair round execution is the trace of a fair asynchronous execution**:
the asynchronous expansion of the execution is fair -- every robot completes
infinitely many cycles (`Execution.toAsync_fair`) -- and it has the same
configurations at the round boundaries (`toAsync_trace`).

This is the bridge the `async` value of the scheduler axis uses: the round-based
executions that the model admits are the ones the asynchronous model admits. -/
theorem AsyncRun.of_fair {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) (h : e.sched.Fair) :
    AsyncRun e :=
  ⟨e.toAsync, e.toAsync_fair h, toAsync_trace e⟩

end MobilityMatters.Assemble.GraphRobots
