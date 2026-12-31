module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Common.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.Trace

@[expose] public section

/-!
# The robots on graphs: the scheduler `async`

The value `async`: the round schedule is **fair**, and a fault-free run is the trace of a
fair asynchronous execution (`Common/Async.lean`); the frozen run is not allowed.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async

open MobilityMatters.Common

/-- **ASYNC**: the round schedule is fair, and a fault-free run is the trace of a fair
asynchronous execution. -/
def meaning : Scheduler.Meaning where
  run {_} _ {_} {_} {alg} e := e.sched.Fair ∧ (NoFaults e → Async.IsFairTrace alg e.conf)

/-- The schedule of an ASYNC run is fair. -/
theorem fair {ι : Type} [Fintype ι] {sys : System ι} {S : Type} {alg : Algorithm sys S}
    {e : RelaxedExecution sys alg} (h : meaning.run e) : e.sched.Fair := h.1

/-- **ASYNC admits the fully synchronous executions**: a fully synchronous schedule is fair, and
a fair round execution is the trace of a fair asynchronous execution (`AsyncRun.of_fair`). -/
theorem admitsFSync : meaning.AdmitsFSync := fun e h =>
  have hfair : e.sched.Fair := fun a t => ⟨t, le_rfl, by rw [h t]; trivial⟩
  ⟨hfair, fun _ => MobilityMatters.Assemble.GraphRobots.AsyncRun.of_fair e hfair⟩

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
