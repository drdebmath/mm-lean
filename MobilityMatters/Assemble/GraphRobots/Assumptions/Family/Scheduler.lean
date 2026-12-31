module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The robots on graphs: the axis `scheduler`

The axis `scheduler` of the families `exploration-luminous` and `oblivious-exploration`
(survey ids `async`, `ssync`, `fsync`; `sequential` is the plane's): **when the robots
act**.  Its meaning is a condition on a run of the round engine.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler

open MobilityMatters.Common

/-- What the engine reads of the scheduler: the condition a run must meet. -/
structure Meaning where
  /-- the runs the scheduler allows -/
  run : ∀ {ι : Type} [Fintype ι] {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type}
    {alg : Algorithm sys S}, RelaxedExecution sys alg → Prop

open MobilityMatters.Schedule in
/-- A scheduler **admits the fully synchronous executions** when every execution whose round
schedule is fully synchronous is a run it allows (as a fault-free run).  This is the inclusion
"FSYNC executions are SSYNC and ASYNC executions" that lets an impossibility proved against a
synchronous adversary transfer to a variant; the values `fsync`, `ssync` and `async` have it
(`FSync.admitsFSync`, `SSync.admitsFSync`, `Async.admitsFSync`), the value `sequential` does not.
It restates the old engine's `Scheduler.holdsRun_of_fsync` ("every scheduler but the sequential
one") over the meaning of the axis. -/
def Meaning.AdmitsFSync (M : Meaning) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {sys : System.{0, 0, 0, 0, 0, 0} ι} {S : Type}
    {alg : Algorithm sys S} (e : Execution sys alg), IsFSync e.sched → M.run e.toRelaxed

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
