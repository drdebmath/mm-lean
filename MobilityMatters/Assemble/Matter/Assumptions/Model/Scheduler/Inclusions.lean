module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential

@[expose] public section

/-!
# Programmable matter: inclusions between schedulers

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- A sequential run is a strong run (the two values have the same runs in the engine). -/
theorem sequential_toStrong {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (h : Sequential.meaning.run e) :
    Strong.meaning.run e := h

/-- A strong run is a weak run: its round schedule is fair, so the run is the trace of a fair
asynchronous execution (`Scheduler.strong_is_async` of the old engine). -/
theorem strong_toWeak {n : ℕ} (hn : 0 < n) {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (h : Strong.meaning.run e) : Weak.meaning.run e :=
  MatterAsync.holdsRun_of_fair hn e h.2

end MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler
