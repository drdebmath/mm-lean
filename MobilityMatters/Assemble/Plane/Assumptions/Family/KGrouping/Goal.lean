module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
public import MobilityMatters.Survey.KGrouping.Goal

@[expose] public section

/-!
# The goal of the family `k-grouping`

The robots, starting on distinct points, split into `k` groups of `n / k` robots; the robots of
a group converge, and the groups stay more than `2η` apart for some fixed `η > 0`
(`Survey.KGrouping.GoalPartition`, the problem `Partition(n, k)` of [Efrima2009Partition] §1,
p. 1357).  Hub task 122 (17 Nov 2026), approved contract C1 and C3.

**The number of groups.**  The paper's input is "a set of robots … and an integer `k`"
([Efrima2009Partition] p. 1357), known to the robots.  The instances of the plane assembler
(`PlaneInstance`: a start and a pattern) have no field for it, so `k` is the **number of points
of the instance's pattern**, `Multiset.card w.2.pattern`.  The start condition also requires the
pattern to be `k` copies of the origin: the program receives the pattern unchanged, in its own
local coordinates (`PlaneProgram`), so the robots learn `k` and nothing else; the constant
pattern gives no landmark.

**The start.**  The start condition is the *non-overlap* assumption of the paper ("No two robots
have the same initial position", p. 1357): `Function.Injective w.2.start`.  The paper's standing
assumption `k ∣ n` and the class `1 < k < n` of Proposition 3.3 are **not** part of the start
condition: they are the class `Survey.KGrouping.Instance.ManyGroups` that a row binds as its
parameter `instances`.

**The goal on a run.**  `GoalPartition k (n / k)` on the positions of the robots, with
`n` the number of robots.  The goal is a convergence: it has no finishing time, so the goal
from the time `T` on is the same goal for every `T` (the survey records the time of the variant
`no-compass` as "impossible").  The family is failure-free in its only modelled variant, and the
two readings of `ifNone` are the same goal.

| source | Lean name | status |
|---|---|---|
| [Efrima2009Partition] §1, p. 1357, `Partition(n, k)` | `meaning` (`holdsRun`, `holdsEv`) | DEFINED |
| [Efrima2009Partition] p. 1357, non-overlap | `meaning` (`start`) | DEFINED |
| [Efrima2009Partition] p. 1357, input `k` | `groups`, `meaning` (`start`) | DEFINED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **number of groups** of an instance: the number of points of its pattern. -/
def groups (pat : Multiset P) : ℕ := Multiset.card pat

/-- The **goal of the family `k-grouping`** on the positions of `n` robots, for the pattern
`pat` of the instance: `Partition(n, k)` with `k = groups pat` groups of `n / k` robots. -/
def partition {n : ℕ} (pos : ℕ → Config n) (pat : Multiset P) : Prop :=
  Survey.KGrouping.GoalPartition (groups pat) (n / groups pat) pos

/-- **The goal of the family `k-grouping`**, for the goal record `goal`. -/
def meaning (_goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start ∧
    w.2.pattern = Multiset.replicate (Multiset.card w.2.pattern) 0
  holdsRun F {_} {k} {_} e pat :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (partition pos pat) (partition pos pat)
  holdsRunFrom F {_} {k} {_} e pat _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (partition pos pat) (partition pos pat)
  holdsEv F {_} pos _ _ pat :=
    F.ifNone (partition pos pat) (partition pos pat)
  holdsEvFrom F {_} pos _ _ pat _ :=
    F.ifNone (partition pos pat) (partition pos pat)

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal
