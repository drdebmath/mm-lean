module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
public import MobilityMatters.Specs.Plane

@[expose] public section

/-!
# The goal of the family `convergence`

The robots get arbitrarily close to one common limit point: for every `ε > 0` there is a time
after which every robot is within `ε` of the limit point (`Specs.Converges`, the goal `Goal` of
`Survey/Convergence/Goal.lean`, equal to it by definition; [Cohen2005Gravitational] §1.1).
Hub task 123 (17 Nov 2026), approved contract, part C.

**The start.**  Any configuration (`start := True`): the paper places the robots anywhere, and
two robots may start on one point (the model of [Cohen2005Gravitational] detects multiplicities,
p. 1518).

**The goal on a run.**  `Specs.Converges` on the positions of the robots, of the round run or of
the event run.  The only modelled variant (`async`) is failure-free, so the two readings of
`ifNone` are the same goal.

**The goal from the time `T` on (the time measure).**  The tail of the run from `T` on converges
(`Specs.Converges (fun t => pos (T + t))`).  A tail converges exactly when the run converges
(`converges_tail_iff`), so the goal from `T` on holds for some `T` exactly when it holds for every
`T`: the model's time bound `m = 0` holds exactly when every admitted run converges, and the time
of a solving algorithm is `0`.  "Finite" time is read as **solvability**; a numeric time row over
this model is **not stated** (it would be vacuous), and the epoch measure of convergence to
accuracy `ε` (`Survey/Convergence/Goal.lean`, "The measures") is PENDING.

| source | Lean name | status |
|---|---|---|
| [Cohen2005Gravitational] §1.1, convergence | `meaning` (`holdsRun`, `holdsEv`) | DEFINED |
| [Cohen2005Gravitational] §1.2, arbitrary start | `meaning` (`start`) | DEFINED |
| the goal from `T` on: the tail converges | `meaning` (`holdsRunFrom`, `holdsEvFrom`) | DEFINED |
| a tail converges iff the run converges | `converges_tail_iff` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **A tail of a run converges exactly when the run converges**: the goal from any time `T` on
is the goal itself. -/
theorem converges_tail_iff {n : ℕ} (c : ℕ → Config n) (T : ℕ) :
    Specs.Converges (fun t => c (T + t)) ↔ Specs.Converges c := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun ε hε => ?_⟩
    obtain ⟨S, hS⟩ := hp ε hε
    refine ⟨T + S, fun t ht i => ?_⟩
    have h : dist (c (T + (t - T)) i) p < ε := hS (t - T) (by omega) i
    rwa [show T + (t - T) = t by omega] at h
  · rintro ⟨p, hp⟩
    refine ⟨p, fun ε hε => ?_⟩
    obtain ⟨S, hS⟩ := hp ε hε
    exact ⟨S, fun t ht i => hS (T + t) (by omega) i⟩

/-- **The goal of the family `convergence`**, for the goal record `goal`. -/
def meaning (_goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ _ := True
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (Specs.Converges pos) (Specs.Converges pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf (T + t) i).1.1
    F.ifNone (Specs.Converges pos) (Specs.Converges pos)
  holdsEv F {_} pos _ _ _ :=
    F.ifNone (Specs.Converges pos) (Specs.Converges pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    F.ifNone (Specs.Converges (fun t => pos (T + t))) (Specs.Converges (fun t => pos (T + t)))

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal
