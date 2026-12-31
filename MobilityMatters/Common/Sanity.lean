module

public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Goals

@[expose] public section

/-!
# The sanity instances

Most families of the survey come with a **sanity check**: an instance in which the
goal is met, and an instance in which it is not.  Without them a claim of the form
"such an algorithm exists" may be satisfied by a goal that every run satisfies, or
by a goal that no run satisfies.

This file gives the **toy instances** that make such checks possible, once:

* `idleSystem` and `idleAlg`: a system in which the entities never move, and an
  algorithm that does nothing;
* `Execution.const`: the execution in which the configuration never changes;
* `NonTrivial`: the shared predicate "the goal is met by some run and missed by
  another" (`Goals.NonTrivial`, of `Common/Goals.lean`).

The instances of the individual families (`oneNodeSystem`, `trivialRun`, ...) are
still written in the family files; the point of this file is that they are
*instances of these*, so that they can be replaced by the shared ones.
-/

namespace MobilityMatters.Sanity

open MobilityMatters.Common
open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The idle system -/

/-- The **idle system**: the entities never move, and each of them sees only its
own light.  It is the system of the sanity checks: nothing happens, so the only
thing a goal can be about is the initial configuration. -/
def idleSystem (ι Pos Light Adv : Type) : System ι where
  Pos := Pos
  Light := Light
  Snap := Light
  Act := Unit
  Adv := Adv
  look := fun _ c i => (c i).2
  move := fun _ c i _ => (c i).1

/-- The **idle algorithm**: the entities do nothing, and they keep their light. -/
def idleAlg {ι Pos Light Adv : Type} (L : Light) :
    Algorithm (idleSystem ι Pos Light Adv) Unit where
  init := ()
  initLight := L
  compute := fun _ _ => ((), L, ())

/-! ## The constant execution -/

/-- The **constant execution**: the configuration never changes.  The hypothesis
says that the engine indeed leaves the configuration alone -- which it does when
the entities do not move. -/
def Execution.const {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (a : sys.Adv) (c : Configuration sys S)
    (h : ∀ i, step sys alg Set.univ a c i = c i) : Execution sys alg where
  conf := fun _ => c
  sched := fun _ => Set.univ
  adv := fun _ => a
  step_eq := by
    intro t
    funext i
    exact (h i).symm

/-- **The constant execution is fully synchronous**: every entity acts in every
round, and nothing happens. -/
theorem Execution.const_isFSync {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (a : sys.Adv) (c : Configuration sys S)
    (h : ∀ i, step sys alg Set.univ a c i = c i) :
    ExecUnder IsFSync (Execution.const a c h) := by
  intro t
  rfl

/-- The **idle execution**: the entities stand at the given positions, and they
never move. -/
def idleExecution {ι Pos Light Adv : Type} (L : Light) (a : Adv) (pos : ι → Pos) :
    Execution (idleSystem ι Pos Light Adv) (idleAlg L) :=
  Execution.const a (fun i => ((pos i, L), ())) (by
    intro i
    simp [step, idleSystem, idleAlg, Set.mem_univ])

/-- The idle execution is fully synchronous. -/
theorem idleExecution_isFSync {ι Pos Light Adv : Type} (L : Light) (a : Adv)
    (pos : ι → Pos) :
    ExecUnder IsFSync (idleExecution L a pos) :=
  Execution.const_isFSync _ _ _

/-! ## Non-vacuity -/

/-- A goal is **non-trivial** when it is met by some run and missed by some other
run.  This is the shared predicate of `Goals.NonTrivial`; it is repeated here
because the sanity instances are where it is used. -/
abbrev NonTrivial {C : Type*} (G : (ℕ → C) → Prop) : Prop :=
  Goals.NonTrivial G

/-- A goal is non-trivial when a constant run satisfies it and another constant
run does not: the two constant runs are the two sanity instances of the
families. -/
theorem NonTrivial.of_const {C : Type*} {G : (ℕ → C) → Prop} {c c' : C}
    (h : G (Goals.constRun c)) (h' : ¬ G (Goals.constRun c')) : NonTrivial G :=
  ⟨⟨Goals.constRun c, h⟩, ⟨Goals.constRun c', h'⟩⟩

end MobilityMatters.Sanity
