module

public import MobilityMatters.Assemble.ObliviousGraphGathering
public import MobilityMatters.Formalization.TeamFromInstance
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Gathering by oblivious robots on rings, with the team in the instance (lane L5)

Lane L5 of `proof/team-from-instance-plan.md`.  In `Assemble/ObliviousGraphGathering.lean`
the team is a measure of the algorithm (`RingProgram.robots`, `team _ := 0`), and an instance
carries the adversary's start for a team of every size.  The sources state their results for
the team of the instance: "`k ≥ 3` robots never gather" ([Navarra2025Oblivious] Theorem III.1),
"for every `k ≥ 2`" ([Klasing2008Ring] Proposition 2.1).  Here (option A):

* **the instance carries the team** (`TeamRingInstance`: a ring instance and a team `k ≥ 1`;
  the start of the run is the ring's start for `k`, `TeamRingInstance.start`);
* **an algorithm is one rule** (`UniformRingProgram`: the move as a function of the size of the
  ring and of the view), run by the team of the instance (`UniformRingProgram.run`).  The view
  of the engine (`view`) is a function `ZMod n → ℕ`: it does not depend on the team through its
  type, so the move of a `RingProgram` was already team-free and `run` only sets the team.  The
  robots are told nothing (`Knowledge.nothing`): they see `n` in their snapshot, and the team
  only through the multiplicities their view shows (all of it with `strong` detection, nothing
  with `none`);
* the model is `Model.teamFromInstance` of the per-team model `assembleK`, whose admission
  pins the team (`w.k = robots`).

Proved here: the shape facts (`assembleT_teamAt`, `assembleT_admits`, `assembleT_solves`), the
transfer on each instance (`uniform_run_transfer`), the round trip between a program and its
rule (`uniformOf_run`), and the lift of the per-team impossibilities
(`questionOnT_exact_of_per_team`).
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **An instance with the team in it**: a ring instance (`n ≥ 3` nodes, the adversary's
starts) and the team `k ≥ 1`; the run starts from the ring's start for `k`. -/
structure TeamRingInstance where
  ring : RingInstance
  k : ℕ
  hk : 1 ≤ k

/-- The start of the team of the instance. -/
def TeamRingInstance.start (w : TeamRingInstance) : Fin w.k → ZMod w.ring.n :=
  w.ring.start w.k

/-- **A rule** of the oblivious robots on a ring, for every team: the move as a function of
the size of the ring and of the view. -/
structure UniformRingProgram where
  move : (n : ℕ) → (ZMod n → ℕ) → Move

/-- The rule run by `k` robots. -/
def UniformRingProgram.run (u : UniformRingProgram) (k : ℕ) : RingProgram :=
  ⟨k, u.move⟩

/-- The rule of a program (its move; the team is forgotten). -/
def uniformOf (a : RingProgram) : UniformRingProgram := ⟨a.move⟩

@[simp] theorem run_robots (u : UniformRingProgram) (k : ℕ) : (u.run k).robots = k := rfl

/-- **Forgetting the team and running the rule by the same team gives the program back.** -/
theorem uniformOf_run (a : RingProgram) : (uniformOf a).run a.robots = a := rfl

theorem run_uniformOf (u : UniformRingProgram) (k : ℕ) : uniformOf (u.run k) = u := rfl

/-- **The per-team model**: a program is admitted on the instances of its own team. -/
noncomputable def assembleK (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := TeamRingInstance
  Algo := RingProgram
  goal alg w := w.k = alg.robots ∧ ringSolves axes alg w.ring
  Solves alg w := w.k = alg.robots ∧ ringSolves axes alg w.ring
  team w := w.k
  size w := w.ring.n
  edges w := w.ring.n
  degree _ := 2
  agents alg := alg.robots
  colours _ := 0
  bits _ _ := 0
  time alg w := ringTime axes alg w.ring
  admits alg w := w.k = alg.robots ∧ ringAdmits axes alg w.ring
  timeBounded alg w := ringTimeBounded axes alg w.ring

/-- **The model of the family with the team in the instance**: one rule, run by the team of
the instance, told nothing. -/
noncomputable def assembleT (axes : GatherAxes) (goal : GatherGoal) : Model :=
  (assembleK axes goal).teamFromInstance UniformRingProgram (Knowledge.nothing _)
    (fun u _ k => u.run k)

@[simp] theorem assembleT_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleT axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- **The shape fact**: the team of the run is the team of the instance. -/
theorem assembleT_teamAt (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleT axes goal).Algo) (w : (assembleT axes goal).World) :
    (assembleT axes goal).teamAt u w = (assembleT axes goal).team w := rfl

@[simp] theorem assembleT_team (axes : GatherAxes) (goal : GatherGoal) (w : TeamRingInstance) :
    (assembleT axes goal).team w = w.k := rfl

/-- **Admission does not depend on the rule**: the start of the team fits the variant. -/
theorem assembleT_admits (axes : GatherAxes) (goal : GatherGoal) (u : UniformRingProgram)
    (w : TeamRingInstance) : (assembleT axes goal).admits u w ↔ axes.initial.ok w.start :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The rule meets the goal on `w`**: its run by the team of `w` gathers from `w`'s start. -/
theorem assembleT_solves (axes : GatherAxes) (goal : GatherGoal) (u : UniformRingProgram)
    (w : TeamRingInstance) :
    (assembleT axes goal).Solves u w ↔ ringSolves axes (u.run w.k) w.ring :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **On each instance the lifted model is the per-team model run by the team of the
instance**, with every measure. -/
theorem uniform_run_transfer (axes : GatherAxes) (goal : GatherGoal) (u : UniformRingProgram)
    (w : TeamRingInstance) :
    ((assembleT axes goal).admits u w ↔ (assembleK axes goal).admits (u.run w.k) w) ∧
    ((assembleT axes goal).Solves u w ↔ (assembleK axes goal).Solves (u.run w.k) w) ∧
    (assembleT axes goal).time u w = (assembleK axes goal).time (u.run w.k) w ∧
    ((assembleT axes goal).timeBounded u w ↔
      (assembleK axes goal).timeBounded (u.run w.k) w) :=
  ⟨Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩

/-- **A program and its rule agree on every instance of the program's team.** -/
theorem uniformOf_transfer (axes : GatherAxes) (goal : GatherGoal) (a : RingProgram)
    (w : TeamRingInstance) (hk : w.k = a.robots) :
    ((assembleT axes goal).admits (uniformOf a) w ↔ ringAdmits axes a w.ring) ∧
    ((assembleT axes goal).Solves (uniformOf a) w ↔ ringSolves axes a w.ring) := by
  have h : (uniformOf a).run w.k = a := by rw [hk]; rfl
  exact ⟨⟨fun h' => h ▸ h'.2, fun h' => ⟨rfl, h ▸ h'⟩⟩,
    ⟨fun h' => h ▸ h'.2, fun h' => ⟨rfl, h ▸ h'⟩⟩⟩

/-- **Per-team impossibilities lift**: if every program of `j` robots that is admitted on an
instance of `P` fails on one, no rule meets the goal on the team class `exact j`. -/
theorem questionOnT_exact_of_per_team (axes : GatherAxes) (goal : GatherGoal) (j : ℕ)
    (P : TeamRingInstance → Prop) (c b t : Bound TeamRingInstance)
    (h : ∀ a : (assembleK axes goal).Algo, (assembleK axes goal).agents a = j →
      (∃ w, (assembleK axes goal).admits a w ∧ P w) →
      ∃ w, (assembleK axes goal).admits a w ∧ P w ∧ ¬ (assembleK axes goal).Solves a w) :
    QuestionOnT (assembleT axes goal) P (Bound.exact j) c b t :=
  teamFromInstance_questionOnT_of_fixed (M := assembleK axes goal)
    (κ := Knowledge.nothing _) (fun _ => ()) (fun _ => rfl) (fun _ _ h => h.1)
    (fun _ _ _ => rfl) h

end MobilityMatters.Assemble.ObliviousGraphGathering
