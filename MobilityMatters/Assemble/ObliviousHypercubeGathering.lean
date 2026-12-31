module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Gathering by oblivious robots on hypercubes (12 Nov 2026)

The network `hypercube` of the family `gathering-oblivious-graphs` ([Cicerone2025Gathering]),
assembled as the complete graph is (`Assemble/ObliviousCompleteGathering.lean`) and routed per
variant by the generator (`VARIANT_MODELS`).

* **Nodes**: the words `Fin d → Bool`, `d ≥ 1`; two words are adjacent when they differ in one
  coordinate (`Q_d`, `2^d` nodes).
* **Frame** ([Cicerone2025Gathering] §2: anonymous nodes, no orientation): the robot at `p` sees
  the cube through `z ↦ p ⊕ π z` (`hframe`), with a permutation `π` of the coordinates chosen by
  the adversary at every activation.  These are exactly the automorphisms of `Q_d` that send the
  origin of the frame to the robot's node.
* **View**: at the word `z` of the frame, the number of robots at its image, capped by the
  multiplicity axis (`cap`, as on the ring).
* **Rule**: the coordinate to flip, in the frame (`none`: stay), a function of `d` and of the view.
  One rule for every team (anonymous robots); the team is the instance's.
* **Schedulers, starts, goal, time**: as on the ring (`Scheduler.allows`, `Initial.hOk`,
  `Gathers`, epochs).
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- An **instance** on a hypercube: the dimension `d ≥ 1`, a team `k ≥ 1`, and the adversary's
start. -/
structure HInstance where
  d : ℕ
  one_le_d : 1 ≤ d
  k : ℕ
  one_le : 1 ≤ k
  start : Fin k → (Fin d → Bool)

/-- The starts the variant admits (as `Initial.ok`, on the words of the cube). -/
def Initial.hOk {k d : ℕ} : Initial → (Fin k → (Fin d → Bool)) → Prop
  | .arbitrary, _ => True
  | .dispersed, s => Function.Injective s

/-- The **frame** of a robot at `p`: the word `z` of the frame is the node `p ⊕ π z`. -/
def hframe {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    Fin d → Bool :=
  fun i => xor (p i) (z (π.symm i))

/-- The unit word `e_j`. -/
def unitW {d : ℕ} (j : Fin d) : Fin d → Bool := fun i => decide (i = j)

/-- A **rule**: the coordinate to flip, in the frame (`none`: stay), from the dimension and the
view. -/
structure HRule where
  move : (d : ℕ) → ((Fin d → Bool) → ℕ) → Option (Fin d)

/-- The number of robots at the node `x`. -/
def hcount {d k : ℕ} (c : Fin k → (Fin d → Bool)) (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The **view** of a robot at `p` through the frame `π`. -/
def hview (μ : Common.Multiplicity) {d k : ℕ} (c : Fin k → (Fin d → Bool))
    (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) : (Fin d → Bool) → ℕ :=
  fun z => cap μ (hcount c (hframe p π z))

/-- The node a robot at `p` moves to, on the answer `a` read in the frame `π`. -/
def hdest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) : Option (Fin d) → (Fin d → Bool)
  | none => p
  | some j => hframe p π (unitW j)

/-- An **execution** of the rule on the instance under the axes. -/
structure HExecution (axes : GatherAxes) (w : HInstance) (u : HRule) where
  pos : ℕ → Fin w.k → (Fin w.d → Bool)
  active : RoundSchedule (Fin w.k)
  frame : ℕ → Fin w.k → Equiv.Perm (Fin w.d)
  start : pos 0 = w.start
  step_active : ∀ t j, j ∈ active t →
    pos (t + 1) j = hdest (pos t j) (frame t j)
      (u.move w.d (hview axes.multiplicity (pos t) (pos t j) (frame t j)))
  step_idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j
  sched : axes.scheduler.allows axes.order active

/-- The rule **solves** the instance: the start is admitted and every admitted execution
gathers. -/
def hSolves (axes : GatherAxes) (u : HRule) (w : HInstance) : Prop :=
  axes.initial.hOk w.start ∧ ∀ e : HExecution axes w u, Gathers e.pos

/-- The first round from which the robots are gathered for good. -/
noncomputable def hGatherRound {k d : ℕ} (pos : ℕ → Fin k → (Fin d → Bool)) : ℕ :=
  sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, pos t j = x}

/-- The epochs an execution takes to gather. -/
noncomputable def hEpochTime {axes : GatherAxes} {w : HInstance} {u : HRule}
    (e : HExecution axes w u) : ℕ :=
  epochsWithin e.active (hGatherRound e.pos)

/-- Every admitted execution gathers within `B` epochs, for some `B`. -/
def hTimeBounded (axes : GatherAxes) (u : HRule) (w : HInstance) : Prop :=
  ∃ B, ∀ e : HExecution axes w u, Gathers e.pos ∧ hEpochTime e ≤ B

/-- The **time**: the least uniform bound on the epochs. -/
noncomputable def hTime (axes : GatherAxes) (u : HRule) (w : HInstance) : ℕ :=
  sInf {B | ∀ e : HExecution axes w u, Gathers e.pos ∧ hEpochTime e ≤ B}

/-- **The assembled model of a variant on hypercubes**: one rule, run by the team of the
instance, told nothing.  The size is `2^d`, so `⌊log₂ n⌋ = d`. -/
noncomputable def assembleHypercubeT (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := HInstance
  Algo := HRule
  goal u w := hSolves axes u w
  Solves u w := hSolves axes u w
  team w := w.k
  size w := 2 ^ w.d
  edges w := w.d * 2 ^ (w.d - 1)
  degree w := w.d
  diameter w := w.d
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time u w := hTime axes u w
  admits _ w := axes.initial.hOk w.start
  timeBounded u w := hTimeBounded axes u w
  teamAt _ w := w.k

@[simp] theorem assembleHypercubeT_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleHypercubeT axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- **The shape fact**: the team of the run is the team of the instance. -/
theorem assembleHypercubeT_teamAt (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleHypercubeT axes goal).Algo) (w : (assembleHypercubeT axes goal).World) :
    (assembleHypercubeT axes goal).teamAt u w = (assembleHypercubeT axes goal).team w := rfl

/-- The frame sends its origin to the robot's node. -/
theorem hframe_zero {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hframe p π (fun _ => false) = p := by
  funext i; simp [hframe]

end MobilityMatters.Assemble.ObliviousGraphGathering
