module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Gathering by oblivious robots on complete graphs (12 Nov 2026, fix queue item 20)

The network `complete` of the family `gathering-oblivious-graphs`
([Cicerone2025Gathering], [Cicerone2021Gathering]).  The ring engine
(`Assemble/ObliviousGraphGathering.lean`) is `ZMod n` with the frames `z ↦ p ± z`; the complete
graph needs its own engine, assembled here and routed per variant by the generator
(`VARIANT_MODELS`).

* **Nodes**: `Fin n`, `n ≥ 3`, every two nodes adjacent.
* **Frame** ([Cicerone2025Gathering] §2: anonymous nodes, no orientation): the robot at `p`
  sees the graph through a bijection `σ` of the nodes with `σ 0 = p` (its own node is the
  origin of its frame), chosen by the adversary at every activation.  On a complete graph these
  are exactly the frames the symmetries allow: the automorphisms of `K_n` fixing `p`.
* **View**: at the index `z` of the frame, the number of robots at `σ z`, capped by the
  multiplicity axis (`cap`, as on the ring).
* **Rule**: the target as an index of the frame (a number read modulo `n`), a function of `n`
  and of the view (`0`: stay).
  One rule for every team (anonymous robots); the team is the instance's.
* **Schedulers, starts, goal, time**: as on the ring (`Scheduler.allows`, `Initial.ok`,
  `Gathers`, epochs).
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- An **instance** on a complete graph: `n ≥ 3` nodes, a team `k ≥ 1`, and the adversary's
start. -/
structure CInstance where
  n : ℕ
  three_le : 3 ≤ n
  k : ℕ
  one_le : 1 ≤ k
  start : Fin k → Fin n

/-- The origin of a frame. -/
def CInstance.o (w : CInstance) : Fin w.n := ⟨0, by have := w.three_le; omega⟩

/-- The frame index named by the number `m` (read modulo `n`; `0` is the robot's own node). -/
def CInstance.idx (w : CInstance) (m : ℕ) : Fin w.n :=
  ⟨m % w.n, Nat.mod_lt _ (by have := w.three_le; omega)⟩

/-- A **rule**: the target, as an index of the frame (a number read modulo `n`, so that a rule
exists for every size), from the size and the view. -/
structure CRule where
  move : (n : ℕ) → (Fin n → ℕ) → ℕ

/-- The starts the variant admits (as `Initial.ok`, on the nodes `Fin n`). -/
def Initial.cOk {k n : ℕ} : Initial → (Fin k → Fin n) → Prop
  | .arbitrary, _ => True
  | .dispersed, s => Function.Injective s

/-- The number of robots at node `x`. -/
def ccount {n k : ℕ} (c : Fin k → Fin n) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The **view** through the frame `σ`. -/
def cview (μ : Common.Multiplicity) {n k : ℕ} (c : Fin k → Fin n) (σ : Equiv.Perm (Fin n)) :
    Fin n → ℕ :=
  fun z => cap μ (ccount c (σ z))

/-- An **execution** of the rule on the instance under the axes. -/
structure CExecution (axes : GatherAxes) (w : CInstance) (u : CRule) where
  pos : ℕ → Fin w.k → Fin w.n
  active : RoundSchedule (Fin w.k)
  frame : ℕ → Fin w.k → Equiv.Perm (Fin w.n)
  frame_fix : ∀ t j, frame t j w.o = pos t j
  start : pos 0 = w.start
  step_active : ∀ t j, j ∈ active t →
    pos (t + 1) j = frame t j (w.idx (u.move w.n (cview axes.multiplicity (pos t) (frame t j))))
  step_idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j
  sched : axes.scheduler.allows axes.order active

/-- The rule **solves** the instance: the start is admitted and every admitted execution
gathers. -/
def cSolves (axes : GatherAxes) (u : CRule) (w : CInstance) : Prop :=
  axes.initial.cOk w.start ∧ ∀ e : CExecution axes w u, Gathers e.pos

/-- The first round from which the robots are gathered for good. -/
noncomputable def cGatherRound {k n : ℕ} (pos : ℕ → Fin k → Fin n) : ℕ :=
  sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, pos t j = x}

/-- The epochs an execution takes to gather. -/
noncomputable def cEpochTime {axes : GatherAxes} {w : CInstance} {u : CRule}
    (e : CExecution axes w u) : ℕ :=
  epochsWithin e.active (cGatherRound e.pos)

/-- Every admitted execution gathers within `B` epochs, for some `B`. -/
def cTimeBounded (axes : GatherAxes) (u : CRule) (w : CInstance) : Prop :=
  ∃ B, ∀ e : CExecution axes w u, Gathers e.pos ∧ cEpochTime e ≤ B

/-- The **time**: the least uniform bound on the epochs. -/
noncomputable def cTime (axes : GatherAxes) (u : CRule) (w : CInstance) : ℕ :=
  sInf {B | ∀ e : CExecution axes w u, Gathers e.pos ∧ cEpochTime e ≤ B}

/-- **The assembled model of a variant on complete graphs**: one rule, run by the team of the
instance, told nothing. -/
noncomputable def assembleCompleteT (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := CInstance
  Algo := CRule
  goal u w := cSolves axes u w
  Solves u w := cSolves axes u w
  team w := w.k
  size w := w.n
  edges w := w.n * (w.n - 1) / 2
  degree w := w.n - 1
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time u w := cTime axes u w
  admits _ w := axes.initial.cOk w.start
  timeBounded u w := cTimeBounded axes u w
  teamAt _ w := w.k

@[simp] theorem assembleCompleteT_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleCompleteT axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- **The shape fact**: the team of the run is the team of the instance. -/
theorem assembleCompleteT_teamAt (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleCompleteT axes goal).Algo) (w : (assembleCompleteT axes goal).World) :
    (assembleCompleteT axes goal).teamAt u w = (assembleCompleteT axes goal).team w := rfl

end MobilityMatters.Assemble.ObliviousGraphGathering
