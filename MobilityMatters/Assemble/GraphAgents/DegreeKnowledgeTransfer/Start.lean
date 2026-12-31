module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): Start

Piece of hub task #2985 (item 2 and the shared definitions of the transfer). See the parent
file `DegreeKnowledgeTransfer.lean`.  No paper statement is formalised here: these are engine
lemmas about the re-indexing `shrink` of #140.

| Item | Lean name | Status |
|---|---|---|
| shared definitions | `paddedInstance`, `InstanceGuards`, `Readings.ShrinkInvariant`, `FaultFree`, `GoalObservational` | definitions |
| padded instance has `trueDelta < D` | `paddedInstance_trueDelta_lt` | PROVED |
| (2) `instanceOk` under `shrink`, given the guards | `instanceOk_shrink_iff_of_guards` | PROVED |
| (2) the guards are the exact side condition | `instanceOk_shrink_iff_guards` | PROVED |
| (2) visible labels agree for label-reading ids meanings | `visible_shrink_of_labels` | PROVED |
| (2) label agreement is exactly what `initialConf_lift` needs | `initialConf_lift_iff_visible` | PROVED |
| (2) arbitrary `Readings.instanceOk` is not preserved | `instanceOk_shrink_counterexample` | PROVED (counterexample; the unconditional statement is NOT FORMALISED because false) |
| (2) arbitrary `visible` is not preserved | `visible_shrink_counterexample` | PROVED (counterexample; the unconditional statement is NOT FORMALISED because false) |

Standard axioms only.
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## Shared definitions of the transfer -/

/-- **A padded instance**: one node, no edge, the port bound `1` while the true maximum degree is
`0`. -/
def paddedInstance : GraphAgentInstance where
  n := 1
  D := 1
  G :=
    { degree := fun _ => 0
      degree_le := fun _ => Nat.zero_le 1
      nbr := fun _ _ => 0
      nbr_inj := fun _ _ _ hq => absurd hq (Nat.not_lt_zero _)
      rev := fun _ q => q
      rev_valid := fun _ _ hq => absurd hq (Nat.not_lt_zero _)
      rev_spec := fun _ _ hq => absurd hq (Nat.not_lt_zero _) }
  H := ⊥
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The **guards of the parts that read the port graph**: topology, graph size, node ids.  Every
other conjunct of `Parts.instanceOk` reads fields that `shrink` keeps. -/
def InstanceGuards (X : Parts) (w : GraphAgentInstance) : Prop :=
  X.topology.ok w ∧ X.graphSize.ok w ∧ X.nodeIds.ok w

/-- **The readings agree on `w` and `shrink w`**: the well-formed instances, and the task, the time
and the bits of every blind algorithm. -/
def _root_.MobilityMatters.Assemble.GraphAgents.Compose.Readings.ShrinkInvariant (R : Readings)
    (w : GraphAgentInstance) : Prop :=
  (R.instanceOk (shrink w) ↔ R.instanceOk w) ∧
    ∀ a : GraphAgentAlgorithm, a.DegreeBlind →
      (R.task a w ↔ R.task a (shrink w)) ∧
        R.time a w = R.time a (shrink w) ∧
        R.bits w a.program = R.bits (shrink w) a.program

/-- **The faults meaning admits exactly the fault-free runs** (at the variant's budget). -/
def FaultFree (X : Parts) (axes : GraphAgentAxes) : Prop :=
  ∀ (v : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = v.team)
    (e : Common.RelaxedExecution (graphAgentSystem v p) (p.toAlgorithm v)),
    X.faults.execOk axes.crashes X.ids.visible h e ↔ Common.NoFaults e

/-- **The goal of the parts is observational on `w`**: one predicate of the observables, outputs,
schedule and adversary reads the goal on the runs of `w` and on those of `shrink w` (and one
predicate, with the round, reads the goal in a round). -/
def GoalObservational (X : Parts) (w : GraphAgentInstance) : Prop :=
  ∃ (Rd : (a : GraphAgentAlgorithm) → (ℕ → Fin a.program.agents → Obs w a.program) →
        (ℕ → Fin a.program.agents → AgentOutput) → Schedule.RoundSchedule (Fin a.program.agents) →
        (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop)
    (Hd : (a : GraphAgentAlgorithm) → (ℕ → Fin a.program.agents → Obs w a.program) →
        (ℕ → Fin a.program.agents → AgentOutput) → Schedule.RoundSchedule (Fin a.program.agents) →
        (ℕ → AgentEnv (Fin w.n) ℕ Unit) → ℕ → Prop),
    (∀ (a : GraphAgentAlgorithm) (e : GraphAgentExecution a w),
      X.read a w e ↔ Rd a (obs e) (algorithmOutput e) e.sched e.adv) ∧
    (∀ (a : GraphAgentAlgorithm) (e : GraphAgentExecution a (shrink w)),
      X.read a (shrink w) e ↔ Rd a (obs (w := shrink w) e) (algorithmOutput e) e.sched e.adv) ∧
    (∀ (a : GraphAgentAlgorithm) (e : GraphAgentExecution a w) (t : ℕ),
      X.holdsAt e t ↔ Hd a (obs e) (algorithmOutput e) e.sched e.adv t) ∧
    (∀ (a : GraphAgentAlgorithm) (e : GraphAgentExecution a (shrink w)) (t : ℕ),
      X.holdsAt e t ↔ Hd a (obs (w := shrink w) e) (algorithmOutput e) e.sched e.adv t)

/-! ## Item 2: the start of the run -/

/-- The label-space condition reads only the team and the label bound, which `shrink` keeps. -/
theorem labelSpaceOk_shrink_iff (ls : LabelSpace) (w : GraphAgentInstance) :
    LabelSpaceOk ls (shrink w) ↔ LabelSpaceOk ls w := by
  cases ls <;> exact Iff.rfl

/-- The padded instance has true maximum degree strictly below its port bound: `trueDelta paddedInstance < paddedInstance.D`. The graph has one node and no edge, so `trueDelta` is `0`, while `D = 1`. -/
theorem paddedInstance_trueDelta_lt : trueDelta paddedInstance < paddedInstance.D := by
  have h0 : trueDelta paddedInstance = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold trueDelta
    exact Finset.sup_le (fun v _ => le_refl 0)
  rw [h0]
  exact Nat.one_pos

/-- **`instanceOk` under `shrink`, given the guards.** -/
theorem instanceOk_shrink_iff_of_guards (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (w : GraphAgentInstance) (h : InstanceGuards X (shrink w) ↔ InstanceGuards X w) :
    (X.readings axes goal epochs).instanceOk (shrink w) ↔ (X.readings axes goal epochs).instanceOk w := by
  show X.instanceOk axes (shrink w) ↔ X.instanceOk axes w
  have hl := labelSpaceOk_shrink_iff axes.labelSpace w
  unfold Parts.instanceOk
  unfold InstanceGuards at h
  constructor
  · rintro ⟨a, b, c, d, e, t, f, g, k, s, n, l⟩
    obtain ⟨t', s', n'⟩ := h.mp ⟨t, s, n⟩
    exact ⟨a, b, c, d, e, t', f, g, k, s', n', hl.mp l⟩
  · rintro ⟨a, b, c, d, e, t, f, g, k, s, n, l⟩
    obtain ⟨t', s', n'⟩ := h.mpr ⟨t, s, n⟩
    exact ⟨a, b, c, d, e, t', f, g, k, s', n', hl.mpr l⟩

/-- **The guards are the exact side condition**: on a well-formed instance, the shrunk instance is
well formed exactly when it passes the guards. -/
theorem instanceOk_shrink_iff_guards (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (w : GraphAgentInstance) (h : (X.readings axes goal epochs).instanceOk w) :
    (X.readings axes goal epochs).instanceOk (shrink w) ↔ InstanceGuards X (shrink w) := by
  change X.instanceOk axes w at h
  show X.instanceOk axes (shrink w) ↔ InstanceGuards X (shrink w)
  have hl := labelSpaceOk_shrink_iff axes.labelSpace w
  unfold Parts.instanceOk at h ⊢
  unfold InstanceGuards
  obtain ⟨a, b, c, d, e, -, f, g, k, -, -, l⟩ := h
  constructor
  · rintro ⟨-, -, -, -, -, t, -, -, -, s, n, -⟩
    exact ⟨t, s, n⟩
  · rintro ⟨t, s, n⟩
    exact ⟨a, b, c, d, e, t, f, g, k, s, n, hl.mpr l⟩

/-- **The visible labels agree** for an ids meaning that reads only the team and the labels. -/
theorem visible_shrink_of_labels (X : Parts) (w : GraphAgentInstance)
    (f : (k : ℕ) → (Fin k → ℕ) → Fin k → Option ℕ)
    (hf : ∀ (w' : GraphAgentInstance) (i : Fin w'.team), X.ids.visible w' i = f w'.team w'.labels i) :
    ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i := by
  intro i
  exact (hf (shrink w) i).trans (hf w i).symm

/-- **The agreement of the visible labels is exactly what `initialConf_lift` needs.** -/
theorem initialConf_lift_iff_visible (X : Parts) {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hp : p.DegreeBlind) (h : p.agents = w.team) :
    X.initialConf w p h = liftConf (X.initialConf (shrink w) p h) ↔
      ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i := by
  constructor
  · intro hEq i
    have hj := congrArg (fun c => AgentLight.label ((c (Fin.cast h.symm i)).1.2)) hEq
    exact hj.symm
  · intro hv
    exact initialConf_lift hp X h hv

/-! ### Counterexamples: the unconditional statements are false -/

/-- Readings whose well-formed instances are those with the padded bound `D = 1`. -/
def paddedReadings : Readings where
  admissible _ := True
  instanceOk w' := w'.D = paddedInstance.D
  task _ _ := True
  bits _ _ := 0
  time _ _ := 0
  timeBounded _ _ := True

/-- An abstract `instanceOk` that reads the bound `D` is not preserved by `shrink`. -/
theorem instanceOk_shrink_counterexample :
    ∃ (R : Readings) (w : GraphAgentInstance), R.instanceOk w ∧ ¬ R.instanceOk (shrink w) := by
  refine ⟨paddedReadings, paddedInstance, rfl, ?_⟩
  exact ne_of_lt paddedInstance_trueDelta_lt

/-- An abstract `visible` that reads the bound `D` differs on `w` and `shrink w`. -/
theorem visible_shrink_counterexample :
    ∃ (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ) (w : GraphAgentInstance)
      (i : Fin w.team), vis (shrink w) i ≠ vis w i := by
  refine ⟨fun w' _ => some w'.D, paddedInstance, ⟨0, Nat.one_pos⟩, ?_⟩
  intro hs
  exact ne_of_lt paddedInstance_trueDelta_lt (Option.some.inj hs)

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
