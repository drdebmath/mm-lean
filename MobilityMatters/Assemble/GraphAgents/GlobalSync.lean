module

public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync

@[expose] public section

/-!
# The global synchronous run of the graph-agent engine (hub task 1526, follow-up F1 of #362)

Since hub task 362 (engine finding GA-global) a variant with `communication := .global` runs on the
**global view**: `Compose.Parts.execOk` routes a glob part to `faults.execOkG true`, so an admitted
run must follow the step of `graphAgentSystemG true w p`, whose `others a` is the light of every
other agent, wherever it is (`graphAgentSystemG_look_others_global`).  The canonical co-located run
`graphAgentExecution … .toRelaxed` follows that step only for silent programs or co-located
configurations.  This file builds the run that the global variants admit.

* `roundG w p c`: one round in which every agent acts on the **global** view (the adversary's
  synchronous choice: every agent active, empty whiteboards).
* `runG w p c₀ t`, `execG w p c₀`: the run from `c₀` and the relaxed execution of
  `graphAgentSystem w p` (fully synchronous schedule, trivial environment) whose rounds are
  `roundG`.  It is pure data over the system of the instance; `(execG …).viewAs true` follows the
  global step in every round by construction (`execG_noFaults`).
* `canonG X w p h`: `execG` from the initial configuration of the parts `X`.
* `canonG_admitted`: for every part set with `communication.glob = true`, `faults` = the meaning of
  `none`, `timing` = the meaning of `sync` and a goal that is not black-hole search (every
  generated static global model with sync timing and no faults: `composeT`/`composeTCounted`/
  `composeU` read these parts), the run is admitted: the timing predicate holds (fully
  synchronous), it starts from the initial configuration, `X.execOk` holds, and `execDelay = 0`.
* Locality, unchanged by the view (`move` is the system's): `roundG_pos`, `runG_succ_pos` (an
  agent stays or moves through one port of its node).
* The global look: `roundG_active` (the round of an agent is the program's output on its global
  snapshot) and `lookG_others` (the snapshot reads every other agent's light).  Arguments of
  indistinguishability over the global run must range over the **whole team**: an agent's snapshot
  depends on the lights of all agents, wherever they are, so two runs agree on an agent's step
  only when they agree on every agent's light (not only on the co-located ones).

| statement | Lean name | status |
|---|---|---|
| the global synchronous run | `roundG`, `runG`, `execG`, `canonG` | definitions |
| it follows the global step | `execG_noFaults` | PROVED |
| it is admitted by every static global, sync, fault-free part set | `canonG_admitted` | PROVED |
| one edge per round | `roundG_pos`, `runG_succ_pos` | PROVED |
| the global snapshot | `roundG_active`, `lookG_others` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.GlobalSync

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule

/-- **One round on the global view**: every agent acts on its snapshot of `graphAgentSystemG true`,
with empty whiteboards (the configuration type is the one of `graphAgentSystem w p`). -/
noncomputable def roundG (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) : GraphAgentConf w p :=
  Common.step (graphAgentSystemG true w p) (p.toAlgorithmG w true) Set.univ ⟨fun _ => 0, ()⟩ c

/-- **The global synchronous run** from the configuration `c₀`. -/
noncomputable def runG (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) : ℕ → GraphAgentConf w p
  | 0 => c₀
  | t + 1 => roundG w p (runG w p c₀ t)

/-- **The global synchronous execution**: a relaxed execution of `graphAgentSystem w p` (fully
synchronous schedule, trivial environment) whose rounds are `roundG`. -/
noncomputable def execG (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) :
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := runG w p c₀
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

@[simp] theorem execG_conf (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) (t : ℕ) : (execG w p c₀).conf t = runG w p c₀ t := rfl

/-- **The global run follows the global step** in every round, for every agent. -/
theorem execG_noFaults (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) : Common.NoFaults ((execG w p c₀).viewAs true) :=
  fun _ _ => rfl

/-- The global run is fully synchronous. -/
theorem execG_isFSync (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) : IsFSync (execG w p c₀).sched := fun _ => rfl

/-- The global run from the initial configuration of the parts `X`. -/
noncomputable def canonG (X : Parts) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.agents = w.team) :
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) :=
  execG w p (X.initialConf w p h)

/-- **The global synchronous run is admitted** by every part set of a static global variant with
synchronous timing and no faults (goal other than black-hole search). -/
theorem canonG_admitted (X : Parts) (axes : GraphAgentAxes)
    (hX : X.communication.glob = true)
    (hf : X.faults = MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning)
    (ht : X.timing = MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning)
    (hbh : ¬ X.goal.isBlackHole)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    X.timing.predicate (canonG X w p h).sched ∧
      (canonG X w p h).conf 0 = X.initialConf w p h ∧
      X.execOk axes w h (canonG X w p h) ∧
      execDelay (canonG X w p h) = 0 := by
  have hfs : IsFSync (canonG X w p h).sched := execG_isFSync w p _
  refine ⟨?_, rfl, ?_, execDelay_of_FSync _ hfs⟩
  · rw [ht]; exact hfs
  · unfold Parts.execOk
    rw [hX, hf]
    exact ⟨execG_noFaults w p _, fun _ _ _ => rfl, fun _ => rfl, fun hb => absurd hb hbh⟩

/-- The global snapshot reads the light of every other agent, wherever it is. -/
theorem lookG_others (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i a : Fin p.agents) :
    ((graphAgentSystemG true w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i).others a =
      if a = i then none else some (c a).1.2 :=
  graphAgentSystemG_look_others_global w p _ _ i a

/-- **The round of an agent on the global view**: the program's output on its global snapshot. -/
theorem roundG_active (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    roundG w p c i =
      (((graphAgentSystemG true w p).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
          (p.computeFixed w.D (c i).2
            ((graphAgentSystemG true w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2,
        (p.computeFixed w.D (c i).2
            ((graphAgentSystemG true w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.1),
        (p.computeFixed w.D (c i).2
            ((graphAgentSystemG true w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).1) := by
  simp only [roundG, Common.step, Set.mem_univ]
  rfl

/-- **Locality on the global view** (`move` is the system's): in a round an agent stays on its
node or moves through one of the ports of its node. -/
theorem roundG_pos (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    (roundG w p c i).1.1 = (c i).1.1 ∨ ∃ q, (roundG w p c i).1.1 = w.G.nbr (c i).1.1 q := by
  unfold roundG Common.step
  simp only [Set.mem_univ]
  generalize ((p.toAlgorithmG w true).compute _ _).2.2 = act
  change AgentAct (Fin w.D) at act
  cases act with
  | stay => left; rfl
  | leave q =>
    show (if q.val < w.G.degree (c i).1.1 then w.G.nbr (c i).1.1 q else (c i).1.1) = _ ∨
      ∃ q', (if q.val < w.G.degree (c i).1.1 then w.G.nbr (c i).1.1 q else (c i).1.1)
        = w.G.nbr (c i).1.1 q'
    by_cases hq : q.val < w.G.degree (c i).1.1
    · exact Or.inr ⟨q, if_pos hq⟩
    · exact Or.inl (if_neg hq)
  | terminate => left; rfl

/-- One edge per round along the global run. -/
theorem runG_succ_pos (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) (t : ℕ) (i : Fin p.agents) :
    (runG w p c₀ (t + 1) i).1.1 = (runG w p c₀ t i).1.1 ∨
      ∃ q, (runG w p c₀ (t + 1) i).1.1 = w.G.nbr (runG w p c₀ t i).1.1 q :=
  roundG_pos w p (runG w p c₀ t) i

end MobilityMatters.Assemble.GraphAgents.GlobalSync
