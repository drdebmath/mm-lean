module

public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Anonymous

@[expose] public section

/-!
# Rendezvous: at `model_anonymous` the memory lower-bound row holds only vacuously (hub task #6098)

NOT GENERATED.  The row `obligation_lb_Czyzowicz2012Forget_anonymous_0` is read here over the
variant's own model `model_anonymous`.  That statement is true, but **VACUOUS**: it is not a proof
of the lower bound of [Czyzowicz2012Forget] and must not be booked as PROVED.  Since 23 Dec 2026 the
credited statement `…_at_model` reads `model_anonymous_nonsym` instead; nothing here proves it.

**Why.**  `NeedsOmega M μ f` bounds the algorithms that solve every instance they admit.  At
`model_anonymous` there is none (`no_universal_solver`):

* an algorithm for `k` agents admits the two-node path with a team of `k` (`pathTeam k`), and the
  rendezvous task asks for a team of two, so `k = 2`;
* on `pathTeam 2` the agents start one at each end, a symmetric start, and in the run with delay
  `0` they never share a node (`not_solves_pathTeam`).

So the premise of the row never holds, and `NeedsOmega` holds at this model for *every* measure and
*every* bound (`needsOmega_of_any_bound`): the row says nothing about memory.  This is an artefact
of the model (finding F1 of the source contract #879, confirmed by task #105), not an error of the source.

**What the source states.**  [Czyzowicz2012Forget], abstract, p.1: a matching lower bound
`Ω(log n)` on the number of memory bits needed to accomplish rendezvous, even for simultaneous
start, achieved already on the class of rings; rendezvous is asked for only when it is feasible.
The feasible-start model `model_anonymous_nonsym` (`Survey/Rendezvous/FeasibleStarts.lean`) reads
that restriction, and the credited row is bound to it (coordinator's ruling on #105, 8 Dec 2026, Q1).

**Declared deviations of the statement read here**: symmetric starts with delay `0` are admitted;
the class of rings and the simultaneous start are not in the statement.

| source | Lean | status |
|---|---|---|
| [Czyzowicz2012Forget] abstract p.1: `Ω(log n)` bits, at `model_anonymous` | `obligation_lb_Czyzowicz2012Forget_anonymous_0_vacuous` | STATED ONLY (the statement holds VACUOUSLY; no credit) |
| no algorithm solves every instance it admits (the counterexample to non-vacuity) | `no_universal_solver` | PROVED |
| at this model `NeedsOmega` holds for every measure and bound | `needsOmega_of_any_bound` | PROVED |
| the lower bound on feasible starts (`model_anonymous_nonsym`, the credited `…_at_model`) | — | NOT FORMALISED |
| the lower bound on rings with simultaneous start | — | NOT FORMALISED (no delay-0 sibling, ruling Q2 of #105) |

The impossibility on the symmetric two-node path is also proved in `Rows/AnonymousRemaining.lean`
(task #908), on `ComposeFacts.twoPathInstance` with the lemmas of `Shared/LookEq.lean` and
`Shared/InvStep.lean`.  The argument is repeated here on `pathTeam`: a row file does not import
another row's proof file, and the shared lemmas with `ComposeFacts.lean` give an import closure of
62 files, over the budget of 60.
-/

namespace MobilityMatters.Survey.Rendezvous.RowsAnonymous

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- The two-node path as a port graph: one port at each node, leading to the other node. -/
def pathPorts : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := by intro v; simp
  nbr := fun v _ => ⟨1 - v.val, by omega⟩
  nbr_inj := by
    intro v p q _ _ hpq
    exact absurd (Fin.ext (by omega) : p = q) hpq
  rev := fun _ _ => ⟨0, by omega⟩
  rev_valid := by intro v p _; exact Fin.isLt _
  rev_spec := by
    intro v p _
    fin_cases v <;> decide

/-- The two-node path with a team of `k` agents, agent `i` at node `i mod 2`.  With `k = 2` it is
the symmetric start, one agent at each end. -/
def pathTeam (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 2
  D := 1
  G := pathPorts
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := k
  hteam := hk
  start := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_refl k
  weights := fun _ => 0
  treasure := 0

/-- The two-node path is connected. -/
theorem pathTeam_connected (k : ℕ) (hk : 1 ≤ k) : (pathTeam k hk).H.Connected := by
  show (⊤ : SimpleGraph (Fin 2)).Connected
  exact SimpleGraph.connected_top

/-- `pathTeam k` is a well-formed instance of `model_anonymous`, for every team `k ≥ 1`. -/
theorem pathTeam_instanceOk (k : ℕ) (hk : 1 ≤ k) :
    parts_anonymous.instanceOk axes_anonymous (pathTeam k hk) :=
  ⟨hk, trivial, fun i => i.isLt, ⟨hk, le_refl k, fun _ => rfl⟩,
    trivial, pathTeam_connected k hk, fun _ => pathTeam_connected k hk,
    fun _ _ _ huv => huv.symm, hk, (inferInstance : Finite (Fin 2)), rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

section Run

variable {k : ℕ} {hk : 1 ≤ k} (p : GraphAgentProgram)

/-- The environment of every round: empty whiteboards. -/
def env0 : (graphAgentSystem (pathTeam k hk) p).Adv := ⟨fun _ => 0, ()⟩

/-- The symmetry invariant: all agents have equal states and equal lights, and distinct agents
stand on distinct nodes. -/
def SymInv (c : MobilityMatters.Common.Configuration (graphAgentSystem (pathTeam k hk) p)
    p.stateType) : Prop :=
  ∀ i j, (c i).2 = (c j).2 ∧ (c i).1.2 = (c j).1.2 ∧ (i ≠ j → (c i).1.1 ≠ (c j).1.1)

/-- Under the invariant any two agents see the same view once the other agents are forgotten. -/
theorem look_eq (c : MobilityMatters.Common.Configuration (graphAgentSystem (pathTeam k hk) p)
    p.stateType) (hc : SymInv p c) (i j : Fin p.agents) :
    forgetOthers ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) i) =
      forgetOthers ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) j) := by
  classical
  have hcard : ∀ l : Fin p.agents,
      (Finset.univ.filter fun a => (c a).1.1 = (c l).1.1).card = 1 := by
    intro l
    rw [Finset.card_eq_one]
    refine ⟨l, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hal
      exact (hc a l).2.2 hal ha
    · rintro rfl
      rfl
  have hlij := (hc i j).2.1
  simp only [forgetOthers]
  congr 1
  · exact congrArg (fun l => l.mem.entry) hlij
  · convert (hcard i).trans (hcard j).symm using 1 <;>
      simp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem] <;>
      congr

/-- Crossing the edge from two different nodes ends on two different nodes. -/
theorem pathPorts_nbr_ne : ∀ (u v : Fin 2) (q : Fin 1), u ≠ v →
    pathPorts.nbr u q ≠ pathPorts.nbr v q := by
  decide

/-- One fully synchronous round of a silent program keeps the symmetry invariant. -/
theorem symInv_step (hp : p.Silent)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem (pathTeam k hk) p) p.stateType)
    (hc : SymInv p c) :
    SymInv p (MobilityMatters.Common.step _ (p.toAlgorithm (pathTeam k hk)) Set.univ
      (env0 p) c) := by
  intro i j
  have hsnap := look_eq p c hc i j
  obtain ⟨hs, -, hne⟩ := hc i j
  have hout : (p.toAlgorithm (pathTeam k hk)).compute (c i).2
        ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) i) =
      (p.toAlgorithm (pathTeam k hk)).compute (c j).2
        ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) j) := by
    have hown : ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) i).own =
        ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) j).own :=
      congrArg (fun s => s.own) hsnap
    have hcomp : p.compute (pathTeam k hk).D (c i).2
          ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) i) =
        p.compute (pathTeam k hk).D (c j).2
          ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) j) := by
      refine (hp _ _ _).trans (Eq.trans ?_ (hp _ _ _).symm)
      rw [hs, hsnap]
    show p.computeFixed _ _ _ = p.computeFixed _ _ _
    simp only [GraphAgentProgram.computeFixed]
    rw [hcomp, hown]
  have hi := Set.mem_univ i
  have hj := Set.mem_univ j
  refine ⟨?_, ?_, fun hij => ?_⟩
  · rw [MobilityMatters.Common.step_active _ _ _ _ _ hi,
      MobilityMatters.Common.step_active _ _ _ _ _ hj, hout]
  · rw [MobilityMatters.Common.step_active_light _ _ _ _ _ hi,
      MobilityMatters.Common.step_active_light _ _ _ _ _ hj, hout]
  · rw [MobilityMatters.Common.step_active_position _ _ _ _ _ hi,
      MobilityMatters.Common.step_active_position _ _ _ _ _ hj, ← hout]
    have hpos := hne hij
    generalize ((p.toAlgorithm (pathTeam k hk)).compute (c i).2
        ((graphAgentSystem (pathTeam k hk) p).look (env0 p) (fun a => (c a).1) i)).2.2 = act
    cases act with
    | stay => exact hpos
    | terminate => exact hpos
    | leave q =>
      have hmv : ∀ l, (graphAgentSystem (pathTeam k hk) p).move (env0 p)
          (fun a => (c a).1) l (.leave q) = pathPorts.nbr (c l).1.1 q :=
        fun l => ite_eq_left (show q.val < pathPorts.degree (c l).1.1 from q.isLt)
      rw [hmv, hmv]
      exact pathPorts_nbr_ne _ _ q hpos

/-- The configurations of the fully synchronous run with delay `0`. -/
noncomputable def syncConf (h : p.agents = (pathTeam k hk).team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem (pathTeam k hk) p) p.stateType
  | 0 => parts_anonymous.initialConf (pathTeam k hk) p h
  | t + 1 => MobilityMatters.Common.step _ (p.toAlgorithm (pathTeam k hk)) Set.univ
      (env0 p) (syncConf h t)

/-- The fully synchronous execution with delay `0`. -/
noncomputable def syncExec (h : p.agents = (pathTeam k hk).team) :
    MobilityMatters.Common.Execution (graphAgentSystem (pathTeam k hk) p)
      (p.toAlgorithm (pathTeam k hk)) where
  conf := syncConf p h
  sched := fun _ => Set.univ
  adv := fun _ => env0 p
  step_eq := fun _ => rfl

/-- With a team of two, the invariant holds in every round of that run. -/
theorem symInv_syncConf (hp : p.Silent) (h : p.agents = (pathTeam k hk).team) (h2 : k = 2)
    (t : ℕ) : SymInv p (syncConf p h t) := by
  induction t with
  | zero =>
    intro i j
    refine ⟨rfl, rfl, fun hij hpos => hij (Fin.ext ?_)⟩
    have hm : i.val % 2 = j.val % 2 := congrArg (fun x : Fin 2 => x.val) hpos
    have hk' : p.agents = 2 := h.trans h2
    have hi := i.isLt
    have hj := j.isLt
    omega
  | succ t ih => exact symInv_step p hp _ ih

end Run

/-- **No algorithm of `model_anonymous` solves the two-node path**, whatever the team: the task asks for
a team of two, and in the run with delay `0` two agents never share a node. -/
theorem not_solves_pathTeam (alg : model_anonymous.Algo) (k : ℕ) (hk : 1 ≤ k) :
    ¬ model_anonymous.Solves alg (pathTeam k hk) := by
  intro hs
  obtain ⟨hag, ⟨hsil, -⟩, -, h2, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hp : alg.1.program.Silent := hsil rfl
  obtain ⟨t, i, j, hij, hpos⟩ := hread hag (syncExec alg.1.program hag).toRelaxed
    ⟨fun _ => 0, fun _ _ => iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩ rfl
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact (symInv_syncConf alg.1.program hp hag (h2 rfl) t i j).2.2 hij hpos

/-- **No algorithm of `model_anonymous` solves every instance it admits**: it admits the two-node
path with its own team, which it does not solve. -/
theorem no_universal_solver (alg : model_anonymous.Algo) :
    ¬ ∀ w, model_anonymous.admits alg w → model_anonymous.Solves alg w :=
  fun hall => not_solves_pathTeam alg _ alg.1.program.hagents
    (hall (pathTeam alg.1.program.agents alg.1.program.hagents) ⟨rfl, pathTeam_instanceOk _ _⟩)

/-- At `model_anonymous` the shape `NeedsOmega` holds for **every** measure `μ` and **every** bound
`f`, because no algorithm satisfies its premise (`no_universal_solver`). -/
theorem needsOmega_of_any_bound (μ : model_anonymous.Algo → model_anonymous.World → ℕ)
    (f : model_anonymous.World → ℕ) : NeedsOmega model_anonymous μ f :=
  fun alg hall => (no_universal_solver alg hall).elim

/-- **The row of [Czyzowicz2012Forget] at `model_anonymous`, VACUOUS**: the
statement holds, only because no algorithm satisfies its premise.  It is not the paper's
`Ω(log n)` lower bound. -/
theorem obligation_lb_Czyzowicz2012Forget_anonymous_0_vacuous :
    Claims.rendezvous.obligation_lb_Czyzowicz2012Forget_anonymous_0 model_anonymous
      model_anonymous_assumptions :=
  needsOmega_of_any_bound _ _

end MobilityMatters.Survey.Rendezvous.RowsAnonymous
