module

public import MobilityMatters.Papers.Dessmark2006Deterministic
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Delay
public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.AnonymousTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Async
public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import MobilityMatters.Survey.Rendezvous.Models.InfiniteDegrees
public import MobilityMatters.Survey.Rendezvous.Models.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledTrees
public import MobilityMatters.Formalization.Claims.Rendezvous.Labelled
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledInfiniteTrees
public import MobilityMatters.Formalization.Claims.Rendezvous.Async
public import MobilityMatters.Formalization.Claims.Rendezvous.InfiniteDegrees
public import MobilityMatters.Formalization.Claims.Rendezvous.Anonymous
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledInfiniteTreesSimultaneous

@[expose] public section

/-!
# The obligations of the survey's family `rendezvous`

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Rendezvous*, the results, the lower bounds, the optimality claims and the open questions
as propositions over a model of the family, each under the assumptions of its own variant.
This file settles them, over the models of `MobilityMatters/Survey/Rendezvous/Models.lean`.

## The model, and what it can say

The model of each variant is the **assembled** model of `MobilityMatters/Assemble/GraphAgents.lean`:
the Look–Compute–Move engine of `Graphs/AgentsRound.lean` on a port-labelled graph, with two
agents, the goal being that the two agents meet, and the measures being the number of agents,
the number of colours, the memory (in bits) and the time.

Three facts about that model are what the obligations turn on.

1. **The agents cannot be told apart.**  The `ids` axis of the assembler is a *constraint on
   the instance* (`Ids.admits`), not a capability of the agent: the program of an agent is
   the same for every agent, its initial memory is the same, and the label of an agent is
   never read.  So the two agents of a rendezvous instance are **anonymous**, in every
   variant -- the ones the survey records with `ids = unique` included.

2. **The goal is demanded in *every* admissible execution.**  The goal of the model is
   `graphTask`, whose last clause says that the two agents meet in every execution that
   respects the axes.

3. **The time measure of the assembled model is the constant `0`**, and the memory measure
   is the number of bits of the states of the program, which does not depend on the
   instance.

## The result: the symmetry of the instance

The consequence of (1) and (2) is the **impossibility** that the survey's own results run
into: two agents that cannot be told apart, on an instance that cannot be told apart, never
meet.  This file proves it.

* The **symmetry** of a port-labelled graph (`PortSym`): an involution `σ` of the nodes that
  preserves the degrees, the neighbours and the arrival ports.
* A round of the engine **preserves** the symmetry of a configuration
  (`round_preserves_symmetry`): two agents at mirror-image nodes, with the same memory and
  the same private state, have the same view, hence they compute the same thing, hence they
  remain at mirror-image nodes.
* Therefore, in the fully synchronous run from a symmetric configuration, the two agents are
  at mirror-image nodes in every round, and -- when the symmetry has no fixed point -- they
  **never meet** (`run_agents_apart`).
* The **two-node path** and the **four-ring** are the symmetric instances: the swap of the
  two nodes is a symmetry of the two-node path, and the half-turn is a symmetry of the
  four-ring.

Every variant of the family has one of these two instances among its instances: the
two-node path is a connected graph (the `arbitrary` topology) *and* a tree (the `tree`
topology), and the four-ring is a ring.

## What is discharged, exactly

| survey obligation | Lean declaration | status |
|---|---|---|
| the results of the **anonymous** variants (the `Claim` obligations of `anonymous`, `anonymous_trees_simultaneous` and `async_anonymous`) | -- | **not settled**: the shape refutations `model_<variant>_no_claim` were withdrawn with S11; the symmetric two-node path defeats every algorithm of the team of two (`no_algorithm_meets_<variant>`) -- the rows of `verify/survey/rendezvous.md` are `STATED ONLY` |
| the results of the **labelled** variants (`labelled`, `labelled_trees`, `labelled_rings_simultaneous`, `infinite_degrees`, `async`) | -- | **not settled**: the agents may read their own label, so the symmetry obstruction does not apply -- the rows are `STATED ONLY` |
| the result of [Dessmark2006Deterministic] for `labelled_trees` (Theorem 2.2) | `labelled_trees_dessmark_k2`, in `paperK2Model` (section `PaperK2`) | **PROVED (SUB-FAMILY: `K₂`; PAPER MODEL)**: Extend-Labels (Theorem 2.1) in the paper's model, on the two-node trees only, not vacuous; since 10 Nov 2026 **with the row's time bound** `O(n + log λ)` (`paperK2Model.minLabel` is the paper's smaller label) |
| the `Ω(log λ)` bound (Theorem 2.3, two-node graph) of `labelled` | `lb_log_label_labelled_k2` (section `PaperK2`), from the paper's `lb_log_label_k2` | **PROVED (SUB-FAMILY: `K₂`; PAPER MODEL)** since 10 Nov 2026, when the generator first stated it (`obligation_lb_Dessmark2006Deterministic_labelled_3`, growth clause); not vacuous (`lb_log_label_labelled_k2_solver`) |
| the two `Ω`-bounds | -- | **not discharged**: the `..._vacuous` discharges rested on the shape of the model and have been withdrawn |
| the three open questions of the survey | -- | **NOT STATED**: comments in the claims file: they name no measure the model can state, so there is no proposition; the questions are not settled |

**No shape refutation is recorded.**  Before S11 the `Claim`-shaped obligations of the
*anonymous* variants were proved false in the assembled model (`model_<variant>_no_claim`),
but that rested on the shape of the model (an admitted instance the goal can never meet),
and a refutation that comes from the shape of a model is not a result; the theorems were
withdrawn with S11.  The rows are `STATED ONLY`, and the *labelled* variants are a
different matter: their agents **may read their own label**, so the symmetry obstruction
does not apply to them either, and the model does not settle their claims.

**The lower bounds are not discharged.**  The `NeedsOmega` shape of the Framework asks
for a statement about the algorithms that meet the goal in *every* instance; the
discharges that were here were vacuous, and a vacuous discharge is a statement about the
shape of the model rather than about the measure, so they have been withdrawn.  The
survey's own bounds -- `Ω(n²)` on the time, `Ω(log n)` on the memory, `Ω(log λ)` on the
length of the labels -- are not settled by this file: they are statements about the
algorithms of the survey, and the model cannot express them.  What the model *does* say
is the symmetry obstruction above, which is the bottleneck the survey names for the
`Ω(log λ)` and the `Ω(log n)` bounds.

## References

* [Czyzowicz2012Forget], [DeMarco2006Asynchronous], [Dessmark2006Deterministic],
  [Dieudonne2015Polynomial], [Fraigniaud2013Delays], [Guilbault2011Asynchronous],
  [Kowalski2008Meet], [Pattanayak2024Treasure], [Pelc2019Survey], [TaShma2014Deterministic]:
  the results the survey records for the family; see `verify/survey/rendezvous.md`.
-/

namespace MobilityMatters.Survey.Rendezvous.Proofs

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

variable {w : GraphAgentInstance} {p : GraphAgentProgram}

/-! ## The engine: the system, the configuration, the round -/

/-- The system of the agents of the program `p` on the instance `w`: the Look–Compute–Move
system of `Graphs/AgentsRound.lean`, with the number of agents at a node as the extra
information the environment gives.  It is the system of the assembler,
`graphAgentSystem w p` (`graphSystem_eq`). -/
noncomputable def Sys (w : GraphAgentInstance) (p : GraphAgentProgram) : System (Fin p.agents) :=
  graphAgentSystem w p

/-- The **algorithm** of the program `p` on the system `Sys w p`.  It is the algorithm of
the assembler, `p.toAlgorithm w`, read on the system `Sys w p`. -/
noncomputable def algOf (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Algorithm (Sys w p) p.stateType :=
  p.toAlgorithm w

/-- The system of the assembler is the system of `Sys`. -/
theorem graphSystem_eq (w : GraphAgentInstance) (p : GraphAgentProgram) :
    graphAgentSystem w p = Sys w p := by rfl

/-- The **perceive** function of the assembled system: the number of agents at the node of
the agent. -/
def perceiveCount (c : Fin p.agents → Fin w.n × p.Mem w.D)
    (i : Fin p.agents) : ℕ :=
  (Finset.univ.filter fun a => (c a).1 = (c i).1).card

/-- The **trivial environment**: the whiteboards are empty. -/
def trivialEnv (w : GraphAgentInstance) : AgentEnv (Fin w.n) ℕ Unit :=
  ⟨fun _ => 0, ()⟩

/-- The **configuration** of the agents: the position, the memory and the private state of
each agent. -/
abbrev Conf (w : GraphAgentInstance) (p : GraphAgentProgram) : Type :=
  Common.Configuration (graphAgentSystem w p) p.stateType

/-- The **round** of the engine on the configuration `c`: every agent acts, and the
environment is the trivial one (the whiteboards are empty). -/
noncomputable def round (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : Conf w p) : Conf w p :=
  step (Sys w p) (algOf w p) Set.univ (trivialEnv w) c

/-- The **run** of the program `p` on the instance `w`, with the fully synchronous schedule
and the trivial environment. -/
noncomputable def run (w : GraphAgentInstance) (p : GraphAgentProgram) (c₀ : Conf w p) :
    ℕ → Conf w p
  | 0 => c₀
  | t + 1 => round w p (run w p c₀ t)

/-- The **fully synchronous execution** of the program `p` on the instance `w`, from the
configuration `c₀`.  It is an admissible execution of the axes: the schedule is fully
synchronous, and the whiteboards are empty. -/
noncomputable def fsyncExec (w : GraphAgentInstance) (p : GraphAgentProgram) (c₀ : Conf w p) :
    Execution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := run w p c₀
  sched := fun _ => Set.univ
  adv := fun _ => trivialEnv w
  step_eq := by intro t; rfl

/-! ## The symmetry of a port-labelled graph -/


/-- A **symmetry** of the port-labelled graph `G`: a map `σ` of the nodes that is an involution (`inv`), preserves the degree of every node (`deg`), maps the neighbour through port `p` of `v` to the neighbour through port `p` of `σ v` (`nbr`), and preserves the arrival port (`rev`). Two agents at nodes `v` and `σ v` see the same local structure. -/
structure PortSym {V : Type*} {D : ℕ} (G : PortGraph V D) (σ : V → V) : Prop where
  
  inv : ∀ v, σ (σ v) = v
  
  deg : ∀ v, G.degree (σ v) = G.degree v
  
  nbr : ∀ v p, G.nbr (σ v) p = σ (G.nbr v p)
  
  rev : ∀ v p, G.rev (σ v) p = G.rev v p

/-- **The number of agents at the node of `i` and at the node of `τ i` are the same**, when
the configuration is symmetric.  This is the counting part of the symmetry argument: the
environment tells each agent how many agents are at its node, and the two agents must read
the same number. -/
theorem countAt_eq_of_sym {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (τ : ι → ι) (hτ : ∀ i, τ (τ i) = i) (σ : V → V) (sinv : ∀ v, σ (σ v) = v)
    (c : ι → V) (h : ∀ i, c (τ i) = σ (c i)) (i : ι) :
    (Finset.univ.filter fun a => c a = c (τ i)).card
      = (Finset.univ.filter fun a => c a = c i).card := by
  classical
  have hcard : (Finset.univ.filter fun a => c a = c i).card
      = (Finset.univ.filter fun a => c a = c (τ i)).card := by
    refine Finset.card_bij' (fun a _ => τ a) (fun b _ => τ b) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [h a, h i, ha]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [h b, hb, h i, sinv]
    · intro a ha
      exact hτ a
    · intro a ha
      exact hτ a
  exact hcard.symm

/-- **The two agents have the same view**, up to the lights of the co-located agents: the
entry port, the degree, the arrival ports, the own light, the whiteboard and the number of
agents at the node are the same.

The **own light** carries the memory *and* the label of the agent ([Pelc2019Survey], §2),
so this is where the two agents must agree on their label: the symmetry argument applies
to the agents that cannot be told apart -- the anonymous ones, and the homonymous ones
that share a label -- and to no others. -/
theorem forgetOthers_look_eq {V : Type*} {D : ℕ} {ι M W E X L : Type*} {R : Type}
    (G : PortGraph V D) (perceive : X → (ι → V × AgentLight M (Fin D) L R) → ι → E)
    (env : AgentEnv V W X) (c : ι → V × AgentLight M (Fin D) L R) (i j : ι)
    (hentry : (c i).2.mem.entry = (c j).2.mem.entry)
    (hdeg : G.degree (c i).1 = G.degree (c j).1)
    (harrival : G.rev (c i).1 = G.rev (c j).1)
    (hown : (c i).2 = (c j).2)
    (hboard : env.board (c i).1 = env.board (c j).1)
    (hextra : perceive env.extra c i = perceive env.extra c j)
    (nodeLabel : V → Option ℕ) (hnode : nodeLabel (c i).1 = nodeLabel (c j).1) :
    forgetOthers ((labelledAgentSystem G perceive nodeLabel).look env c i)
      = forgetOthers ((labelledAgentSystem G perceive nodeLabel).look env c j) := by
  have h1 : ((labelledAgentSystem G perceive nodeLabel).look env c i).entry = (c i).2.mem.entry := rfl
  have h2 : ((labelledAgentSystem G perceive nodeLabel).look env c j).entry = (c j).2.mem.entry := rfl
  have h3 : ((labelledAgentSystem G perceive nodeLabel).look env c i).degree = G.degree (c i).1 := rfl
  have h4 : ((labelledAgentSystem G perceive nodeLabel).look env c j).degree = G.degree (c j).1 := rfl
  have h5 : ((labelledAgentSystem G perceive nodeLabel).look env c i).arrival =
      fun p => if p.val < G.degree (c i).1 then G.rev (c i).1 p else p := rfl
  have h6 : ((labelledAgentSystem G perceive nodeLabel).look env c j).arrival =
      fun p => if p.val < G.degree (c j).1 then G.rev (c j).1 p else p := rfl
  have h7 : ((labelledAgentSystem G perceive nodeLabel).look env c i).own = (c i).2 := rfl
  have h8 : ((labelledAgentSystem G perceive nodeLabel).look env c j).own = (c j).2 := rfl
  have h9 : ((labelledAgentSystem G perceive nodeLabel).look env c i).board = env.board (c i).1 := rfl
  have h10 : ((labelledAgentSystem G perceive nodeLabel).look env c j).board = env.board (c j).1 := rfl
  have h11 : ((labelledAgentSystem G perceive nodeLabel).look env c i).extra = perceive env.extra c i := rfl
  have h12 : ((labelledAgentSystem G perceive nodeLabel).look env c j).extra = perceive env.extra c j := rfl
  have h13 : ((labelledAgentSystem G perceive nodeLabel).look env c i).node = nodeLabel (c i).1 := rfl
  have h14 : ((labelledAgentSystem G perceive nodeLabel).look env c j).node = nodeLabel (c j).1 := rfl
  cases he : (labelledAgentSystem G perceive nodeLabel).look env c i with
  | mk e1 d1 a1 o1 t1 b1 x1 n1 =>
    cases he' : (labelledAgentSystem G perceive nodeLabel).look env c j with
    | mk e2 d2 a2 o2 t2 b2 x2 n2 =>
      rw [he] at h1 h3 h5 h7 h9 h11 h13
      rw [he'] at h2 h4 h6 h8 h10 h12 h14
      simp only [forgetOthers, AgentSnap.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact h1.trans (hentry.trans h2.symm)
      · exact h3.trans (hdeg.trans h4.symm)
      · refine h5.trans (Eq.trans ?_ h6.symm)
        rw [hdeg, harrival]
      · exact h7.trans (hown.trans h8.symm)
      · trivial
      · exact h9.trans (hboard.trans h10.symm)
      · exact h11.trans (hextra.trans h12.symm)
      · exact h13.trans (hnode.trans h14.symm)

/-! ## A round preserves the symmetry -/

/-- **A round preserves the symmetry of the configuration.**  Two agents at mirror-image
nodes, with the same memory and the same private state, have the same view -- the
environment is trivial and the two nodes are mirror images -- hence they compute the same
thing, hence they are at mirror-image nodes in the next round, with the same memory and the
same private state. -/
theorem round_preserves_symmetry (w : GraphAgentInstance) (p : GraphAgentProgram)
    (σ : Fin w.n → Fin w.n) (hsym : PortSym w.G σ)
    (τ : Fin p.agents → Fin p.agents) (hτ : ∀ i, τ (τ i) = i)
    (c : Conf w p)
    (hmem : ∀ i, (c (τ i)).1.2 = (c i).1.2)
    (hstate : ∀ i, (c (τ i)).2 = (c i).2)
    (hpos : ∀ i, (c (τ i)).1.1 = σ ((c i).1.1))
    (hsilent : p.Silent) (hvis : w.labelsVisible = false := by rfl) :
    ∀ i,
      (round w p c (τ i)).1.2 = (round w p c i).1.2 ∧
      (round w p c (τ i)).2 = (round w p c i).2 ∧
      (round w p c (τ i)).1.1 = σ ((round w p c i).1.1) := by
  intro i
  have hview : forgetOthers ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)
      = forgetOthers ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i)) := by
    refine forgetOthers_look_eq w.G (fun (_ : Unit) c i => perceiveCount c i) (trivialEnv w)
      (fun j => (c j).1) i (τ i) ?_ ?_ ?_ ?_ ?_ ?_
      (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) ?_
    · rw [hmem i]
    · rw [hpos i]
      exact (hsym.deg _).symm
    · rw [hpos i]
      exact funext fun q => (hsym.rev _ _).symm
    · rw [hmem i]
    · rfl
    · exact (countAt_eq_of_sym τ hτ σ hsym.inv (fun a => (c a).1.1) hpos i).symm
    · simp [hvis]
  have hcomp :
      (algOf w p).compute (c i).2 ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)
        = (algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i)) := by
    have hraw : p.compute w.D (c i).2 ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i) =
        p.compute w.D (c (τ i)).2
          ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i)) := by
      calc p.compute w.D (c i).2 ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)
        = p.compute w.D (c i).2
            (forgetOthers ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)) :=
          hsilent w.D _ _
      _ = p.compute w.D (c (τ i)).2
            (forgetOthers ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))) := by
          rw [hview, hstate i]
      _ = p.compute w.D (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i)) :=
          (hsilent w.D _ _).symm
    have hlabels :
        ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i).own.label =
        ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i)).own.label := by
      change (c i).1.2.label = (c (τ i)).1.2.label
      rw [hmem i]
    simp only [algOf, GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
    rw [hraw, hlabels]
  set act : AgentAct (Fin w.D) :=
    ((algOf w p).compute (c i).2 ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2
    with hact
  have hact' : ((algOf w p).compute (c (τ i)).2
      ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.2 = act := by
    rw [hact]
    exact (congrArg (fun t => t.2.2) hcomp).symm
  have hmove : (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) act
      = σ ((Sys w p).move (trivialEnv w) (fun j => (c j).1) i act) := by
    cases act with
    | stay =>
        have h1 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) .stay = (c (τ i)).1.1 :=
          by simp [Sys, graphAgentSystem, labelledAgentSystem]
        have h2 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) i .stay = (c i).1.1 :=
          by simp [Sys, graphAgentSystem, labelledAgentSystem]
        rw [h1, h2]
        exact hpos i
    | leave q =>
        -- the engine follows `q` only when it is a port of the node; `σ` keeps the degree,
        -- so both agents take the same branch
        have h1 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) (.leave q)
            = if q.val < w.G.degree (c (τ i)).1.1 then w.G.nbr (c (τ i)).1.1 q
              else (c (τ i)).1.1 := rfl
        have h2 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) i (.leave q)
            = if q.val < w.G.degree (c i).1.1 then w.G.nbr (c i).1.1 q else (c i).1.1 := rfl
        rw [h1, h2, hpos i]
        by_cases hq : q.val < w.G.degree (c i).1.1
        · have hq' : q.val < w.G.degree (σ (c i).1.1) := (hsym.deg _).symm ▸ hq
          simp only [hq, hq', ↓reduceIte]
          exact hsym.nbr _ _
        · have hq' : ¬ q.val < w.G.degree (σ (c i).1.1) := (hsym.deg _).symm ▸ hq
          simp only [hq, hq', ↓reduceIte]
          rfl
    | terminate =>
        have h1 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) .terminate
            = (c (τ i)).1.1 :=
          by simp [Sys, graphAgentSystem, labelledAgentSystem]
        have h2 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) i .terminate = (c i).1.1 :=
          by simp [Sys, graphAgentSystem, labelledAgentSystem]
        rw [h1, h2]
        exact hpos i
  have hpos' : (round w p c i).1.1
      = (Sys w p).move (trivialEnv w) (fun j => (c j).1) i
          ((algOf w p).compute (c i).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2 :=
    step_active_position (Sys w p) (algOf w p) Set.univ (trivialEnv w) c (Set.mem_univ i)
  have hposτ : (round w p c (τ i)).1.1
      = (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i)
          ((algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.2 :=
    step_active_position (Sys w p) (algOf w p) Set.univ (trivialEnv w) c
      (Set.mem_univ (τ i))
  have hlight : (round w p c i).1.2
      = ((algOf w p).compute (c i).2
          ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.1 :=
    step_active_light (Sys w p) (algOf w p) Set.univ (trivialEnv w) c (Set.mem_univ i)
  have hlightτ : (round w p c (τ i)).1.2
      = ((algOf w p).compute (c (τ i)).2
          ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.1 :=
    step_active_light (Sys w p) (algOf w p) Set.univ (trivialEnv w) c
      (Set.mem_univ (τ i))
  have hstate' : (round w p c i).2
      = ((algOf w p).compute (c i).2
          ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).1 :=
    step_active (Sys w p) (algOf w p) Set.univ (trivialEnv w) c (Set.mem_univ i)
  have hstateτ : (round w p c (τ i)).2
      = ((algOf w p).compute (c (τ i)).2
          ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).1 :=
    step_active (Sys w p) (algOf w p) Set.univ (trivialEnv w) c (Set.mem_univ (τ i))
  refine ⟨?_, ?_, ?_⟩
  · -- the memory of the two agents is the same
    have h2 : (round w p c (τ i)).1.2
        = ((algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.1 := hlightτ
    have hc : ((algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.1
        = ((algOf w p).compute (c i).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.1 :=
          (congrArg (fun t => t.2.1) hcomp).symm
    have h3 : ((algOf w p).compute (c i).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.1
        = (round w p c i).1.2 := hlight.symm
    exact h2.trans (hc.trans h3)
  · -- the private state of the two agents is the same
    have h2 : (round w p c (τ i)).2
        = ((algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).1 := hstateτ
    have hc : ((algOf w p).compute (c (τ i)).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).1
        = ((algOf w p).compute (c i).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).1 :=
          (congrArg (fun t => t.1) hcomp).symm
    have h3 : ((algOf w p).compute (c i).2
            ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).1
        = (round w p c i).2 := hstate'.symm
    exact h2.trans (hc.trans h3)
  · -- the two agents are at mirror-image nodes
    have h2 : (round w p c (τ i)).1.1
        = (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i)
            ((algOf w p).compute (c (τ i)).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.2 := hposτ
    have h3 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i)
            ((algOf w p).compute (c (τ i)).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) (τ i))).2.2
        = (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) act :=
      congrArg (fun a => (Sys w p).move (trivialEnv w) (fun j => (c j).1) (τ i) a) hact'
    have h4 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) i act
        = (Sys w p).move (trivialEnv w) (fun j => (c j).1) i
            ((algOf w p).compute (c i).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2 :=
      congrArg (fun a => (Sys w p).move (trivialEnv w) (fun j => (c j).1) i a) hact
    have h5 : (Sys w p).move (trivialEnv w) (fun j => (c j).1) i
            ((algOf w p).compute (c i).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2
        = (round w p c i).1.1 := hpos'.symm
    have h6 : σ ((Sys w p).move (trivialEnv w) (fun j => (c j).1) i
            ((algOf w p).compute (c i).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2)
        = σ (round w p c i).1.1 := congrArg (fun a => σ a) h5
    have h7 : σ ((Sys w p).move (trivialEnv w) (fun j => (c j).1) i act)
        = σ ((Sys w p).move (trivialEnv w) (fun j => (c j).1) i
            ((algOf w p).compute (c i).2
              ((Sys w p).look (trivialEnv w) (fun j => (c j).1) i)).2.2) :=
      congrArg (fun a => σ a) h4
    exact h2.trans (h3.trans (hmove.trans (h7.trans h6)))

/-- **The run of a symmetric configuration is symmetric.** -/
theorem run_preserves_symmetry (w : GraphAgentInstance) (p : GraphAgentProgram)
    (σ : Fin w.n → Fin w.n) (hsym : PortSym w.G σ)
    (τ : Fin p.agents → Fin p.agents) (hτ : ∀ i, τ (τ i) = i)
    (c₀ : Conf w p)
    (hmem : ∀ i, (c₀ (τ i)).1.2 = (c₀ i).1.2)
    (hstate : ∀ i, (c₀ (τ i)).2 = (c₀ i).2)
    (hpos : ∀ i, (c₀ (τ i)).1.1 = σ ((c₀ i).1.1))
    (hsilent : p.Silent) (hvis : w.labelsVisible = false := by rfl) :
    ∀ t i,
      (run w p c₀ t (τ i)).1.2 = (run w p c₀ t i).1.2 ∧
      (run w p c₀ t (τ i)).2 = (run w p c₀ t i).2 ∧
      (run w p c₀ t (τ i)).1.1 = σ ((run w p c₀ t i).1.1) := by
  intro t
  induction t with
  | zero =>
      intro i
      exact ⟨hmem i, hstate i, hpos i⟩
  | succ t ih =>
      intro i
      exact round_preserves_symmetry w p σ hsym τ hτ (run w p c₀ t) (fun i => (ih i).1)
        (fun i => (ih i).2.1) (fun i => (ih i).2.2) hsilent hvis i

/-- **The two agents never meet**, when the configuration is symmetric and the symmetry has
no fixed point: they are at mirror-image nodes in every round, and the symmetry moves every
node. -/
theorem run_agents_apart (w : GraphAgentInstance) (p : GraphAgentProgram)
    (σ : Fin w.n → Fin w.n) (hsym : PortSym w.G σ) (hnoFix : ∀ v, σ v ≠ v)
    (τ : Fin p.agents → Fin p.agents) (hτ : ∀ i, τ (τ i) = i)
    (c₀ : Conf w p)
    (hmem : ∀ i, (c₀ (τ i)).1.2 = (c₀ i).1.2)
    (hstate : ∀ i, (c₀ (τ i)).2 = (c₀ i).2)
    (hpos : ∀ i, (c₀ (τ i)).1.1 = σ ((c₀ i).1.1))
    (hsilent : p.Silent) (hvis : w.labelsVisible = false := by rfl) :
    ∀ t i, (run w p c₀ t i).1.1 ≠ (run w p c₀ t (τ i)).1.1 := by
  intro t i hcon
  have h := (run_preserves_symmetry w p σ hsym τ hτ c₀ hmem hstate hpos hsilent hvis t i).2.2
  exact hnoFix _ (hcon.trans h).symm

/-! ## The symmetric instances -/

/-- The port-labelled graph of the **two-node path**: the two nodes are joined by one edge,
and the two ends of the edge are numbered with the port `0`.  The graph is *symmetric*:
the swap of the two nodes is a symmetry of it. -/
def twoNodePortGraph : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := by intro v; simp
  nbr := fun v p => ⟨1 - v.val, by have := v.isLt; omega⟩
  nbr_inj := by
    intro v p q _ _ hpq
    have hpq' : p = q := by fin_cases p <;> fin_cases q <;> rfl
    exact absurd hpq' hpq
  rev := fun v p => 0
  rev_valid := by intro v p _; exact Fin.isLt _
  rev_spec := by
    intro v p _
    fin_cases v <;> decide

/-- The **two-node path**, an instance of the family: two nodes joined by one edge, two
agents, one at each end.  The two-node path is a connected graph (the `arbitrary` topology
of the assembler) *and* a tree (the `tree` topology): it is an instance of the variants
whose topology is not the ring. -/
def twoNodePath : GraphAgentInstance where
  n := 2
  D := 1
  G := twoNodePortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  hgoodCount := by decide
  start := fun i => ⟨i.val, by have := i.isLt; omega⟩
  labels := fun _ => 0
  blackHole := 0
  goodCount := 2
  weights := fun _ => 0
  treasure := 0

/-- The **swap** of the two nodes of the two-node path. -/
def twoNodeSwap (v : Fin 2) : Fin 2 := ⟨1 - v.val, by have := v.isLt; omega⟩

/-- The swap of the two nodes is a symmetry of the two-node path. -/
theorem twoNodePath_sym : PortSym twoNodePath.G twoNodeSwap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> rfl
  · intro v
    rfl
  · intro v p
    apply Fin.ext
    have hv := v.isLt
    simp only [twoNodeSwap, twoNodePortGraph]
    rfl
  · intro v p
    rfl

/-- The port-labelled graph of the **four-ring**: the four nodes are joined in a cycle, and
the two ends of every edge are numbered independently, with the port `0` of a node leading
to its successor and the port `1` to its predecessor.  The graph is *symmetric*: the
half-turn is a symmetry of it. -/
def ring4PortGraph : PortGraph (Fin 4) 2 where
  degree := fun _ => 2
  degree_le := by intro v; simp
  nbr := fun v p =>
    if p.val = 0 then ⟨(v.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    else ⟨(v.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  nbr_inj := by
    intro v p q _ _ hpq
    fin_cases p <;> fin_cases q
    · exact absurd hpq (by decide)
    · fin_cases v <;> decide
    · fin_cases v <;> decide
    · exact absurd hpq (by decide)
  rev := fun v p => ⟨1 - p.val, by have := p.isLt; omega⟩
  rev_valid := by
    intro v p _
    fin_cases p <;> decide
  rev_spec := by
    intro v p _
    fin_cases p <;> fin_cases v <;> decide

/-- The **four-ring**, an instance of the family: four nodes joined in a cycle, two agents,
at two opposite nodes.  It is an instance of the variant whose topology is the ring. -/
def ring4 : GraphAgentInstance where
  n := 4
  D := 2
  G := ring4PortGraph
  H := SimpleGraph.cycleGraph 4
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  hgoodCount := by decide
  start := fun i => ⟨2 * i.val, by have := i.isLt; omega⟩
  labels := fun _ => 0
  blackHole := 0
  goodCount := 2
  weights := fun _ => 0
  treasure := 0

/-- The **half-turn** of the four-ring. -/
def ring4HalfTurn (v : Fin 4) : Fin 4 := ⟨(v.val + 2) % 4, Nat.mod_lt _ (by omega)⟩

/-- The half-turn is a symmetry of the four-ring. -/
theorem ring4_sym : PortSym ring4.G ring4HalfTurn := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> rfl
  · intro v
    rfl
  · intro v p
    apply Fin.ext
    have hv := v.isLt
    have hp := p.isLt
    simp only [ring4HalfTurn, ring4PortGraph]
    fin_cases v <;> fin_cases p <;> decide
  · intro v p
    rfl

/-- The swap of the two nodes of the two-node path moves every node. -/
theorem twoNodeSwap_ne (v : Fin 2) : twoNodeSwap v ≠ v := by
  intro h
  have h' := congrArg Fin.val h
  have hv := v.isLt
  simp only [twoNodeSwap] at h'
  omega

/-- The half-turn of the four-ring moves every node. -/
theorem ring4HalfTurn_ne (v : Fin 4) : ring4HalfTurn v ≠ v := by
  intro h
  have h' := congrArg Fin.val h
  have hv := v.isLt
  have hi : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
  rcases hi with hi | hi | hi | hi
  · have hi' : v = ⟨0, by omega⟩ := by
      apply Fin.ext
      exact hi
    rw [hi'] at h'
    simp only [ring4HalfTurn] at h'
    exact absurd h' (by decide)
  · have hi' : v = ⟨1, by omega⟩ := by
      apply Fin.ext
      exact hi
    rw [hi'] at h'
    simp only [ring4HalfTurn] at h'
    exact absurd h' (by decide)
  · have hi' : v = ⟨2, by omega⟩ := by
      apply Fin.ext
      exact hi
    rw [hi'] at h'
    simp only [ring4HalfTurn] at h'
    exact absurd h' (by decide)
  · have hi' : v = ⟨3, by omega⟩ := by
      apply Fin.ext
      exact hi
    rw [hi'] at h'
    simp only [ring4HalfTurn] at h'
    exact absurd h' (by decide)

/-! ## The two agents of a team of two -/

/-- The **swap** of the two agents of a team of two: the agent `i` is sent to the other
one.  The program of the model is the same for the two agents, so the swap is the only
thing that could tell them apart -- and it does not: the model gives them the same memory. -/
def swapAgents (p : GraphAgentProgram) (hp2 : p.agents = 2) (i : Fin p.agents) : Fin p.agents :=
  ⟨1 - i.val, by have := i.isLt; omega⟩

/-- The swap of the two agents is an involution. -/
theorem swapAgents_involutive (p : GraphAgentProgram) (hp2 : p.agents = 2) :
    ∀ i : Fin p.agents, swapAgents p hp2 (swapAgents p hp2 i) = i := by
  intro i
  apply Fin.ext
  have hv := i.isLt
  simp only [swapAgents]
  omega

/-- The swap of the two agents moves every agent. -/
theorem swapAgents_ne (p : GraphAgentProgram) (hp2 : p.agents = 2) :
    ∀ i : Fin p.agents, swapAgents p hp2 i ≠ i := by
  intro i h
  have hv := i.isLt
  have h' : (swapAgents p hp2 i).val = i.val := Fin.ext_iff.mp h
  simp only [swapAgents] at h'
  omega

/-- The swap of the two agents swaps them: the two agents of a team of two are the only
ones, so two different agents are swapped by it. -/
theorem swapAgents_swap (p : GraphAgentProgram) (hp2 : p.agents = 2) :
    ∀ a b : Fin p.agents, a ≠ b → b = swapAgents p hp2 a := by
  intro a b hab
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := by
    intro h
    exact hab (Fin.ext h)
  simp only [swapAgents]
  omega

/-- **The two agents of the two-node path start at mirror-image nodes.** -/
theorem twoNodePath_start {p : GraphAgentProgram} (hagents : p.agents = twoNodePath.team)
    (hp2 : p.agents = 2) :
    ∀ i : Fin p.agents,
      twoNodePath.start (Fin.cast hagents (swapAgents p hp2 i))
        = twoNodeSwap (twoNodePath.start (Fin.cast hagents i)) := by
  intro i
  have hteam : twoNodePath.team = 2 := rfl
  have hagents2 : p.agents = 2 := hagents.trans hteam
  have hcast : ∀ j : Fin p.agents, (Fin.cast hagents2 j).val = j.val := by
    intro j
    rfl
  change twoNodePath.start (Fin.cast hagents2 (swapAgents p hp2 i))
    = twoNodeSwap (twoNodePath.start (Fin.cast hagents2 i))
  apply Fin.ext
  have hv := i.isLt
  change (Fin.cast hagents2 (swapAgents p hp2 i)).val
    = 1 - (Fin.cast hagents2 i).val
  rw [hcast (swapAgents p hp2 i), hcast i]
  simp only [swapAgents]

/-- **The two agents of the four-ring start at mirror-image nodes.** -/
theorem ring4_start {p : GraphAgentProgram} (hagents : p.agents = ring4.team)
    (hp2 : p.agents = 2) :
    ∀ i : Fin p.agents,
      ring4.start (Fin.cast hagents (swapAgents p hp2 i))
        = ring4HalfTurn (ring4.start (Fin.cast hagents i)) := by
  intro i
  have hteam : ring4.team = 2 := rfl
  have hagents2 : p.agents = 2 := hagents.trans hteam
  have hcast : ∀ j : Fin p.agents, (Fin.cast hagents2 j).val = j.val := by
    intro j
    rfl
  change ring4.start (Fin.cast hagents2 (swapAgents p hp2 i))
    = ring4HalfTurn (ring4.start (Fin.cast hagents2 i))
  apply Fin.ext
  have hv := i.isLt
  change 2 * (Fin.cast hagents2 (swapAgents p hp2 i)).val
    = ((2 * (Fin.cast hagents2 i).val) + 2) % 4
  rw [hcast (swapAgents p hp2 i), hcast i]
  simp only [swapAgents]
  omega

/-! ## The task of the assembler -/

/-- Under synchronous timing, the registers of the synchronous runs are among those of the delayed
runs (the legacy `GraphAgentsDelay.usedRegs_subset`, at the parts of the axes). -/
theorem usedRegs_subset_D (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (htime : axes.timing = .sync) :
    (partsOf axes goal).usedRegs axes w p ⊆ (partsOf axes goal).usedRegsD axes w p := by
  rintro r ⟨h, e, t, i, hT, h0, hok, hf, hm, hr⟩
  have hT' : (timingOf axes.timing).predicate ((partsOf axes goal).schedule e) := hT
  rw [htime] at hT'
  exact ⟨h, e, t, i, Assemble.GraphAgentsDelay.isDelayedFSync_of_FSync hT', h0, hok, hf, hm, hr⟩

/-- **A solver with a delay solves the synchronous task** (the legacy
`GraphAgentsDelay.taskD_task`, at the parts of the axes). -/
theorem taskD_task (axes : GraphAgentAxes) (goal : GraphAgentGoal) (htime : axes.timing = .sync)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (read : GraphAgentExecution a w → Prop)
    (h : (partsOf axes goal).taskD axes a w read) : (partsOf axes goal).graphTask axes a w read := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨h2, ?_⟩, h4, h5, fun h' e hT h0 hok => h6 h' e ?_ h0 hok⟩
  · obtain ⟨B, hB⟩ := h3
    exact ⟨B, fun x ⟨r, hr, hx⟩ =>
      hB ⟨r, usedRegs_subset_D axes goal w a.program htime hr, hx⟩⟩
  · have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'
    exact Assemble.GraphAgentsDelay.isDelayedFSync_of_FSync hT'


/-- The number of agents of the task: the program uses as many agents as the instance has. -/
theorem task_agents {axes : GraphAgentAxes} {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e)) : a.program.agents = w.team :=
  h.1

/-- The program of the task is admissible for the axes. -/
theorem task_admissible {axes : GraphAgentAxes} {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e)) :
    (partsOf axes familyGoal).communication.isNone → a.program.Silent :=
  h.2.1.1

/-- The instance of the task has two agents: the goal of the family is the meeting of two
agents. -/
theorem task_two {axes : GraphAgentAxes} {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e)) : w.team = 2 :=
  h.2.2.2.1 rfl

/-- The goal of the task is met in every admissible execution. -/
theorem task_goal {axes : GraphAgentAxes} {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e))
    (hagents : a.program.agents = w.team)
    (e : GraphAgentExecution a w)
    (hfs : (partsOf axes familyGoal).timing.predicate e.sched)
    (hinit : e.conf 0 = (partsOf axes familyGoal).initialConf w a.program hagents)
    (hok : (partsOf axes familyGoal).execOk axes w hagents e) :
    (partsOf axes familyGoal).read a w e :=
  h.2.2.2.2 hagents e hfs hinit hok

/-! ## The impossibility -/

/-- **The program of an admissible agent is silent**: it does not read the memories of the
co-located agents, and it is the same program for every agent.  This is where the `ids`
axis of the assembler bites: the label of an agent is never read, so the two agents of a
rendezvous instance cannot be told apart. -/
theorem silent_of_admissible (axes : GraphAgentAxes) (p : GraphAgentProgram)
    (h : axes.communication = .none → p.Silent) (hc : axes.communication = .none) : p.Silent :=
  h hc

/-- The fully synchronous execution of the program `p` is admissible for the timing of the
axes: the timing axis is either `sync` (the schedule is fully synchronous) or `async`
(the schedule is **fair** -- every agent is activated in infinitely many rounds -- and
the execution is the trace of a fair asynchronous execution, which is what the
*shared ASYNC bridge* gives). -/
theorem execUnder_fsync (axes : GraphAgentAxes) (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : Conf w p) :
    Common.ExecUnder ((partsOf axes familyGoal).timing.predicate) (fsyncExec w p c₀) := by
  show Common.ExecUnder ((timingOf axes.timing).predicate) (fsyncExec w p c₀)
  cases axes.timing with
  | sync => exact fun t => rfl
  | async => exact fun a t => ⟨t, le_rfl, Set.mem_univ _⟩

/-- **No algorithm makes the two agents meet on the symmetric instance.**  The two agents
cannot be told apart, the instance cannot be told apart, and so the two agents never meet:
the goal of the variant is not met in the symmetric instance, and no algorithm meets it in
every instance. -/
theorem no_meeting_on_symmetric (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm) (hagents : a.program.agents = w.team) (hp2 : a.program.agents = 2)
    (hwk : w.team = 2)
    (σ : Fin w.n → Fin w.n) (hsym : PortSym w.G σ) (hnoFix : ∀ v, σ v ≠ v)
    (τ : Fin a.program.agents → Fin a.program.agents) (hτ : ∀ i, τ (τ i) = i)
    (hτswap : ∀ x y : Fin a.program.agents, x ≠ y → y = τ x)
    (hstart : ∀ i : Fin a.program.agents,
      w.start (Fin.cast hagents (τ i)) = σ (w.start (Fin.cast hagents i)))
    (hlabel : ∀ i : Fin a.program.agents,
      ((partsOf axes familyGoal).initialConf w a.program hagents (τ i)).1.2
        = ((partsOf axes familyGoal).initialConf w a.program hagents i).1.2)
    (hweak : axes.faults ≠ .weakByzantine)
    (hsilent : a.program.Silent) (hvis : w.labelsVisible = false := by rfl) :
    ¬ (∀ (h : a.program.agents = w.team)
        (e : GraphAgentExecution a w),
        (partsOf axes familyGoal).timing.predicate e.sched →
        e.conf 0 = (partsOf axes familyGoal).initialConf w a.program h →
        (partsOf axes familyGoal).execOk axes w h e →
        (partsOf axes familyGoal).read a w e) := by
  intro hgoal
  set c₀ : Conf w a.program :=
    (partsOf axes familyGoal).initialConf w a.program hagents with hc₀
  set e : Common.Execution (graphAgentSystem w a.program) (a.program.toAlgorithm w) :=
    fsyncExec w a.program c₀ with he
  have hread : (partsOf axes familyGoal).read a w e.toRelaxed := by
    refine hgoal hagents e.toRelaxed ?_ ?_ ?_
    · exact execUnder_fsync axes w a.program c₀
    · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · -- the faults: the execution is fault-free; the program is silent, so it also follows
        -- the step of the global view (hub task 362)
        show cond (communicationOf axes.communication).glob
          ((faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible hagents
            e.toRelaxed)
          ((faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible hagents e.toRelaxed)
        cases hc : (communicationOf axes.communication).glob
        · show (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible hagents
            e.toRelaxed
          cases hfaults : axes.faults with
          | none =>
              exact Common.Execution.noFaults e
          | crash =>
              obtain ⟨d, hdcrashed, hAtMost⟩ := e.noFaults.noCrash
              refine ⟨d, hAtMost, ?_⟩
              intro i hi
              rw [hdcrashed] at hi
              exact absurd hi (by simp)
          | weakByzantine =>
              -- the weakly Byzantine faults ask that the labels be constant in time, which
              -- the model does not give to a correct agent; no variant of the family uses
              -- them
              exact absurd hfaults hweak
          | strongByzantine =>
              obtain ⟨d, hdcrashed, hAtMost⟩ := e.noFaults.noCrash
              refine ⟨d.crashed, hAtMost, ?_, ?_, ?_⟩
              · intro t i hi
                exact d.correct t i hi
              · intro i hi
                rw [hdcrashed] at hi
                exact absurd hi (by simp)
              · intro t i hi
                rw [hdcrashed] at hi
                exact absurd hi (by simp)
        · show (faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible hagents
            e.toRelaxed
          have hnf' : Common.NoFaults (e.toRelaxed.viewAs true) :=
            (noFaults_viewAs_of_silent hsilent true _).2 (Common.Execution.noFaults e)
          cases hfaults : axes.faults with
          | none => exact hnf'
          | crash =>
              exact ⟨⟨∅, fun _ => 0, fun t i _ => hnf' t i, fun i hi => absurd hi (Set.notMem_empty i)⟩,
                ⟨Set.finite_empty, by simp⟩, fun i hi => absurd hi (Set.notMem_empty i)⟩
          | weakByzantine => exact absurd hfaults hweak
          | strongByzantine =>
              exact ⟨∅, ⟨Set.finite_empty, by simp⟩, fun t i _ => hnf' t i,
                fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩
      · -- the whiteboards are empty
        intro _
        intro t v
        rfl
      · -- the simultaneous start
        intro _
        rfl
      · -- the black hole: the family is not `black-hole-search`
        intro h
        exact absurd h (show ¬ (goalOf familyGoal).isBlackHole by decide)
  have hread' : ∃ t x y, x ≠ y ∧ (e.conf t x).1.1 = (e.conf t y).1.1 := hread
  rcases hread' with ⟨t, x, y, hxy, hpos⟩
  have hba : y = τ x := hτswap x y hxy
  have hpos' : (run w a.program c₀ t x).1.1 = (run w a.program c₀ t y).1.1 := hpos
  rw [hba] at hpos'
  exact run_agents_apart w a.program σ hsym hnoFix τ hτ c₀
    (fun i => by
      show ((partsOf axes familyGoal).initialConf w a.program hagents (τ i)).1.2
        = ((partsOf axes familyGoal).initialConf w a.program hagents i).1.2
      exact hlabel i)
    (fun i => rfl) (fun i => by
      show w.start (Fin.cast hagents (τ i)) = σ (w.start (Fin.cast hagents i))
      exact hstart i)
    hsilent (hvis := hvis) t x hpos'

/-- **No algorithm of the model of a variant meets the goal in every instance.** -/
theorem no_meeting_on_task (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (a : GraphAgentAlgorithm)
    (htask : (partsOf axes familyGoal).graphTask axes a w
      (fun e => (partsOf axes familyGoal).read a w e))
    (hp2 : a.program.agents = 2)
    (σ : Fin w.n → Fin w.n) (hsym : PortSym w.G σ) (hnoFix : ∀ v, σ v ≠ v)
    (hstart : ∀ i : Fin a.program.agents,
      w.start (Fin.cast (task_agents htask) (swapAgents a.program hp2 i))
        = σ (w.start (Fin.cast (task_agents htask) i)))
    (hlabel : ∀ i : Fin a.program.agents,
      ((partsOf axes familyGoal).initialConf w a.program (task_agents htask)
          (swapAgents a.program hp2 i)).1.2
        = ((partsOf axes familyGoal).initialConf w a.program (task_agents htask) i).1.2)
    (hweak : axes.faults ≠ .weakByzantine)
    (hsilent : a.program.Silent) (hvis : w.labelsVisible = false := by rfl) :
    ¬ (∀ (h : a.program.agents = w.team)
        (e : GraphAgentExecution a w),
        (partsOf axes familyGoal).timing.predicate e.sched →
        e.conf 0 = (partsOf axes familyGoal).initialConf w a.program h →
        (partsOf axes familyGoal).execOk axes w h e →
        (partsOf axes familyGoal).read a w e) := by
  intro hall
  have hnot := no_meeting_on_symmetric axes w a (task_agents htask) hp2 (task_two htask) σ
    hsym hnoFix (swapAgents a.program hp2) (swapAgents_involutive a.program hp2)
    (swapAgents_swap a.program hp2) hstart hlabel hweak hsilent hvis
  exact hnot hall

/-- **No algorithm of the model of the variant "anonymous" makes the two agents meet in every
instance.**  The two agents cannot be told apart (the `ids` axis of the assembler is a
constraint on the instance, and the label of an agent is never read by the program), and
the instance `twoNodePath` cannot be told apart either: the two agents start at mirror-image
nodes of a symmetric port-labelled graph, and they stay there. -/
theorem no_algorithm_meets_anonymous (alg : model_anonymous.Algo) :
    ¬ model_anonymous.Solves alg twoNodePath := by
  intro h
  obtain ⟨a, ha⟩ := alg
  have htask : (partsOf axes_anonymous familyGoal).graphTask axes_anonymous a twoNodePath
      (fun e => (partsOf axes_anonymous familyGoal).read a twoNodePath e) :=
    taskD_task _ _ rfl a twoNodePath _ h
  have hagents := htask.1
  have hadm := htask.2.1
  have hp2 : a.program.agents = 2 := by
    rw [hagents]
    rfl
  have hsilent : a.program.Silent :=
    silent_of_admissible axes_anonymous a.program hadm.1 (by rfl)
  have hstart : ∀ i : Fin a.program.agents,
      twoNodePath.start (Fin.cast hagents (swapAgents a.program hp2 i))
        = twoNodeSwap (twoNodePath.start (Fin.cast hagents i)) := twoNodePath_start hagents hp2
  exact no_meeting_on_task axes_anonymous twoNodePath a htask hp2 twoNodeSwap twoNodePath_sym
    (by exact twoNodeSwap_ne) hstart (by intro i; rfl) (by decide) hsilent rfl
    (fun hh e hfs hinit hok' => task_goal htask hagents e hfs hinit hok')

/-- **No algorithm of the model of the variant "anonymous_trees_simultaneous" makes the two agents meet in every
instance.**  The two agents cannot be told apart (the `ids` axis of the assembler is a
constraint on the instance, and the label of an agent is never read by the program), and
the instance `twoNodePath` cannot be told apart either: the two agents start at mirror-image
nodes of a symmetric port-labelled graph, and they stay there. -/
theorem no_algorithm_meets_anonymous_trees_simultaneous (alg : model_anonymous_trees_simultaneous.Algo) :
    ¬ model_anonymous_trees_simultaneous.Solves alg twoNodePath := by
  intro h
  obtain ⟨a, ha⟩ := alg
  have htask : (partsOf axes_anonymous_trees_simultaneous familyGoal).graphTask axes_anonymous_trees_simultaneous a twoNodePath
      (fun e => (partsOf axes_anonymous_trees_simultaneous familyGoal).read a twoNodePath e) := h
  have hagents := htask.1
  have hadm := htask.2.1
  have hp2 : a.program.agents = 2 := by
    rw [hagents]
    rfl
  have hsilent : a.program.Silent :=
    silent_of_admissible axes_anonymous_trees_simultaneous a.program hadm.1 (by rfl)
  have hstart : ∀ i : Fin a.program.agents,
      twoNodePath.start (Fin.cast hagents (swapAgents a.program hp2 i))
        = twoNodeSwap (twoNodePath.start (Fin.cast hagents i)) := twoNodePath_start hagents hp2
  exact no_meeting_on_task axes_anonymous_trees_simultaneous twoNodePath a htask hp2 twoNodeSwap twoNodePath_sym
    (by exact twoNodeSwap_ne) hstart (by intro i; rfl) (by decide) hsilent rfl
    (fun hh e hfs hinit hok' => task_goal htask hagents e hfs hinit hok')


/-! ## The shape refutations, withdrawn (S11)

Before S11 this file proved that no algorithm meets the goal in every instance it admits
(`no_algorithm_meets_every_instance`) and hence that the claims of the anonymous variants
are false in the model (`model_anonymous_no_claim`,
`model_anonymous_trees_simultaneous_no_claim`, `model_async_anonymous_no_claim`).  The
argument used, for an algorithm whose team is not two, an instance of its team that the
goal of the family (which demands a team of two) can never meet -- a refutation from the
shape of the model, not a result -- and it relied on the old `admits`, which did not ask
for a well-formed instance.  S11 changed `admits`, and the theorems are withdrawn; the rows
stay `STATED ONLY`.  What remains is the content: the symmetric two-node path defeats every
algorithm of the team of two in the node-only anonymous variants (`no_algorithm_meets_anonymous`,
`no_algorithm_meets_anonymous_trees_simultaneous`). -/

/-! ## The obligations of the family, one by one

The generated obligations of `MobilityMatters.Formalization.Claims` are *claims*: some
algorithm meets the goal in every instance it admits, with the bounds the survey records.
No claim and no `Ω`-bound of the family is discharged over the generated models: the
former shape refutations and vacuous discharges were withdrawn (see above), and the
discharge of [Dessmark2006Deterministic] is in the paper's model, below.

**Fidelity.** For the two asynchronous variants a meeting at a node or a swap in one
round counts. The swap represents a crossing inside an edge ([Pelc2019Survey], §2).
-/

/-! ## The paper's model: [Dessmark2006Deterministic] on the two-node graph

The paper file `MobilityMatters/Papers/Dessmark2006Deterministic.lean` proves, in the paper's
own model (`MobilityMatters/Papers/RendezvousModel.lean`, §1.1 of the paper), Theorem 2.1
(Procedure Extend-Labels meets on `K₂` within `2⌊log l⌋ + 6` steps, arbitrary startup), the
`Ω(log l)` part of Theorem 2.3 (on `K₂`, simultaneous startup) and the `Ω(n)` part of
Proposition 3.1 (oriented ring, arbitrary startup).  This section reads them as obligations.

**The model `paperK2Model`.**  Instances: the admissible instances of the paper on `K₂`
(connected, two distinct labels larger than `1`; the start nodes, the labels and the startup
times are the adversary's -- they *are* the instance).  Algorithms: the paper's programs
(`RendezvousModel.Algo`), with the memory type `ℕ × ℕ` of Extend-Labels (the `Model`
interface needs one type of algorithms; for a `Claim`, which asks for *one* algorithm, a
restriction of the algorithms only makes the discharge harder).  Goal: rendezvous at a node
(`RendezvousModel.Meets`), crossings on the edge not counted, as in the paper.  Time: the
number of steps from the startup of the later agent until rendezvous (`k2Cost`).

**Status word.**  `PROVED (SUB-FAMILY: K₂)`: the generated obligation is discharged, not
vacuously, in a model whose instances are only the trees with two nodes.  It is weaker than
`PROVED`.  On `K₂`, the paper's Theorem 2.2 (trees, `O(n + log l)`) *is* Theorem 2.1: the
tree is its own central edge.

**Why not the generated model `model_labelled_trees`.**  (1) *Start policy*: not the
obstacle -- the assembled model starts the agents where the instance says, the adversary's
choice, as in the paper (`initialConf_is_the_instance_start`, S5).  (2)
*Startup*: the assembled engine starts every agent in the configuration of round `0` and
models a delay by the scheduler (`execDelay`); the paper's agents "are created at their
startup time and not waiting in the node before it", so a visit of a dormant agent's node is
not a meeting; a lemma turning a `RendezvousModel` instance into an engine execution with this
semantics does not exist.  (3) *Perception*: the engine's view carries the number of agents
at the node and the lights (labels) of co-located agents; the paper's agent perceives only the
degree and the port of entry until rendezvous (`solo`); the simulation of a solo run by the
engine is not formalised.  (4) The topology axis `tree` admits every finite tree, while the
paper file formalises only `K₂` (Theorem 2.2's tree exploration and central node/edge are
NOT STATED there). -/

section PaperK2

open MobilityMatters.Papers

/-- The **cost** of a run in the paper's model: the number of steps from the startup of the
later agent until rendezvous (`0` if the agents never meet). -/
noncomputable def k2Cost {Mem : Type} (A : RendezvousModel.Algo Mem)
    (I : RendezvousModel.Instance (ZMod 2) 1) : ℕ := by
  classical
  exact if h : RendezvousModel.Meets A I then Nat.find h else 0

/-- **The model of the variant "Labelled agents in trees" on the sub-family `K₂`**, built on
the paper's model (see the section header). -/
noncomputable def paperK2Model (asm : Assumptions) : Model where
  assumptions := asm
  World := {I : RendezvousModel.Instance (ZMod 2) 1 //
    I.G = RendezvousModel.k2 ∧ RendezvousModel.Admissible I}
  Algo := RendezvousModel.Algo (ℕ × ℕ)
  goal alg w := RendezvousModel.Meets alg w.1
  Solves alg w := RendezvousModel.Meets alg w.1
  team _ := 2
  size _ := 2
  edges _ := 1
  degree _ := 1
  agents _ := 2
  colours _ := 1
  bits _ _ := 0
  time alg w := k2Cost alg w.1
  -- the **smaller label** `l` of the paper (§1.1), the `λ` of the survey's bounds (10 Nov 2026:
  -- the generated rows of the labelled variants read it since then)
  minLabel w := min (w.1.label 0) (w.1.label 1)

/-- **The cost of Extend-Labels on `K₂`** is at most `2⌊log₂ l⌋ + 6`, `l` the smaller label,
on every instance of the model (Theorem 2.1 of [Dessmark2006Deterministic]). -/
theorem paperK2Model_extendLabels_time (asm : Assumptions) (w : (paperK2Model asm).World) :
    (paperK2Model asm).time Dessmark2006Deterministic.extendLabels w ≤
      2 * Nat.log 2 (min (w.1.label 0) (w.1.label 1)) + 6 := by
  classical
  obtain ⟨hG, _, hne, h0, h1⟩ := w.2
  obtain ⟨t, ht, hm⟩ := Dessmark2006Deterministic.theorem2_1 w.1 hG hne (by omega) (by omega)
  show k2Cost _ w.1 ≤ _
  unfold k2Cost
  split_ifs with h
  · exact le_trans (Nat.find_min' h hm) ht
  · exact absurd ⟨t, hm⟩ h

/-- The program that never moves. -/
def idleK2 : RendezvousModel.Algo (ℕ × ℕ) where
  init _ _ := (0, 0)
  act _ := none
  update m _ _ := m

/-- The solo run of the program `idleK2` (which never moves) never leaves its start node: for every graph `G`, label `L`, start node `v` and step count `k`, the position after `k` steps of `RendezvousModel.solo` is `v`. -/
theorem idleK2_solo {V : Type} {D : ℕ} (G : Graphs.AgentsRound.PortGraph V D) (L : ℕ) (v : V)
    (k : ℕ) : (RendezvousModel.solo idleK2 G L v k).1 = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (RendezvousModel.soloStep idleK2 G (RendezvousModel.solo idleK2 G L v k)).1 = v
    simp only [RendezvousModel.soloStep, idleK2]
    exact ih

/-- **The goal of `paperK2Model` is not trivial**: the program that never moves does not meet
on the instance with the agents at the two ends of `K₂`. -/
theorem paperK2Model_goal_not_trivial (asm : Assumptions) :
    ∃ alg w, ¬ (paperK2Model asm).Solves alg w := by
  refine ⟨idleK2, ⟨Dessmark2006Deterministic.k2Sim 2 3, rfl,
    (Dessmark2006Deterministic.k2Sim_admissible (by decide) (by decide) (by decide)).1⟩, ?_⟩
  rintro ⟨t, ht⟩
  unfold RendezvousModel.MeetsAt RendezvousModel.posAt at ht
  rw [idleK2_solo, idleK2_solo] at ht
  exact absurd ht (by decide)

/-- **The survey's result [Dessmark2006Deterministic] for the variant "Labelled agents in
trees" (Theorem 2.2, `O(n + log λ)`) — PROVED on the sub-family `K₂`, with its time bound.**

The obligation is the generated row, which since 10 Nov 2026 states the time bound
`O(n + log λ)`, `log λ` the length `⌊log₂ λ⌋ + 1` of the smaller label (`minLabel` of
`paperK2Model` is the paper's `l`), read in `paperK2Model`: Procedure Extend-Labels meets on
every admissible instance on `K₂`, whatever the start nodes, the labels and the startup times
the adversary chooses (Theorem 2.1 of the paper), within `2⌊log₂ l⌋ + 6` steps of the startup
of the later agent (`paperK2Model_extendLabels_time`), which is at most
`6 · (n + ⌊log₂ l⌋ + 1) + 6` with `n = 2`.  The goal is not trivial
(`paperK2Model_goal_not_trivial`). -/
theorem labelled_trees_dessmark_k2 :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_trees_0
      (paperK2Model Claims.rendezvous.assumptions_labelled_trees) rfl := by
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_
  refine ⟨Dessmark2006Deterministic.extendLabels, trivial, trivial, trivial,
    ⟨⟨6, fun w => ?_⟩, fun _ _ => trivial⟩,
    ⟨⟨Dessmark2006Deterministic.k2Sim 2 3, rfl,
      (Dessmark2006Deterministic.k2Sim_admissible (by decide) (by decide) (by decide)).1⟩,
      trivial⟩, fun w _ => ?_⟩
  · have h := paperK2Model_extendLabels_time Claims.rendezvous.assumptions_labelled_trees w
    show k2Cost _ w.1 ≤ 6 * (2 + (Nat.log2 (min (w.1.label 0) (w.1.label 1)) + 1)) + 6
    change k2Cost _ w.1 ≤ 2 * Nat.log 2 (min (w.1.label 0) (w.1.label 1)) + 6 at h
    rw [Nat.log2_eq_log_two]
    omega
  · obtain ⟨hG, _, hne, h0, h1⟩ := w.2
    obtain ⟨t, -, ht⟩ := Dessmark2006Deterministic.theorem2_1 w.1 hG hne (by omega) (by omega)
    exact ⟨t, ht⟩

/-- **The survey's lower bound `Ω(log λ)`** of the variant "Labelled agents, arbitrary finite
graphs" ([Dessmark2006Deterministic] Theorem 2.3: "the two-node graph, agents at both ends,
simultaneous start"), the generated row `obligation_lb_Dessmark2006Deterministic_labelled_3`
(stated since 10 Nov 2026, with the growth clause, `log λ` the length `⌊log₂ λ⌋ + 1` of the
smaller label) — **PROVED on the sub-family `K₂`, in the paper's model**: for every program
that meets on every admissible instance on `K₂`, and every `N`, the instance of
`theorem2_3_log_cost` with `⌊log₂ λ⌋ = N + 1` (two labels of the same length whose move/stay
sequences agree for `N` steps, simultaneous start) has `N ≤ ⌊log₂ λ⌋ + 1` and a cost of at
least `N + 1`, so `⌊log₂ λ⌋ + 1 ≤ 2 · cost + 2`.  Not vacuous:
`lb_log_label_labelled_k2_solver` (Extend-Labels meets on every instance). -/
theorem lb_log_label_labelled_k2 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_3
      (paperK2Model Claims.rendezvous.assumptions_labelled) rfl := by
  intro alg hsol
  refine ⟨2, by norm_num, fun N => ?_⟩
  obtain ⟨I, hG, hadm, -, hlog, hno⟩ :=
    Dessmark2006Deterministic.theorem2_3_log_cost alg (N + 1) (by omega)
  have hm : RendezvousModel.Meets alg I := hsol ⟨I, hG, hadm⟩ trivial trivial
  have hge : N + 1 ≤ k2Cost alg I := by
    classical
    unfold k2Cost
    rw [dite_eq_left hm]
    by_contra hlt
    exact hno ⟨Nat.find hm, by omega, Nat.find_spec hm⟩
  refine ⟨⟨I, hG, hadm⟩, trivial, trivial, ?_, Or.inr ?_⟩
  · show N ≤ Nat.log2 (min (I.label 0) (I.label 1)) + 1
    rw [Nat.log2_eq_log_two, hlog]
    omega
  · show Nat.log2 (min (I.label 0) (I.label 1)) + 1 ≤ 2 * k2Cost alg I + 2
    rw [Nat.log2_eq_log_two, hlog]
    omega

/-- **Non-vacuity of `lb_log_label_labelled_k2`**: Procedure Extend-Labels admits an instance
of `paperK2Model` and meets on every one (Theorem 2.1 of [Dessmark2006Deterministic]). -/
theorem lb_log_label_labelled_k2_solver :
    ∃ alg : (paperK2Model Claims.rendezvous.assumptions_labelled).Algo,
      (∃ w, (paperK2Model Claims.rendezvous.assumptions_labelled).admits alg w) ∧
      ∀ w, (paperK2Model Claims.rendezvous.assumptions_labelled).admits alg w →
        (paperK2Model Claims.rendezvous.assumptions_labelled).Solves alg w := by
  refine ⟨Dessmark2006Deterministic.extendLabels,
    ⟨⟨Dessmark2006Deterministic.k2Sim 2 3, rfl,
      (Dessmark2006Deterministic.k2Sim_admissible (by decide) (by decide) (by decide)).1⟩,
      trivial⟩, fun w _ => ?_⟩
  obtain ⟨hG, _, hne, h0, h1⟩ := w.2
  obtain ⟨t, -, ht⟩ := Dessmark2006Deterministic.theorem2_1 w.1 hG hne (by omega) (by omega)
  exact ⟨t, ht⟩

/-- **The survey's lower bound `Ω(log λ)`** of the variants "Labelled agents, arbitrary finite
graphs" and "Labelled agents in trees" ([Dessmark2006Deterministic], Theorem 2.3, "the two-node
graph, agents at both ends, simultaneous start"), which the generator recorded as text only
until 10 Nov 2026 (the generated row of `labelled` is discharged on `K₂` by
`lb_log_label_labelled_k2`): **in the paper's model**, for
every program (any memory type) and every `m ≥ 1` there is an admissible instance on `K₂`,
with simultaneous startup and smaller label `l` with `⌊log₂ l⌋ = m`, whose cost is at least
`m`.  The paper's theorem, re-exported.  Not vacuous: Extend-Labels meets within `2m + 6`
steps on every such instance (`Dessmark2006Deterministic.k2_optimal_cost`). -/
theorem lb_log_label_k2 (m : ℕ) (hm : 1 ≤ m) {Mem : Type} (A : RendezvousModel.Algo Mem) :
    ∃ I : RendezvousModel.Instance (ZMod 2) 1, I.G = RendezvousModel.k2 ∧
      RendezvousModel.Admissible I ∧ I.Simultaneous ∧
      Nat.log 2 (min (I.label 0) (I.label 1)) = m ∧ ¬ RendezvousModel.MeetsWithin A I (m - 1) :=
  Dessmark2006Deterministic.theorem2_3_log_cost A m hm

/-- **Proposition 3.1 of [Dessmark2006Deterministic], the `Ω(n)` part** (oriented ring,
arbitrary startup), which no variant of the survey records as an obligation (the ring variant
of the survey has simultaneous startup, and the `Ω(n²)` bound of the variant "Labelled agents"
is Theorem 4.4, not formalised): **in the paper's model**, every program has, for every two
distinct labels larger than `1`, an admissible instance on the oriented `n`-ring whose cost
exceeds every `c` with `4c + 2 < ⌊n/2⌋`.  The paper's theorem, re-exported. -/
theorem lb_linear_ring_delay {Mem : Type} (A : RendezvousModel.Algo Mem) (n : ℕ) (hn : 3 ≤ n)
    (L₁ L₂ : ℕ) (hne : L₁ ≠ L₂) (h1 : 1 < L₁) (h2 : 1 < L₂) :
    ∃ I : RendezvousModel.Instance (ZMod n) 2, I.G = RendezvousModel.ring n hn ∧
      RendezvousModel.Admissible I ∧
      ((I.label 0 = L₁ ∧ I.label 1 = L₂) ∨ (I.label 0 = L₂ ∧ I.label 1 = L₁)) ∧
      ∀ c, 4 * c + 2 < n / 2 → ¬ RendezvousModel.MeetsWithin A I c :=
  Dessmark2006Deterministic.prop3_1_linear_cost A n hn L₁ L₂ hne h1 h2

end PaperK2

end MobilityMatters.Survey.Rendezvous.Proofs
