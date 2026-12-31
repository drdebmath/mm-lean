module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Indistinguishability of runs on graphs that agree where the agents look (hub task #1180, piece P4a)

Contract #1180 (approved 7 Dec 2026), ruling (c): the run of a program on two trees that agree on the
explored part `T(L(≤ t+1))` is the same up to the end of phase `t`. This leaf module states it for the
labelled Look-Compute-Move system of the engine (`Graphs/AgentsRound.lean`, `labelledAgentSystemG`,
either view `glob`), with the co-located agent count as the perception (the one `graphAgentSystemG`
uses): a node map `f`, injective, that commutes with the ports, arrival ports, degrees, node labels
and whiteboards at every node where an agent is activated, carries a run prefix on the first graph to
the run prefix on the second with the same schedule. No engine file is edited.

| Lean | content | status |
|---|---|---|
| `NodeAgrees` | `f` agrees at the node `v` (degree, arrival ports, neighbours, node label) | definition |
| `mapConf` | a configuration carried by `f` | definition |
| `graphAgentSystemG_eq_coCount` | the engine's system is the labelled system with `coCount` | PROVED |
| `look_transport` | one Look is the same on both graphs | PROVED |
| `prefix_transport` | the run prefix is carried by `f` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RunTransport

open MobilityMatters.Common
open MobilityMatters.Graphs.AgentsRound

/-- The node map `f` **agrees at the node `v`**: same number of ports, same arrival ports, the port
`p` of `f v` leads to `f` of the neighbour through `p` of `v`, and the same node label. -/
def NodeAgrees {V₁ V₂ : Type*} {D : ℕ} (G₁ : PortGraph V₁ D) (G₂ : PortGraph V₂ D)
    (lab₁ : V₁ → Option ℕ) (lab₂ : V₂ → Option ℕ) (f : V₁ → V₂) (v : V₁) : Prop :=
  G₂.degree (f v) = G₁.degree v ∧ G₂.rev (f v) = G₁.rev v ∧
    (∀ p, G₂.nbr (f v) p = f (G₁.nbr v p)) ∧ lab₂ (f v) = lab₁ v

/-- A configuration of positions, lights and states carried by the node map `f`. -/
def mapConf {V₁ V₂ ι Lt S : Type*} (f : V₁ → V₂) (c : ι → (V₁ × Lt) × S) : ι → (V₂ × Lt) × S :=
  fun i => ((f (c i).1.1, (c i).1.2), (c i).2)

/-- The co-located count, the perception of `graphAgentSystemG`. -/
noncomputable def coCount {V ι Lt : Type*} [Fintype ι] (_ : Unit) (c : ι → V × Lt) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun a => (c a).1 = (c i).1).card

/-- **One Look is the same on both graphs** when `f` is injective and agrees at the node of the
agent, and the whiteboards agree there. -/
theorem look_transport {V₁ V₂ : Type*} {D : ℕ} {ι M W L : Type*} {R : Type} [Fintype ι]
    (glob : Bool) (G₁ : PortGraph V₁ D) (G₂ : PortGraph V₂ D)
    (lab₁ : V₁ → Option ℕ) (lab₂ : V₂ → Option ℕ) (f : V₁ → V₂) (hf : Function.Injective f)
    (env₁ : AgentEnv V₁ W Unit) (env₂ : AgentEnv V₂ W Unit)
    (c : ι → V₁ × AgentLight M (Fin D) L R) (i : ι)
    (hv : NodeAgrees G₁ G₂ lab₁ lab₂ f (c i).1)
    (hb : env₂.board (f (c i).1) = env₁.board (c i).1) :
    (labelledAgentSystemG (W := W) G₂ coCount lab₂ glob).look env₂ (fun j => (f (c j).1, (c j).2)) i =
      (labelledAgentSystemG (W := W) G₁ coCount lab₁ glob).look env₁ c i := by
  obtain ⟨hdeg, hrev, -, hlab⟩ := hv
  have hext : env₂.extra = env₁.extra := Subsingleton.elim _ _
  have hcount : coCount env₂.extra (fun j => (f (c j).1, (c j).2)) i = coCount env₁.extra c i := by
    rw [hext]
    unfold coCount
    congr 1
    ext a
    simp [hf.eq_iff]
  cases glob <;>
    (simp only [labelledAgentSystemG, cond, hdeg, hrev, hlab, hb, hcount]
     try (congr 1; funext a; by_cases h : (c a).1 = (c i).1 <;> simp [h, hf.eq_iff]))

/-- **The run prefix is carried by `f`** (ruling (c) of contract #1180): two runs of the same program
(same initial state and light, same Compute) on `G₁` and `G₂`, with the same schedule before round `T`,
both following the engine's step, the second starting at `f` of the first; if `f` is injective and, in
every round before `T`, agrees at the node of every activated agent, with equal whiteboards there,
then in every round up to `T` the second run is `f` of the first. -/
theorem prefix_transport {V₁ V₂ : Type*} {D : ℕ} {ι M W L S : Type*} {R : Type} [Fintype ι]
    (glob : Bool) (G₁ : PortGraph V₁ D) (G₂ : PortGraph V₂ D)
    (lab₁ : V₁ → Option ℕ) (lab₂ : V₂ → Option ℕ)
    (alg₁ : Algorithm (labelledAgentSystemG (ι := ι) (W := W) (M := M) (L := L) (R := R) G₁ coCount lab₁ glob) S)
    (alg₂ : Algorithm (labelledAgentSystemG (ι := ι) (W := W) (M := M) (L := L) (R := R) G₂ coCount lab₂ glob) S)
    (hcomp : ∀ s v, alg₂.compute s v = alg₁.compute s v)
    (e₁ : RelaxedExecution _ alg₁) (e₂ : RelaxedExecution _ alg₂)
    (f : V₁ → V₂) (hf : Function.Injective f) (T : ℕ)
    (hsched : ∀ t < T, e₂.sched t = e₁.sched t)
    (h₁ : ∀ t < T, ∀ i, e₁.FollowsStep t i) (h₂ : ∀ t < T, ∀ i, e₂.FollowsStep t i)
    (h0 : e₂.conf 0 = mapConf f (e₁.conf 0))
    (hagree : ∀ t < T, ∀ i ∈ e₁.sched t,
      NodeAgrees G₁ G₂ lab₁ lab₂ f (e₁.conf t i).1.1 ∧
        (e₂.adv t).board (f (e₁.conf t i).1.1) = (e₁.adv t).board (e₁.conf t i).1.1) :
    ∀ t ≤ T, e₂.conf t = mapConf f (e₁.conf t) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    have htT : t < T := ht
    have ih' := ih (Nat.le_of_lt htT)
    funext i
    have e2 := h₂ t htT i
    have e1 := h₁ t htT i
    unfold RelaxedExecution.FollowsStep at e1 e2
    simp only [mapConf]
    rw [e2, e1, ih', hsched t htT]
    by_cases hi : i ∈ e₁.sched t
    · obtain ⟨hv, hb⟩ := hagree t htT i hi
      have hlook := look_transport glob G₁ G₂ lab₁ lab₂ f hf (e₁.adv t) (e₂.adv t)
        (fun j => (e₁.conf t j).1) i hv hb
      beta_reduce at hlook
      simp only [step, mapConf, hi, ↓reduceIte]
      rw [hcomp]
      erw [hlook]
      obtain ⟨hdeg, -, hnbr, -⟩ := hv
      generalize alg₁.compute _ _ = o
      obtain ⟨s', l', a⟩ := o
      cases a <;> simp [labelledAgentSystemG, hnbr, hdeg, apply_ite f]
    · simp only [step, mapConf, hi, ↓reduceIte]
      rfl

/-- The system of a graph-agent instance (`graphAgentSystemG`) is the labelled system with the
perception `coCount` (the two decidability instances of the node comparison agree). -/
theorem graphAgentSystemG_eq_coCount (glob : Bool)
    (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance)
    (p : MobilityMatters.Assemble.GraphAgents.GraphAgentProgram) :
    MobilityMatters.Assemble.GraphAgents.graphAgentSystemG glob w p =
      labelledAgentSystemG (ι := Fin p.agents) (M := Fin p.dataStates) (W := ℕ) (L := Option ℕ)
        (R := p.Reg) w.G coCount
        (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) glob := by
  unfold MobilityMatters.Assemble.GraphAgents.graphAgentSystemG coCount
  congr
  funext _ c i
  exact Finset.card_bij (fun a _ => a) (by simp) (by simp) (by simp)

end MobilityMatters.Survey.CollaborativeExploration.RunTransport
