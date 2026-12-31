module

public import MobilityMatters.Survey.Rendezvous.Shared.LookEq

@[expose] public section

/-!
# Rendezvous: one synchronous round on the two-node path keeps the symmetry invariant (shared helper, hub task #4966)

NOT GENERATED.  One lemma shared by three proofs that no deterministic anonymous algorithm meets
on the symmetric two-node path `ComposeFacts.twoPathInstance` under the fully synchronous
schedule: `AsyncNodeOnly.lean` (task 309, finding D1), `Rows/AnonymousRemaining.lean` (task #908)
and `Rows/AnonymousTreesSimultaneousRemaining.lean` (task #909).  Each of them keeps its own
invariant `Inv` and environment `env0` (definitionally `SymInv` and `env0` here) and
derives its `inv_step` and `nbr_ne` from the lemmas here.

| source | Lean | status |
|---|---|---|
| helper (no survey row): crossing the edge from two different nodes ends on two different nodes | `twoPath_nbr_ne` | PROVED |
| helper (no survey row): a fully synchronous round of a silent program, empty whiteboards, keeps equal states, equal lights and distinct nodes | `symInv_step_of_silent` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.InvStep

open MobilityMatters.Assemble.GraphAgents

/-- The environment of every round on the two-node path: empty whiteboards. -/
def env0 (p : GraphAgentProgram) : (graphAgentSystem ComposeFacts.twoPathInstance p).Adv :=
  ⟨fun _ => 0, ()⟩

/-- The symmetry invariant on the two-node path: all agents have equal states and equal lights,
and distinct agents stand on distinct nodes. -/
def SymInv (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) : Prop :=
  ∀ i j, (c i).2 = (c j).2 ∧ (c i).1.2 = (c j).1.2 ∧ (i ≠ j → (c i).1.1 ≠ (c j).1.1)

/-- Crossing the edge of the two-node path from two different nodes ends on two different
nodes. -/
theorem twoPath_nbr_ne : ∀ (u v : Fin 2) (q : Fin 1), u ≠ v →
    ComposeFacts.twoPathPortGraph.nbr u q ≠ ComposeFacts.twoPathPortGraph.nbr v q := by
  decide

/-- **One fully synchronous round keeps the symmetry invariant.**  For a silent program on the
two-node path, with empty whiteboards (`env0`) and every agent active, two agents with equal states and
lights on distinct nodes see the same view (`Shared.LookEq.look_eq_of_lights_nodes`), so they
compute the same output: they keep equal states and lights and either both stay or both cross the
edge, which keeps their nodes distinct (`twoPath_nbr_ne`). -/
theorem symInv_step_of_silent (p : GraphAgentProgram) (hp : p.Silent)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) (hc : SymInv p c) :
    SymInv p (MobilityMatters.Common.step _ (p.toAlgorithm ComposeFacts.twoPathInstance) Set.univ
      (env0 p) c) := by
  intro i j
  have hsnap : forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) i) =
      forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) j) :=
    MobilityMatters.Survey.Rendezvous.Shared.LookEq.look_eq_of_lights_nodes p c
      (fun i j => (hc i j).2.1) (fun i j => (hc i j).2.2) i j
  obtain ⟨hs, -, hne⟩ := hc i j
  have hout : (p.toAlgorithm ComposeFacts.twoPathInstance).compute (c i).2
        ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
          (fun a => (c a).1) i) =
      (p.toAlgorithm ComposeFacts.twoPathInstance).compute (c j).2
        ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
          (fun a => (c a).1) j) := by
    have hown : ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
          (fun a => (c a).1) i).own =
        ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
          (fun a => (c a).1) j).own := congrArg (fun s => s.own) hsnap
    have hcomp : p.compute ComposeFacts.twoPathInstance.D (c i).2
          ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
            (fun a => (c a).1) i) =
        p.compute ComposeFacts.twoPathInstance.D (c j).2
          ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
            (fun a => (c a).1) j) := by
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
    generalize ((p.toAlgorithm ComposeFacts.twoPathInstance).compute (c i).2
        ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
          (fun a => (c a).1) i)).2.2 = act
    cases act with
    | stay => exact hpos
    | terminate => exact hpos
    | leave q =>
      -- every port of the two-node path is valid (degree 1, `q : Fin 1`)
      have hmv : ∀ k, (graphAgentSystem ComposeFacts.twoPathInstance p).move (env0 p)
          (fun a => (c a).1) k (.leave q) = ComposeFacts.twoPathPortGraph.nbr (c k).1.1 q :=
        fun k => ite_eq_left (show q.val < ComposeFacts.twoPathPortGraph.degree (c k).1.1 from q.isLt)
      rw [hmv, hmv]
      exact twoPath_nbr_ne _ _ q hpos

end MobilityMatters.Survey.Rendezvous.Shared.InvStep
