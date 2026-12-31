module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

@[expose] public section

/-!
# Count-blind computations and runs ignore the other agents

The local noninterference lemma for the W8 adversary.  The graph, the agent's own
label and memory, and the zero whiteboards are fixed; the configurations of all
other agents may differ.  No memory bound, progress assumption, or equality
between the behaviours of different labels is used.

The transport between a truncated tree and its completion still requires a
separate prefix argument; see `proof/silent-tree-lower-design.md`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentIndistinguishability

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

/-- Equal local observations give equal computations, even with different
co-located memories and counts.  The own label is part of `own`. -/
theorem compute_eq_of_localView {u : GraphUniformProgram} (hu : CountBlind u)
    (D : ℕ) (s : Fin u.states)
    (v v' : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ)
    (he : v.entry = v'.entry) (hd : v.degree = v'.degree)
    (ha : v.arrival = v'.arrival) (ho : v.own = v'.own)
    (hb : v.board = v'.board) (hn : v.node = v'.node) :
    u.compute D s v = u.compute D s v' := by
  have hv : {v with others := 0, extra := 0} =
      {v' with others := 0, extra := 0} := by
    cases v
    cases v'
    simp_all
  rw [hu D s v, hu D s v', hv]

/-- In one fully synchronous round on zero whiteboards, the next configuration
of an agent depends only on its own current configuration. -/
theorem round_eq_of_self_eq {u : GraphUniformProgram} (hu : CountBlind u)
    (k : ℕ) (w : GraphAgentInstance)
    (c c' : GraphAgentConf w (u.runProgram k))
    (i : Fin (u.runProgram k).agents) (hc : c i = c' i) :
    graphAgentRound w (u.runProgram k) c i =
      graphAgentRound w (u.runProgram k) c' i := by
  classical
  let p := u.runProgram k
  let env : (graphAgentSystem w p).Adv := ⟨fun _ => 0, ()⟩
  let v := collapseView ((graphAgentSystem w p).look env (fun j => (c j).1) i)
  let v' := collapseView ((graphAgentSystem w p).look env (fun j => (c' j).1) i)
  have hcompute : u.compute w.D (c i).2 v = u.compute w.D (c' i).2 v' := by
    have hs : (c i).2 = (c' i).2 := congrArg Prod.snd hc
    rw [hs]
    apply compute_eq_of_localView hu
    all_goals simp [v, v', collapseView, graphAgentSystem, labelledAgentSystem, hc]
    all_goals rfl
  have hfixed : (p.toAlgorithm w).compute (c i).2
        ((graphAgentSystem w p).look env (fun j => (c j).1) i) =
      (p.toAlgorithm w).compute (c' i).2
        ((graphAgentSystem w p).look env (fun j => (c' j).1) i) := by
    change (let out := u.compute w.D (c i).2 v;
        (out.1, {out.2.1 with label := v.own.label}, out.2.2)) =
      (let out := u.compute w.D (c' i).2 v';
        (out.1, {out.2.1 with label := v'.own.label}, out.2.2))
    rw [hcompute]
    simp only [v, v', collapseView, graphAgentSystem, labelledAgentSystem, hc]
  change MobilityMatters.Common.step (graphAgentSystem w p) (p.toAlgorithm w)
      Set.univ env c i =
    MobilityMatters.Common.step (graphAgentSystem w p) (p.toAlgorithm w)
      Set.univ env c' i
  simp only [MobilityMatters.Common.step, Set.mem_univ, ↓reduceIte]
  rw [hfixed]
  simp only [graphAgentSystem, labelledAgentSystem, hc]

/-- The complete individual run is independent of every other agent's initial
configuration.  The compared agent retains the same label. -/
theorem run_eq_of_self_eq {u : GraphUniformProgram} (hu : CountBlind u)
    (k : ℕ) (w : GraphAgentInstance)
    (c₀ c₀' : GraphAgentConf w (u.runProgram k))
    (i : Fin (u.runProgram k).agents) (hc : c₀ i = c₀' i) (t : ℕ) :
    graphAgentRun w (u.runProgram k) c₀ t i =
      graphAgentRun w (u.runProgram k) c₀' t i := by
  induction t with
  | zero => exact hc
  | succ t ih => exact round_eq_of_self_eq hu k w _ _ i ih

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentIndistinguishability

#print axioms MobilityMatters.Survey.CollaborativeExploration.TreeSilentIndistinguishability.run_eq_of_self_eq
