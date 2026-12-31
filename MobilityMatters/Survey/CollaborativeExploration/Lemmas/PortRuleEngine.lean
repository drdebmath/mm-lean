module

public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree

@[expose] public section

/-!
# The program of a rule on the global view, shared by the port-tree programs

The engine layer that `Lemmas/PolylogGame.lean` and `Lemmas/BfdnState.lean` repeated (hub task 6430):
a rule of a robot (`Rule`), its program (`prog`), and the reading of one activation and of the lights
on the global view. The second file defines `BfdnRule` as `Rule` and `bfdnProg` as `prog`.

| source | Lean name | status |
|---|---|---|
| the program of a rule | `Rule`, `outV`, `prog` | DEFINED |
| the light and the view of a robot in a run | `lightE`, `viewE` | DEFINED |
| one activation and the lights read (no paper statement) | `move_toAct`, `engine_step`, `engine_label`, `engine_idle`, `lights_viewE` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PortRule

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.PortTree (nxt rd toAct)


/-- A rule of a robot: from the degree and the arrival ports of its node, its label and register, and
the lights of the team, to its new register and its port. -/
abbrev Rule := ℕ → (ℕ → ℕ) → ℕ → ℕ → Finset (ℕ × ℕ) → ℕ × Option ℕ

/-- The output of the rule on a view. -/
noncomputable def outV (r : Rule) (D : ℕ)
    (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) : ℕ × Option ℕ :=
  r v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0) (rd v.own).1 (rd v.own).2
    (insert (rd v.own) (v.others.map rd).toFinset)

/-- **The program of a rule**: the register is the only memory. -/
noncomputable def prog (r : Rule) : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D _ v =>
    (0, ⟨⟨none, 0⟩, v.own.label, (outV r D v).1⟩, toAct D (outV r D v).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

variable {r : Rule} {w : GraphAgentInstance}
  {e : RelaxedExecution (graphAgentSystem w ((prog r).runProgram w.team))
    (((prog r).runProgram w.team).toAlgorithm w)}

/-- The light of robot `a` in round `t`. -/
def lightE (e : RelaxedExecution (graphAgentSystem w ((prog r).runProgram w.team))
    (((prog r).runProgram w.team).toAlgorithm w)) (t : ℕ)
    (a : Fin ((prog r).runProgram w.team).agents) :
    GraphAgentMem 1 w.D (RegType true) := (e.conf t a).1.2

/-- The view of robot `i` in round `t`, on the global view. -/
noncomputable def viewE (e : RelaxedExecution (graphAgentSystem w ((prog r).runProgram w.team))
    (((prog r).runProgram w.team).toAlgorithm w)) (t : ℕ)
    (i : Fin ((prog r).runProgram w.team).agents) :
    GraphUniformView (GraphAgentMem 1 w.D (RegType true)) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystemG true w ((prog r).runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

theorem move_toAct (env : (graphAgentSystemG true w ((prog r).runProgram w.team)).Adv)
    (c : Fin ((prog r).runProgram w.team).agents →
      (graphAgentSystemG true w ((prog r).runProgram w.team)).Pos ×
        (graphAgentSystemG true w ((prog r).runProgram w.team)).Light)
    (i : Fin ((prog r).runProgram w.team).agents) (a : Option ℕ) :
    (graphAgentSystemG true w ((prog r).runProgram w.team)).move env c i (toAct w.D a) =
      a.elim (c i).1 (nxt w (c i).1) := by
  cases a with
  | none => rfl
  | some q =>
    by_cases h : q < w.D
    · rw [show toAct w.D (some q) = .leave ⟨q, h⟩ from dite_eq_left h]
      have e : nxt w (c i).1 q = if q < w.G.degree (c i).1 then w.G.nbr (c i).1 ⟨q, h⟩
          else (c i).1 := dite_eq_left h
      exact Eq.trans rfl e.symm
    · rw [show toAct w.D (some q) = .stay from dite_eq_right h]
      have e : nxt w (c i).1 q = (c i).1 := dite_eq_right h
      exact Eq.trans rfl e.symm

/-- One activation of a robot on the global step. -/
theorem engine_step (t : ℕ) (i : Fin ((prog r).runProgram w.team).agents)
    (hf : (e.viewAs true).FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 =
        (outV r w.D (viewE e t i)).2.elim (e.conf t i).1.1 (nxt w (e.conf t i).1.1) ∧
      rd (lightE e (t + 1) i) = ((rd (lightE e t i)).1, (outV r w.D (viewE e t i)).1) := by
  have hf' : e.conf (t + 1) i =
      Common.step (graphAgentSystemG true w ((prog r).runProgram w.team))
      (((prog r).runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  unfold lightE
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]
  exact ⟨move_toAct (e.adv t) _ i _, rfl⟩

/-- An activated robot keeps its label. -/
theorem engine_label (t : ℕ) (i : Fin ((prog r).runProgram w.team).agents)
    (hf : (e.viewAs true).FollowsStep t i) (ha : i ∈ e.sched t) :
    (lightE e (t + 1) i).label = (lightE e t i).label := by
  have hf' : e.conf (t + 1) i =
      Common.step (graphAgentSystemG true w ((prog r).runProgram w.team))
      (((prog r).runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  unfold lightE
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]
  rfl

/-- A robot that is not active keeps its node and its light. -/
theorem engine_idle (t : ℕ) (i : Fin ((prog r).runProgram w.team).agents)
    (hf : (e.viewAs true).FollowsStep t i) (ha : i ∉ e.sched t) :
    e.conf (t + 1) i = e.conf t i := by
  have hf' : e.conf (t + 1) i =
      Common.step (graphAgentSystemG true w ((prog r).runProgram w.team))
      (((prog r).runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]

/-- The lights a robot reads on the global view, its own included, are those of the team. -/
theorem lights_viewE (t : ℕ) (i : Fin ((prog r).runProgram w.team).agents) :
    insert (rd (viewE e t i).own) ((viewE e t i).others.map rd).toFinset =
      Finset.univ.image fun a => rd (lightE e t a) := by
  classical
  have hoth : ∀ m, m ∈ (viewE e t i).others ↔ ∃ a, a ≠ i ∧ lightE e t a = m := by
    intro m
    unfold viewE collapseView
    dsimp only
    rw [Multiset.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hxm⟩
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
      have h1 := graphAgentSystemG_look_others_global w ((prog r).runProgram w.team) (e.adv t)
        (fun j => (e.conf t j).1) i a
      rw [id] at hxm
      have h2 := h1.symm.trans hxm
      by_cases h : a = i
      · rw [ite_eq_left h] at h2; cases h2
      · rw [ite_eq_right h] at h2
        exact ⟨a, h, Option.some.inj h2⟩
    · rintro ⟨a, h, rfl⟩
      refine ⟨_, Multiset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
      exact (graphAgentSystemG_look_others_global w ((prog r).runProgram w.team) (e.adv t)
        (fun j => (e.conf t j).1) i a).trans (ite_eq_right h)
  ext x
  rw [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨i, Finset.mem_univ _, rfl⟩
    · obtain ⟨a, -, rfl⟩ := (hoth m).1 hm
      exact ⟨a, Finset.mem_univ _, rfl⟩
  · rintro ⟨a, -, rfl⟩
    by_cases h : a = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨_, (hoth _).2 ⟨a, h, rfl⟩, rfl⟩


end MobilityMatters.Survey.CollaborativeExploration.PortRule
