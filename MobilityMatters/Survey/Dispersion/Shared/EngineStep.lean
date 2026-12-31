module

public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# One engine round of a uniform rule program, shared by the dispersion engine bridges

`GroupDFSRows.engine_step` and `TourWalkRows.engine_step` had the same proof for two different
uniform programs (`dfsProgram`, `walkProgram`) whose `compute` is `(s, rule D deg arr own others)`.
This file proves it once, for any uniform program and any such `rule` (hub task 5064); both rows
files keep their names as thin applications.

| source | Lean name | status |
|---|---|---|
| engine helper (no source) | `engine_step_gen` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.EngineMask

/-- Overwriting the label of a memory with its own label leaves it unchanged. -/
theorem light_with_label_gen {u : GraphUniformProgram} {D : ℕ} (m : u.Mem D) (l : Option ℕ)
    (h : m.label = l) : ({ m with label := l } : u.Mem D) = m := by
  cases m; cases h; rfl

/-- **One engine round of an active agent that follows the program**, for a uniform program `u`
whose `compute` is `(s, r D degree arrival own others)` with `r` keeping the label. -/
theorem engine_step_gen {w : GraphAgentInstance} {k : ℕ} (u : GraphUniformProgram)
    (r : ∀ D : ℕ, ℕ → (Fin D → Fin D) → u.Mem D → Multiset (u.Mem D) →
      u.Mem D × AgentAct (Fin D))
    (hr : ∀ D s v, u.compute D s v = (s, r D v.degree v.arrival v.own v.others))
    (hl : ∀ D deg arr me O, (r D deg arr me O).1.label = me.label)
    (e : Common.RelaxedExecution (graphAgentSystem w (u.runProgram k))
      ((u.runProgram k).toAlgorithm w))
    (t : ℕ) (i : Fin (u.runProgram k).agents) (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 = UniformRotor.moveTo (maskG w.G) (e.conf t i).1.1
        (r w.D (w.G.degree (e.conf t i).1.1) ((maskG w.G).rev (e.conf t i).1.1) (e.conf t i).1.2
          (collapseView ((graphAgentSystem w (u.runProgram k)).look (e.adv t)
            (fun j => (e.conf t j).1) i)).others).2 ∧
      (e.conf (t + 1) i).1.2 =
        (r w.D (w.G.degree (e.conf t i).1.1) ((maskG w.G).rev (e.conf t i).1.1) (e.conf t i).1.2
          (collapseView ((graphAgentSystem w (u.runProgram k)).look (e.adv t)
            (fun j => (e.conf t j).1) i)).others).1 := by
  unfold RelaxedExecution.FollowsStep at hf
  have hs : e.conf (t + 1) i =
      (((graphAgentSystem w (u.runProgram k)).move (e.adv t) (fun j => (e.conf t j).1) i
        (r w.D (w.G.degree (e.conf t i).1.1) ((maskG w.G).rev (e.conf t i).1.1) (e.conf t i).1.2
          (collapseView ((graphAgentSystem w (u.runProgram k)).look (e.adv t)
            (fun j => (e.conf t j).1) i)).others).2,
        ({ (r w.D (w.G.degree (e.conf t i).1.1) ((maskG w.G).rev (e.conf t i).1.1) (e.conf t i).1.2
          (collapseView ((graphAgentSystem w (u.runProgram k)).look (e.adv t)
            (fun j => (e.conf t j).1) i)).others).1 with
              label := (e.conf t i).1.2.label } : u.Mem w.D)), (e.conf t i).2) := by
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    have hc : ∀ s v, ((u.runProgram k).toAlgorithm w).compute s v =
        (s, { (r w.D v.degree v.arrival v.own (collapseView v).others).1 with
          label := v.own.label }, (r w.D v.degree v.arrival v.own (collapseView v).others).2) := by
      intro s v
      show (let out := u.compute w.D s (collapseView v)
        (out.1, { out.2.1 with label := v.own.label }, out.2.2)) = _
      dsimp only
      have h := hr w.D s (collapseView v)
      first | erw [h] | simp only [h]
      try rfl
    rw [hc]
    try rfl
  constructor
  · rw [hs, UniformRotorSolver.sys_move]
  · rw [hs]
    exact light_with_label_gen _ _ (hl _ _ _ _ _)

end MobilityMatters.Survey.Dispersion.Shared
