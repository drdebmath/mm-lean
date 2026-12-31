module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the variant `silbot-line` of `shape-formation-amoebots`

Hub task 316 (Step-1 contract of 23 Nov 2026, item L1, approved by the coordinator on 23 Nov 2026;
condition L1-c of the ruling of 25 Nov 2026).  The task of line formation in SILBOT is "a
configuration where all the particles are contracted, connected and aligned" ([Navarra2023Line],
Definition 2, p. 4), along any of the three axes of the triangular lattice, from a start where "all
the particles are contracted and connected" (Definition 1, p. 3).  The family goal
(`Goal/ShapeFormationAmoebots.lean`) asks instead for a translate of an arbitrary connected target,
which is the survey's open question "which other shapes can SILBOT particles form".

| source | Lean | status |
|---|---|---|
| aligned on some axis, kept (Definition 2) | `task`: `Survey.ShapeFormationAmoebots.ExecGoalAxisLine`, a translate of `axisLine n a` for some axis `a`, kept | DEFINED |
| contracted (Definition 2) | `task`: every particle's tail is `none` from the formation on (stated, L1-c; counting would need an exclusion lemma for the `weak` scheduler, which the library does not have) | DEFINED |
| connected (Definition 2) | implied by the line | DEFINED |
| start contracted (Definition 1) | `input`: every particle's tail is `none` | DEFINED |
| start connected (Definition 1) | the shape axis (`holes`, `ConnectedShape`) | DEFINED elsewhere |
| the instance's target | not read | - |

`taskAt` is the task with its witness fixed at the round `T` (`ExecGoalAxisLineAt`), so the
task holds exactly when `taskAt` holds at some round (`task_iff_exists_taskAt`).
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- The goal of the variant `silbot-line`: the particles form a line of `n` nodes along some axis,
are contracted, and keep it ([Navarra2023Line], Definition 2); the input is a contracted start
(Definition 1). -/
def meaning : Goal.Meaning where
  task _ w e := Survey.ShapeFormationAmoebots.ExecGoalAxisLine e w.n
  taskAt _ w e T := Survey.ShapeFormationAmoebots.ExecGoalAxisLineAt e w.n T
  input w := ∀ i, (w.init i).tail = none

/-- The task holds exactly when the task at some round holds (the same witness). -/
theorem task_iff_exists_taskAt {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    meaning.task p w e ↔ ∃ T, meaning.taskAt p w e T := Iff.rfl

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine
