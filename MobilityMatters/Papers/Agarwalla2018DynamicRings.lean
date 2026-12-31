module

@[expose] public section

/-!
# Deterministic dispersion of mobile robots in dynamic rings

Ankush Agarwalla, John Augustine, William K. Moses Jr., Madhav Sankar K., and Arvind Krishna
Sridhar, *Deterministic Dispersion of Mobile Robots in Dynamic Rings*, arXiv:1707.06391v3,
2017 (PDF read from `Agarwalla2018DynamicRings.pdf`).

This file formalises Observation 1 from Section 6: with no visibility, a deterministic
robot's move is determined by its own view, which contains only information available at
its current node. Consequently, if two configurations give the robot the same view, its
chosen move is the same. The adversarial constructions for Theorems 6–7 and Lemmas 9–10 are
not formalised.

## Model

The paper studies `n` labelled robots on an `n`-node ring. The robots execute synchronously;
in each round the adversary may permute the ring's node order (vertex permutation dynamism),
remove at most one ring edge (restricted 1-interval connectivity), or both. Robots have
chirality in Section 6, can detect the least and second-least labels at their own node, and
with no visibility cannot see robots at other nodes. A robot's choice of move depends on
information at its own node. The full execution model and dispersion goal are not encoded
here; this file isolates the local-dependence observation used by the impossibility proof.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| no-visibility local view, §2.3, p. 5 | `NoVisibilitySystem`, `view`, `chooseMove` | DEFINED (abstract local-decision interface) |
| Observation 1, §6, p. 13: the robot's move depends only on its node's information | `observation1` | PROVED (same local view gives same move) |
| Theorems 6–7, Lemmas 9–10, pp. 13–18: deterministic dispersion impossibility | — | STATED ONLY (the adversarial configuration analysis is not formalised) |
| Theorems 1–5, Algorithms 1–5 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Agarwalla2018DynamicRings

universe u v w x y

variable {Robot : Type u} {Node : Type v} {World : Type w} {View : Type x} {Move : Type y}

/-- The local-decision interface for a robot with no visibility. The view is computed from
the current world and the robot's current node; its deterministic rule has no access to
information at other nodes. -/
structure NoVisibilitySystem (Robot : Type u) (Node : Type v) (World : Type w)
    (View : Type x) (Move : Type y) where
  /-- The node occupied by each robot in each configuration. -/
  position : World → Robot → Node
  /-- Information available at a node, including the co-located robots' labels. -/
  localInfo : World → Node → View
  /-- The deterministic rule applied to the robot's local view. -/
  rule : Robot → View → Move

/-- The view of a robot in a world configuration. -/
def view (S : NoVisibilitySystem (Robot := Robot) (Node := Node) (World := World)
    (View := View) (Move := Move)) (world : World) (robot : Robot) : View :=
  S.localInfo world (S.position world robot)

/-- The move chosen by a robot from its current view. -/
def chooseMove (S : NoVisibilitySystem (Robot := Robot) (Node := Node) (World := World)
    (View := View) (Move := Move)) (world : World) (robot : Robot) : Move :=
  S.rule robot (view S world robot)

/-- **Observation 1 (p. 13).** If a robot has the same local view in two configurations,
its deterministic choice of move is unchanged. This is the local-dependence fact used by
the adversary before changing the ring. -/
theorem observation1
    (S : NoVisibilitySystem (Robot := Robot) (Node := Node) (World := World)
      (View := View) (Move := Move))
    (world₁ world₂ : World) (robot : Robot)
    (hview : view S world₁ robot = view S world₂ robot) :
    chooseMove S world₁ robot = chooseMove S world₂ robot := by
  simp [chooseMove, hview]

end MobilityMatters.Papers.Agarwalla2018DynamicRings
