module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `exploration/one-pebble`

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a lemma in the source's own model (`EdgeColouredGraph`, `CycleRobot`). Catalogue record `exploration/one-pebble/result/Fraigniaud2005Space`, row `Claims.exploration.obligation_Fraigniaud2005Space_one_pebble_0`; it is not proved anywhere. Missing bridge: the pebble model and Theorems 1–3.

Sources in this module (each in its own namespace `MobilityMatters.Variants.Exploration.OnePebble.<Source>`): Fraigniaud2005Space.
Moved from `Papers/<Source>.lean` on 23 Oct 2026 (layout by problem, `CODEX.md` section 1). The source carries its own model (`EdgeColouredGraph`, `CycleRobot`). This module does not use `Variants/Exploration/Model.lean`: that file exists, but it holds only the `exploration/known-n` alias and the Moore-agent source model of the known-`n` proof, with no pebble; this module imports only Mathlib. A shared model for this variant would need the pebble (hub task 694 corrected this sentence, which called the shared model future work).
-/

/-!
# Space lower bounds for graph exploration via reduced automata

Pierre Fraigniaud, David Ilcinkas, Sergio Rajsbaum, and Sébastien Tixeuil,
*Space Lower Bounds for Graph Exploration via Reduced Automata*, SIROCCO 2005,
LNCS 3499, pp. 140–154.

This file formalises Lemma 1 (p. 143): after the robot has entered the cycle of its finite
state automaton, on a finite homogeneous graph it eventually returns to the same node in the
same state. The proof uses that the graph move of a fixed edge colour is an involution, the
state transition on the automaton cycle is bijective, and the set of node-state pairs is
finite. The reduction procedure, the collective traps, and the memory lower bounds are not
formalised here.

## Model

The paper's graph is undirected, connected, and anonymous, with distinct local port numbers
at each node. In a homogeneous graph all nodes have the same degree and the ports agree at
both ends, so a robot state specifies an edge colour and the next state. The model below is
the cycle portion of that automaton on a finite homogeneous graph. `EdgeColouredGraph`
records each colour move as an involution. `CycleRobot` records the edge colour and the
bijective transition between consecutive states of the robot's cycle.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| finite homogeneous graph, §2.1, pp. 142–143 | `EdgeColouredGraph` | DEFINED |
| robot's cycle in its state graph, §2.2, p. 143 | `CycleRobot` | DEFINED (cycle segment only) |
| Lemma 1, p. 143: return to the same node in the same state | `repeated_iterate`, `step_injective`, `lemma1_return` | PROVED for the cycle segment |
| Theorems 1–3 and Corollaries 1–2, pp. 141–154 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Variants.Exploration.OnePebble.Fraigniaud2005Space

universe u v w

variable {V : Type u} {C : Type v} {Q : Type w}

set_option autoImplicit false

/-- A finite homogeneous graph represented by its edge-colour moves. -/
structure EdgeColouredGraph (V C : Type*) where
  /-- Move from a node along the edge of colour `c`. -/
  next : V → C → V
  /-- Each undirected edge has the same colour at both ends. -/
  involutive : ∀ x c, next (next x c) c = x

/-- The cycle part of a robot's state automaton. -/
structure CycleRobot (C Q : Type*) where
  /-- The edge colour selected in each state. -/
  exit : Q → C
  /-- The next state in the cycle. -/
  nextState : Q → Q
  /-- The cycle transition is bijective. -/
  nextState_bijective : Function.Bijective nextState

/-- One move of the robot on the homogeneous graph. -/
def step (G : EdgeColouredGraph V C) (A : CycleRobot C Q) : V × Q → V × Q
  | (x, q) => (G.next x (A.exit q), A.nextState q)

/-- The product transition is injective: the state transition identifies the state, and
the involution for the corresponding edge colour then identifies the node. -/
theorem step_injective (G : EdgeColouredGraph V C) (A : CycleRobot C Q) :
    Function.Injective (step G A) := by
  intro a b h
  rcases a with ⟨x, q⟩
  rcases b with ⟨y, r⟩
  have hpos := congrArg Prod.fst h
  have hstate := congrArg Prod.snd h
  have hqr : q = r := A.nextState_bijective.1 hstate
  subst r
  have hxy := congrArg (fun z => G.next z (A.exit q)) hpos
  have hnodes : G.next (G.next x (A.exit q)) (A.exit q) =
      G.next (G.next y (A.exit q)) (A.exit q) := by
    simpa [step] using hxy
  simpa [G.involutive] using hnodes

/-- In a finite type, every orbit has two equal values within the first `|X| + 1` terms. -/
theorem repeated_iterate [Fintype V] [Fintype Q] (f : V × Q → V × Q) (x : V × Q) :
    ∃ i j, i < j ∧ j ≤ Fintype.card (V × Q) ∧ f^[i] x = f^[j] x := by
  let X := V × Q
  let g : Fin (Fintype.card X + 1) → X := fun i => f^[i.val] x
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hcard := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hcollision : ∃ i j, i ≠ j ∧ g i = g j := by
    by_contra h
    apply hnotinj
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  obtain ⟨i, j, hne, heq⟩ := hcollision
  have hval : i.val ≠ j.val := by
    intro hv
    apply hne
    exact Fin.ext hv
  have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne hval
  have hiBound : i.val ≤ Fintype.card (V × Q) := by
    have h := i.isLt
    simpa [X] using (Nat.le_of_lt_succ h)
  have hjBound : j.val ≤ Fintype.card (V × Q) := by
    have h := j.isLt
    simpa [X] using (Nat.le_of_lt_succ h)
  rcases hlt with hij | hji
  · exact ⟨i.val, j.val, hij, hjBound, heq⟩
  · exact ⟨j.val, i.val, hji, hiBound, heq.symm⟩

/-- **Lemma 1 (p. 143).** Once the robot is on its state cycle in a finite homogeneous
graph, it returns after a positive number of moves to the same node and the same state. -/
theorem lemma1_return [Fintype V] [Fintype Q]
    (G : EdgeColouredGraph V C) (A : CycleRobot C Q) (x : V × Q) :
    ∃ p, 0 < p ∧ (step G A)^[p] x = x := by
  obtain ⟨i, j, hij, hj, hrepeat⟩ := repeated_iterate (step G A) x
  have hcancel := Function.iterate_cancel (step_injective G A) hrepeat.symm
  refine ⟨j - i, by omega, ?_⟩
  exact hcancel

end MobilityMatters.Variants.Exploration.OnePebble.Fraigniaud2005Space
