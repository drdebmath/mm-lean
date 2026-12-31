module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `exploration/perpetual`

Sources in this module (each in its own namespace `MobilityMatters.Variants.Exploration.Perpetual.<Source>`): Fraigniaud2005Automaton.
Moved from `Papers/<Source>.lean` on 23 Oct 2026 (layout by problem, `CODEX.md` section 1). The sources still carry their own model; factoring a shared model into `Variants/Exploration/Model.lean` is future work.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) a result in its own model**, not needed by any generated row. Catalogue
records `exploration/perpetual/result/Fraigniaud2005Automaton` and
`exploration/perpetual/lower_bound/Fraigniaud2005Automaton` (declarations
`Claims.exploration.obligation_Fraigniaud2005Automaton_perpetual_0` and
`Claims.exploration.obligation_lb_Fraigniaud2005Automaton_perpetual_0`) are discharged natively,
without this file, in `Survey/Exploration/IncDFS/Upper.lean`
(`obligation_Fraigniaud2005Automaton_perpetual_0_generated`) and `Survey/Exploration/IncDFS/Lower.lean`
(`obligation_lb_Fraigniaud2005Automaton_perpetual_0_generated`). What differs: the model here is the
regular edge-coloured intermediate graph of the paper's Theorem 2, not the generated port-labelled
graph engine, and only the repeated-state step is proved. No library module uses these
declarations; the module is reachable only from the root `MobilityMatters.lean`.
-/

/-!
# Graph exploration by a finite automaton (Fraigniaud et al.)

Pierre Fraigniaud, David Ilcinkas, Guy Peer, Andrzej Pelc, and David Peleg,
*Graph Exploration by a Finite Automaton*, Theoretical Computer Science 345 (2005),
pp. 331–344. The proof below follows the journal PDF
`MobilityMatters/papers/Fraigniaud2005Automaton.pdf`.

This file formalises the repeated-state step in the proof of Theorem 2: on an edge-coloured
regular graph, the state sequence of a finite automaton is deterministic, so a repeated state
makes the future state sequence periodic. It does not formalise the pseudo-palindrome
reduction, the planar trap construction, or the bound of `K + 1` nodes.

## Model and scope

The paper's general model is an anonymous connected undirected graph with locally labelled
ports; the graph and its size are unknown, and the robot perpetually explores by traversing
edges. Theorem 2 works in an intermediate `d`-regular edge-coloured graph, where each colour
selects one incident edge and is the same at both ends. `EdgeColouredGraph` records that
intermediate structure with an involutive colour step and distinct neighbours for distinct
colours. `Robot` captures the state-based choice of colour and the state transition on the
colour just traversed. Degree is fixed, as in the regular tree used by that proof.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| regular edge-coloured graph used in Theorem 2, pp. 6–7 | `EdgeColouredGraph` | DEFINED (the regular intermediate model) |
| finite automaton and its run, §2, p. 5 | `Robot`, `Robot.stateAt`, `Robot.positionAt` | DEFINED (regular edge-coloured specialization) |
| Theorem 2 proof, p. 7: a state repeats among the first `K + 1` states | `repeated_state` | PROVED |
| Theorem 2 proof, pp. 7–8: a repeated state gives periodic future states and edge colours | `state_periodic`, `colour_periodic` | PROVED |
| Theorem 2, pp. 6–9: planar trap with at most `K + 1` nodes | — | STATED ONLY (the pseudo-palindrome reduction and graph construction are not formalised) |
| Theorems 4 and 6, Corollary 5, pp. 10–12 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Variants.Exploration.Perpetual.Fraigniaud2005Automaton

universe u v

variable {V : Type u} {C : Type v} {S : Type*}

set_option autoImplicit false

/-! ## The regular edge-coloured graph -/

/-- A `d`-regular graph represented by its incident edge colours. Each colour gives the
neighbour across that edge; the same colour returns along the edge, and distinct colours
lead to distinct neighbours. This is the intermediate model used in Theorem 2's trap proof,
not the paper's full locally port-labelled graph model. -/
structure EdgeColouredGraph (V C : Type*) where
  /-- The edge of colour `c` incident with node `x` leads to this node. -/
  next : V → C → V
  /-- The colour labels agree at the two ends of an undirected edge. -/
  involutive : ∀ x c, next (next x c) c = x
  /-- Distinct incident colours correspond to distinct edges. -/
  proper : ∀ x c₁ c₂, c₁ ≠ c₂ → next x c₁ ≠ next x c₂

/-- A finite automaton on a regular edge-coloured graph. Its state determines the colour
of the next edge, and traversing that edge determines the next state. -/
structure Robot (C S : Type*) where
  /-- The chosen edge colour in each state. -/
  exit : S → C
  /-- The state after traversing an edge of colour `c`. -/
  transition : S → C → S
  /-- The initial state. -/
  initial : S

/-- The state transition induced by one move in a regular edge-coloured graph. -/
def Robot.stateStep (R : Robot C S) (s : S) : S :=
  R.transition s (R.exit s)

/-- The automaton's state at time `t`. -/
def Robot.stateAt (R : Robot C S) : ℕ → S
  | 0 => R.initial
  | t + 1 => R.stateStep (R.stateAt t)

/-- The node at time `t`, starting at `x`. -/
def Robot.positionAt (R : Robot C S) (G : EdgeColouredGraph V C)
    (x : V) : ℕ → V
  | 0 => x
  | t + 1 => G.next (R.positionAt G x t) (R.exit (R.stateAt t))

/-- Shifting a recursive state run by `k` steps is iteration of its state transition. -/
theorem stateAt_add (R : Robot C S) (t k : ℕ) :
    R.stateAt (t + k) = (R.stateAt t |> fun s => (R.stateStep^[k]) s) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show t + (k + 1) = (t + k) + 1 by omega]
      simp only [Robot.stateAt, Function.iterate_succ_apply']
      rw [ih]

/-- Among the first `K + 1` states of a `K`-state robot, two states are equal. -/
theorem repeated_state [Fintype S] (R : Robot C S) :
    ∃ i j, i < j ∧ j ≤ Fintype.card S ∧ R.stateAt i = R.stateAt j := by
  let f : Fin (Fintype.card S + 1) → S := fun i => R.stateAt i.val
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hcollision : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra h
    apply hnotinj
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  obtain ⟨i, j, hne, heq⟩ := hcollision
  have hval : i.val ≠ j.val := by
    intro heq
    apply hne
    exact Fin.ext heq
  have hlt : i.val < j.val ∨ j.val < i.val := by
    rcases lt_or_gt_of_ne hval with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hlt with hij | hji
  · exact ⟨i.val, j.val, hij, by omega, heq⟩
  · exact ⟨j.val, i.val, hji, by omega, heq.symm⟩

/-- If a state repeats after `p` moves, all later states repeat with the same period. -/
theorem state_periodic (R : Robot C S) {i j : ℕ}
    (hstate : R.stateAt i = R.stateAt j) :
    ∀ k, R.stateAt (i + k) = R.stateAt (j + k) := by
  intro k
  induction k with
  | zero => exact hstate
  | succ k ih =>
      rw [show i + (k + 1) = (i + k) + 1 by omega,
          show j + (k + 1) = (j + k) + 1 by omega]
      simp only [Robot.stateAt]
      rw [ih]

/-- A repeated state makes the chosen edge-colour sequence periodic. -/
theorem colour_periodic (R : Robot C S) {i j : ℕ}
    (hstate : R.stateAt i = R.stateAt j) :
    ∀ k, R.exit (R.stateAt (i + k)) = R.exit (R.stateAt (j + k)) := by
  intro k
  rw [state_periodic R hstate k]

end MobilityMatters.Variants.Exploration.Perpetual.Fraigniaud2005Automaton
