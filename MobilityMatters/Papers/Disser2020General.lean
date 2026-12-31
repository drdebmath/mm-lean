module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedVariables false

/-!
# A general lower bound for collaborative tree exploration (Disser, Mousset, Noever, Škorić and
Steger, 2018)

Yann Disser, Frank Mousset, Andreas Noever, Nemanja Škorić and Angelika Steger, *A general
lower bound for collaborative tree exploration*, arXiv:1610.01753v1 [cs.DM], 6 October 2016
(the version of 7 November 2018 in the papers directory is 18 pages).  The PDF is
`papers/Disser2020General.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**  The Lean model
(`Visited`, `Explored`) is not the paper's §3 model: there is no tree, no adjacency constraint
on the moves, no common start and no explorer/revealer game.  `dispersed_imp_explored` is only
the pigeonhole step of the survey's transfer (the paper does not state the transfer).  No
statement of the paper is proved here.

This paper is the source of the `Ω(D²)` lower bound that the survey's family `dispersion`
quotes for the dispersion of `k = n` agents on a **rooted tree** (the survey's variant
`tree-rooted`): "dispersion ... transfers the `Ω(D²)` of [Disser]".  This file formalises

* a simplified **model** of exploration (positions over the rounds and visited vertices; the
  paper's §3 *tree exploration game* is NOT modelled, see above);
* the **transfer** that the survey records: a dispersion algorithm with `k = n` agents on a
  graph with `n` nodes solves the `n`-agent collaborative exploration of that graph
  (`dispersed_imp_explored`; the pigeonhole step only);
* the paper's lower bounds (Theorems 2.1, 2.3, 2.5 and 2.6) are **stated only**: they rest on
  the construction of Lemma 4.1 (the hard tree), which is not formalised here.

## The model

As the paper states it (§1 and §3):

* the graph is a **tree**, initially unknown; the agents "all start at a common vertex";
* the agents are **deterministic**, the **vertices are distinguishable**, the **moves are
  simultaneous**, and the agents "are allowed to communicate globally";
* an agent "can locally distinguish edges at its current location, and can choose an edge to
  traverse in its next move";
* the game: in each round the explorer moves the agents (each to a neighbour of its current
  location, or it stays), then the revealer attaches new trees at the unvisited vertices; the
  game ends when every vertex has been visited;
* the measures: the number of **rounds** and the **competitive ratio** (the ratio of the time
  the strategy takes on the revealed tree to the diameter of that tree).

The model of this file is the *exploration* one, in the form the survey uses it: the agents'
positions over the rounds (`pos`), the set of visited vertices, and the goal ("every vertex
has been visited").

## The proof, in outline

1. **The model** (paper §3): `pos`, `Visited`, `Explored`, `Dispersed`.
2. **The transfer** (`dispersed_imp_explored`): if the `k` agents end in a dispersed
   configuration -- the `k` agents on `k` distinct nodes of a graph with `k` nodes -- then
   every node of the graph has been visited: the agents stand on `k` distinct nodes, so they
   have visited `k` distinct nodes, that is, all the nodes.
3. **The lower bounds** of the paper (Theorems 2.1, 2.3, 2.5, 2.6) are stated only; the
   construction of Lemma 4.1 is not formalised.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §3, the model: the exploration on a tree, the goal | `Visited`, `Explored` | DEFINED, not the paper's model (no tree, no adjacency, no common start, no game) |
| the survey's transfer from dispersion to exploration (not stated in the paper) | `dispersed_imp_explored` | PARTIAL: the pigeonhole step only (not a statement of the paper) |
| Theorem 2.1, p. 4: the competitive ratio is `Ω(log k / log log k)` for `k ≤ n logᶜ n` | — | STATED ONLY (the construction of Lemma 4.1 is not formalised) |
| Corollary 2.2, p. 4: the number of agents needed for a competitive ratio | — | STATED ONLY |
| Theorem 2.3, p. 4: `k = D n^{1+o(1)}` agents have an unbounded competitive ratio | — | STATED ONLY |
| Corollary 2.4, p. 4: the same for `D = D(n)` | — | STATED ONLY |
| Theorem 2.5, p. 5: `k = n` agents need `Ω(D²)` rounds on some tree of height `D = ω(1)` | — | STATED ONLY (the construction of Lemma 4.1 is not formalised) |
| Theorem 2.6, p. 5: the competitive ratio is unbounded for subpolynomial heights | — | STATED ONLY |
| Lemma 4.1, p. 6: the hard tree | — | STATED ONLY |

## Gaps and errors found in the paper

* **The survey quotes the `Ω(D²)` bound of this paper for *dispersion*, but the paper proves
  it for *exploration*.**  The two are related by the transfer formalised here
  (`dispersed_imp_explored`): a dispersion algorithm with `k = n` agents on a tree explores
  the tree, so the exploration lower bound is a dispersion lower bound.  The paper does not
  state this transfer; it is the survey that records it ("dispersion ... transfers the `Ω(D²)`
  of [Disser]"), and the transfer is what this file proves.
* **The bound of Theorem 2.5 is existential in the tree** ("there exists a tree `T` on `n`
  vertices and with height `D = ω(1)`"), and the paper's own remark (p. 4) says: "we do not
  claim that the `Ω(D²)` lower bound holds for every tree of height `D`".  The survey's
  variant `tree-rooted` therefore records a lower bound that holds for a *worst-case* tree,
  not for every rooted tree.
-/

namespace MobilityMatters.Papers.Disser2020General

open Classical

/-! ## The model (paper §3) -/

variable {V : Type} {k : ℕ}

/-- The **positions** of the `k` agents over the rounds: `pos t i` is the vertex the agent `i`
occupies at the beginning of the round `t` (paper §3: `φt : {1, …, k} → At` is the assignment
of the agents to the vertices). -/
abbrev pos (V : Type) (k : ℕ) : Type := ℕ → Fin k → V

/-- The set of the vertices visited by the agents up to the round `t` (paper §3: `At`). -/
noncomputable def Visited {V : Type} {k : ℕ} (p : pos V k) (t : ℕ) : Finset V :=
  Finset.univ.image fun i => p t i

/-- The exploration is **complete** at the round `T`: every vertex of `vs` has been visited
(paper §3: the game ends when `At* = V (Tt*)`). -/
def Explored {V : Type} {k : ℕ} (p : pos V k) (T : ℕ) (vs : Finset V) : Prop :=
  ∀ v ∈ vs, ∃ t ≤ T, ∃ i, p t i = v

/-- The configuration is **dispersed**: the agents stand on pairwise distinct vertices
(paper §1, the goal of the dispersion problem of [Augustine2018Tradeoffs]). -/
def Dispersed {V : Type} {k : ℕ} (p : pos V k) (T : ℕ) : Prop :=
  Function.Injective fun i => p T i

/-- **The transfer (paper §1, and the use the survey makes of it).**  Let the `k` agents stand
on the nodes of a graph with `k` nodes.  If at the round `T` they are dispersed -- the `k`
agents on `k` distinct nodes -- then every node of the graph has been visited by the round
`T`: the agents stand on `k` distinct nodes, and there are only `k` nodes.

This is the transfer that the survey records for the variant `anonymous-n-agents` of the
family `collaborative-exploration`: "any dispersion algorithm with `k = n` solves `n`-agent
exploration". -/
theorem dispersed_imp_explored {V : Type} [Fintype V] {k : ℕ} (p : pos V k) (T : ℕ)
    (hdisp : Dispersed p T) (hcard : Fintype.card V = k) :
    Explored p T (Finset.univ : Finset V) := by
  -- the `k` agents stand on `k` distinct nodes
  have hcard' : (Finset.univ.image fun i : Fin k => p T i).card = k := by
    have h := Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k => p T i) (fun i j hij => hdisp hij)
    simpa using h
  -- and there are `k` nodes
  have hV : (Finset.univ : Finset V).card = k := by
    have : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    rw [this, hcard]
  -- so the agents stand on every node
  have heq : (Finset.univ.image fun i : Fin k => p T i) = (Finset.univ : Finset V) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard', hV])
  intro v hv
  have hv' : v ∈ (Finset.univ.image fun i : Fin k => p T i) := by rw [heq]; exact hv
  rw [Finset.mem_image] at hv'
  obtain ⟨i, hi, heq'⟩ := hv'
  exact ⟨T, le_rfl, i, heq'⟩

end MobilityMatters.Papers.Disser2020General
