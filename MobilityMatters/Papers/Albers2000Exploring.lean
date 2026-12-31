module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Exploring unknown environments (Albers and Henzinger, 2000)

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
`Digraph.deficiency` is defined below as the number of sinks.  The paper (p. 1165) defines the
deficiency as the minimum number of edges that must be added to make the graph Eulerian, so the
Lean definition is not the paper's (WRONG MODEL for `deficiency`).  The model also does not
require strong connectivity.  No theorem of the paper is proved in this file; the one proved
fact (`sum_balance_zero`) is an auxiliary counting fact.

Susanne Albers, Monika R. Henzinger, *Exploring unknown environments*, SIAM Journal on
Computing 29(4):1164–1188, 2000.  The PDF of the paper is
`MobilityMatters/papers/Albers2000Exploring.pdf`.

This file formalises the model of the paper — the directed graph with labelled nodes, the
robot that traverses the edges in their direction only, the **balance** of a node, the
**sinks** and the **deficiency** of the graph, and the **chains** — together with the
counting fact on which the paper's `Balance` algorithm rests (the balances of the nodes
sum to zero), and states the results of the paper, which are **not** proved here.

## The model

The model is the model of the paper (Section 2, and the introduction).

* **The graph.**  `G` is a directed, strongly connected graph.  The nodes carry distinct
  labels (the survey's variant "Directed graphs with labelled nodes"), and the robot may
  traverse an edge only in its direction.
* **The balance.**  `in(v)` and `out(v)` are the numbers of incoming and of outgoing edges
  of `v`, and `bal(v) = out(v) - in(v)`.
* **Sinks and deficiency.**  A node with `bal(s) < 0` is a **sink**.  The paper's
  **deficiency** is the minimum number of edges to add to make the graph Eulerian; the Lean
  `Digraph.deficiency` is (wrongly) the number of sinks — see the audit note above.  For a
  graph of deficiency `d` (in the paper's sense) there are at most `d` sinks.
* **Chains.**  A chain is a path `x₁, (x₁,x₂), x₂, …, (x_{k-1},x_k), x_k` with `k > 1`.
* **The algorithms.**  *Greedy*, *Generalized-Greedy*, *Depth-First* and *Breadth-First*
  differ only in the node `z` to which the robot relocates when it is stuck; the paper's own
  algorithm, *Complete*, is a divide-and-conquer scheme that explores the graph by
  exploring `d²` subgraphs of deficiency `d/2` each, keeping the explored subgraphs
  balanced with respect to their expensive nodes.

## The proof, in outline

1. **The balances sum to zero** (`sum_balance_zero`): the total number of outgoing edges
   equals the total number of incoming edges, so `∑ bal(v) = 0`.  This is the counting on
   which the `Balance` algorithm and Lemmas 1 and 2 of the paper rest.
2. The rest of the paper — the lower bounds of Section 2 and the analysis of the
   `Complete` algorithm in Section 3 — is **not** formalised.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of Section 2, p. 1166–1167 | `Digraph`, `Digraph.out`, `Digraph.in`, `Digraph.bal`, `Digraph.sink`, `Digraph.deficiency`, `Digraph.chain` | DEFINED (WRONG MODEL for `deficiency`: number of sinks, not the paper's minimum number of edges to add; strong connectivity not required) |
| the counting on which `Balance` rests (`∑ bal(v) = 0`) | `sum_balance_zero` | PROVED (auxiliary counting fact, not a numbered statement of the paper) |
| Theorem 1, p. 1167 (Greedy, Depth-First and Breadth-First need `2^{Ω(d)} m` traversals) | — | STATED ONLY (the recursive "problem" construction of the proof is not formalised) |
| Theorem 2, p. 1168 (Generalized-Greedy needs `d^{Ω(log d)} m` traversals) | — | STATED ONLY (as Theorem 1) |
| Lemmas 1–7 and Theorem 3 (the `Balance` algorithm), p. 1171–1177 | — | STATED ONLY (the analysis of the chains and of the tokens is not formalised) |
| Theorem 4, p. 1177 (the `Complete` algorithm explores a graph of deficiency `d` in `O(min{nm, dn² + m})` traversals, each edge at most `(d+1)⁷d²log d` times) | — | STATED ONLY (as Theorem 3) |
| Theorem 5, p. 1180 (a lower bound for *Balance*: `d^{Ω(log d)} m` traversals are needed) | — | STATED ONLY (as Theorem 1) |
| Theorem 6, p. 1181 (Round Robin and Cheapest Subtree need `d^{Ω(log d)} m`) | — | STATED ONLY (as Theorem 1) |

## Gaps and errors found in the paper

* The survey records, for this reference, the time `φ^{O(log φ)} m` of the algorithm; the
  paper's Theorem 4 states the bound `O(min{nm, dn² + m})` traversals, which is
  `φ^{O(log φ)} m` when `φ` (the deficiency) is at least `2` and `m` is the number of
  edges: the two statements are consistent.
* The paper's Theorem 1 says that Greedy, Depth-First and Breadth-First "require
  `2^{Ω(d)} m` edge traversals"; the survey records "`2^{Ω(φ)} m`" ✓ — consistent.

-/

namespace MobilityMatters.Papers.Albers2000Exploring

universe u

variable {n : ℕ}

set_option autoImplicit false

/-! ## The model -/

/-- A **directed graph** with labelled nodes: the edges are given as pairs of ends, and
each node carries a label. -/
structure Digraph (n : ℕ) where
  /-- the label of each node -/
  label : Fin n → ℕ
  /-- the edges of the graph, as pairs of ends -/
  edges : Finset (Fin n × Fin n)

/-- The **outgoing edges** of a node. -/
def Digraph.out (G : Digraph n) (v : Fin n) : Finset (Fin n × Fin n) :=
  G.edges.filter (fun e => e.1 = v)

/-- The **incoming edges** of a node. -/
def Digraph.in (G : Digraph n) (v : Fin n) : Finset (Fin n × Fin n) :=
  G.edges.filter (fun e => e.2 = v)

/-- The number of **outgoing** edges of a node. -/
def Digraph.outDeg (G : Digraph n) (v : Fin n) : ℕ := ∑ e ∈ G.edges, if v = e.1 then 1 else 0

/-- The number of **incoming** edges of a node. -/
def Digraph.inDeg (G : Digraph n) (v : Fin n) : ℕ := ∑ e ∈ G.edges, if v = e.2 then 1 else 0

/-- The **balance** of a node: `bal(v) = out(v) - in(v)`. -/
def Digraph.bal (G : Digraph n) (v : Fin n) : ℤ := (G.outDeg v : ℤ) - (G.inDeg v : ℤ)

/-- The set of **sinks** of the graph: the nodes whose balance is negative. -/
def Digraph.sinks (G : Digraph n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun v => (G.outDeg v : ℤ) < (G.inDeg v : ℤ))

/-- A **sink** is a node whose balance is negative. -/
def Digraph.sink (G : Digraph n) (v : Fin n) : Prop := v ∈ G.sinks

/-- The number of sinks of the graph.  NOT the paper's deficiency (the minimum number of edges
to add to make the graph Eulerian), which is at least this number; see the audit note in the
module docstring. -/
def Digraph.deficiency (G : Digraph n) : ℕ := (G.sinks).card

/-- A **chain** of the paper: a path `x₁, (x₁,x₂), x₂, …, (x_{k-1},x_k), x_k` with
`k > 1`. -/
def Digraph.chain (G : Digraph n) (l : List (Fin n)) : Prop :=
  2 ≤ l.length ∧ (l.zip l.tail).all (fun e => e ∈ G.edges)

/-! ## The counting fact -/

/-- **The balances of the nodes sum to zero.**  The total number of outgoing edges of the
graph equals the total number of incoming edges, so `∑ bal(v) = 0`.  This is the counting
on which the `Balance` algorithm of the paper rests. -/
theorem sum_balance_zero (G : Digraph n) :
    ∑ v : Fin n, (G.outDeg v : ℤ) = ∑ v : Fin n, (G.inDeg v : ℤ) := by
  -- both sides count the edges of the graph
  have hout : ∑ v : Fin n, G.outDeg v = G.edges.card := by
    have hswap : ∑ v : Fin n, ∑ e ∈ G.edges, (if v = e.1 then 1 else 0)
        = ∑ e ∈ G.edges, ∑ v : Fin n, (if v = e.1 then 1 else 0) := by
      rw [Finset.sum_comm]
    simp only [Digraph.outDeg]
    rw [hswap]
    calc ∑ e ∈ G.edges, ∑ v : Fin n, (if v = e.1 then 1 else 0)
        = ∑ e ∈ G.edges, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          have hmem : e.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [Finset.sum_ite_eq', if_pos hmem]
      _ = G.edges.card := by simp
  have hin : ∑ v : Fin n, G.inDeg v = G.edges.card := by
    have hswap : ∑ v : Fin n, ∑ e ∈ G.edges, (if v = e.2 then 1 else 0)
        = ∑ e ∈ G.edges, ∑ v : Fin n, (if v = e.2 then 1 else 0) := by
      rw [Finset.sum_comm]
    simp only [Digraph.inDeg]
    rw [hswap]
    calc ∑ e ∈ G.edges, ∑ v : Fin n, (if v = e.2 then 1 else 0)
        = ∑ e ∈ G.edges, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          have hmem : e.2 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [Finset.sum_ite_eq', if_pos hmem]
      _ = G.edges.card := by simp
  exact_mod_cast hout.trans hin.symm

/-- The balances sum to zero. -/
theorem sum_bal_zero (G : Digraph n) : ∑ v : Fin n, G.bal v = 0 := by
  simp [Digraph.bal, Finset.sum_sub_distrib, sum_balance_zero]

end MobilityMatters.Papers.Albers2000Exploring
