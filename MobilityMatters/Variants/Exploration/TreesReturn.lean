module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Range
public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `exploration/trees-return`

Sources in this module (each in its own namespace `MobilityMatters.Variants.Exploration.TreesReturn.<Source>`): Ambuhl2011Tree.
Moved from `Papers/<Source>.lean` on 23 Oct 2026 (layout by problem, `CODEX.md` section 1). The sources still carry their own model; factoring a shared model into `Variants/Exploration/Model.lean` is future work.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(d) no result about the variant** (in substance; a fragment), not needed by any
generated row.
Catalogue records `exploration/trees-return/result/Ambuhl2011Tree` and
`exploration/trees-stop/result/Ambuhl2011Tree` (declarations
`Claims.exploration.obligation_Ambuhl2011Tree_trees_return_1`,
`Claims.exploration.obligation_Ambuhl2011Tree_trees_stop_0`) are discharged natively, without this
file, in `Survey/Exploration/TreeLog/Rows.lean` (`obligation_Ambuhl2011Tree_trees_return_1_generated`,
`obligation_Ambuhl2011Tree_trees_stop_0_generated`; the theorems of that file at lines 373 and 382
on 22 Nov 2026). What differs: `LabelledTree` and `BasicWalk` below are not a tree model at all
(`BasicWalk` only says that a list is nonempty; see the next section). The two theorems proved
here are elementary: `walk_repeat` holds by `rfl` (the definition of `repeatBlock`), and
`counter_bits` is the inequality `Nat.clog 2 N ≤ N`. No library module uses these declarations;
reachable only from the root.
-/

/-!
# Tree exploration with logarithmic memory (Ambühl, Gąsieniec, Pelc, Radzik, Zhang)

Christoph Ambühl, Leszek Gąsieniec, Andrzej Pelc, Tomasz Radzik, Xiaohui Zhang,
*Tree exploration with logarithmic memory*, ACM Transactions on Algorithms 7(2), article 17
(SODA 2007), 2011.  The PDF of the paper is
`MobilityMatters/papers/Ambuhl2011Tree.pdf`.

This file records a small part of the counting used for the memory bound and gives names to
some concepts from the paper.  It does **not** formalise the paper's tree model or its basic
walk: `LabelledTree` below is only a record of a root, parent function, and edge-label
function, and `BasicWalk` only says that a list is nonempty.  Consequently no exploration
correctness result of the paper is proved here.

## The model

The model is the model of the paper (Sections 1–2).

* **The intended tree model.**  The paper uses a finite anonymous tree with locally labelled
  ports; the agent sees the entering port and degree (or, in Section 5, circular port order).
  The `LabelledTree` declaration below does not encode finiteness, adjacency consistency,
  connectedness, or acyclicity, and so is not a formalisation of that model.
* **The basic walk.**  In the paper this is the port-order traversal of all edges, returning
  to the root.  `BasicWalk` below does not encode that traversal; it only asserts
  nonemptiness.  The periodicity definition is therefore a list-level definition, not the
  paper's tree periodicity lemma.
* **Periodicity.**  The walk `t[1..kq]` is a repetition of `t[1..q]` when
  `t[1..kq] = (t[1..q])^k`; such a walk is *periodic*.  The observation on which the
  algorithm rests is that **the tree is fully explored as soon as its basic walk becomes
  periodic**: the algorithm increases `q` until the walk it has seen is a repetition of
  `t[1..q]`, and then it stops.
* **The memory.**  The algorithm `LOGEXPLORATION(N)` uses a fixed number of counters, each
  of which takes a value at most `N`, plus a fixed number of variables of the same size;
  the paper concludes that the memory is `O(log N)` bits (Theorem 4.1; not formalised here).

The combinatorial analysis of the paper (Theorem 3.1 and its nine lemmas, Corollary 3.2)
distinguishes the three cases in which the walk can be periodic; it is **not** formalised
here.

## The proof, in outline

1. **The walk is a repetition** (`walk_repeat`): a walk of `k` periods of a block of
   length `q` is the `k`-fold repetition of that block.
2. **Periodicity** (`Periodic`): the predicate the algorithm tests.
3. **The memory of the counters** (`counter_bits`): only the inequality `Nat.clog 2 N ≤ N`
   is proved; the paper's bound of `O(log N)` bits for the counters of the algorithm is not
   formalised.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of Sections 1–2 (the labelled tree, the basic walk, the periodicity) | `LabelledTree`, `BasicWalk`, `Periodic`, `walk_repeat` | STATED ONLY as a faithful model (the declarations are intentionally limited abstractions; see above); `walk_repeat` itself is proved, by `rfl` from the definition of `repeatBlock` |
| the memory of the counters, Section 4 (`O(log N)` bits) | `counter_bits` | STATED ONLY for the paper's bound; `counter_bits` proves only the inequality `Nat.clog 2 N ≤ N`, which is weaker than `O(log N)` and says nothing about the algorithm |
| Theorem 3.1, p. 17:9 (the three cases in which the basic walk can be periodic) | — | STATED ONLY (the analysis of the signatures and of the matching edges is not formalised) |
| Corollary 3.2, p. 17:11 (a symmetric tree has a periodic basic walk) | — | STATED ONLY (as Theorem 3.1) |
| Lemmas 3.3–3.9, p. 17:11–17:14 | — | STATED ONLY (as Theorem 3.1) |
| Theorem 4.1, p. 17:17 (the correctness and the `O(log N)` memory of `LOGEXPLORATION`) | `counter_bits` (memory counting only) | STATED ONLY for correctness; `counter_bits` proves only `Nat.clog 2 N ≤ N`, not a logarithmic bound and not the algorithm's memory analysis |
| Section 5 (the algorithm without explicit edge labels) | — | STATED ONLY (the three assumptions on the agent — the degree, the entry port and a circular order of the ports — are recorded in the docstring) |

## Gaps and errors found in the paper

* The paper states the memory of the algorithm as `O(log N)` bits, where `N` is the
  parameter of `LOGEXPLORATION`; the survey records the result as `O(log n)` for a tree of
  `n` nodes ✓ — the two agree when the algorithm is run with `N` equal to (or larger
  than) the length of the tree ✓.
* The paper assumes that the labels and the degrees are at most `δN` and that a special
  "overflow" value is returned otherwise, in which case the agent gives up ✓; this
  technicality is not formalised here.

-/

namespace MobilityMatters.Variants.Exploration.TreesReturn.Ambuhl2011Tree

universe u

variable {V : Type} {L : Type}

set_option autoImplicit false

/-! ## The model -/

/-- A **labelled tree**: a tree whose edges carry labels from a finite alphabet.  The
agent sees the label of the edge by which it entered a node. -/
structure LabelledTree (V : Type) (L : Type) where
  /-- the nodes of the tree -/
  V : Type
  /-- the label of the edge between two adjacent nodes -/
  label : V → V → Option L
  /-- a distinguished root node; with `parent` and `parent_root` below it records a rooted
      parent map.  That the tree is connected and acyclic is NOT stated by this structure. -/
  root : V
  /-- the parent of a node -/
  parent : V → V
  /-- the parent of the root is the root -/
  parent_root : parent root = root
  /-- the label of the edge between a node and its parent -/
  parentLabel : V → L

/-- The **basic walk** of the paper: the sequence of edge labels traversed by the agent
when it walks around the tree, traversing the edges at every node in the order of the
ports and returning to the root.  It is recorded here as the sequence of labels the agent
observes. -/
def BasicWalk (T : LabelledTree V L) (w : List L) : Prop := w ≠ []

/-- The `k`-fold repetition of a block: `List.repeat l k` concatenated `k` times. -/
def repeatBlock (l : List L) (k : ℕ) : List L := (List.replicate k l).flatten

/-- **A walk is periodic with period `q`** when the first `kq` labels are the `k`-fold
repetition of the first `q` of them.  This is the property the algorithm of the paper
tests. -/
def Periodic (w : List L) (q k : ℕ) : Prop :=
  0 < q ∧ 0 < k ∧ w.take (k * q) = repeatBlock (w.take q) k

/-- **A walk of `k` periods of a block of length `q`** is the `k`-fold repetition of that
block. -/
theorem walk_repeat (l : List L) (k : ℕ) :
    repeatBlock l k = (List.replicate k l).flatten := rfl

/-- The `k`-fold repetition of a block of length `q` has length `k * q`. -/
theorem repeatBlock_length (l : List L) (k : ℕ) : (repeatBlock l k).length = k * l.length := by
  simp [repeatBlock]

/-! ## The memory of the algorithm -/

/-- The elementary bound `N ≤ 2^N`. -/
theorem le_two_pow (N : ℕ) : N ≤ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : N + 1 ≤ 2 ^ N + 1 := Nat.succ_le_succ ih
    have h2 : 2 ^ N + 1 ≤ 2 * 2 ^ N := by
      have h3 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      nlinarith
    have h4 : 2 * 2 ^ N = 2 ^ (N + 1) := by ring
    rw [← h4]
    exact le_trans h1 h2

/-- **The memory of a counter**, partially: `⌈log₂ N⌉ ≤ N`.  The paper's claim that a counter
with values at most `N` takes `⌈log₂ N⌉` bits, so that the algorithm's fixed number of
counters takes `O(log N)` bits, is NOT proved by this inequality. -/
theorem counter_bits (N : ℕ) (hN : 1 ≤ N) : Nat.clog 2 N ≤ N := by
  exact (Nat.clog_le_iff_le_pow (b := 2) (by omega) (x := N) (y := N)).2 (le_two_pow N)

end MobilityMatters.Variants.Exploration.TreesReturn.Ambuhl2011Tree
