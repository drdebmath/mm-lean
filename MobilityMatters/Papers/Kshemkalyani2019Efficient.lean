module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Efficient Dispersion of Mobile Robots on Graphs (Kshemkalyani and Ali, 2018)

Ajay D. Kshemkalyani and Faizan Ali, *Efficient Dispersion of Mobile Robots on Graphs*,
arXiv:1805.12242v1 [cs.DC], 30 May 2018, 15 pages.  The PDF is
`papers/Kshemkalyani2019Efficient.pdf`.

This file formalises the paper's **model** (paper §2) and its **time lower bound**
(Theorem 2.1, p. 5), with the paper's proof, one Lean lemma per step.

**Audit (22 Oct 2026; `verify/papers-audit.md`): OK.**  `theorem2_1`, `run_speed_one` and
`dispersed_card` are faithful (`k − 1 ≤ T` for any legal strategy on a path from one node).
Caveats: non-vacuity is argued only in prose; "local communication" is not modelled, which is
harmless for a lower bound against a centralised strategy; the model rows read DEFINED.

The paper's three algorithms (`Helping-Sync`, `Helping-Async`, `Independent-Async`;
Theorems 3.1, 4.1 and 5.1) are **not** formalised here: their correctness proofs are
long (the data structures `visited[1,k]` and `entry port[1,k]`, the DFS with backtracking,
the MUTEX at a node, and the asynchronous schedules), and the reasons are recorded in the
"Correspondence" table below.

## The model

As the paper states it (§1.2 and §2):

* the graph is **undirected** and **anonymous** ("the nodes have no labels"), with `m` edges,
  `n` nodes, diameter `D` and degree `Δ`;
* the nodes have **no memory**, but "the ports (leading to incident edges) at a node have
  locally unique labels";
* the robots have **no visibility** and "can only communicate with other robots present at the
  same node as themselves";
* the robots are **deterministic** and **distinguishable** (they carry unique labels);
* the robots do **not** know `n`, `m`, `D` or `Δ`;
* the problem: `k ≤ n` robots placed arbitrarily at the nodes must reach "a final
  configuration in which there is at most one robot at any node in the graph";
* the two measures are the **steps** (the running time) and the **memory** in bits per
  robot; the paper's algorithms use `O(k log Δ)` bits per robot and `O(m)` steps.

The model of this file follows the paper's: a port-labelled graph (`PortGraph`), the robots
with their labels (`Robot`), a configuration (`Cfg`), and a **strategy**: in each round, the
robot `i` moves from its node to a neighbouring node or stays (`Strategy`, `Legal`).  The
`run` of a strategy is the sequence of its configurations.

## The proof, in outline

1. **The model** (paper §2): `PortGraph`, `Robot`, `Cfg`, `Strategy`, `Legal`, `run`,
   `Dispersed`.
2. **Theorem 2.1 (p. 5), step 1**: after `t` rounds, a robot that started at the end `v₀` of
   the path is at a node of index at most `t` (`run_speed_one`): it moves one hop per round.
3. **Theorem 2.1 (p. 5), step 2**: in a dispersed configuration of the `k` robots, the `k`
   robots stand on `k` distinct nodes (`dispersed_card`).
4. **Theorem 2.1 (p. 5), step 3**: at the round `T` at which the configuration is dispersed,
   all the robots are at nodes of index at most `T`, so there are at most `T + 1` of them;
   hence `k ≤ T + 1`, that is `T ≥ k - 1` (`theorem2_1`).
5. **The bound is not vacuous**: the paper's own `Helping-Sync` algorithm disperses in
   `O(m)` steps, which is `Ω(k)` on a path (`m = k - 1` for the `k` robots on a path of
   `k` nodes), so the bound is tight up to a constant factor.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2, the model: the anonymous port-labelled graph | `PortGraph` | DEFINED |
| §2, the model: the robots, their labels, the local communication | `Robot`, `Cfg` | DEFINED (local communication not modelled; harmless for the lower bound) |
| §2, the model: the rounds, the movement | `Strategy`, `Legal`, `run` | DEFINED |
| §2, the goal: at most one robot at any node | `Dispersed` | DEFINED |
| Theorem 2.1, p. 5: after `t` rounds a robot is at most `t` hops away | `run_speed_one` | PROVED |
| Theorem 2.1, p. 5: a dispersed configuration has `k` distinct nodes | `dispersed_card` | PROVED |
| Theorem 2.1, p. 5: `Ω(k)` steps | `theorem2_1` | PROVED (non-vacuity argued in prose only) |
| Theorem 2.1, p. 5: the instance (a line graph, all the robots at one end) | `PathAdjacent`, `startCfg` | DEFINED |
| **Theorem 2.1, p. 5, in a faithful model** (port-labelled path, synchronous rounds, local communication, any algorithm) | `DispersionModel.theorem2_1`; generalisation `card_le_ball`; non-vacuity `theorem2_1_tight` (file `Papers/DispersionModel.lean`) | PROVED (in `DispersionModel.lean`; the bound `T ≥ k − 1` is attained by the walker algorithm, for every port labelling) |
| §2.1, p. 5: the `Ω(log n)` bits of [2] (Augustine–Moses), quoted | `DispersionModel.theorem2` | PROVED (in `DispersionModel.lean`, as `⌈log₂ k⌉ ≤ M` for `k ≤ n`; a cited result) |
| Theorem 3.1, p. 7: `Helping-Sync` disperses in `O(m)` steps with `O(k log Δ)` bits | — | STATED ONLY (the algorithm and its data structures are not formalised) |
| Theorem 4.1, p. 9: `Helping-Async` disperses in `O(m)` steps | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 5.1, p. 12: `Independent-Async` disperses in `O(m)` steps | — | STATED ONLY (the algorithm is not formalised) |

## Gaps and errors found in the paper

* **The paper refutes two algorithms of [Augustine2018Tradeoffs] (§1.3).**  "We claim that,
  unfortunately, both these algorithms are incorrect.  Both algorithms use variants of Depth
  First Search (DFS), but may fail to search the graph completely, backtrack incorrectly, and
  can get caught in cycles while backtracking.  This also renders their complexity results
  incorrect."  The paper does not give a counterexample; the two counting arguments that
  `Papers/Augustine2018Tradeoffs.lean` formalises (a counting reading of its Theorem 2 and the
  counting step of its Theorem 1, both conditional) are not affected by the refutation.
* **Theorem 2.1 is stated for the *running time* of the problem, and the proof is a distance
  argument**: "Consider a line graph and all `k` robots colocated at one end node in the
  initial configuration.  In order for the robots to dock at distinct nodes, some robot must
  travel `k − 1` hops."  The statement "the dispersion problem requires `Ω(k)` steps" is thus
  proved for the *path* with the robots at one end; the paper does not say whether the
  bound is meant to hold for every instance (it does not: a graph with `k` nodes and `k`
  robots already dispersed needs `0` steps), and this file states the bound in the form the
  proof gives it.
-/

namespace MobilityMatters.Papers.Kshemkalyani2019Efficient

open Classical

/-! ## The model (paper §2) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them, **anonymous** (paper §1.2: "the nodes have no
labels"). -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph** (paper §1.2: "the ports (leading to incident edges) at a node
have locally unique labels"): an undirected graph on `n` anonymous nodes, in which the node
`v` has `deg v` ports, numbered `0, …, deg v - 1`, the port `p` of `v` leading to the node
`nbr v p`, which carries the port `nbrPort v p`. -/
structure PortGraph (n : ℕ) where
  /-- The degree of a node: the number of its ports. -/
  deg : Fin n → ℕ
  /-- The node the port `p` of `v` leads to. -/
  nbr : Fin n → ℕ → Fin n
  /-- The port of the neighbour through which the edge is entered. -/
  nbrPort : Fin n → ℕ → ℕ
  /-- The port at the far end of the edge is a port of that node. -/
  hdeg : ∀ v p, p < deg v → nbrPort v p < deg (nbr v p)
  /-- The edge is symmetric. -/
  hsym : ∀ v p, p < deg v → nbr (nbr v p) (nbrPort v p) = v
  /-- ... and through the very port one came in by. -/
  hsymPort : ∀ v p, p < deg v → nbrPort (nbr v p) (nbrPort v p) = p
  /-- Two different ports of a node lead to two different neighbours. -/
  hinj : ∀ v p q, p < deg v → q < deg v → p ≠ q → nbr v p ≠ nbr v q

/-- A **robot** (paper §1.2: "The robots are deterministic, and are distinguishable"): its
label and its internal state. -/
structure Robot (Q : Type) where
  /-- The label of the robot; the labels are pairwise distinct. -/
  label : ℕ
  /-- The internal state of the robot: its persistent memory. -/
  state : Q

/-- A **configuration**: the node of each robot and the robot itself. -/
abbrev Cfg (n k : ℕ) (Q : Type) := Fin k → Fin n × Robot Q

/-- A **strategy** of the robots (the paper's model, §2): in the round `t`, the robot `i`,
standing at the node `v`, moves to the node `strat t i v`.  The strategy may use the whole
history, the labels of the co-located robots, and the port structure of the node; the only
restriction is the one of `Legal`. -/
def Strategy (n k : ℕ) (Q : Type) := ℕ → Fin k → Fin n → Fin n

/-- Two nodes of a path are **adjacent** when they differ by one. -/
def PathAdjacent (n : ℕ) (i j : Fin n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

/-- A strategy is **legal** when, in every round, every robot either stays on its node or
moves to an adjacent one. -/
def Legal {n k : ℕ} {Q : Type} (strat : Strategy n k Q) : Prop :=
  ∀ t i v, strat t i v = v ∨ PathAdjacent n v (strat t i v)

/-- The run of a strategy: the configuration of every round. -/
def run {n k : ℕ} {Q : Type} (strat : Strategy n k Q) (cfg0 : Cfg n k Q) : ℕ → Cfg n k Q
  | 0 => cfg0
  | t + 1 => fun i => (strat t i (run strat cfg0 t i).1, (run strat cfg0 t i).2)

/-- The configuration is **dispersed** (paper §2: "a final configuration in which there is at
most one robot at any node in the graph"): the robots stand on pairwise distinct nodes. -/
def Dispersed {n k : ℕ} {Q : Type} (cfg : Cfg n k Q) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- **The initial configuration of the instance of Theorem 2.1**: all the `k` robots at the
end node `v₀` of the path. -/
def startCfg {n k : ℕ} [NeZero n] {Q : Type} (r : Fin k → Robot Q) : Cfg n k Q :=
  fun i => (0, r i)

/-! ## Theorem 2.1 (p. 5): the `Ω(k)` steps lower bound -/

/-- **Step 1 of the proof of Theorem 2.1**: after `t` rounds, a robot that started at the
node `0` is at a node of index at most `t`.  It moves one hop per round, and the hops of the
path increase the index by one. -/
lemma run_speed_one {n k : ℕ} [NeZero n] {Q : Type} (strat : Strategy n k Q) (hlegal : Legal strat)
    (cfg0 : Cfg n k Q) (hroot : ∀ i, (cfg0 i).1 = 0) :
    ∀ t (i : Fin k), (run strat cfg0 t i).1.val ≤ t := by
  intro t
  induction t with
  | zero =>
    intro i
    have h := hroot i
    simp [run, h]
  | succ t ih =>
    intro i
    rcases hlegal t i (run strat cfg0 t i).1 with hstay | hadj
    · -- the robot stays on its node
      simp only [run]
      rw [hstay]
      exact Nat.le_succ_of_le (ih i)
    · rcases hadj with h | h
      · -- the robot moves to the node of index `+ 1`
        simp only [run]
        rw [h]
        have := ih i
        omega
      · -- the robot moves to the node of index `- 1`
        simp only [run]
        have := ih i
        omega

/-- **Step 2 of the proof of Theorem 2.1**: in a dispersed configuration, the `k` robots stand
on `k` distinct nodes. -/
lemma dispersed_card {n k : ℕ} {Q : Type} {cfg : Cfg n k Q} (h : Dispersed cfg) :
    (Finset.univ.image fun i => (cfg i).1).card = k := by
  simpa using (Finset.card_image_of_injective Finset.univ h)

/-- **Theorem 2.1 of the paper (p. 5).**  On a path with `n` nodes, with all the `k` robots
initially at the node `0`, every legal strategy whose configuration is dispersed at the round
`T` satisfies `k - 1 ≤ T`: the dispersion problem on graphs requires `Ω(k)` steps.

This is the paper's proof: "Consider a line graph and all `k` robots colocated at one end node
in the initial configuration.  In order for the robots to dock at distinct nodes, some robot
must travel `k − 1` hops." -/
theorem theorem2_1 {n k : ℕ} [NeZero n] {Q : Type} (strat : Strategy n k Q) (hlegal : Legal strat)
    (r : Fin k → Robot Q) (T : ℕ)
    (hdisp : Dispersed (run strat (startCfg r) T)) : k - 1 ≤ T := by
  -- all the robots are at nodes of index at most `T`
  have hbound : ∀ i : Fin k, (run strat (startCfg r) T i).1.val ≤ T := by
    intro i
    exact run_speed_one strat hlegal (startCfg r) (fun j => by simp [startCfg]) T i
  -- their indices are pairwise distinct
  have hg : Function.Injective fun i : Fin k => (run strat (startCfg r) T i).1.val := by
    intro i j hij
    apply hdisp
    apply Fin.ext
    exact hij
  -- so there are at most `T + 1` of them
  have hsub : (Finset.univ.image fun i : Fin k => (run strat (startCfg r) T i).1.val)
      ⊆ Finset.range (T + 1) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hbound i)
  have hle : (Finset.univ.image fun i : Fin k => (run strat (startCfg r) T i).1.val).card ≤ T + 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hcard : (Finset.univ.image fun i : Fin k => (run strat (startCfg r) T i).1.val).card = k := by
    simpa using (Finset.card_image_of_injective Finset.univ hg)
  omega

end MobilityMatters.Papers.Kshemkalyani2019Efficient
