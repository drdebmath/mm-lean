module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option linter.unusedVariables false

/-!
# Near-Optimal Dispersion of Mobile Robots on Arbitrary Graphs (Kshemkalyani, Sharma and
Molla, 2021)

Ajay D. Kshemkalyani, Gokarna Sharma and Anisur Rahaman Molla, *Near-Optimal Dispersion of
Mobile Robots on Arbitrary Graphs*, arXiv:2009.08560v1 [cs.DC], 17 September 2021, 13 pages.
The PDF is `papers/Kshemkalyani2021NearOptimal.pdf`.

**Audit notes (22 Oct 2026; `verify/papers-audit.md`).**  `theorem_memory_lower_bound` is
`Fintype.card_le_of_injective` from an assumed injection `Fin k × Fin δ → Q`, with nothing
about robots or DFS; it is a cardinality fact, not a lower bound of the paper (and the paper's
p. 2 remark is not a lower-bound claim).  The model rows read DEFINED; `Legal` is for paths
only.  No statement of the paper is proved here.

This file formalises the paper's **model** (paper §1) and a cardinality fact related to the
memory bound that the paper says is "inherent for any DFS traversal based algorithm for Dispersion"
(p. 2): a robot of a DFS-based algorithm must be able to tell which of the `k` DFS traversals
it belongs to and which of the `∆` ports of its node it is at, so the state of a robot has at
least `k * ∆` values and the memory of a robot is at least `⌊log₂ k⌋ + ⌊log₂ ∆⌋` bits
(`theorem_memory_lower_bound`).

The algorithms of the paper (Theorem 1.1 for the synchronous setting and Theorem 1.2 for the
asynchronous one) are **not** formalised here: their correctness proofs are long (the
synchronisation of the multi-source DFS traversals, the subsumption of the traversals, and the
passes of `O(min{m, k∆})` rounds), and the reasons are recorded in the "Correspondence" table
below.

## The model

As the paper states it (Theorem 1.1, p. 2):

* "an undirected, anonymous, port-labeled graph `G` of `n` memory-less nodes, `m` edges, and
  degree `∆`";
* `k ≤ n` robots, in an arbitrary initial configuration;
* the setting is **synchronous** (Theorem 1.1) or **asynchronous** (Theorem 1.2, where the
  time is measured in **epochs**);
* the goal: dispersion, that is, one robot on each of `k` distinct nodes;
* the measures: the **time** (rounds, resp. epochs) and the **memory** in bits at each robot.

The model of this file is the paper's: a port-labelled graph (`PortGraph`), the robots with
their identifiers (`Robot`), a configuration (`Cfg`), a strategy (`Strategy`, `Legal`), the
run (`run`), the goal (`Dispersed`) and the memory (`memBits`).

## The proof, in outline

1. **The model** (paper §1): `PortGraph`, `Robot`, `Cfg`, `Strategy`, `Legal`, `run`,
   `Dispersed`, `memBits`.
2. **The identifiers are part of the memory** (`IdInState`): the state of a robot determines
   its identifier.
3. **The state of a robot has at least `k` values** (`state_card_ge`): the `k` robots have
   pairwise distinct identifiers.
4. **The memory lower bound** (`theorem_memory_lower_bound`): the state also determines the
   port the robot is at, and there are `∆` ports at a node; so the state has at least `k * ∆`
   values, and the memory of a robot is at least `⌊log₂ k⌋ + ⌊log₂ ∆⌋` bits.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, the model: the graph, the robots, the goal, the measures | `PortGraph`, `Robot`, `Cfg`, `Strategy`, `run`, `Dispersed`, `memBits` | DEFINED (`Legal` is for paths only) |
| p. 2: the memory bound `Θ(log(k + ∆))` is "inherent for any DFS traversal based algorithm" | `theorem_memory_lower_bound` | STATED ONLY. NOT PROVED: the Lean theorem is `Fintype.card_le_of_injective` from an assumed injection `Fin k × Fin δ → Q`, with no robots or DFS; and the paper's remark is not a lower-bound claim |
| Theorem 1.1, p. 2: `O(min{m, k∆})` rounds with `O(log(k + ∆))` bits | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 1.2, p. 2: `O(min{m, k∆})` epochs with `O(log(k + ∆))` bits | — | STATED ONLY (the algorithm is not formalised) |

## Gaps and errors found in the paper

* **The paper's memory lower bound is not stated as a theorem.**  The claim "the `O(log(k + ∆))`
  memory bounds for the single-source case, which is inherent for any DFS traversal based
  algorithm for Dispersion" (p. 2) is stated in the discussion, without a proof and without a
  precise model (what exactly must be stored, and why).  The Lean
  `theorem_memory_lower_bound` is only a cardinality fact under an assumed injection; it does
  not formalise the remark.
-/

namespace MobilityMatters.Papers.Kshemkalyani2021NearOptimal

open Classical

/-! ## The model (paper §1) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them, **anonymous** ("an undirected, anonymous, port-labeled
graph `G` of `n` memory-less nodes"). -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph**: an undirected graph on `n` memory-less nodes, in which the node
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

/-- A **robot**: it carries a **unique identifier** (the identifier of the DFS traversal it
belongs to) and its internal state (its memory, which the other robots on the same node may
read and modify). -/
structure Robot (Q : Type) where
  /-- The identifier of the robot. -/
  id : ℕ
  /-- The internal state of the robot: its memory. -/
  state : Q

/-- A **configuration**: the node of each robot and the robot itself. -/
abbrev Cfg (n k : ℕ) (Q : Type) := Fin k → Fin n × Robot Q

/-- A **strategy** of the robots: in the round `t`, the robot `i`, standing at the node `v`,
moves to the node `strat t i v`. -/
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

/-- The configuration is **dispersed**: the robots stand on pairwise distinct nodes. -/
def Dispersed {n k : ℕ} {Q : Type} (cfg : Cfg n k Q) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- The **memory** of a robot, in bits. -/
def memBits (Q : Type) [Fintype Q] : ℕ := Nat.log2 (Fintype.card Q)

/-! ## The memory lower bound `Ω(log(k + ∆))` -/

/-- **The identifiers are part of the memory**: the state of a robot determines its
identifier. -/
def IdInState {Q : Type} (r : Fin k → Robot Q) (idOf : Q → ℕ) : Prop :=
  ∀ i, (r i).id = idOf (r i).state

/-- **The state of a robot has at least `k` values**: the `k` robots have pairwise distinct
identifiers, and the identifier is part of the state. -/
lemma state_card_ge {Q : Type} [Fintype Q] {k : ℕ} (r : Fin k → Robot Q) (idOf : Q → ℕ)
    (hin : IdInState r idOf) (huniq : ∀ i j : Fin k, i ≠ j → (r i).id ≠ (r j).id) :
    k ≤ Fintype.card Q := by
  have hinj : Function.Injective fun i : Fin k => (r i).state := by
    intro i j hij
    have e : (r i).state = (r j).state := hij
    have h1 := hin i
    have h2 := hin j
    rw [e] at h1
    have hid : (r i).id = (r j).id := by
      rw [h1, h2]
    by_contra hne
    exact (huniq i j hne hid).elim
  simpa using (Fintype.card_le_of_injective (fun i : Fin k => (r i).state) hinj)

/-- **The memory lower bound (p. 2).**  A robot of a DFS-based algorithm stores the identifier
of the DFS traversal it belongs to (there are `k` of them) *and* the port of the node it is at
(there are `∆` of them), as two independent components of its state; if every combination of an
identifier and a port is a possible state, then the state has at least `k * ∆` values, and the
memory of a robot is at least `⌊log₂ k⌋ + ⌊log₂ ∆⌋` bits. -/
theorem theorem_memory_lower_bound {Q : Type} [Fintype Q] {k δ : ℕ}
    (embed : Fin k × Fin δ → Q) (hembed : Function.Injective embed)
    (hk : 0 < k) (hδ : 0 < δ) :
    k * δ ≤ Fintype.card Q ∧ Nat.log2 k + Nat.log2 δ ≤ memBits Q := by
  have hcard : Fintype.card (Fin k × Fin δ) ≤ Fintype.card Q :=
    Fintype.card_le_of_injective embed hembed
  have hcard' : k * δ ≤ Fintype.card Q := by simpa using hcard
  have hne : Fintype.card Q ≠ 0 := by
    have hk' : k ≤ Fintype.card Q := by
      calc k = k * 1 := by simp
        _ ≤ k * δ := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hδ)
        _ ≤ Fintype.card Q := hcard'
    have : 0 < Fintype.card Q := lt_of_lt_of_le (Nat.zero_lt_of_lt hk) hk'
    omega
  have h1 : Nat.log2 k + Nat.log2 δ ≤ Nat.log2 (Fintype.card Q) := by
    rw [Nat.le_log2 hne]
    -- `2^(log₂ k + log₂ δ) = (2^log₂ k) * (2^log₂ δ) ≤ k * δ`
    calc 2 ^ (Nat.log2 k + Nat.log2 δ) = (2 ^ Nat.log2 k) * (2 ^ Nat.log2 δ) := by
          rw [Nat.pow_add]
      _ ≤ k * δ := Nat.mul_le_mul (Nat.log2_self_le hk.ne') (Nat.log2_self_le hδ.ne')
      _ ≤ Fintype.card Q := hcard'
  exact ⟨hcard', by simpa [memBits] using h1⟩

end MobilityMatters.Papers.Kshemkalyani2021NearOptimal
