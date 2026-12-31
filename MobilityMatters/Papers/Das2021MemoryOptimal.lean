module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedVariables false

/-!
# Memory Optimal Dispersion by Anonymous Mobile Robots (Das, Bose and Sau, 2020)

Archak Das, Kaustav Bose and Buddhadeb Sau, *Memory Optimal Dispersion by Anonymous Mobile
Robots*, arXiv:2008.00701v2 [cs.DC], 4 December 2020, 14 pages.  The PDF is
`papers/Das2021MemoryOptimal.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* **The coin is never flipped**: `step` copies `coin` unchanged forever, from one common
  `initCoin`, so the Lean model is deterministic, which defeats the paper's point.
* There is no entry port and no degree in what a robot sees, though Algorithm 1 uses both.
* The view is the full multiset of co-located `(state, coin)`, but the paper's robots cannot
  see each other in that way.
* `Dispersed` omits termination, and the rooted start is not imposed; `run` is unused.
* `memory_lower_bound` is plain cardinality (a surjection `Q → Fin δ` gives `δ ≤ |Q|`), with no
  robots or algorithm, and it was mislabelled: the paper's Theorem 6 is the `O(log ∆)` *upper*
  bound.
No statement of the paper is proved in this file.

This file gives a model meant to be the paper's (paper §2; WRONG MODEL, see above) and a
cardinality fact related to the memory of its main result (Theorem 6, p. 12: "Algorithm 1
requires `O(log ∆)` bits of memory at each robot and this is optimal in terms of memory").

The paper's algorithm (Algorithm 1, the three-stage DFS of the anonymous robots) and its
correctness proofs (Theorems 1 to 5) are **not** formalised here; the reasons are recorded in
the "Correspondence" table below.

## The model

As the paper states it (§1 and §2):

* the graph `G` has `n` nodes, `m` edges, diameter `D` and maximum degree `∆`; it is
  **anonymous** ("the nodes have no labels"), and the ports of a node have locally unique
  labels;
* the `k ≤ n` robots are **anonymous** ("they do not have any unique identifiers"), and they
  are initially placed at a node of the graph;
* the robots may use a **fair coin** to generate random bits; "the problem can be solved even
  by anonymous robots if each robot is given access to a fair coin";
* the robots have **no visibility** of the graph and can only communicate with the robots on
  their own node;
* the goal: "a configuration in which each robot is at a distinct node of the graph";
* the measure: the **memory** in bits at each robot; the paper's algorithm uses `O(log ∆)`
  bits, which is optimal.

The model of this file is the anonymous one: a robot carries a state of a finite type `Q` (its
persistent memory) and draws a coin from a type `R` in each round; its **view** is the
multiset of the `(state, coin)` of the other active robots at its node.  The memory of an
algorithm is `memBits Q = ⌊log₂ |Q|⌋` bits.

## The proof, in outline

1. **The model** (paper §2): `PortGraph`, `Agent`, `Cfg`, `view`, `Rule`, `Algo`, `run`,
   `Dispersed`, `memBits`.
2. **The port needs `⌈log₂ ∆⌉` bits** (`portBits`, `portBits_spec`): the port a robot entered
   by is a number below `∆`, and `∆ ≤ 2^(⌈log₂ ∆⌉)`.
3. **A cardinality fact** (`memory_lower_bound`): a surjection `Q → Fin ∆` gives `∆ ≤ |Q|`
   and `⌊log₂ ∆⌋ ≤ memBits Q`.  There are no robots and no algorithm in the statement, so it
   is not the `Ω(log ∆)` bound that the paper quotes from Molla and Moses (TAMC 2019).
4. **The upper bound** (`Theorem 6`): the algorithm stores the entry port, the parent port, the
   child port, the direction and the role of the robot, that is `O(log ∆)` bits; the algorithm
   itself is not formalised here.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2, the model: the anonymous port-labelled graph | `PortGraph` | DEFINED |
| §2, the model: the anonymous robots, their state and their coin | `Agent`, `view`, `Rule`, `step`, `run` | DEFINED, WRONG MODEL (the coin is never flipped; no entry port or degree; the view shows co-located states) |
| §2, the goal: each robot at a distinct node | `Dispersed` | DEFINED (omits termination; rooted start not imposed) |
| §2, the measure: the memory in bits at each robot | `memBits` | DEFINED |
| §1, the port is encoded in `⌈log₂ ∆⌉` bits | `portBits`, `portBits_spec` | PROVED (true arithmetic, not a statement of the paper) |
| §1: the `Ω(log ∆)` bits lower bound (quoted from Molla–Moses; not the paper's Theorem 6) | `memory_lower_bound` | STATED ONLY. NOT PROVED: the Lean theorem is plain cardinality (`δ ≤ |Q|` from an assumed surjection `Q → Fin δ`), with no robots or algorithm |
| §1.2: the `Ω(log k)` bits lower bound of [2] (Augustine–Moses, deterministic), quoted | `DispersionModel.theorem2` (file `Papers/DispersionModel.lean`) | PROVED (in `DispersionModel.lean`; a cited result, for deterministic robots) |
| §1.2: the time lower bound of [2], quoted as `Ω(log D)` | `DispersionModel.omegaD` | PROVED (in `DispersionModel.lean`, in the stronger form `Ω(D)` that [2] proves, for `k = n`; a cited result) |
| Abstract: anonymous deterministic robots cannot disperse (a result of Molla–Moses) | `DispersionModel.anonymous_impossible` | PROVED (in `DispersionModel.lean`, for the rooted start with `k ≥ 2`; a cited result) |
| Theorem 6, p. 12: the `O(log ∆)` bits upper bound (Algorithm 1) | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 1, p. 8: the state of the first stage of the DFS | — | STATED ONLY |
| Theorem 2, p. 9: the state of the second stage | — | STATED ONLY |
| Theorem 3, p. 10: the settled robots have terminated by round `t₂ + t₁` | — | STATED ONLY |
| Theorem 4, p. 11: `rL` terminates at `vL` | — | STATED ONLY |
| Theorem 5, p. 11: Algorithm 1 is correct | — | STATED ONLY |

## Gaps and errors found in the paper

* **The `Ω(log ∆)` lower bound is quoted, not proved.**  The paper says: "it is known that the
  robots require `Ω(log ∆)` bits of memory to achieve dispersion, where `∆` is the maximum
  degree of `G`" — the reference is Molla and Moses (TAMC 2019).  The Lean
  `memory_lower_bound` is only a cardinality fact under an assumed surjection from states to
  ports; it is not that bound (the argument of Molla and Moses is a symmetry argument on the
  ports).
* **The claim of the abstract that the problem is unsolvable for anonymous deterministic
  robots** ("If the robots are anonymous, i.e., they do not have any unique identifiers, then
  the problem is not solvable by any deterministic algorithm") is a theorem of Molla and Moses
  (TAMC 2019), proved in this library in
  `MobilityMatters/Theorems/DispersionRingInvisible.lean`; it is not re-proved here.
-/

namespace MobilityMatters.Papers.Das2021MemoryOptimal

open Classical

/-! ## The model (paper §2) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them, **anonymous** (paper §1: "the nodes have no
labels"). -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph**: an undirected graph on `n` anonymous nodes, in which the node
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

/-- A **robot** (paper §2): an **anonymous** robot, that is, it carries **no identifier**; it
has a state (its persistent memory) and it draws a coin from the type `R` in each round. -/
structure Agent (Q R : Type) where
  /-- The internal state of the robot: its persistent memory. -/
  state : Q
  /-- The coin the robot draws in the current round. -/
  coin : R

/-- A **configuration**: the node of each robot and the robot itself. -/
abbrev Cfg (n k : ℕ) (Q R : Type) := Fin k → Fin n × Agent Q R

/-- **Audit (22 Oct 2026):** the paper's robots do not see the co-located states in this way;
this view is not the paper's.

The **view** of the robot `i`: the multiset of the `(state, coin)` of the **other** robots
at its node -- this is what the robots exchange in the communication step of the round (paper
§2: the robots "can only communicate with other robots present at the same node").  The
robots are anonymous: the view does not tell the robot apart from the others. -/
def view {Q R : Type} (cfg : Cfg n k Q R) (i : Fin k) : Multiset (Q × R) :=
  ((Finset.univ.filter fun j => j ≠ i ∧ (cfg j).1 = (cfg i).1).val.map
    fun j => ((cfg j).2.state, (cfg j).2.coin))

/-- The transition rule of an algorithm: from its own state, its own coin and its view, a
robot computes its next state and the port it leaves by. -/
structure Rule (n : ℕ) (Q R : Type) where
  /-- The next state and the port to leave by; `none` means "stay on the node". -/
  next : Q → R → Multiset (Q × R) → Q × Option ℕ

/-- An algorithm: the initial state of a robot, its initial coin and its rule. -/
structure Algo (n : ℕ) (Q R : Type) where
  /-- The initial state of a robot. -/
  initState : Q
  /-- The initial coin of a robot. -/
  initCoin : R
  /-- The transition rule. -/
  rule : Rule n Q R

/-- One round, for the robot `i`.  **Audit (22 Oct 2026):** the coin is copied unchanged, so
no coin is ever flipped and the model is deterministic (WRONG MODEL). -/
def step (G : PortGraph n) {Q R : Type} (A : Algo n Q R) (cfg : Cfg n k Q R) (i : Fin k) :
    Fin n × Agent Q R :=
  let out := A.rule.next (cfg i).2.state (cfg i).2.coin (view cfg i)
  match out.2 with
  | none => ((cfg i).1, ⟨out.1, (cfg i).2.coin⟩)
  | some p => (G.nbr (cfg i).1 p, ⟨out.1, (cfg i).2.coin⟩)

/-- The run of the robots, in synchronous rounds. -/
def run (G : PortGraph n) {Q R : Type} (A : Algo n Q R) (cfg0 : Cfg n k Q R) : ℕ → Cfg n k Q R
  | 0 => cfg0
  | t + 1 => fun i => step G A (run G A cfg0 t) i

/-- The configuration is **dispersed** (paper §1: "a configuration in which each robot is at a
distinct node of the graph"). -/
def Dispersed {n k : ℕ} {Q R : Type} (cfg : Cfg n k Q R) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- The **memory** of a robot, in bits (paper §1): the number of bits its state needs. -/
def memBits (Q : Type) [Fintype Q] : ℕ := Nat.log2 (Fintype.card Q)

/-! ## The memory: the port needs `⌈log₂ ∆⌉` bits -/

/-- The number of bits needed to store a port of a node of degree `∆`: `⌈log₂ ∆⌉`. -/
def portBits (δ : ℕ) : ℕ := Nat.log2 δ + 1

/-- **A port of a node of degree `∆` fits in `portBits ∆` bits**: `∆ ≤ 2^(portBits ∆)`. -/
lemma portBits_spec (δ : ℕ) (hδ : 0 < δ) : δ ≤ 2 ^ portBits δ := by
  unfold portBits
  have h1 : δ < 2 ^ (Nat.log2 δ + 1) := Nat.lt_log2_self
  omega

/-- **A cardinality fact.**  A surjection `portOf : Q → Fin δ` gives `δ ≤ |Q|` and
`⌊log₂ δ⌋ ≤ memBits Q`.

**Audit (22 Oct 2026):** an earlier docstring called this "the memory lower bound (Theorem 6
of the paper)".  It is not: there are no robots or algorithm in the statement, and the
paper's Theorem 6 is the `O(log ∆)` *upper* bound.  The `Ω(log ∆)` lower bound (quoted from
Molla and Moses) is NOT PROVED here. -/
theorem memory_lower_bound {Q : Type} [Fintype Q] {δ : ℕ} (hδ : 0 < δ)
    (portOf : Q → Fin δ) (hsurj : Function.Surjective portOf) :
    δ ≤ Fintype.card Q ∧ Nat.log2 δ ≤ memBits Q := by
  have hcard : Fintype.card (Fin δ) ≤ Fintype.card Q :=
    Fintype.card_le_of_surjective portOf hsurj
  have hcard' : δ ≤ Fintype.card Q := by simpa using hcard
  have hne : Fintype.card Q ≠ 0 := by
    have : 0 < Fintype.card (Fin δ) := by rw [Fintype.card_fin]; exact hδ
    omega
  have h1 : Nat.log2 δ ≤ Nat.log2 (Fintype.card Q) := by
    rw [Nat.le_log2 hne]
    exact le_trans (Nat.log2_self_le (by omega)) hcard'
  exact ⟨hcard', h1⟩
