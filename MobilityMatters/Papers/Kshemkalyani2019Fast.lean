module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedVariables false

/-!
# Efficient Dispersion of Mobile Robots on Arbitrary Graphs and Grids (Kshemkalyani, Molla and
Sharma, 2019)

Ajay D. Kshemkalyani, Anisur Rahaman Molla and Gokarna Sharma, *Efficient Dispersion of Mobile
Robots on Arbitrary Graphs and Grids*, arXiv:1812.05352v3 [cs.DC], 27 April 2019, 14 pages.
The PDF is `papers/Kshemkalyani2019Fast.pdf`.

**Audit notes (22 Oct 2026; `verify/papers-audit.md`).**
* The `Ω(k)` time bound (`theorem_time_lower_bound`) is genuinely proved (same caveats as in
  `Kshemkalyani2019Efficient`), but it is the result of the cited earlier paper
  ([Kshemkalyani2019Efficient], Theorem 2.1), not of this paper.
* The `Ω(log k)` memory bound (`theorem_memory_lower_bound`) is only a pigeonhole fact,
  CONDITIONAL on `IdInState` (the hypothesis puts the `k` distinct IDs into the state); it is
  not a lower bound of the paper.
* An earlier "gap" (that Theorem 1.2 says `O(min(k, n))`) was a `pdftotext` artefact and is
  withdrawn: the PDF has `O(min(k, √n))`.

This file formalises the paper's **model** (paper §2, "Model Details and Preliminaries") and
two **lower bounds** related to the paper's results:

* the **time lower bound** `Ω(k)` (the paper: "the runtime of our algorithm is optimal (up to
  a `O(log k)` factor) in constant-degree arbitrary graphs", and, for the grids, "in grid,
  time lower bound is `Ω(D) = Ω(√n)` for `k = Ω(n)`"): with `k` robots at one end of a path,
  dispersion needs `k - 1` rounds (`theorem_time_lower_bound`);
* the **memory lower bound** `Ω(log k)` that follows from the unique identifiers of the
  robots ("Each robot has a unique `⌈log k⌉`-bit ID taken from `[1, k]`"): the `k` distinct
  identifiers are part of the memory of the robots, so the state of a robot has at least `k`
  values (`theorem_memory_lower_bound`).

The two algorithms of the paper (the synchronised parallel DFS for arbitrary graphs,
Theorem 1.1, and the grid algorithm, Theorem 1.2) are **not** formalised here: their
correctness proofs (Lemma 3.1, Lemma 4.1 and the sub-component machinery of §4) are long,
and the reasons are recorded in the "Correspondence" table below.

## The model

As the paper states it (§2):

* the graph `G` is **connected**, unweighted, undirected and **anonymous** ("nodes do not have
  identifiers but, at any node, its incident edges are uniquely identified by a label (aka
  port number)"); the nodes have **no memory**; "any number of robots are allowed to move
  along an edge at any time";
* the `k ≤ n` robots are placed arbitrarily on the nodes, one or more robots may occupy the
  same node, and each robot has a **unique `⌈log k⌉`-bit ID** taken from `[1, k]`;
* a robot has **no visibility** and "can only communicate with other robots present on the
  same node"; when it moves from `u` to `v` "it is aware of the port of `u` it used to leave `u`
  and the port of `v` it used to enter `v`"; the memory of a robot may be read and modified by
  the other robots on the same node;
* each robot knows `m`, `n`, `∆` and `k`;
* the setting is **synchronous**: every robot is active in every "Communicate-Compute-Move"
  cycle, and a cycle is a round;
* the **goal** (Definition 1): "the robots reposition autonomously to reach a configuration
  where each robot is on a distinct node of `G`";
* the two measures: the **time** (the number of rounds) and the **memory** (the number of bits
  stored at each robot).

## The proof, in outline

1. **The model** (paper §2): `PortGraph`, `Robot`, `Cfg`, `Strategy`, `Legal`, `run`,
   `Dispersed`, `memBits`.
2. **The time lower bound** (`theorem_time_lower_bound`): after `t` rounds a robot that
   started at the end of the path is at most `t` hops away (`run_speed_one`); a dispersed
   configuration has `k` distinct nodes (`dispersed_card`); hence the round at which the
   configuration is dispersed is at least `k - 1`.
3. **The memory lower bound** (`theorem_memory_lower_bound`): the `k` robots have `k` distinct
   identifiers, and the identifier is part of the memory of the robot, so the state of a robot
   has at least `k` values (`state_card_ge`), and the memory of a robot is at least `⌊log₂ k⌋`
   bits.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2, the model: the connected, anonymous, port-labelled graph | `PortGraph` | DEFINED |
| §2, the model: the robots, their unique identifiers, the local communication | `Robot`, `Cfg` | DEFINED |
| §2, the model: the synchronous rounds and the movement | `Strategy`, `Legal`, `run` | DEFINED |
| Definition 1, p. 5: the goal of dispersion | `Dispersed` | DEFINED |
| §2, the measure: the memory in bits at each robot | `memBits` | DEFINED |
| §1: the `Ω(k)` time lower bound (cited from [Kshemkalyani2019Efficient], Theorem 2.1) | `theorem_time_lower_bound` | PROVED (a cited result, not this paper's) |
| §2: the `Ω(log k)` memory lower bound (the identifiers) | `theorem_memory_lower_bound` | PROVED (CONDITIONAL: `IdInState`). A pigeonhole fact (`k` distinct IDs in the state give `k ≤ |Q|`), not the paper's bound |
| §1, Table 1-2: the `Ω(log k)` memory lower bound (cited from [1], Augustine–Moses), in a faithful model | `DispersionModel.theorem2` (file `Papers/DispersionModel.lean`) | PROVED (in `DispersionModel.lean`; a cited result; the `log ∆` part of Table 1's `Ω(log(max(k, ∆)))` is NOT STATED) |
| §1: the `Ω(k)` time lower bound, in a faithful model | `DispersionModel.theorem2_1`, `theorem2_1_tight` | PROVED (in `DispersionModel.lean`; a cited result) |
| §1, p. 3: the `Ω(D)` time lower bound "in any graph" (cited from [1]) | `DispersionModel.omegaD` | PROVED (in `DispersionModel.lean`, for `k = n`; a cited result) |
| Theorem 1.1, p. 3: `O(min(m, k∆) · log k)` rounds with `O(log n)` bits | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 1.2, p. 3: `O(min(k, √n))` rounds on a grid with `Θ(log k)` bits | — | STATED ONLY (the algorithm is not formalised) |
| Lemma 3.1, p. 6: the DFS traversal settles the robots | — | STATED ONLY |
| Lemma 4.1 and §4: the sub-component machinery | — | STATED ONLY |

## Gaps and errors found in the paper

* **Withdrawn after the audit (22 Oct 2026).**  An earlier version of this section claimed that
  Theorem 1.2 (p. 3) says `O(min(k, n))` while the abstract says `O(min(k, √n))`.  That was a
  `pdftotext` artefact: the PDF has `O(min(k, √n))` in both places.  No error is claimed.
-/

namespace MobilityMatters.Papers.Kshemkalyani2019Fast

open Classical

/-! ## The model (paper §2) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them, **anonymous** (paper §2: "nodes do not have
identifiers"). -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph** (paper §2): an undirected graph on `n` anonymous nodes, in which
the node `v` has `deg v` ports, numbered `0, …, deg v - 1`, the port `p` of `v` leading to the
node `nbr v p`, which carries the port `nbrPort v p`. -/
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

/-- A **robot** (paper §2): it carries a **unique identifier** ("a unique `⌈log k⌉`-bit ID
taken from `[1, k]`") and its internal state (its memory, which the other robots on the same
node may read and modify). -/
structure Robot (Q : Type) where
  /-- The identifier of the robot: the robots are pairwise distinguishable. -/
  id : ℕ
  /-- The internal state of the robot: its memory. -/
  state : Q

/-- A **configuration**: the node of each robot and the robot itself. -/
abbrev Cfg (n k : ℕ) (Q : Type) := Fin k → Fin n × Robot Q

/-- A **strategy** of the robots (paper §2, the "Compute" step): in the round `t`, the robot
`i`, standing at the node `v`, moves to the node `strat t i v`. -/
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

/-- The configuration is **dispersed** (paper, Definition 1: "a configuration where each robot
is on a distinct node of `G`"). -/
def Dispersed {n k : ℕ} {Q : Type} (cfg : Cfg n k Q) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- The **memory** of a robot, in bits (paper §2: "Memory comes from a single source -- the
number of bits stored at each robot"). -/
def memBits (Q : Type) [Fintype Q] : ℕ := Nat.log2 (Fintype.card Q)

/-- The initial configuration of the instance of the time lower bound: all the `k` robots at
the node `0` of the path. -/
def startCfg {n k : ℕ} [NeZero n] {Q : Type} (r : Fin k → Robot Q) : Cfg n k Q := fun i => (0, r i)

/-! ## The time lower bound `Ω(k)` -/

/-- **Step 1**: after `t` rounds, a robot that started at the node `0` is at a node of index
at most `t`: it moves one hop per round. -/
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
    · simp only [run]
      rw [hstay]
      exact Nat.le_succ_of_le (ih i)
    · rcases hadj with h | h
      · simp only [run]
        rw [h]
        have := ih i
        omega
      · simp only [run]
        have := ih i
        omega

/-- **Step 2**: in a dispersed configuration, the `k` robots stand on `k` distinct nodes. -/
lemma dispersed_card {n k : ℕ} {Q : Type} {cfg : Cfg n k Q} (h : Dispersed cfg) :
    (Finset.univ.image fun i => (cfg i).1).card = k := by
  simpa using (Finset.card_image_of_injective Finset.univ h)

/-- **The `Ω(k)` time lower bound** (the paper, §1: the runtime of Theorem 1.1 "is optimal
(up to a `O(log k)` factor) in constant-degree arbitrary graphs").  On a path with `n` nodes,
with all the `k` robots initially at the node `0`, every legal strategy whose configuration is
dispersed at the round `T` satisfies `k - 1 ≤ T`. -/
theorem theorem_time_lower_bound {n k : ℕ} [NeZero n] {Q : Type} (strat : Strategy n k Q)
    (hlegal : Legal strat) (r : Fin k → Robot Q) (T : ℕ)
    (hdisp : Dispersed (run strat (startCfg r) T)) : k - 1 ≤ T := by
  have hbound : ∀ i : Fin k, (run strat (startCfg r) T i).1.val ≤ T := by
    intro i
    exact run_speed_one strat hlegal (startCfg r) (fun j => by simp [startCfg]) T i
  have hg : Function.Injective fun i : Fin k => (run strat (startCfg r) T i).1.val := by
    intro i j hij
    apply hdisp
    apply Fin.ext
    exact hij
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

/-! ## The memory lower bound `Ω(log k)` -/

/-- **The identifiers are part of the memory**: the state of a robot determines its
identifier.  This is the paper's accounting: "Each robot has a unique `⌈log k⌉`-bit ID taken
from `[1, k]`", and the memory of a robot is the number of bits it stores. -/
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

/-- **The `Ω(log k)` memory lower bound** (the paper, §2: "Each robot has a unique
`⌈log k⌉`-bit ID"; the memory of a robot is the number of bits it stores, so the robots need
`Ω(log k)` bits). -/
theorem theorem_memory_lower_bound {Q : Type} [Fintype Q] {k : ℕ} (r : Fin k → Robot Q)
    (idOf : Q → ℕ) (hin : IdInState r idOf)
    (huniq : ∀ i j : Fin k, i ≠ j → (r i).id ≠ (r j).id) (hk : 0 < k) :
    Nat.log2 k ≤ memBits Q := by
  have hcard : k ≤ Fintype.card Q := state_card_ge r idOf hin huniq
  have hne : Fintype.card Q ≠ 0 := by omega
  have h1 : Nat.log2 k ≤ Nat.log2 (Fintype.card Q) := by
    rw [Nat.le_log2 hne]
    exact le_trans (Nat.log2_self_le (by omega)) hcard
  simpa [memBits] using h1

end MobilityMatters.Papers.Kshemkalyani2019Fast
