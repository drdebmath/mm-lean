module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedVariables false

/-!
# Efficient Dispersion of Mobile Agents without Global Knowledge (Shintaku, Sudo, Kakugawa and
Masuzawa, 2020)

Takahiro Shintaku, Yuichi Sudo, Hirotsugu Kakugawa and Toshimitsu Masuzawa, *Efficient
Dispersion of Mobile Agents without Global Knowledge*, arXiv:2008.09379v1 [cs.DC], 21 August
2020, 12 pages.  The PDF is `papers/Shintaku2020Knowledge.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**  `run` never updates
`AgentState`, there is no `Asvl` algorithm, and levels and agents are not modelled.
`level_bound` is only the arithmetic step `ℓ / 2^(i-1) > 0 → i ≤ log₂ ℓ + 1` of Lemma 1 (the
halving claim, which is the content of the lemma, is absent), and `level_bits` is an encoding
fact about numbers.  An earlier "gap" (that `ℓ` is used for two quantities) is withdrawn; see
the last section.  No statement of the paper is proved here.

This file gives the paper's **model** (paper §1; see above) and the arithmetic steps of two
lemmas of its correctness proof:

* **Lemma 1** (p. 8): "No agent reaches a level larger than `log₂ ℓ + 1`", with the paper's
  halving argument (at most `ℓ / 2^{i-1}` agents reach the level `i`) — `level_bound`;
* **Lemma 2** (p. 9): the memory of an agent is `O(log(k + δ_max))` bits; the part of it
  that is a counting argument -- the level variable `a.lv` needs `O(log log ℓ)` bits, by
  Lemma 1 -- is `level_bits`.

The algorithm `Asvl` and its correctness (Theorems 1 and 2, and Lemmas 3 to 7) are **not**
formalised here; the reasons are recorded in the "Correspondence" table below.

## The model

As the paper states it (§1):

* an undirected graph; `k` agents are placed arbitrarily at its nodes; the agents "can
  migrate from node to node via an edge in the graph synchronously";
* the goal: "let the `k` agents be located at different `k` nodes with minimizing the number
  of steps before dispersion is completed and the working memory space used by the agents";
* the paper's point: the algorithm of Kshemkalyani and Ali (ICDCN 2019) "assumes that each
  agent has global knowledge such as the number of edges and the maximum degree of a graph",
  while this paper's algorithm "does not require such global knowledge but keeps the
  asymptotically same running time and slightly smaller memory space".

The model of this file is the paper's: a port-labelled graph (`PortGraph`), the agents with
the six variables of `Asvl` (`AgentState`), a configuration (`Cfg`), the rounds (`run`), the
goal (`Dispersed`) and the memory (`memBits`).

## The proof, in outline

1. **The model** (paper §1): `PortGraph`, `AgentState`, `Cfg`, `run`, `Dispersed`, `memBits`.
2. **Lemma 1** (`level_bound`): if at most `ℓ / 2^{i-1}` agents reach the level `i`, then no
   agent reaches a level larger than `log₂ ℓ + 1`.  The proof is the paper's: the level of an
   agent is the number of times it has killed a leader of its own level, and the number of
   agents at a level `i` is at most `ℓ / 2^{i-1}`; a level `i` with `2^{i-1} > ℓ` is therefore
   empty.
3. **Lemma 2** (`level_bits`): the level of an agent is a number at most `log₂ ℓ + 1`, so it
   is encoded in `⌈log₂(log₂ ℓ + 1)⌉` bits, that is `O(log log ℓ)` bits -- the first of the
   six variables of the paper's memory accounting.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, the model: the graph, the agents, the synchronous moves, the goal | `PortGraph`, `AgentState`, `Cfg`, `run`, `Dispersed` | DEFINED (`run` never updates `AgentState`; no `Asvl`) |
| §1, the measure: the working memory space of an agent | `memBits` | DEFINED |
| Lemma 1, p. 8: no agent reaches a level larger than `log₂ ℓ + 1` | `level_bound` | PARTIAL: the arithmetic step only (`ℓ / 2^(i-1) > 0 → i ≤ log₂ ℓ + 1`); the halving claim is absent, and levels and agents are not modelled. The lemma is NOT PROVED |
| Lemma 2, p. 9: the memory of an agent is `O(log(k + δ_max))` bits | `level_bits` | STATED ONLY (`level_bits` is an encoding fact about numbers, not the lemma) |
| Lemma 3, p. 9: once the agents are at different nodes, none leaves | — | STATED ONLY |
| Lemma 4, p. 9: the virtual level never decreases | — | STATED ONLY |
| Lemma 5, p. 9: an active leader increases its level | — | STATED ONLY |
| Lemma 6, p. 10: a weak zombie increases its virtual level | — | STATED ONLY |
| Lemma 7, p. 10: the execution reaches a settled configuration | — | STATED ONLY |
| Theorem 1, p. 11: `Asvl` disperses within `O(m' log ℓ)` steps | — | STATED ONLY (the algorithm is not formalised) |

## Gaps and errors found in the paper

* **Withdrawn after the audit (22 Oct 2026).**  An earlier version of this section claimed that
  the paper uses `ℓ` for two different quantities (initial leaders in Lemma 1, nodes in
  Theorem 1).  That claim is withdrawn: the number of occupied nodes equals the number of
  initial leaders, so the two readings agree.
-/

namespace MobilityMatters.Papers.Shintaku2020Knowledge

open Classical

/-! ## The model (paper §1) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them. -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph**: an undirected graph on `n` nodes, in which the node `v` has
`deg v` ports, numbered `0, …, deg v - 1`, the port `p` of `v` leading to the node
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

/-- The **state** of an agent (paper §4.2, the six variables of `Asvl`): the level `lv`, the
leader `leader`, the last node visited `last`, the port `port`, the incoming port `pin` and the
outgoing port `pout`. -/
structure AgentState where
  /-- `a.lv`: the level of the agent. -/
  lv : ℕ
  /-- `a.leader`: the identifier of the leader of the agent, if any. -/
  leader : Option ℕ
  /-- `a.last`: the last node the agent visited. -/
  last : ℕ
  /-- `a.port`: the port the agent is at. -/
  port : ℕ
  /-- `a.pin`: the port through which the agent entered its node. -/
  pin : ℕ
  /-- `a.pout`: the port through which the agent left its node. -/
  pout : ℕ

/-- A **configuration**: the node of each agent and its state. -/
abbrev Cfg (n k : ℕ) := Fin k → Fin n × AgentState

/-- One round: every agent moves to a neighbour of its node, or stays. -/
def step (G : PortGraph n) (cfg : Cfg n k) (i : Fin k) (p : Option ℕ) : Fin n × AgentState :=
  match p with
  | none => ((cfg i).1, (cfg i).2)
  | some q => (G.nbr (cfg i).1 q, (cfg i).2)

/-- The run of the agents, in synchronous rounds. -/
def run (G : PortGraph n) (cfg0 : Cfg n k) (move : ℕ → Fin k → Option ℕ) : ℕ → Cfg n k
  | 0 => cfg0
  | t + 1 => fun i => step G (run G cfg0 move t) i (move t i)

/-- The configuration is **dispersed** (paper §1: "let the `k` agents be located at different
`k` nodes"). -/
def Dispersed {n k : ℕ} (cfg : Cfg n k) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- The **working memory space** of an agent, in bits (paper §1). -/
def memBits (Q : Type) [Fintype Q] : ℕ := Nat.log2 (Fintype.card Q)

/-! ## Lemma 1 (p. 8): the level of an agent -/

/-- **The arithmetic step of Lemma 1 of the paper (p. 8)** (not the lemma: the halving
claim, which is its content, is absent; audit of 22 Oct 2026).  The paper's argument: "for any
`i ≥ 1`, at most `ℓ / 2^{i-1}` leaders reaches level `i`.  Thus, no agent reaches a level
larger than `log₂ ℓ + 1`."

So: if the level `i` is reached by some agent, then `ℓ / 2^{i-1} > 0`, that is
`2^{i-1} ≤ ℓ`, that is `i ≤ log₂ ℓ + 1`. -/
lemma level_bound {ℓ i : ℕ} (hℓ : 0 < ℓ) (h : ℓ / 2 ^ (i - 1) > 0) : i ≤ Nat.log2 ℓ + 1 := by
  -- `ℓ / 2^(i-1) > 0` means that `2^(i-1)` is at most `ℓ`
  have hle : 2 ^ (i - 1) ≤ ℓ := by
    have h1 : (1 : ℕ) ≤ ℓ / 2 ^ (i - 1) := by omega
    have h2 := (Nat.le_div_iff_mul_le ((by rw [Nat.pow_pos_iff]; exact Or.inl (by norm_num)))).1 h1
    simpa using h2
  have hne : ℓ ≠ 0 := by omega
  have hlog : i - 1 ≤ Nat.log2 ℓ := by
    rw [Nat.le_log2 hne]
    exact hle
  omega

/-! ## Lemma 2 (p. 9): the memory of the level variable -/

/-- **The level variable of the paper's Lemma 2 (p. 9)**: the level of an agent is at most
`log₂ ℓ + 1` by Lemma 1, so it is a number of at most `log₂ ℓ + 1`, which is encoded in
`portBits`-like fashion in `Nat.log2 (Nat.log2 ℓ + 1) + 1` bits -- the `O(log log ℓ)` bits of
the paper's memory accounting. -/
def levelBits (ℓ : ℕ) : ℕ := Nat.log2 (Nat.log2 ℓ + 1) + 1

/-- **Lemma 2 of the paper (p. 9), for the level variable**: the level of an agent is a number
of at most `log₂ ℓ + 1`, and it fits in `levelBits ℓ` bits. -/
lemma level_bits {ℓ : ℕ} (hℓ : 0 < ℓ) : Nat.log2 ℓ + 1 ≤ 2 ^ levelBits ℓ := by
  unfold levelBits
  have h1 : Nat.log2 ℓ + 1 < 2 ^ (Nat.log2 (Nat.log2 ℓ + 1) + 1) := by
    have hpos : 0 < Nat.log2 ℓ + 1 := by omega
    exact Nat.lt_log2_self
  omega

end MobilityMatters.Papers.Shintaku2020Knowledge
