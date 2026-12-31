module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore

@[expose] public section

/-!
# Dispersion on directed graphs: the DFS of [Italiano2022Directed] (Theorem 1(b)) — BLOCKED

**Source.** G. F. Italiano, D. Pattanayak, G. Sharma, *Dispersion of mobile robots on directed
anonymous graphs*, J. Parallel Distrib. Comput. 204 (2025) 105139 (`Italiano2022Directed.pdf`),
§5: Algorithm 1 (`DFS_l`, the rooted DFS with the phases `explore`, `retrace1`, `retrace2`,
ranked root ports) and Algorithm 2 (general initial configurations: one DFS per node with several
robots, DFS identifiers, subsumption).

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_0` over `model_directed`
(memory `Θ(log (k + Δ_out))`, time `O(k² Δ_out)`, every admitted instance: strongly connected, `k ≤ n`,
robots placed **arbitrarily**).

## Status

| source step | Lean name | status |
|---|---|---|
| Algorithm 1 + 2 as a program of the directed engine (`DProgram`), register layout | — | NOT FORMALISED |
| memory `O(log (k + Δ_out))` for that program | — | NOT FORMALISED |
| Lemma 11 (rooted case, `O(k² Δ_out)` rounds) | — | NOT FORMALISED |
| Lemma 16 (general case, `O(k² Δ_out)` rounds) | — | **the source's proof has a gap; the bound fails for Algorithm 2** (below) |
| the row `directed_0` exactly as generated | `DirectedTime.obligation_Italiano2022Directed_directed_0_directed` (`DirectedTime.lean`, task 7297) | PROVED there, by our own program and not by Algorithm 2 |

## The gap in Lemma 16 (general initial configurations)

Algorithm 2, lines 6–10: when the robots of DFS `i` arrive at a node settled by DFS `j`, if
`i < j` they walk to `head(j)` and continue DFS `j`; if `i > j`, DFS `i` **continues its
traversal, erasing the values written by DFS `j`** (Fig. 6(iv)): the node becomes a newly visited
node of DFS `i`, whose out-ports DFS `i` then explores again.  Lemmas 14–16 bound the *wait* of the
highest DFS by the transfer times `k_M − 1` per meeting, but they do not count the time an
intermediate DFS `l` spends traversing (and re-traversing lower territory) before it meets
DFS `l + 1`.  These traversals can be sequential, and each can cost `Θ(m²)` rounds on a region of
`m` nodes, so the total is not `O(k² Δ_out)`.

**The family** (checked twice by hand against Algorithms 1 and 2), `Δ_out = 2`, a parameter `t ≥ 2`,
`m = t` region nodes and `t` DFSs `L₁ < L₂ < … < L_t` (DFS identifiers = the largest robot
identifier on the start node, chosen so by the adversary):

* the region `R`: nodes `p₁, …, p_m`; port `0` of `pᵢ` leads to `p_{i+1}` (`i < m`), port `1` of
  every `pᵢ` leads to `p₁`; port `0` of `p_m` leads to `a₂`;
* for `2 ≤ j ≤ t`: nodes `a_j`, `b_j`; `a_j` has the single port `0` to `b_j`; port `0` of `b_j`
  leads to `p₁`, port `1` of `b_j` leads to `a_{j+1}` (to a node `e` for `j = t`); `e` has the single
  port `0` to `p₁`.  The digraph is strongly connected, `n = m + 2(t − 1) + 1`;
* the start: `m + 1` robots on `p₁` (DFS `L₁`) and two robots on each `a_j` (DFS `L_j`); so
  `k = m + 2t − 1 = n`.

Run: in rounds 1–2 every `L_j` (`j ≥ 2`) settles on `a_j` and `b_j` and has no unsettled robot
left (`head(L_j) = b_j`).  `L₁` settles `p₁, …, p_m` and its last robot reaches `a₂` (owned by
`L₂ > L₁`), walks to `b₂` and continues `L₂`.  `L₂` explores port `0` of `b₂`, overwrites
`p₁, …, p_m` (owned by `L₁ < L₂`), closes the cycle at `a₂`, and backtracks to `p_m`; then each port
`1` of `p_m, p_{m−1}, …, p₁` closes a cycle `p₁ → … → pᵢ → p₁` of length `i`, and its two retrace
laps and the walk to the next backtrack target cost about `3i` rounds: about `1.5 m²` rounds in all.
Only then does `L₂` explore port `1` of `b₂`, reach `a₃` (owned by `L₃ > L₂`) and hand its robot to
`L₃`, which overwrites `R` again and pays `1.5 m²` again, and so on.  The `t − 1` stages are
sequential, so dispersion takes at least `1.5 m² (t − 1)` rounds.  With `m = t`, `k = 3t − 1`, this
is about `k³ / 18` rounds, which is not `O(k² Δ_out) = O(k²)`.

The rooted case (Lemma 11) is not affected by this example.  Whether *some* program meets the
generated row (`O(log (k + Δ_out))` bits and `O(k² Δ_out)` rounds from arbitrary starts) is open
here: the source's program does not, and no other program is formalised.
-/
