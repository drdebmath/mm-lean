# Findings on [Italiano2022Directed] — 13 Nov 2026

*On G. F. Italiano, D. Pattanayak, G. Sharma, "Dispersion of mobile robots on directed anonymous
graphs", J. Parallel Distrib. Comput. 204 (2025) 105139 (local `Italiano2022Directed.pdf`), §5:
Algorithm 1 (`DFS_l`, rooted) and Algorithm 2 (general initial configurations), Lemmas 11, 14–16
and Theorem 1(b).*  Sources of this note: hub task 2 (the student's claim, documented in
`MobilityMatters/Survey/Dispersion/DirectedDFS.lean`) and the referee audit
`proof/hub-audit-2026-11-13.md`, item 2 (with the simulator `search/italiano-directed/`). No
literature search for an erratum or a later version was done.

## The model

Synchronous rounds (every robot active in every round); `k ≤ n` robots with unique `O(log k)`-bit
IDs; an anonymous, strongly connected digraph with out-ports `1..δ_out(v)`; nodes have no memory;
communication among co-located robots only; one arc per round. All DFS state lives in the
settled robots' variables (`settled`, `status`, `recentPort`, `nodeRank`, `rootPort`,
`cycleClosingNode`, `DFSID`). Algorithm 2: on a node with several robots the DFS ID is the
largest robot ID there; when DFS `i` meets DFS `j`, if `i < j` its unsettled robots walk to
`head(j)` and join DFS `j`; if `i > j`, DFS `i` "continues its traversal, **erasing the values set
in all the variables by DFS `j`**" (line 10; §5.2: "except in `w.settled`").

## The finding: Lemma 16's time bound fails for Algorithm 2 as written

Lemma 16 claims `O(k² Δ_out)` rounds from every initial configuration. Lemma 14 bounds the wait
of the highest DFS of a meeting component by the walks to the heads (`≤ k_M − 1` per meeting), but
it omits the **traversal time of each intermediate DFS** between being joined by the DFS below
and meeting the DFS above; during it the higher DFSs sit idle. Under the erase reading each such
traversal re-explores the erased lower territory, and the traversals are sequential.

**The family** (`Δ_out = 2`, parameter `t ≥ 2`, `m = t`, `k = n = 3t − 1`): a region
`p_1, …, p_m` (port 0 of `p_i` to `p_{i+1}`, port 1 of every `p_i` to `p_1`, port 0 of `p_m` to
`a_2`); for `2 ≤ j ≤ t` nodes `a_j → b_j`, port 0 of `b_j` to `p_1`, port 1 of `b_j` to `a_{j+1}`
(to `e` for `j = t`), `e → p_1`. Start: `m + 1` robots on `p_1` (DFS `L_1`), two robots on each
`a_j` (DFS `L_j`), `L_1 < L_2 < … < L_t`. Each `L_j` (`j ≥ 2`) in turn overwrites the region and
pays about `1.5 m²` rounds before it reaches `a_{j+1}`.

**Measured** (`search/italiano-directed/family.py`, the paper's cost accounting per phase):

| t | n = k | rounds (erase) | k²·Δ_out | rounds / k² | hand lower bound 1.5t²(t−1) | rounds (adopt) |
|---|---|---|---|---|---|---|
| 2 | 5 | 37 | 50 | 1.48 | 6 | 16 |
| 3 | 8 | 130 | 128 | 2.03 | 27 | 43 |
| 4 | 11 | 304 | 242 | 2.51 | 72 | 82 |
| 5 | 14 | 583 | 392 | 2.97 | 150 | 133 |
| 6 | 17 | 991 | 578 | 3.43 | 270 | 196 |
| 7 | 20 | 1552 | 800 | 3.88 | 441 | 271 |
| 8 | 23 | 2290 | 1058 | 4.33 | 672 | 358 |

Under the erase reading `rounds / k²` grows linearly in `t` (≈ `0.16 k³` rounds): `Θ(k³)`, not
`O(k² Δ_out)`. The run on the family meets none of the cases the paper leaves unspecified (the
simulator's counts of ad hoc resolutions are 0).

## The two readings of the merge

* **Erase** (the text: line 10 and §5.2): the counterexample holds. This is the reading of the
  finding.
* **Adopt** (DFS `i` keeps the lower DFS's exploration state; Fig. 6(iv) says only that it
  "overwrites the DFS ID"): the family runs in `Θ(k²)` rounds (`rounds / k² ≈ 0.68`), but the
  algorithm then fails on other inputs (random strongly connected digraphs, `n ≤ 40`: a
  cycle-closing node left without a `rootPort` in 276,630 of 731,839 runs), and the paper's
  invariants (Lemmas 3, 7–10) are not argued for it.

## What is unaffected

Lemma 11 (one start node, the rooted case): `O(k² Δ_out)` rounds for Algorithm 1. Random
rooted runs (488,197, `n ≤ 40`, `Δ_out ≤ 4`) never failed and stayed below `0.92 k² Δ_out`. The
memory bound is not in question.

## Confidence and phrasing

About **90%** that Lemma 16 fails for Algorithm 2 as written; the residual doubt is about the
authors' intended reading of line 10, not about the run. Suggested phrasing: "the proof of
Lemma 14 omits the traversal time of the intermediate DFSs; with the merge read as in the text
(erase), the family with `Δ_out = 2`, `k = n = 3t − 1` needs `Θ(k³)` rounds". Whether some other
program meets `O(log(k + Δ_out))` bits and `O(k² Δ_out)` rounds from arbitrary starts is open
here. Tracker: `verify/survey/dispersion.md`, row `obligation_Italiano2022Directed_directed_0`
(status unchanged, memory only).
