# Referee report on `proof/trees-known-n.md` (tree exploration with stop; n known)

Referee: independent agent, 2026-10-18. Report checked: `proof/trees-known-n.md`, 542 lines.
Code checked: `search/trees/unfold.py`. Referee code: `search/trees/review/`, three scripts:
- `check_unfold.py`: end-to-end check of Lemma 3;
- `check_star.py`: stress test of the consistency claim (★);
- `small_k.py`: exhaustive search over small robots.

The author never received the sub-referee's verdict on Lemma 3, so I re-derived Sections 4.1–4.4
line by line instead of relying on the code.

## Verdicts

| Claim | Verdict | Notes |
|---|---|---|
| Report complete and internally consistent | **Yes, with editorial fixes** | All seven sections are present, and the numbers agree across Sections 3, 4.3, 4.4 and the summary. Lemma 1 is missing from the numbering (Lemma 0, 2, 3), and four statements need small corrections (E1–E4). |
| Lemma 2 (escape lemma) | **VERIFIED** | All bounds re-derived (details below). |
| (C1)–(C3) | **VERIFIED** | One trivial constant needs K ≥ 2 (E3). |
| Lemma 3 (unfolding), including (★), the projection argument and the size bound | **VERIFIED, with one FIXABLE hypothesis issue** | No missing geometric case found. The statement "for every 16K-deep coloured tree" is slightly too general (E1). |
| Theorem 4: fails on some tree of max degree 3 with ≤ 2^{20K} nodes; hence Ω(log log N) and Ω(log log n) | **VERIFIED** | The trees actually used (the ball T_0, and the Lemma 0 trees) are not affected by E1. The arithmetic of N_K ≤ 2^{20K} is correct. |
| Theorem 5a: K(n) → ∞; finitely many n per K | **VERIFIED** | |
| Theorem 5b: window statement; (1−o(1)) log log log n bits infinitely often | **VERIFIED, with a FIXABLE condition** | M(K) ≤ K^{8K} holds only for K ≥ 6, but the Answer (item 3) states the window without this condition (E2). |
| Item 4: a bound N = O(n) gives nothing beyond item 3 | **VERIFIED as a statement about the proved lower bounds** | The wording should make clear it describes what the method gives, not the true complexity (E4). |
| Return: Θ(log n) in every knowledge model | **VERIFIED** | Lower bound: [Diks2004Tree] Thm 4.1, read in full; it holds for a robot built for one fixed tree. Upper bound: [Ambuhl2011Tree], abstract only. |
| Novelty of Ω(log log n) for stop | **No prior result found** (confidence about 80–85%) | See the Literature section. |

Overall: the headline result (Theorem 4) appears **correct**. I found no counterexample by
analysis, by the stress tests of (★), by the end-to-end simulations (which rebuild the failing tree
T'' explicitly), or by small exhaustive searches. I recommend the edits below. Even so, an
exponential improvement of a 2002 bound should get one more expert reading before it goes into
the survey as established.

---

## 1. Line-by-line check of the proof

### Lemma 2 (escape lemma)

**Case split.**
- The states F^i(σ) for i ≤ K−1 contain a repetition, or else F^K repeats one of them.
- After index t, every state is one of F^0, …, F^{t+p−1}, all with index ≤ K−1.
- So if no final state appears among the first K states, none ever appears. The cases (H) and
  (B) are exclusive and exhaustive.

**Bounded case.** If G² = 1 (this includes G = e), then Z_{s+2p} = Z_s. The walk stays within
t + 2p − 1 ≤ 2K − 1 of Z_0.

**Escaping case.**
- Since Z_{t+p} = G Z_t and |w| = p, we get l ≤ d(Z_t, G Z_t) ≤ p.
- d(Z_t, A_G) = (d(Z_t, G Z_t) − l)/2 ≤ p/2.
- For 0 ≤ r < p, d(Z_{t+r}, A_G) ≤ p/2 + r < 3p/2. Since G preserves distance to its axis,
  (i) follows.
- Nearest-point projection onto a geodesic of a tree is 1-Lipschitz, and ζ(πGx) = ζ(πx) + l.
  So |ζ(πZ_{t+qp+r}) − ζ(πZ_t) − ql| ≤ r < p, which is (iii).
- (ii) follows from (iii): the decrease is more than −2p ≥ −2K.

Everything checks.

### (C1)–(C3)

**(C1).** Each long trip visits v. Two visits to v in the same state would make the run periodic.
Hence r ≤ (number of distinct states at v) ≤ K. Correct.

**(C2).**
- Terminals of different principal subtrees are ≥ 2H apart. A walk of type (H) moves less than
  K, and a bounded walk stays within 2K. So a long trip is escaping.
- d(w, Z_t) ≤ t + 1 ≤ K + 1 and d(Z_t, πZ_t) ≤ p/2. So πZ_t ∈ β_j, at distance
  ≥ H − 5K/2 − 1 from v.
- The report writes ≥ H − 3K, which needs K ≥ 2. K = 1 is irrelevant: then t = 0 and p = 1, so G
  is an involution and no long trip exists. See E3.
- The axis meets both β_j and β_{j'}, so it passes through r_j, v and r_{j'}. Orientation then
  follows from (ii), because the two projections are more than 2K apart. Correct.

**(C3).**
- During S_k every terminal visited lies in T_{j_k}, because long trips are exactly the excursions
  that change subtree.
- For an escaping excursion, take a = π(Z_t) and b = π(z').
- β_{j_k} ∪ B(v, R_0) is convex, since β is convex, the ball is convex, and the ball contains the
  root edge of β.
- (ii) applied at both ends confines π(Z_s) to [ζ(a) − 2K, ζ(b) + 2K]. If ζ(b) < ζ(a), it is
  within 2K of a.
- Hence every position lies in β_{j_k} ∪ B(v, 6K+1) ⊆ β_{j_k} ∪ B(v, 8K). Correct, with slack.

### Lemma 3

**Blocks.** In T' coordinates the walk of trip k+1 is γ_k Z_s, with period element
γ_k G γ_k^{-1}. So Z'_{s+mp} = γ_k G^m Z_s, and the trip ends at γ_k G^m u_{k+1} = γ_{k+1}(u_{k+1}).
Since v = e lies on A_G, the corridor [c_k, c_{k+1}] is an axis segment of length exactly D. The
colours at its two ends are as stated.

**Disjointness of plug branches given (★).** Two half-trees of Γ are either disjoint, nested, or
cover Γ together. The nested case and the covering case each put one block's centre in the other's
branch. Correct.

**(★) by induction.** I checked every step.
- *Fresh case.*
  - By (I1) and (I2), the points of S_k within 2K of c_k lie on corridors incident to c_k. This
    needs D − 6K > 2K; in fact D ≥ 16K.
  - S_k is convex, so N_{k+1} ∩ S_k is an initial segment [c_k, x].
  - If d(c_k, x) ≥ 2K, then ρ and ρ_Q share 2K edges, which is the exact-return case.
  - x is the projection of c_{k+1} onto S_k. Hence d(c_{k+1}, S_k) > D − 2K, giving (I1) and (I2)
    for the new centre.
  - For an old centre c_i, the geodesic to any point of [x, c_{k+1}] passes through x. Hence
    d ≥ D − 6K, which is (I2) for the new corridor.
  - Entering a plug branch B_b from outside needs the edge (c_b, r_b), with c_b ∈ S_k. The only
    candidate is c_b = x = c_k, and there the corridor uses colour d_{j_{k+1}} ≠ d_{j_k}.
  - B_{k+1} cannot meet S_k. Otherwise, since S_k is connected and contains c_k ∉ B_{k+1}, it would
    contain c_{k+1}.
- *Exact-return case.*
  - Fine–Wilf applies because the shared length 2K ≥ l + l' − gcd(l, l').
  - Two rays from c_k with the same colour sequence are equal (Cayley graph).
  - All corridors have the same length D, so c_{k+1} = c_Q.
  - The action is free, so γ_{k+1} = γ_Q.
  - The plug index: I checked both orientations of Q, using (I4) for the case c_{i+1} = c_k.
    Correct.
- *Robot data used.* (★) uses nothing about the robot except, for each long trip, a cyclically
  reduced G of length ≤ K whose first letter is j_{k+1} and whose last letter is j_k. This is
  exactly what makes the brute-force stress test in Section 2 meaningful.

**Internal neighbourhood.**
- A plug-branch node within 8K of S_r is within 8K of its own centre, because S_r ∩ B_b = ∅.
- Such a node is therefore an internal plug node, since 8K < H.
- So the 8K-neighbourhood of S_r in T' is a copy of the Γ-neighbourhood, with ports equal to
  colours. Correct.

**Run reproduction: short trips.** The copy γ_k(T_{j_k} ∪ B(v, 8K)) has the same degrees and ports
as in T. Correct.

**Run reproduction: long trips.** All three projection cases check.
- *Behind c_k.* Then Z_s ∈ β_{j_k}. If s ≥ τ, (ii) gives ζ(πZ_s) ≥ ζ(v) + H − 7K/2. So s < τ, and
  Z_s is an internal node of T_{j_k}.
- *Beyond c_{k+1}.* (iii) gives ζ < ζ(v) − H + 4K + ml for s < t + mp. So s ≥ t + mp, and
  Z_{s−mp} is an internal node of T_{j_{k+1}}, because its projection is beyond v.
- *On the corridor.* Then z is within 3K/2 of S_r, hence internal.
- *Arrival.* The state on arrival agrees because τ − 1 ≥ t and p | mp. The entry port agrees
  because the last edge is the γ_{k+1}-copy of T's last edge.

**Counting.**
- Run length: steps(T) ≤ K|T| − 1, and Σ m_k p_k ≤ r·D·K/2 ≤ K²D/2, using l ≥ 2.
- Outside neighbours of a connected V' in a tree of maximum degree 3: at most |V'| + 2.
- Hence |T''| ≤ 2K|T| + K²D + 2.
- T'' is a faithful truncation: visited nodes keep their degree and ports. Padding a path at an
  unvisited leaf is harmless. Correct.

### Theorem 4 arithmetic

- |T_0| = 3·2^{16K} − 2.
- Λ_K = lcm(1..K) < 3^K (Hanson 1972; the report should cite it), so D ≤ 16K + 3^K.
- N_K = 2K(3·2^{16K} − 2) + K²D + 4 ≤ 6K·2^{16K} + K²(16K + 3^K) + 4.
- For K = 1 this is 393,239 ≤ 2^{20}, and the margin only grows with K. So N_K ≤ 2^{20K}.
- A robot that explores every tree with ≤ N nodes therefore needs 2^{20K} > N, that is
  log₂K > log₂log₂N − log₂20, or −4.32. Correct.
- The statement "nothing known: Ω(log log n)" has the same meaning as [Diks2004Tree] Thm 3.2: a
  robot that explores all trees of maximum degree 3 with at most n nodes.

### Theorem 5

**(a).**
- Lemma 0 gives 16K-deep trees of every size n ≥ 3·2^{16K} − 2.
- Lemma 3 then gives failure at every size ≥ 2Kn + K²D + 4. This is ≤ (2K+1)n because
  n ≥ 3·2^{16K} ≫ K²(16K + 3^K) + 4.
- Finitely many robots have at most K states, so K(n) → ∞. Correct.
- Lemma 0 trees have one degree-2 terminal, and its child is a leaf. So E1 does not affect them.

**(b).**
- *Covering argument, done over the integers.* Each robot covers at most the integers
  {m, …, (2K+1)m − 1}. Greedy covering from a reaches at most a(2K+1)^M − 1, so a(2K+1)^M is not
  covered. The argument is correct.
- *Robot count.* K·2^K·3^K·K^{6K} ≤ K^{8K} needs K ≥ 6. For K = 2 the left side is 294,912 and
  the right side is 65,536.
- If λ may take any integer value, the relevant information is λ mod 6 (degree-2 and degree-3
  nodes). Then 6^K replaces 3^K, and K ≥ 6 still suffices.
- *Final step.* log₂ n ≤ K^{9K} gives 9K log₂K ≥ log₂log₂ n, hence
  log₂K ≥ log₂log₂log₂ n − log₂log₂log₂log₂ n − O(1). Correct.

### Remarks and the remaining items

- **Remark 1 / item 4.**
  - A robot for [N/c, N] is in particular an A_N, so every exact-n lower bound transfers.
  - Theorem 5a adds only K > (c−1)/2.
  - The statement is correct as a description of what is proved.
- **Remark 2.** Correct. It applies to starts at a leaf.
- **Fact 1 and the return statement.**
  - [Diks2004Tree] Thm 4.1 (read): a robot with fewer than n states has two start nodes with the
    same state at the first visit of a fixed node, so it stops at the same node from both.
  - This holds for a robot built for a single known tree T.
  - With [Ambuhl2011Tree] (O(log n), no knowledge needed), return costs Θ(log n), or Θ(log N), in
    every knowledge model. Correct.

### Was the Diks et al. argument really doubly exponential for a reason?

I read their proof of Thm 3.1 and 3.2.
- They pick lengths a < b with f_a = f_b by pigeonhole over (3K)^{3K} functions. This makes b, and
  hence the depth of T, as large as K^{O(K)}.
- The new proof avoids this. It places the next plug copy at exactly the G^m-translate of the
  arrival leaf. Then both the arrival state (by periodicity) and the entry port (by translation)
  are automatically correct, and no length-matching function is needed.
- This is a genuine simplification, and I see no hidden reason why it should fail. Diks et al.
  also handle "runs hitting old leaves", with a middle-of-path argument; (I1)–(I3) replace that
  step cleanly.

## 2. Computer checks (referee)

The total CPU time was about 7 minutes on one core.

**`check_unfold.py`** is independent of the author's code. Compared with it, it adds:
- trees with degree-2 terminals (Lemma 0 style);
- the effective constant K_eff = max over excursions of (t+p). All margins of Sections 4.2–4.3 use
  only this quantity, so an instance is "in hypothesis" iff H ≥ 16·K_eff;
- numerical checks of (C1), (C2) (axis through v, orientation), (C3), (I1), (I2), (I3), (★), the
  halting time, and Σ m p ≤ rDK/2;
- an explicit build of T'' as a finite port-labelled graph, validated as a tree with maximum
  degree 3 and consistent ports. The robot is then re-run on T'' by a plain simulator that knows
  nothing about Γ, and the check confirms that it halts with unvisited nodes.

The runs:

| Robots | Trials | Halting instances | In hypothesis | With ≥1 / ≥2 / ≥3 long trips (in hypothesis) | Failures |
|---|---|---|---|---|---|
| random, K = 3..6, H = 16K mostly | 4000 + 300 | 1216 | 1120 | 26 / 8 / 0 | 0 |
| "modal" (many states, autonomous cycles of length ≤ 3, H = 48) | 4000 + 300 | 1253 | 905 | 171 / 37 / 6 | 0 |
| author's counter robots, out of hypothesis (end-to-end only) | 6 | 2 | 0 | 13 long trips, 13 fresh blocks each | 0 |

As in the author's runs, in-hypothesis robot runs never produced two *fresh* blocks: second long
trips were exact returns. A robot can relocate far inside a principal subtree only through many
excursions, and random robots rarely do this. I therefore tested (★) separately.

**`check_star.py`** builds the blocks from arbitrary sequences of admissible axes and checks (★)
and (I1)–(I3).
- An admissible axis is a cyclically reduced G of length ≤ K, with first letter j_{k+1} and last
  letter j_k.
- The sequences come from random words, small word pools (to force near-coincidences and
  returns), inverses (exact returns), and proper powers.
- Parameters: K = 2..7, up to 15 trips.
- With D as in the proof (c = 16), 2,500 sequences had no violation. Many had 5–15+ distinct
  blocks.
- With D only ≥ 4K, and even ≥ K (still a multiple of lcm(1..K)), there were also no violations of
  (★) in 1,000 more sequences. The margins in the proof are generous.

**`small_k.py`** runs a lazy-backtracking exhaustive search for K-state robots that explore with
stop every port-labelled tree of maximum degree 3 with 2..N nodes, from every start node.
- Test-set sizes: 1, 3, 12, 50, 219, 987, 4552 start-rooted labelled trees for n = 2..8.
- Results:
  - K = 2: N_max = 2.
  - K = 3: N_max = 3.
  - K = 4: N_max = 3 (exhaustive).
  - K = 5: N_max = 4 (exhaustive: no 5-state robot handles all trees with ≤ 5 nodes).
  - K = 6: inconclusive (time limit).
- These numbers are consistent with Theorem 4, but they cannot test it, since the bound 2^{20K}
  is astronomically lax at these sizes. I found no small robot that hints at a contradiction.

Note on the author's code: `unfold.py` asserts |V'| ≤ K·steps + K²D + 1. This is weaker than the
proof's bound, steps + K²D/2 + 1; the referee code checks the sharper version. The run
`python unfold.py 3000 7` re-ran clean: 997 halting instances, 13 of them with 2 long trips.

## 3. Literature

I searched OpenAlex forward citations (138 works citing Diks et al., 60 citing Ambühl et al.),
Semantic Scholar, arXiv and the web, and read the full texts where available.

| Paper | Model | Result | Answers or implies Ω(log log n) for stop? |
|---|---|---|---|
| Diks, Fraigniaud, Kranakis, Pelc, SODA 2002 / J. Alg. 2004 | as in the report | K-state robot fails on a tree of size 2^{(4K)^{4K}}; Ω(log log log n). Open question: stop vs return. | No (it is the bound being improved) |
| Ambühl, Gasieniec, Pelc, Radzik, Zhang, SODA 2007 / TALG 2011 | same, return | O(log n) | No (upper bound; full text not accessed) |
| Fraigniaud, Ilcinkas, Pelc, DAM 156 (2008) | regular graphs, perpetual | memory hierarchy G_k ⊊ G_{f(k)} | No; cites Ω(log log log n) for trees in related work |
| Fraigniaud, Ilcinkas, Rajsbaum, Tixeuil, SIROCCO 2005 / LNCS 3895 | graphs, stop with a pebble | Ω(log n) | No (graphs with a pebble); restates Ω(log log log n) for trees |
| Ilcinkas, PhD thesis 2006; HDR 2019 | survey | restates Diks; notes Rollik's K^{O(K)} trap for one pebble (general graphs) | No (different model) |
| Kosowski, HDR 2013 | survey | O(log N) with a known bound | No |
| Zhang, Yu, Wang, Yao, Lau, IJFCS 2012 | labelled graphs | restates Ω(log log log n) | No |
| Disser, Hackfeld, Klimm, JACM 2019 | graphs, pebbles | Θ(log log n) *pebbles*; restates Ω(log log log n) for tree stop | No |
| Bojko, Gotfryd, Kowalski, Pająk, MFCS 2022 | dual memory | intro: stop "still a superconstant Ω(log log log n)" | No; confirms the bound was open in 2022 |
| Fraigniaud, Pelc, TALG 2013 (rendezvous in trees) | rendezvous | Ω(log log n) on lines via the lcm of cycle lengths | No (different task); the closest technique (lcm periodicity) |
| Tree exploration with advice (Fraigniaud-Ilcinkas-Pelc 2006/08); Pelc 2018; graph-walking automata (Martynova-Okhotin, Kunc-Okhotin) | unlimited memory, or a marked start | n/a | No |

**Verdict.** No published Ω(log log n), and no 2^{O(K)} trap, for tree exploration with stop was
found. Confidence about 80–85%, consistent with the author's 85%.

**Not accessed:**
- the full text of Ambühl et al.;
- the Gasieniec–Radzik WG 2008 survey;
- the full LNCS 3895 essay;
- the journal version of Diks et al. (the SODA version was read);
- Google Scholar "cited by" lists.

## 4. Requested edits

- **E1 (Lemma 3 hypothesis).**
  - *Problem.* For a general coloured tree, a degree-2 terminal whose two neighbours are both
    internal can get the same colour on both edges, because "edges at terminals get the colour of
    their internal end". The embedding into Γ is then not injective, and "T ∩ β_j = T_j" (as sets
    in Γ) can fail.
  - *Fix.* Either (a) restrict Lemma 3 to coloured trees in which every degree-2 terminal has a
    leaf child (this covers T_0 and the Lemma 0 trees, and therefore Theorems 4 and 5), or
    (b) define the plug as an abstract copy of T_{j_k} glued to γ_k(v) at γ_k(r_j).
  - *Why (b) works.* The proof uses Γ-geometry only for the internal component of v and its
    terminal neighbours: long trips run inside it, and (C3) only needs that short-trip positions
    outside B(v, 8K) lie in T_{j_k}.
- **E2 (window statement).** In the Answer, item 3, write "for K ≥ 6, every window
  [a, a(2K+1)^{K^{8K}}] …", or use (2K+1)^{M(K)} with M(K) = K·2^K·3^K·K^{6K}. Also mention the
  λ mod 6 point in the count.
- **E3 (C2).** Say "for K ≥ 2", or use the exact constant H − 5K/2 − 1. Note that 1-state robots
  make no long trips.
- **E4 (item 4 and Remark 1).** Rephrase, for example: "Knowing n up to a constant factor:
  lower bounds for exact n transfer, and our method gives nothing more (only K > (c−1)/2 from
  Theorem 5a)."
- **E5 (editorial).**
  - Renumber the lemmas (there is no Lemma 1).
  - In the summary table, replace "Θ(log N) for N = n" with "Θ(log N)".
  - Cite Hanson (1972) for lcm(1..K) < 3^K.
  - In Section 2, update the OpenAlex citation counts (about 138 + 60 at review time) and add the
    Kosowski HDR, Zhang et al. and the Ilcinkas-thesis Rollik remark to the table.
- **E6 (Section 5).** Mention that `unfold.py`'s |V'| assertion is weaker than the proved bound.
  Optionally cite the referee checks above, which cover the end-to-end T'' validation, the
  in-hypothesis K_eff instances, and the (★) stress test with up to 15 fresh blocks.
- **E7 (confidence line).** After these fixes, the risk flagged in the report ("an overlooked
  geometric case in Lemma 3") is addressed by this review: (★) and the projection argument were
  re-derived and stress-tested. I would still keep the survey wording as "new result, not yet
  peer reviewed".
