# Three oblivious robots with visibility one cannot perpetually explore a ring under SSYNC

A proof by hand, for rings of at least 7 nodes. It is formalised, lemma by lemma, in
`Theorems/RingObliviousHand.lean` (theorem `Hand.no_perpetual_exploration`; Lean checks every
round of every case). The earlier machine-checked proof, `Theorems/RingOblivious.lean`, uses
computer-found certificates and covers rings of at least 10 nodes. `search/human.py` runs the
adversary of this proof against all 432 algorithms and every initial configuration. See §7 for
what is already known.

## 1. Model

We use the model of the survey and of Ooshita and Tixeuil [OT].

- **Ring.** An anonymous, unoriented ring of $n$ nodes. Robots cannot read node labels or a
  common left and right.
- **Robots.** Three robots: anonymous, **oblivious** (no memory between cycles) and without lights
  (one colour). Robots may share a node, which is then a **tower**.
- **Visibility φ = 1, with multiplicity detection.** A robot on node $v$ sees how many robots are on
  $v$ and on each of the two neighbours of $v$. It cannot tell which neighbour is which.
- **Moves.** In a Look–Compute–Move cycle a robot either stays or moves to a neighbour.
- **SSYNC scheduler.** In each round the scheduler activates a non-empty set of robots. Each
  activated robot performs a full cycle, and all activated robots use the same snapshot. The
  scheduler is **fair**: every robot is activated infinitely often. It is an adversary.
- **Symmetric views.** When a robot's two neighbours hold the same number of robots, its view is
  symmetric. If such a robot moves, the scheduler chooses the direction [OT, §2.1].
- **Perpetual exploration.** In every fair execution, every node is visited infinitely often.

**Theorem.** Let $n \ge 7$. Take any algorithm for three oblivious robots with visibility 1 on a ring
of $n$ nodes, and any initial configuration. Then there is a fair SSYNC execution in which the
robots occupy at most 6 distinct nodes in total. Hence some node is never visited, and the
algorithm does not achieve perpetual exploration. Every SSYNC execution is also an ASYNC
execution, so the same holds under ASYNC.

**Corollary.** Two colours are necessary for three robots with φ = 1 to explore a ring
perpetually under SSYNC or ASYNC. They are also sufficient [OT, Theorem 13].

### Remarks on the model

- **Weaker robots are covered.** A robot with weaker multiplicity detection, or none, sees less.
  Its algorithm is a special case of one that reads exact counts, so the theorem covers it too.
- **Every initial configuration fails.** The theorem holds whatever the initial configuration
  is, so it holds under any restriction on initial configurations (no towers, connected, …).
- **Chirality is not covered.** The proof uses the scheduler's freedom to choose the direction of
  a robot with a symmetric view. With a common chirality that freedom is gone.

## 2. Views and decision tables

Write a view as $o\cdot a\cdot b$: $o$ robots on my node and $a \le b$ on my two neighbours. With
three robots there are seven views:

| view | name | what the robot sees |
| --- | --- | --- |
| 1·0·0 | alone | nobody on either side |
| 1·0·1 | end of a pair | one robot on one side, nobody on the other |
| 1·0·2 | next to a tower | a tower of two on one side, nobody on the other |
| 1·1·1 | middle of a line | one robot on each side |
| 2·0·0 | tower, alone | a tower of two (me included), nobody around |
| 2·0·1 | tower next to a robot | a tower of two, one robot on one side |
| 3·0·0 | full tower | all three robots on my node |

**Symmetric views** (1·0·0, 1·1·1, 2·0·0, 3·0·0). The algorithm can only say *stay* (S) or *move*
(M). If it says M, the scheduler chooses the direction.

**Asymmetric views** (1·0·1, 1·0·2, 2·0·1). Here the two sides look different, so the algorithm can
say S, **A** (move toward the side with fewer robots, here the empty side) or **B** (move toward
the side with more robots).

Formally, the algorithm reads an oriented view and the scheduler chooses the orientation. The
scheduler fixes one orientation for each asymmetric view, and the algorithm then behaves by a
fixed table. Whatever the table says, the scheduler only uses moves the algorithm allows. So it
is enough to defeat every **table**:

$$s_1 = T(1·0·0),\ t = T(1·1·1),\ d = T(2·0·0),\ \tau = T(3·0·0) \in \{S, M\},$$
$$p = T(1·0·1),\ q = T(1·0·2),\ u = T(2·0·1) \in \{S, A, B\}.$$

There are $2^4\cdot 3^3 = 432$ tables. The proof never enumerates them.

## 3. Shapes

Distance means distance on the ring. For $n \ge 7$, every configuration of three robots has
exactly one of six shapes:

| shape | description | views |
| --- | --- | --- |
| **I** | pairwise distance ≥ 2 | all 1·0·0 |
| **P** | two robots on adjacent nodes (a *pair*), the third at distance ≥ 2 from both | pair 1·0·1, third 1·0·0 |
| **L** | three robots on three consecutive nodes | ends 1·0·1, middle 1·1·1 |
| **T2** | a tower of two, the third at distance ≥ 2 | tower 2·0·0, third 1·0·0 |
| **T21** | a tower of two, the third on a neighbour of the tower | tower 2·0·1, third 1·0·2 |
| **T3** | all three on one node | 3·0·0 |

The six shapes cover every case:
- If two robots share a node, the shape is T3, T21 or T2.
- Otherwise, the shape is L if the three nodes are consecutive.
- Otherwise, it is P if some two robots are adjacent (the third is then not adjacent to either).
- Otherwise, it is I.

## 4. Safe configurations

Two facts are used throughout.

- **(F) Frozen configurations.** If every robot's view in configuration $C$ has decision S,
  activating all robots in every round is fair and nothing ever moves.
- **(D) Direction.** A robot with a symmetric view and decision M goes to whichever neighbour the
  scheduler picks.

Call $C$ **safe** if the scheduler can reach, in finitely many rounds, a finite cycle of rounds
that returns to its first configuration and activates every robot. Repeating the cycle forever
gives a fair execution, and the robots occupy only finitely many nodes.

**Lemma 1 (I).** Every configuration of shape I is safe and occupies at most 6 nodes.

*Proof.*
1. If $s_1 = S$, the configuration is frozen (F).
2. Otherwise, pick a direction $e = \pm 1$. Activate all three robots: each sees 1·0·0, and by
   (D) the scheduler moves every robot one step in direction $e$. The configuration has only
   turned, so it is still of shape I.
3. Activate all three again, and the scheduler moves them back.
4. This two-round cycle uses each robot's node and its neighbour in direction $e$: at most 6
   nodes. ∎

**Lemma 2 (P).** Let the pair be robots $i$ on $x$ and $j$ on $x+1$, and let the third robot $k$
be on $z$. Every such configuration is safe and occupies at most 6 nodes: $x-1,\dots,x+2$, $z$ and a
neighbour $z'$ of $z$.

*The neighbour $z'$.* Let $z' = z - 1$ if $z = x - 2$, and $z' = z + 1$ otherwise. Then $z'$ is
at distance ≥ 2 from $x$ and from $x+1$. The only way $z + 1$ could be too close is $z = x-2$, and
then $z - 1 = x - 3$ is fine because $n \ge 7$.

*Proof, by cases on $p$.*

- **$p = S$.** If $s_1 = S$, the configuration is frozen. Otherwise, in each round activate all
  three robots. The pair stays, and $k$ goes $z \to z' \to z$: it is alone at $z$ and at $z'$,
  so (D) applies.
- **$p = A$.** One robot of the pair steps away from the other, and the result has shape I.
  - If $z \ne x-2$, activate $i$: it moves to $x-1$. The robots are on $x-1$, $x+1$ and $z$,
    pairwise at distance ≥ 2. Lemma 1 with $e = +1$ uses
    $\{x-1, x, x+1, x+2, z, z+1\}$, and here $z+1 = z'$.
  - If $z = x-2$, activate $j$: it moves to $x+2$. The robots are on $x-2$, $x$ and $x+2$,
    pairwise at distance ≥ 2 because $n \ge 7$. Lemma 1 with $e = -1$ uses
    $\{x-3, \dots, x+2\}$, and here $x-2 = z$ and $x-3 = z'$.
- **$p = B$.** Activate all three robots in each round. The pair robots move toward each other,
  so $i \to x+1$ and $j \to x$, and they **swap**. The positions are unchanged. Meanwhile $k$ stays
  if $s_1 = S$, or goes $z \to z' \to z$ if $s_1 = M$. Since $z'$ is not adjacent to the pair, the
  pair keeps its view 1·0·1. ∎

**Lemma 3 (T2).** Let the tower be on $x$ and the third robot $k$ on $z$. Every such configuration
is safe and occupies at most 6 nodes.

*Proof.*

- **$d = S$.** If $s_1 = S$, the configuration is frozen. Otherwise, activate all robots in each
  round, and bounce $k$ between $z$ and $z'$, with $z'$ as in Lemma 2.
- **$d = M$.** Activate one tower robot. By (D) the scheduler sends it to $x+1$, or to $x-1$ if
  $z = x+2$. Either way the two nodes now form a pair, with $z$ at distance ≥ 2: shape P. Lemma 2
  uses at most 6 nodes, and they include $x$ and $z$.
  - If $z \ne x+2$, the nodes are $\{x-1, x, x+1, x+2, z, z'\}$.
  - If $z = x+2$, the nodes are $\{x-2, \dots, x+3\}$. ∎

**Lemma 4 (T21).** Let the tower $\{i, j\}$ be on $x$, the third robot $k$ on $s = x+e$
($e = \pm1$), and let $b = x - e$. Every such configuration is safe and occupies at most 6 nodes.
If $u, q \in \{S, B\}$, the robots never leave $\{x, s\}$.

*Proof.*

- **$u = A$.** Activate $i$ and $j$ together. Both see 2·0·1 and move away from $k$, so both land
  on $b$. Now there is a tower on $b$ and $k$ on $s$, at distance 2: shape T2.
- **$q = A$** (and $u \ne A$). Activate $k$. It moves away from the tower to $s+e$: shape T2,
  with the tower on $x$.
- **$u = q = S$.** Frozen.
- **$u = S$, $q = B$.**
  1. Activate $k$. It joins the tower: shape T3 on $x$.
  2. If $\tau = S$, this is frozen.
  3. Otherwise, the cycle takes each robot $r$ in turn. Activate $r$ alone: it sees 3·0·0 and
     the scheduler sends it to $s$ (D). Activate $r$ again: it sees 1·0·2 and B sends it back
     into the tower.
- **$u = B$, $q = S$.**
  1. Activate $i$ alone. It sees 2·0·1, and B sends it to $s$, where it forms a tower with $k$.
  2. Activate $i$ again. It sees 2·0·1 with the single robot $j$ on $x$, and B sends it back to
     $x$.
  3. Do the same with $j$.
  4. Activate $k$ alone: it stays.

  This is a cycle on $\{x, s\}$.
- **$u = q = B$.** Activate all three robots in each round. $i$ and $j$ move to $s$ while $k$
  moves to $x$, which gives the same shape mirrored. The next round moves them back. This is a
  cycle on $\{x, s\}$.

*Counting.*
- For $u = A$: Lemma 3 from the tower on $b$ and $k$ on $s$ ends in Lemma 2, with the pair
  $\{b-e, b\}$ and $z = s$. That uses at most $\{x-3e,\dots,x+2e\}$, 6 nodes, including $x$.
- For $q = A$: it uses at most $\{x-2e,\dots,x+3e\}$, 6 nodes. ∎

**Lemma 5 (L).** Let the robots be $i, m, j$ on $x-1, x, x+1$. Every such configuration is safe and
occupies at most 6 nodes.

*Proof.*

- **$p = A$.** Activate $j$. It moves away from $m$, to $x+2$. Now there is a pair on $\{x-1, x\}$
  and a robot on $x+2$: shape P. Lemma 2 uses at most $\{x-2,\dots,x+3\}$.
- **$p = B$.** Activate $i$. It moves onto $m$: shape T21 with the tower on $x$ and the single
  robot on $x+1$. By Lemma 4 with $e = +1$, this uses $\{x-3,\dots,x+2\}$ or
  $\{x-2,\dots,x+3\}$. Both contain $x-1$, the node $i$ left.
- **$p = S$.** If $t = S$, the configuration is frozen. Otherwise, activate $m$ and let the
  scheduler send it to $x-1$. Now there is a tower on $x-1$ and a robot on $x+1$, at distance 2:
  shape T2. Lemma 3 uses at most $\{x-3,\dots,x+2\}$. ∎

**Lemma 6 (T3).** If $\tau = S$, a configuration of shape T3 is frozen. Otherwise, activate one robot
and let the scheduler send it to a neighbour: this gives shape T21, and Lemma 4 applies. In either
case it occupies at most 6 nodes. ∎

## 5. Proof of the theorem

By §3 the initial configuration has one of the six shapes, and Lemmas 1–6 show each of them is
safe. The execution "reach the cycle, then repeat it forever" is a fair SSYNC execution. It
occupies at most 6 nodes, and $n \ge 7$, so some node is never visited. ∎

Notes:

- **Where SSYNC is needed.** The scheduler activates two or three robots at once in these places:
  - the robots that turn together (Lemma 1), the pair that swaps (Lemma 2, $p = B$) and the tower
    that moves as one (Lemma 4, $u = A$ and $u = q = B$);
  - the frozen and bouncing rounds, where everyone is activated only for fairness.

  Under FSYNC this freedom is lost, and indeed one colour suffices there [Ooshita2025Colors, $f=0$].
  Activating one robot at a time is not enough: the computer search finds 34 (algorithm, start)
  pairs where the sequential scheduler cannot keep the robots within one step of their starts.
- **Small rings.**
  - $n \le 6$: the proof needs room. It uses that nodes up to 6 steps apart are distinct, and
    on 6 nodes its executions can occupy every node.
  - $n = 5, 6$: exhaustive search (`search/ring3.py`) shows that the theorem still holds.
  - $n = 4$: some algorithms do explore perpetually, so the answer there is yes.

## 6. The proof in Lean

`Theorems/RingObliviousHand.lean` follows this proof step by step, on the model of
`Theorems/RingOblivious.lean`. Every round of every case is written out, and Lean checks that each
activated robot's move is one its decision allows.

| this proof | Lean |
| --- | --- |
| a fair execution that stays on the nodes $S$ | `Trapped A c S` |
| a few rounds, then a cycle that activates everyone | `Trapped.cons`, `Trapped.cycle`, `Trapped.frozen` |
| §2, the decision table | `code A o a b`, with `two` and `three` for the cases |
| Lemma 1 (I) | `trapped_iso` |
| Lemma 2 (P) | `trapped_pair` |
| Lemma 3 (T2) | `trapped_tower2` |
| Lemma 4 (T21) | `trapped_tower21` |
| Lemma 5 (L) | `six_line` |
| Lemma 6 (T3) | `six_tower3` |
| §3, every configuration has a shape | `six_any`, `case_tower`, `case_adj`, `six_perm` |
| the theorem | `Hand.no_perpetual_exploration (hn : 7 ≤ n)` |

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It has no `sorry`
and no `native_decide`, and changing any move in it makes Lean reject the proof.

## 7. What was known

Ooshita and Tixeuil [OT, Theorem 14] prove that with two colours {G, W}, φ = 1 and $k = 3$ under
SSYNC, the only solvable initial configurations for $n \ge 9$ are the eight listed in their
Theorem 13. All eight use both colours. Their Appendix B covers every one-colour configuration:

| configurations | lemma |
| --- | --- |
| towers of one colour | Lemma 25, $n \ge 6$ |
| longest distance ≥ 4 or = 3 | Lemmas 26 and 27 |
| longest distance 2 with a tower | Lemma 28 |
| the pattern XYX, which includes WWW | Lemma 29 |

An algorithm for oblivious robots is a two-colour algorithm whose robots stay W. **So for $n \ge 9$
the theorem above already follows from [OT, Theorem 14].** They do not state it: their Table 1 and
conclusion list only two-colour results. The survey, which cites the same paper as
[Ooshita2022Ring], lists the question as open.

What this note adds:

1. **Rings of 7 and 8 nodes** by hand, and 5 and 6 by exhaustive search. [OT] needs $n \ge 9$.
2. **An explicit statement** that two colours are necessary for three robots, and a
   self-contained proof of it.
3. **A stronger adversary.** It keeps the robots on at most 6 nodes, and the Lean adversary keeps
   every robot within one step of its start.
4. **Machine-checked proofs** in Lean 4: this proof for rings of at least 7 nodes, and a
   certificate-based one for rings of at least 10 nodes. They also check the one-colour case of
   [OT]'s case analysis, which is terse at places: Lemma 27 says "since we do not consider colors
   here … symmetric to C".
5. **A positive answer for n = 4.**

A literature search (Datta–Lamani–Larmore–Petit, Lamani–Potop-Butucaru–Tixeuil, Blin et al.,
Nagahama–Ooshita–Inoue, Ooshita et al. OPODIS 2024 and CANDAR-W 2025, grid and torus papers, and
everything Semantic Scholar lists as citing [OT]) found no other result that states or implies the
one-colour impossibility.
- Some sources could only be read as abstracts: the Information and Computation version of [OT],
  Nagahama et al. (IC 2023) and Blin et al. (DISC 2010).
- The check of [OT] is against its arXiv version, https://arxiv.org/abs/1805.03965 v1.

## References

- [OT] F. Ooshita, S. Tixeuil. *Ring exploration with myopic luminous robots.* SSS 2018;
  Information and Computation 285:104702, 2022. arXiv:1805.03965.
- [Ooshita2025Colors] F. Ooshita, H. Kakugawa, S. Kamei, M. Shibata. *Crash-tolerant perpetual
  exploration of myopic luminous robots with fewer colors on rings.* CANDAR Workshops 2025.
- [Datta2013Local] A. K. Datta, A. Lamani, L. L. Larmore, F. Petit. *Ring exploration by oblivious
  agents with local vision.* ICDCS 2013.
