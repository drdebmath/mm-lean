# GATHERRING, task T1: the growing biggest hole ([Navarra2025Oblivious] Lemma V.1) — 12 Nov 2026

Status: **not proved**; the claim holds in exhaustive simulation; a partial argument below.

**Update, 12 Nov 2026 (second session): step 5 is closed.**  For windows that stay in case (iii)
the claim is **proved** (Theorem A below, one epoch).  The claim as worded for all of task T1
("every run of `k` rounds leaves T1 or grows the biggest hole") is **false**: on the 11-ring with
8 robots an epoch starts in case (iii), passes through case (i), stays in T1 and keeps the biggest
hole (§S5).  What holds on all of T1, and suffices for a bound of `O(n)` epochs, is in §S6.  The
text between here and "Step 5 closed" is the first session's and is kept unchanged.

## The claim

In task T1, case (iii) of move `m1` (at least two holes; not every island of two nodes; not two
holes of one node), every robot next to a biggest hole steps away from it (an island end steps
inward; a lone robot steps into its other hole; between two biggest holes the adversary
chooses).  Lemma V.1 (as the time bound of Theorem V.1 uses it): within one epoch the biggest
hole grows, unless the configuration leaves task T1.

## Evidence

`search/gathering-ring-rr/lemmaV1.py`: from every reachable configuration of task T1 (every start
of the amended class, every round-robin order, every orientation), every run of `k` rounds either
leaves task T1 or ends with a bigger biggest hole.  Checked for `n ≤ 10`, `k ≤ 4`, and
`(n, k) = (7, 5), (8, 5)`: no exception.

## Why the source's proof is not enough

The source argues that the robots next to the biggest hole leave it, so the hole grows by two per
epoch.  It does not treat two interactions that the adversary controls:

* a lone robot on a tower between two biggest holes steps into one of them (the adversary
  chooses), which shrinks that hole without emptying its own node;
* an island of two nodes between two biggest holes swaps its robots (each end steps away from its
  own biggest hole onto the other end), so neither end empties.

## Partial argument (window `[t, t + k)`, assume the biggest hole size `M` stays and T1 case (iii) holds)

1. **No node empties.**  A robot leaves a node only when the node is next to a biggest hole; if
   the node empties it merges with that hole, which then has more than `M` nodes.
2. Hence holes only shrink and islands only grow; the set of biggest holes only loses members.
   It never becomes empty: a hole shrinks only when a robot flees *another* biggest hole, which
   keeps its size.
3. Take a biggest hole `H` that lives through the window.  Every robot on its left end `e` at
   time `t` is activated once and steps off `e`.  As `e` never empties, some robot steps onto `e`
   in the window, from its other neighbour `x`, fleeing a biggest hole `H₂` beyond `x`: at that
   moment the island is exactly `{e, x}`.
4. If every biggest hole lives through the window, the island between two of them is fixed for
   the whole window, so by 3 every island has two nodes and every hole is biggest — case (i), not
   case (iii): contradiction.
5. **Open case**: a biggest hole `H₂` next to a living `H` (across an island of two) dies during
   the window.  It dies by a lone robot on a tower `y` fleeing a biggest hole `H₄` beyond `y`;
   by 1, `y` keeps a robot through the window, so some robot steps back onto `y` or not all of
   `y`'s robots leave it — which needs `H₄` to die before their activation, and so on along the
   ring.  Closing this chain (a finite ring, each death caused by a living biggest hole further
   along) is the missing step.

## What a formal proof needs

* Islands and holes of an arbitrary configuration on `ZMod n` (maximal runs, the biggest hole,
  adjacency) — none of the earlier parts needed them, as their shapes have at most two islands.
* The answers of move `m1` (i), (ii), (iii) on views, for the rule hypothesis.
* The argument above with step 5 closed, plus the transitions out of case (iii) within a window
  into cases (i), (ii) (handled: `RingRRPair.twoOnes_exit` for (ii)) and into tasks T2–T5.

---

# Step 5 closed — 12 Nov 2026 (second session)

Sections S1–S4: the proof for case (iii).  S5: the counterexample to the per-epoch claim on all of
T1.  S6: what replaces it.  S7: the tests.  S8: for the formaliser.  S9: literature and caveats.

## S1. Notation

The ring is `ZMod n`.  Round `s` activates one robot; `C_s` is the configuration before round `s`
and `C_{s+1}` the one after it.  "At time `s`" means "in `C_s`".  A robot changes node only in a
round in which it is activated, and then by at most one edge.

* `occ_s(x)`: node `x` holds at least one robot at time `s`.
* `Run_s(a, m)`: the `m` nodes `a, a+1, …, a+m−1` are empty at time `s`.
* `M_s`: the largest `m` with `Run_s(a, m)` for some `a` (the size of the biggest hole).
* `big_s(x)`: `x` lies in a run of `M_s` empty nodes, i.e. `x` is a node of a biggest hole.  If
  `Run_s(a, M_s)` then `a−1` and `a+M_s` are occupied (else a longer run), so such a run *is* a hole.
* A **window** is `W = {t, …, t+k−1}`, `k` consecutive rounds.  Under round robin every robot is
  activated in exactly one round of `W` (`window_unique`, `window_hit` in `RingRRGather.lean`).
* `d` always ranges over `{+1, −1}`.

No island is needed in the proof: only runs of empty nodes and the occupancy of neighbours.

## S2. The hypothesis on the rule

**(Flee)** at round `s`, for the activated robot, on node `x`: let `D = {d : big_s(x+d)}`.  If `D`
is empty the robot stays on `x`.  Otherwise it ends on a node of `{x − d : d ∈ D}` (when `D` has
both directions the frame, hence the adversary, picks one of the two neighbours; **it does not
stay**).

This is the last line of move `m1` ("else `r` moves away from the biggest hole") and also its line
for all islands of two nodes with a unique biggest hole ("`r` moves toward its occupied
neighbour").  So (Flee) holds at every configuration of T1 in case (iii) and in case (i) with one
biggest hole.  Checked against `gring.moves` on every occupancy of the rings of 5 to 14 nodes
(`v1_window.py rule`).  It covers the four situations: an island end steps inward; a lone robot
next to one biggest hole steps into its other hole; a lone robot between two biggest holes steps
into one of them; everyone else stays.

## S3. The statement

**Theorem A.**  Let `W = {t, …, t+k−1}` be a window of a round-robin execution such that, for every
`s ∈ W`:

* (W2) `C_s` has at least two occupied nodes and at least one empty node;
* (W3) the robot activated at round `s` obeys (Flee) with respect to `C_s`.

Then `M_{t+k} ≥ M_t`.  If moreover `M_{t+k} = M_t =: M`, then the occupied set is the same at every
time of `[t, t+k]`, and in it every occupied node has exactly one occupied neighbour and every
empty node is a node of a biggest hole (the pattern "two occupied, `M` empty" repeated around the
ring).

**Corollary (Lemma V.1 for case (iii)).**  If `C_s` is in task T1, in case (iii) or in case (i) with
a unique biggest hole, for every `s ∈ W`, then `M_{t+k} ≥ M_t + 1`.  In words: **from a
configuration of case (iii), within `k` rounds (one epoch, at any phase of the round robin) the
biggest hole has grown, or the configuration has left case (iii)** — to another task, or to
case (i) or (ii) of T1.  No hypothesis on `n`, on towers or on the start class.

*Proof of the corollary.*  T1 has at least two holes, hence (W2); (Flee) holds by S2.  The
exceptional pattern of Theorem A has all islands of two nodes and all holes biggest, which is
neither case (iii) nor "a unique biggest hole" with two holes or more.  ∎

## S4. Proof of Theorem A

Fix the window and (W2), (W3).  By (W2), `1 ≤ M_s ≤ n − 2` for `s ∈ W`.

**F1 (one step).**  Let `s ∈ W`, the activated robot on `x`.  Then `M_{s+1} ≥ M_s`, and if `x` is
empty at time `s+1` then `M_{s+1} ≥ M_s + 1`.

*Proof.*  If the robot stays, `C_{s+1} = C_s`.  Otherwise it ends on `x − d` with `big_s(x+d)`.  As
`x` is occupied, the run of `M_s` empty nodes through `x+d` is `x+d, x+2d, …, x+M_s d`.  The only
node that can become occupied is `x − d`, and it is none of them: `x − d = x + jd` with
`1 ≤ j ≤ M_s` would give `n ∣ j + 1 ≤ M_s + 1 < n`.  So these nodes are empty at `s+1`:
`M_{s+1} ≥ M_s`.  If `x` is empty at `s+1`, then `x, x+d, …, x+M_s d` are `M_s + 1` consecutive
empty nodes.  ∎

From now on assume `M_{t+k} = M_t = M`; we derive the pattern.  By F1, `M_s = M` on `[t, t+k]` and:

**F2.**  (a) No node empties: `occ_s(x)` implies `occ_{s'}(x)` for `t ≤ s ≤ s' ≤ t+k`.
(b) `big_{s'}(x)` implies `big_s(x)` for `s ≤ s'` (the same `M` nodes were empty earlier).
(c) If `occ_s(x)` and `big_s(x+d)`, then `x+d, …, x+Md` are empty and `x+(M+1)d` is occupied at
time `s`.

**F3 (round robin).**  (a) A robot activated at round `u ∈ W` keeps its node on `[t, u]` and on
`[u+1, t+k]`.  (b) If node `z` is empty at time `s ∈ W`, a robot standing on `z` at a time
`u ∈ (s, t+k]` was activated in a round of `[s, u)`; so it is not activated at round `u`, and no
robot ever leaves `z` in `(s, t+k)`.

**Lemma A (no robot steps into a biggest hole).**  There is no round `s ∈ W` at which the activated
robot moves from its node `y` to `y + d` with `big_s(y+d)`.

*Proof.*  Suppose there is one, and take such `(s, y, d)` with `s` **largest**; call the robot `ρ`.

1. By (Flee), ending on `y + d = y − (−d)` needs `big_s(y − d)`.  By F2(b), `big_u(y ± d)` for all
   `u ∈ [t, s]`: both neighbours of `y` are empty on `[t, s]`.
2. `y` is occupied at time `t+k` (F2(a)).  Let `q` be a robot on `y` at time `t+k`, and `u` its
   round.
3. `q` did not step **onto** `y` at round `u`: it would come from `y ± 1`; for `u ≤ s` these nodes
   are empty at time `u` (item 1); for `u > s` they are empty at time `s`, and F3(b) says a robot
   standing on one of them at time `u` is not activated at round `u`.
4. So `q` is on `y` at time `u` and stays there at round `u` (F3(a): had it moved, it would not be
   on `y` at `t+k`).  By (Flee), neither `big_u(y+d)` nor `big_u(y−d)`.  With item 1: `u > s`.
5. At time `s`, by F2(c), the biggest hole through `y − d` is `Λ = {y−d, y−2d, …, y−Md}`.  At time
   `u` it is not entirely empty (otherwise `big_u(y−d)`, as `M_u = M`).  Let `s' ∈ [s, u)` be the
   first round whose move puts a robot on a node of `Λ`; at time `s'` all of `Λ` is empty, so its
   nodes satisfy `big_{s'}`.  `s' ≠ s`, because `ρ` went to `y + d ∉ Λ` (again `n > M + 1`).
   The mover of round `s'` comes from an occupied neighbour of `Λ`, so
   * from `y`, onto `y − d`: by (Flee) this needs `big_{s'}(y+d)`; but `y + d` holds `ρ` from
     time `s+1 ≤ s'` on (F2(a)).  Impossible.
   * from `y − (M+1)d`, onto `y − Md`: a robot steps into a biggest hole at round `s' > s`.  This
     contradicts the choice of `s`.  ∎

In step 5 the hole on the far side of `y` must die before `q`'s turn, and it can only die from its
far end, later than `s`: this is the chain of the first session's step 5, and taking `s` largest
closes it — **the chain is strictly increasing in time inside a window of `k` rounds**; the
finiteness of the ring is not used.

Consequence, with F2(b): on `[t, t+k]` the predicate `big_s` does not depend on `s`, and a node of a
biggest hole is empty at every time of the window.

**Lemma B (the island next to a biggest hole).**  Let `e+d, e+2d, …, e+Md` be a biggest hole (at
one time of `[t, t+k]`, hence at every time).  Then `e` and `e − d` are occupied at every time of
`[t, t+k]`, and `e−2d, …, e−(M+1)d` is a biggest hole.

*Proof.*  The hole is empty at every time and `M_s = M`, so `e` is occupied at every time (an
empty `e` would give `M + 1` consecutive empty nodes).  Let
`q` be on `e` at time `t+k`, with round `u`.  If `q` is on `e` at time `u`: `big_u(e+d)`, so by
(Flee) it ends on `e − d` or `e + d`, not on `e`, and never returns (F3(a)) — impossible.  So `q`
stepped onto `e` at round `u`, not from `e + d` (empty), hence from `e − d`; ending on
`e = (e−d) − (−d)` needs `big_u(e − 2d)`.  As `e − d` is occupied at time `u`, F2(c) gives the
biggest hole `e−2d, …, e−(M+1)d`; by the consequence of Lemma A it is a biggest hole at every
time, and `e − d`, next to it, is occupied at every time.  ∎

**End of the proof.**  `M ≥ 1`, so some `Run_{t+k}(a, M)` exists; put `c = M + 2`.  By induction on
`j ≥ 0`: the nodes `a − jc, …, a − jc + M − 1` are a biggest hole, and `a − jc − 1`, `a − jc − 2`
are occupied, at every time of the window.  (`j = 0`: Lemma B with `e = a − 1`, `d = +1` gives
`a − 1`, `a − 2` occupied and the biggest hole `a − c, …, a − 3`.  Step: the same with
`a − (j+1)c` in place of `a`.)  Every node of `ZMod n` is
`a − jc + i` for some `j ≥ 0` and `i ∈ {−2, −1, 0, …, M−1}` (division by `c`), so the occupancy of
every node is known and constant on the window: occupied exactly for `i ∈ {−2, −1}`.  The node with
`i = −1` has `a − jc` empty and `a − jc − 2` occupied; the node with `i = −2` has `a − jc − 1`
occupied and `a − (j+1)c + M − 1` empty.  ∎

**Where each hypothesis is used.**  Round robin: F3 only (each robot once per window).  "Does not
stay next to a biggest hole, even between two": item 4 of Lemma A and the first case of Lemma B.
"Moves only away from a biggest hole": F1, items 1 and 5 of Lemma A, Lemma B.  Two occupied
nodes: `n > M + 1`.

## S5. An epoch of T1 that does not grow the biggest hole

The claim under "The claim" and "Evidence" above — *every* run of `k` rounds from a configuration
of T1 leaves T1 or grows the biggest hole — is false.  `lemmaV1.py` could not see it: it needs
three islands and holes of two nodes, so `n ≥ 11`.

Ring of 11 nodes, 8 robots: `a` on node 2; `b1, b2` on 3; `c` on 6; `d1, d2` on 7; `e1, e2` on 10.
Holes `{0,1}`, `{4,5}`, `{8,9}`: three biggest holes, `M = 2`, islands `{2,3}`, `{6,7}`, `{10}`:
task T1, case (iii).  Round robin in the order `d1, c, d2, b1, a, e1, e2, b2` (first epoch):

| round | robot | move | occupancy after (robots per node 0…10) | case | biggest holes |
|---|---|---|---|---|---|
| 1 | `d1` | 7 → 6 (flees `{8,9}`) | `..12..21..2` | (iii) | 3 |
| 2 | `c` | 6 → 7 (flees `{4,5}`) | `..12..12..2` | (iii) | 3 |
| 3 | `d2` | 7 → 6 | `..12..21..2` | (iii) | 3 |
| 4 | `b1` | 3 → 2 (flees `{4,5}`) | `..21..21..2` | (iii) | 3 |
| 5 | `a` | 2 → 3 (flees `{0,1}`) | `..12..21..2` | (iii) | 3 |
| 6 | `e1` | 10 → 9 (between two biggest holes; the adversary's choice) | `..12..21.11` | **(i)**, two biggest holes | 2 |
| 7 | `e2` | 10 → 0 (case (i): toward its empty neighbour; node 10 empties) | `1.12..21.1.` | (iii) | 1 |
| 8 | `b2` | 3 → 2 (flees `{4,5}`) | `1.21..21.1.` | (iii) | 1 |

Every robot is activated once, the configuration is in T1 at every round, and `M = 2` at the end.
`v1_window.py example` replays it with `gring.moves`.  It is the smallest: no such epoch for
`6 ≤ n ≤ 10` (`k ≤ 10`), for `n = 11`, `k = 6, 7`, for `n = 12, 13`, `k = 7, 8`, for `n = 14`,
`k = 7`; for `n = 11` there are 3 starts with `k = 8` and 9 with `k = 9`, all with three holes of
two nodes.  (On the 5-ring the per-epoch claim fails only in case (ii), on the starts already
excluded from the class: `proof/navarra2025-five-ring-k4.md`.)

This does not contradict Theorem A: the window leaves case (iii) at round 6.  It does not
contradict the source's Lemma V.1 either (which only says "less than `n` epochs"), but it does
contradict the reading "the biggest hole grows in every epoch of T1".  The mechanism is the one
missing in the source's proof: in case (i) with several biggest holes a robot steps **into** a
biggest hole, and (unlike in case (iii)) its node may empty without the biggest hole growing.

## S6. What holds on all of T1

The cases of T1, on a configuration: (i-a) all islands of two nodes, one biggest hole; (i-b) all
islands of two nodes, several biggest holes; (ii) exactly two holes, of one node each, not (i);
(iii) the rest.  Rule hypotheses: (Flee) in (iii) and (i-a); **(Into)** in (i-b): a robot on `x`
with `big(x+d)` ends on `x + d` (it has one empty neighbour), the others stay; the answers of
`PairRule` / `AllTwoRule` (`RingRRPair.lean`) with two holes of one node.

**Proposition B (a unique biggest hole grows by two per epoch).**  Let `C_s` be in T1 for every
`s ∈ W`, and let `C_t` have exactly one biggest hole.  Then `M_{t+k} ≥ M_t + 2`.

*Proof.*  A unique biggest hole excludes (i-b) and (ii), so (Flee) applies.  Invariant on
`[t, t+k]`: there is an interval `R_s` of empty nodes, containing the hole `R_t = {a, …, a+M−1}`,
which is the unique biggest hole at time `s`.  Step: only robots next to `R_s` move, away from it,
so no node of `R_s` is stepped onto (a node with `R_s` on both sides is the only occupied node:
one hole, not T1); if the mover's node `x` empties, `R_{s+1} = R_s ∪ {x}`, and no other hole
gains a node.  Let `e = a − 1`; we show `e ∈ R_{t+k}`.  If not, `e` is occupied at every time (an
empty `e` joins `R_s`, as `a ∈ R_s`).  Take `q` on `e` at `t+k`, with round `u`.  On `e` at time `u`
it leaves `e` (it is next to `R_u`) and does not return.  So it stepped from `e − 1` onto `e`,
which by (Flee) needs `e − 2 ∈ R_u`; `R_u` is an interval containing `e + 1` and `e − 2` but not
`e − 1`, `e`, so it is the whole ring but these two nodes: one hole, not T1.  Symmetrically
`e' = a + M ∈ R_{t+k}`, and `e ≠ e'` (else one occupied node).  ∎

**Proposition C (leaving case (i-b)).**  From a configuration of case (i-b), within `k` rounds a
robot steps into a biggest hole (nothing moves before, and the robots next to a biggest hole are
activated in every window).  After that step `M` is unchanged (another biggest hole is intact;
the hole entered has `M − 1` nodes; if the mover's node empties it is a new hole of one node).
For `M ≥ 2` the number of biggest holes drops by one.

**Proposition D (case (i) is met at most once per value of `M`).**  After the step of
Proposition C, as long as the configuration is in T1 with the same `M`, it is not in case (i).

*Proof.*  Let the mover go from `x` to `x − 1`, its island being `{x, x+1}`.  In cases (ii), (iii)
with `M` constant no node empties (F1; in (ii) an emptied node gives holes of one and two nodes,
task T4).  If `x` keeps a robot, `x` has two occupied neighbours for ever.  If `x` empties and
`M = 1`: `x − 2` was occupied, and now has two occupied neighbours.  If `x` empties and `M ≥ 2`:
the invariant is "`x − 1`, `x + 1` occupied, and either `x` occupied, or `x` and `x − 2` empty and
(`x − 3` occupied ⟹ `x − 4` occupied)".  It holds after the step (for `M = 2`, `x − 3` is the end
of an island of two nodes; for `M ≥ 3` it is empty).  It is kept: `x − 2` could be stepped onto
from `x − 1` (needs `big(x)`, but `{x}` is a hole of one node, `M ≥ 2`) or from `x − 3` (needs
`big(x − 4)`, but `x − 4` is occupied); `x − 3` can only be stepped onto from `x − 4`, which keeps
a robot.  Under the invariant either `x` has two occupied neighbours or `x − 1` has none.  ∎

Also: from case (iii) with `M = 1`, case (i) is not met while `M = 1` (a node that becomes occupied
was a hole of one node, so it has two occupied neighbours, for ever).

**Consequence (the bound that replaces "the hole grows every epoch").**  From a configuration of T1
at time `t`, `n ≥ 6`:

* *Several biggest holes, `M ≥ 2`*: by time `t + 3k` the configuration has left T1 or `M` has
  grown.  (No (i-b) in `[t, t+k)`: Theorem A.  Otherwise (i-b) at some `s₁ < t + k`; Proposition C
  gives the step at some `s₂ < s₁ + k`; Proposition D gives case (iii) from `s₂ + 1` on; Theorem A
  on the window starting at `s₂ + 1`, which ends by `t + 3k − 1`.  Case (ii) needs `M = 1`.)
* *After a growth* (in (iii) or (i-a): one hole gains a node, the others do not) the biggest hole
  is unique, and stays so in T1 (proof of Proposition B): `+2` per `k` rounds.  As `M ≤ n − 3` in
  T1, T1 is left within `k (⌊(n − 3 − M)/2⌋ + 1)` rounds.
* *`M = 1`*: with exactly two holes, `RingRRPair.twoOnes_exit` (`3k + 1` rounds).  With three or
  more, by time `t + 2k`: T1 is left, or `M = 2` (then unique), or two holes remain (then
  `3k + 1` more).

So T1 lasts **at most `max(k (⌊n/2⌋ + 1), 5k + 1)` rounds**: `O(n)` epochs, `O(1)` epochs (at most
three) before the first growth and one epoch per growth of two afterwards.  The source's "the
biggest hole grows by 2 in each epoch" is right once the biggest hole is unique; its "a unique
biggest hole exists at the end of the first epoch" is not what is proved here (three epochs).
The arithmetic of this consequence is not tight and is the least checked part of this section.

## S7. Tests run (`search/gathering-ring-rr/v1_window.py`, one core, about two CPU-minutes in total)

A window is searched exhaustively: every order of the `k` activations and every choice of the
adversary, states `(robots not yet activated per node, robots activated per node)`.

| test | what | range | result |
|---|---|---|---|
| `pure n k` | Theorem A's corollary: from every configuration of case (iii) (all towers), no window keeps case (iii) with `M` not bigger | every `5 ≤ n ≤ 12`, `2 ≤ k ≤ 8` (10860 starts); `(9,9)`, `(11,10)`, `(11,11)`, `(12,10)`, `(13,7)`, `(13,9)`, `(14,6)`, `(14,8)`, `(15,7)`, `(16,6)` (up to 13171 starts each) | no exception |
| `rand` | the same, 3000 random starts | `12 ≤ n ≤ 24`, `6 ≤ k ≤ 16` | no exception |
| `rand2` | the same, 1500 random starts in which every hole is biggest | `n ≤ 26`, `k ≤ 16` | no exception |
| `claims n k` | on every *partial* window of case (iii) with `M` constant: (A1) a robot that can step into a biggest hole stands on a node with no activated robot (items 1–3 of Lemma A); (A2) a robot that stays on a node `y` from which a robot stepped into a biggest hole: the biggest hole on the other side was entered from its far end (item 5); (A4) an activated robot on a node `e` next to a biggest hole: `e − d` is occupied and `e − 2d` is in a biggest hole, or that hole was entered from its far end (Lemma B) | `(6,6)`, `(7,7)`, `(8,8)`, `(9,8)`, `(10,8)`, `(11,8)`, `(12,8)`, `(13,7)`, `(14,6)`; 85094 states at `(12,8)` | no exception |
| `steps n k` | one step from every configuration of T1: `M` never shrinks; F1; the mover flees a biggest hole; unique after growth; uniqueness kept; biggest holes only die; (i-b): into a biggest hole, `M` kept, case (i) left, one biggest hole fewer for `M ≥ 2` | `(6,6)`, `(7,7)`, `(8,8)`, `(9,9)`, `(10,8)`, `(11,8)`, `(12,8)`, `(13,7)` | no exception |
| `rule n` | (Flee) and (Into) against `gring.moves`, every occupancy in T1; `n ≥ M + 3` | `n = 5, …, 14` | agree |
| `unique n k` | Proposition B | `(7,7)`, `(8,8)`, `(9,9)`, `(10,9)`, `(11,9)`, `(12,8)`, `(13,8)`, `(14,7)` | no exception |
| `reenter n` | Proposition D at the level of occupancy (towers free) | `n = 6, 8, 9, …, 16` (the 7-ring has no such configuration) | case (i) never met again; (ii) only for `M = 1` |
| `mixed n k` | the per-epoch claim on all of T1 | every `5 ≤ n ≤ 10`, `2 ≤ k ≤ 10` (12734 starts); `(11,6…9)`, `(12,7)`, `(12,8)`, `(13,7)`, `(13,8)`, `(14,7)` | **fails** at `(11,8)` (3 starts) and `(11,9)` (9 starts); on the 5-ring only on excluded starts (case (ii), `k ≥ 4`); holds elsewhere in the range |
| `example` | the run of S5, move by move | — | replayed |
| `stretch 11 start` | every round-robin order from 5 of these starts: longest stay in T1 with `M` constant | `k = 8, 9` | 11 to 14 rounds (at most 1.62 epochs; the bound of S6 is 3) |

## S8. For the formaliser

Statement to prove first, self-contained (no islands, no task predicates): **Theorem A** with
hypotheses (W2), (W3) on a window.  Suggested order:

1. `Run`, `M`, `big` on an occupancy `ZMod n → Prop` (S1), with `M ≤ n − 2` from two occupied
   nodes, and "a run of `M` empty nodes has occupied neighbours".
2. F1 (one step; the only arithmetic is `n ∤ j + 1` for `1 ≤ j ≤ M`), then F2.
3. F3 from `window_unique` / `window_hit`.
4. Lemma A, by strong induction on `t + k − s` (or: take the largest `s`).  The invariant over the
   window is F2 ("no node empties, biggest holes are the same nodes or die"); the quantity that
   decreases is `t + k − s`, the number of rounds left after an entry into a biggest hole; the
   robot that matters is `q`, any robot on `y` at the end of the window — it is activated after
   `s` and stays, which forces a later entry.
5. Lemma B and the induction on `j`; the conclusion as "every occupied node has exactly one
   occupied neighbour and every empty node is `big`".
6. Then the link to the rule: at a view of T1 case (iii) or (i-a) the answer is (Flee).  The case
   predicate "all islands of two nodes" is best stated as "every occupied node has exactly one
   occupied neighbour", which is the form Theorem A delivers.

After that, in this order: Proposition B (short, same tools), Proposition C, Proposition D, and
the consequence of S6.  The per-epoch statement on all of T1 must **not** be stated: it is false
(S5).

## S9. Literature and caveats

* The source is A. Navarra and F. Piselli, *Oblivious Robots Under Round Robin: Gathering on
  Rings*, arXiv:2502.03939v2 (7 Feb 2025), published at IJTCS-FAW 2025 (LNCS 15828, pp. 166–180).
  A web search (12 Nov 2026) found no journal version and no erratum; a follow-up on
  vertex- and edge-transitive graphs is arXiv:2511.08222 (Cicerone, Di Fonso, Di Stefano,
  Navarra), not read.  The proceedings version was not accessed; the proof of Lemma V.1 read here
  is the arXiv one.  Nothing here is claimed as new mathematics beyond completing that proof.
* Everything depends on the reading of move `m1` in `gring.py`, in particular: a lone robot
  between two biggest holes **moves** (to either side).  If it stayed, Theorem A would fail (three
  lone robots at distance 3 on the 9-ring never move).
* Theorem A and Propositions B–D are written proofs, tested but not machine-checked.  The
  consequence of S6 is a composition whose constants were not optimised or tested beyond
  `stretch`.
* Not treated here: the transitions out of T1 (which task is reached), the 5-ring, and case (ii)
  (already in `RingRRPair.lean` for `n ≥ 6`).

---

# Fix-queue lane, 12 Nov 2026 (third session): the landing shapes and the composition re-derived

## L1. Where a run lands when it leaves T1 (tested)

`search/gathering-ring-rr/landing.py`: every start of the amended class, every round-robin order,
every adversary choice; every transition from a configuration of T1 to one outside T1, recorded
as (task, hole sizes, number of occupied nodes).  Range: `(n, k)` = `(5, 3…5)`, `(6, 3…5)`,
`(7, 3…5)`, `(8, 3…5)`, `(9…12, 4)`, and the full dispersed rings `n = 6…9`.  Result: always
task T4 (two holes, one of one node), task T5 (`p`), or — only on the 6-ring — task T2 with one
hole of one node.  **No run lands on three consecutive nodes (`o3`) or on two adjacent nodes
(`o2`) from T1**; so no third error in the source here.

Why (the proof to formalise).  In T1 a move changes the occupancy at two nodes at most: the
mover's node `x` may empty, its target may fill.  (a) An island end steps inward (cases (iii),
(i-a), (ii)): the target is occupied; if `x` empties it joins the hole beside it; the number of
holes does not change.  (b) A lone robot steps into its other hole `H'` (case (iii)): if `H'` has
one node and the robot was alone, `x` joins the biggest hole on its other side and `H'` vanishes —
the number of holes drops by one; with exactly two holes this would need `H'` of one node and the
other hole bigger, which is task T4, not T1; so from T1 at least two holes remain.  (c) In case
(i-b) a robot steps into a biggest hole of `M` nodes: for `M ≥ 2` that hole survives; for `M = 1`
it vanishes, and if the mover's node keeps a robot the number of holes drops by one — from two
holes (the only such T1 configuration with all islands of two nodes and holes of one node and two
holes is the 6-ring) to one hole of one node: the 6-ring exit.  With at least two holes after
the move, the configuration is in T1, T4 (`h`) or T5 (`p`): `o1`, `o2`, `o3`, `b4`, `b5`, `f`
have at most one hole.

## L2. The composition (re-derived)

Cases of T1: (i-a) all islands of two nodes, one biggest hole; (i-b) all islands of two nodes,
several biggest holes; (ii) two holes of one node, not (i); (iii) the rest.  Write `M` for the
size of the biggest hole; in T1, `M ≤ n − 3` (two holes at least, two occupied nodes at least).

1. *From (iii) or (i-a) at `t`.*  If the `k` rounds from `t` stay in (iii) ∪ (i-a): Theorem A
   gives `M_{t+k} ≥ M_t + 1` (the pattern of Theorem A is (i-b)).  Otherwise the run leaves
   T1 (done), or reaches (ii) (then `RingRRPair.twoOnes_exit`), or reaches (i-b) at some
   `s₁ < t + k` (item 2).
2. *From (i-b) at `s₁`.*  Proposition C: a robot steps into a biggest hole at some
   `s₂ < s₁ + k`, nothing moving before; `M` unchanged.  Proposition D: from `s₂ + 1`, while in
   T1 with the same `M`, never case (i).  So item 1 applies from `s₂ + 1` without reaching (i-b):
   by `s₂ + 1 + k ≤ t + 3k`, `M` has grown, or the run left T1 or reached (ii).
3. *After a growth* (in (iii) or (i-a) a growth makes the grown hole the only biggest one: the
   node that empties joins one hole, or merges two holes into one larger than all others),
   Proposition B: while in T1, `+2` per `k` rounds, and the biggest hole stays unique (so neither
   (i-b) nor (ii) is met again).
4. *Bound.*  Phase 1 (items 1–2) lasts at most `3k` rounds; if it ends in (ii), `3k + 1` more
   rounds reach the shape of T4 (`twoOnes_exit`); otherwise phase 2 lasts at most
   `k (⌊(n − 3 − 1)/2⌋ + 1)` rounds (from `M ≥ 1 + 1 = 2`… to `n − 3`).  Total at most
   `max(6k + 1, 3k + k(⌊n/2⌋ + 1))`, which is at most `k (n + 6)` for `n ≥ 6` and `k ≥ 1`: the
   bound of `RingRRAssemble.V1Hyp`.  (§S6 states `max(k(⌊n/2⌋ + 1), 5k + 1)`; the difference is the
   `3k` of phase 1 before the `3k + 1` of (ii), which §S6 counts from the start of T1 with `M = 1`;
   the larger constant here is safe and enough, as the claims are `O(n)`.)
5. *(ii) and the rule.*  (ii) is inside T1 for the source, but `V1Hyp` lets the run stop there,
   because `twoOnes_exit` is proved.

## L3. The plan for Lean

`RingRRV1.lean`: occupancy, runs and `M` on an execution (`Nat.findGreatest`), (Flee) and (Into)
as properties of a round; F1, F2, F3, Lemma A, Lemma B, the induction around the ring
(Theorem A); Propositions B, C, D; the landing lemma (L1); the link to the rule (`mT1` answers
(Flee) in (iii) and (i-a), (Into) in (i-b)); the composition (L2) discharging `V1Hyp`.

## L4. Lemma V.1 proved in Lean (12 Nov 2026, third session, later)

`MobilityMatters/Survey/GatheringObliviousGraphs/RingRRV1.lean` proves `RingRRAssemble.V1Hyp` with
no hypothesis (`v1Hyp`; standard axioms only), hence `gathers_ge7'` and `gathers_six'`.  What is
proved, and where it departs from §S6 and §L2:

* **Theorem A** (§S3–S4) exactly as on paper: `F1`, `F2a`, `F2b`, `M_const`, `first_entry`,
  `q_late`, `lemmaA` (strong induction on the rounds left in the window), `run_fwd` (a run of the
  biggest size stays empty to the end of the window), `lemmaB`, `runW_iter` (the induction around
  the ring with step `M + 2`), `thmA` (every occupied node has exactly one occupied neighbour,
  every empty node is a node of a biggest hole).  Nothing in §S4 needed changing.
* **The rule** (§S2): `rule_flee` (move `m1` answers (Flee) in cases (iii) and (i-a)) and
  `rule_into` (it answers (Into) in case (i-b)), through `nb_frame`: the two tests of `m1`
  ("a biggest hole on my `+` side", "on my `−` side") are `bigR` at the two neighbours, and
  `bigA_iff`: a biggest hole of Table I is a hole of the size `maxRun`.
* **The landing** (§L1): `land_flee`, `land_into` (and their reflections): from task T1 outside
  case (ii), one step keeps two holes — the only step that could remove a hole needs a hole of one
  node next to the mover, and then a third hole exists (`third_start`), since exactly two holes of
  sizes 1 and `M ≥ 2` is task T4 and of sizes 1 and 1 is case (ii).  With two holes, a
  configuration outside T1 is `p` or task T4 (`inv_of_land`).  So **no run leaves T1 into `o3`,
  `o2`, one hole or no hole**: the simulation of §L1 is now a proof (for `n ≥ 6`).  Case (ii) is
  not entered by these lemmas: the run stops there, and `twoOnes_exit` (proved) takes over.
* **The composition is not §S6's.**  Instead of Propositions B and D, a potential:
  `Φ = (n − M) + [one biggest hole ? 0 : |big| + [three consecutive occupied nodes ? 0 : n + 1]]`,
  with `|big|` the number of nodes of biggest holes (`Phi`, `Phi_le : Φ ≤ 3n + 1`).
  - One step never raises `Φ` (`phi_step`): a (Flee) step either grows `M` — then the grown hole
    is the only biggest one (`grow_uniq`) — or empties no node, so the biggest holes only lose
    nodes, uniqueness and three-in-a-row persist (`mono_big`, `mono_uniq`, `mono_three`).  An
    (Into) step keeps `M` (`into_occ`) and drops the bracket: for `M ≥ 2` the entered hole stops
    being biggest (`|big|` drops), for `M = 1` three consecutive nodes become occupied.
  - Two epochs lower `Φ` (`phi_drop`): if the first epoch never meets case (i-b), Theorem A grows
    `M` (`grow_window`); otherwise, from the first (i-b) configuration a robot steps into a biggest
    hole within one epoch (`into_window`, Proposition C).
  - So T1 (outside (ii)) lasts at most `2k(3n + 2) = k(6n + 4)` rounds (`t1_exit`).  This replaces
    the bound `max(6k + 1, 3k + k(⌊n/2⌋ + 1))` of §L2 (which needed Propositions B and D and is
    not formalised); the constant is worse (6 epochs per unit of `n` instead of one half), the
    proof shorter.  `V1Hyp`'s bound is now `k(6n + 4)` (it was `k(n + 6)`, which the proof does not
    give), and `gathers_ge7`/`gathers_six` gather within `k(7n + 12) + 2` rounds (was
    `k(2n + 12) + 2`).  Both are `O(n)` epochs, which is what the claims need (`Bound.bigO`).
* **Not needed in Lean:** Propositions B and D, the per-`M` bookkeeping of §S6, and the 6-ring
  disjunct of `V1Hyp` (kept in the statement; `t1_exit` never uses it, as case (ii) is an exit).


## L5. The rows (12 Nov 2026, third session, end)

With `v1Hyp` proved, the six rows of `ring-rr` and `ring-rr-distinct` are proved exactly as
generated (`MobilityMatters/Survey/GatheringObliviousGraphs/RingRRClass.lean`; the small rings in
`RingRRSmall.lean`).  Two points of the paper side that the formalisation settled:

* **The rings of four and five nodes.**  On four nodes the view of `p` is symmetric (`2 = −2`), so
  the source's task T5 cannot name a direction; the first activated robot steps to either middle
  node and every other robot follows within the epoch (`four_p`).  On five nodes task T1 is
  exactly two holes of one node (`T1_five`), and the class's 5-ring exception is exactly what
  makes the pair merge: with one robot on each node of the pair, the first of them to move steps
  onto the other, giving `p` (`five_pair`); four single robots reach that configuration through
  task T2 (`five_four`).
* **The time.**  Lean gives at most `7n + 14` epochs (`k (7n + 12) + 2` rounds, `time_le`), not
  the source's `n − 3`; the rows ask `O(n)`, so this is enough.  The constant comes from the
  potential of §L4 (six epochs per unit of `n` in T1) and the phases of parts 1–3.
