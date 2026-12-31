# Referee report: `proof/dispersion-log-k-general.md`

Report under review: *Dispersion with O(log k) bits from general starts: sinks as maximal DFS
objects*, with its code `search/dispersion-logk-general/{check_cover.py, scan_sim.py}`.
Context: `proof/dispersion-log-k-memory.md` (Theorem 1, rooted) and its review.
Referee scripts: `search/dispersion-logk-general/review/replay_schedules.py` (CPU < 1 s).
Sources read: KS (OPODIS 2021, Algorithms 1–4, §§4–5), KKMS (arXiv 2503.16216, §§5, 8.1, 8.2),
Pattanayak et al. (arXiv 2507.01298, §6), all with `pdftotext`.

## 0. Verdicts

| Claim | Verdict |
|---|---|
| Theorem 2 (idmax known, O(k) rounds, O(log k) bits, conditional on M) | **Honestly labelled as conditional, but the hypothesis is misstated (E1), and the reduction "every sink interaction is one of KS's own cases" is not accurate (E2, E3).** The memory half is sound (Lemma 1). The time half needs a narrower hypothesis M′ and three rule changes. With those it is a plausible conditional result, not a proved one. |
| Hypothesis M as stated | **Too strong, and not what KKMS/Pattanayak rely on** (E1). |
| Lemma 1 (memory) | **Correct**, with two small specification gaps (E4). |
| Lemma 2 (route) | **Correct** once S2 meets only *settled* sink members (E4b). |
| Lemma 3 (shared scan) | **The port bound is correct. The proof of the time bound has two gaps** (E5: "every block makes progress" is false as written; μ_c is never bounded). Both can be fixed, and the bound then changes by a constant factor. |
| Lemma 4 | Correct (it follows from the port part of Lemma 3). |
| LIVE classification in S3 | **Gap** (E6): a head group of a real DFS standing on an empty KKMS node is classified *free*. |
| G-1..G-5 "closed" | G-1, G-2 and G-4: **closed**, modulo E4–E6. G-3 and G-5: **reduced to M**, not closed, and they inherit E2/E3. The table's wording "Closed" and "Reduced to KS" is acceptable only for G-1, G-2 and G-4. |
| Lemma R (δ_u < K_i at a growth backtrack) | **Correct** (the counting statement). Several DFSs interacting at u do not break it: see §4. |
| "The parent port can be recovered without storing it" (§4.5) | **Gap** (E7). The identification rule is ambiguous: in KS's code a *completed child* of u also has `child` = the prober's pin. The parent may also be an empty KKMS node. The first problem has an easy fix; the second is open. |
| Proposition 4 | **Correct but weak.** It shows only that the naive storage trap fails. The status table's "the obstruction ... is not a lower bound" overstates this a little (E8). |
| Probing schedules (§5) | **The numbers replay exactly.** But the interpretation is wrong in one direction (E9): the 6+wait+6 schedule is *no more* robust than 3+wait+3 against the failure that can actually happen, which is a parity change. Only a block of 6 consecutive presences (a pair, or *waiting* at a low node) is robust. |
| Earlier report's 14-round lone schedule | **Not an error; no correction needed** (E9). Period-5 patterns cannot arise for a KKMS oscillator. 3+wait+3 detects every visit sequence with *even* gaps ≤ 6, which is stronger than "every even period". |
| Literature | No paper found that answers (a) or (b). The report's verdict stands. Confidence that the ∞-key sink is new: about 80%. |

## 1. Hypothesis M (task 1)

**E1 (error in the hypothesis). M is quantified over "any family of objects that satisfies
M1–M5", with keys from an arbitrary total order. KS's own text says that this generality fails.**
KS, §1 *Techniques*: the size-based key is what removes the log ℓ factor. "(i) the size of the
subsumed traversal is smaller than the size of the subsuming traversal and hence the collapse ...
can be done in time proportional to the size of the subsumed traversal, and (ii) it avoids the
need of revisiting the nodes of the subsumed traversal more than once". In contrast, "the drawback
of the subsumption based on DFS ID is that the algorithm cannot limit the repeating traversal ...
adding Θ(log ℓ) factor". A family whose key is the DFS ID satisfies M1–M5 as written: M1 is keys
that never decrease and a cheap comparison, and M2–M5 do not mention keys. So M, read literally,
claims what KS says ID keys cannot give.

KKMS §8.1 likewise argues "the sum of all the subsuming phases is O(k)" from re-traversals costing
O(d_i), with d_i the number of settled agents. Pattanayak et al. §6 subsume "iff |D2| < |D1|".
Neither relies on "key-agnostic" modularity. Both rely on modularity of the *growth* procedure with
**size keys**. The report's sentence in §4.2, "we have not found any place in KS's proof where a
key must equal a count of agents, apart from the cost terms", is therefore not accurate. The size
order is used in the time analysis itself: the doubling along a chain of subsumptions, where the
absorber's size at least doubles at each step, so the chain's total cost is ≤ 2k.

*Fix (recommended).* Replace M by a narrower M′:

> M′. KKMS-general (KS's merging layer with size keys and RootedSyncDisp growth) runs in O(k)
> rounds [KKMS Thm 8.1], and this remains true when some objects are **terminal absorbers**:
> objects that are never subsumed, have radius ≤ 1 from their head, and absorb only by
> Collapse_Into_Parent / Collapse_Into_Child of a real DFS.

M′ is much closer to what the literature asserts. There is also a supporting argument the author
can add. Every agent collapses into a sink at most once, since sink members never move, so the
sink side breaks the doubling argument only at the *last* link of each chain, and that link costs
O(d_j) ≤ k. This is not a proof (the waits of other DFSs on a sink-side meeting still need
accounting), but it shows why the sinks should not hurt.

**Is the theorem honestly stated as conditional?** Yes. The Status table, Theorem 2's heading,
Caveat 1 and §7 all say "conditional on M", and §0 says the survey question stays open. With E1
the condition should be M′, and the confidence "medium on M" should be lowered for M as written.

**E2 (gap). K3 is not one of KS's cases.** KS's meeting graph has **out-degree ≤ 1** (Def. 4.1:
"at most out-degree = 1"), because a DFS meets another only through its single head, and it stops
growing until the meeting is resolved. Rule S3 lets S_c have **several pending LIVE meetings at
once** (one per LIVE port, while it keeps probing further ports). So S_c has out-degree > 1, and it
grows during unresolved meetings. KS's partition into X/Y components and its deadlock-freedom
argument are stated for out-degree ≤ 1.

*Fix.* At most one outstanding meeting per sink: the lowest LIVE port in the block, as KKMS §8.2
does for async probes ("the treelabel t′ settler at the u_i reachable by the lowest numbered port
is considered"). Suspend probing until that meeting is resolved. Lemma 3's count is unchanged,
since waits are excluded there, but the total waiting time must then be charged under M′.

**E3 (gap). The head of S_c in K3.** In KS the "head" of the meeting DFS i *moves to the junction*:
all unsettled robots go there, and Collapse_Into_Child(j, i) brings j's robots "to i's junction
head(i)". In SinkKS the head stays at c, only some crew members go to y ∈ T_j as explorers, and the
rest keep probing. This is a modification of KS, not a case of it.

It works if an explorer holding p_y(c) stays at y until j's robots arrive there. The settler of j at
y may have been collected, so nobody *at* y stores the port. The rule should say so explicitly.

## 2. Lemma 1 (memory, task 2)

The accounting holds. Every value is an ID (≤ idmax), a key (H, ID), a rank ≤ H, a counter ≤ k
(crew size, `collapsing_children`, K_i), a phase mod 26, P_c ≤ k + 1, or a port of a low node. The
whole argument rests on one invariant: *no high node is ever a tree node of a real DFS*. That
invariant follows from S1 and S2, and from the fact that KS traversals follow tree edges. KS
re-traversals (*"if you reach a node which has no settled robot or a settled robot with a different
treelabel, one simply backtracks"*) do step onto high neighbours, but they leave again in the next
round by the pin, so nothing is stored. Both P_c ≤ k + 1 and the probe ports ≤ k + 1 are correct.
At a low head the ≤ k + 1 bound is not even needed.

**E4 (small specification gaps).**
- (a) **Race at an unoccupied high node.** S2 sends "the lowest-ID unsettled agent" of a real DFS to
  settle at c. Two such agents from different DFSs, or one plus a sink-crew member, can enter c in
  the same round. Both carry sink keys (H, ID). S5 covers only "sink-crew members" as losers.
  *Fix:* the larger ID settles, and every loser returns by its fresh pin (a port of c, used
  immediately). The loser's DFS then meets S_c (K1).
- (b) **Transient sink agents are not sink members.** S2 says "sees a sink member at a probed
  neighbour m ⇒ meet". If a sink-crew bouncer, or an S7 explorer, is seen at a free node m, the DFS
  would meet S_c at a node that stores no port to c, and Lemma 2 fails there. *Fix:* meet only on a
  *settled* sink member (centre or leaf). Transient sink agents are ignored, and S5 resolves any
  collision.

## 3. Lemmas 2–4 and the time bound (task 3)

**E5 (gaps in the proof of Lemma 3).**
- (a) "Every block makes progress" is false as written. A port can be probed *free* in a block,
  and a real DFS can settle on that node, or move its head there, in the round before the crew
  member arrives. That block then settles nobody, advances P_c by nothing, and starts no meeting.
  The next probe of that port classifies it as PERM or LIVE, so each failed block is followed by
  progress on the same port. The bound becomes ≤ 2·26·(2k + μ_c). This is harmless but should be
  stated.
- (b) **μ_c is never bounded,** yet Theorem 2 needs Σ-free O(k) sink-side time. With the
  one-meeting-at-a-time rule (E2), each meeting of S_c ends with the met real DFS j subsumed: into
  S_c, or into whoever locked head(j) first. Real DFSs are created only at time 0, so
  μ_c ≤ #initial groups ≤ k. Without that rule, S_c can hold several pending meetings with the same
  j, and the count is less clean. Add this argument.
- (c) **The capacity count.** "#PERM + #LIVE ≤ k − |crew|" needs |T_j| ≤ (agents of j) for KKMS
  trees with empty nodes, and not only M5 (Σ|V(O)| ≤ k). The port bound survives with M5 alone:
  the first free port is ≤ k + 1 ≤ H. Write it that way.

**E6 (gap in the LIVE classification).** S3 defines *free* as "no settler and no oscillator seen
during the window". In KKMS, settlers sit at even depths only, and the head of a real DFS j can be
an odd-depth node that is not yet covered by an oscillator (KKMS §5.3 assigns coverage as the DFS
proceeds). A crew prober at that node sees **j's unsettled head group and nothing else**. The node
is then classified *free*, and a crew member settles *on a node of T_j*. That is a configuration
no rule handles: a sink leaf inside a live tree, on j's collapse and retrace paths.

*Fix.* LIVE also when the head group of a real DFS is present (states are visible). Transient
agents of a real DFS (bouncing probers, explorers) at a node outside T_j must *not* start a meeting,
because the junction would hold no settler. Such a port should be skipped for that block and probed
again. That kind of wait is bounded by the real DFS's own O(1) probing at that node, and it has to
be charged like the waits of E2.

I did not find a schedule that breaks the O(k) bound once E2, E5 and E6 are fixed. I also cannot
certify it, since the remaining argument is M′.

## 4. Lemma R and Proposition 4 (task 4)

**Lemma R.** The counting argument is right. If a growth probe at u examines all δ_u ports and finds
only own, non-free nodes, then δ_u ≤ |T_i| − 1 ≤ K_i − 1. This uses |T_i| ≤ K_i, which is KKMS's
invariant with empty nodes. In the unknown-k setting the probe should be limited to ports
1..K_i: if δ_u ≥ K_i, those ports already contain a non-own node, so the head never needs to look
beyond K_i. That gives the O(1)-iteration claim.

*Several DFSs at u.* The hypothesis "no free neighbour and no meeting" covers everything:
- a neighbour that is a node of another DFS starts a meeting, so the event is not a backtrack;
- a neighbour that holds only a transient foreign agent is free in KKMS's sense (no settler), so i
  moves forward;
- foreign agents *at u itself* (explorers, a junction group of j) do not change δ_u or the set of
  own neighbours.

So the inequality holds in every case. The only way to break it is a rule that treats a neighbour
as "neither free nor a meeting". E6's fix introduces exactly such a rule for transient agents, so
under that fix Lemma R must read: "a backtrack happens only after every port in 1..K_i has been
seen own".

**E7 (gap in the recovery claim).** "Identify the parent as the unique tree neighbour whose `child`
pointer equals the prober's pin." In KS Algorithm 1 (lines 10–12 and 16–18) the settler's `child`
variable is incremented through its ports, and the node backtracks exactly when `child` = `parent`.
So a **completed child v′ of u keeps v′.child = p_{v′}(u)**, which is the pin of a prober coming
from u. The rule is therefore ambiguous between the parent and every finished child.

*Fix:* the parent is the neighbour with `child` = pin **and** `parent` ≠ pin, or the one with
smaller rank.

A second problem is open. In KKMS the parent can be an **empty** (odd-depth) node, and then no
settler at it holds `child`. The earlier report (§6, caveat 1) already notes that KKMS is terse
about where an empty node's pointers live. Lemma R's recovery needs that convention to be fixed.
This affects only part (b), which is labelled open, so the status does not change.

**Proposition 4.** Correct. At most k non-free nodes, so if δ_x ≥ k + g, ports 1..k + g contain g
free ones; otherwise every port of x is < k + g ≤ 2k. The index of a free port is ≤ k + g in both
cases, even without knowing k.

**E8 (wording).** The Proposition shows that *one particular* lower-bound strategy (forcing the
storage of one port at one node) fails. It does not show that "the obstruction is not a lower
bound" in any stronger sense, and §4.5 says as much in its own last paragraph. The status table
(row (b)) and §4.5's heading sentence should say "the storage-only form of the obstruction cannot
give a lower bound".

## 5. Probing schedules (task 5)

Independent replay (`review/replay_schedules.py`):

| Schedule (presences at u) | misses, period ≤ 6 | misses, period ∈ {2,4,6} | evader, KKMS window wording (gaps ≤ 6) | evader, even gaps ≤ 6 |
|---|---|---|---|---|
| pair, 1..7 | 0 | 0 | none | none |
| lone 6+wait+6: 1,3,…,11,14,…,24 | 0 | 0 | **[4,10,15,21,27]** | none |
| lone 3+wait+3: 1,3,5,8,10,12 | 5 (all period 5) | 0 | **[4,9,15]** | none |
| naive bouncer 1,3,…,23 | — | 6 | — | [0,2,8,14,20,26] |

So the report's numbers are reproduced exactly (5 period-5 misses for 3+wait+3; 6 misses for the
naive bouncer).

**E9 (wrong interpretation; earlier report correct).**
- **Period 5 cannot occur.** A KKMS oscillator walks a closed walk in the DFS tree (KKMS Lemma 2:
  w–a–w–b–w–c–w, or s–p–a–p–b–p–s). The tree is bipartite, so as long as the oscillator never
  pauses, its visits to u are separated by **even** gaps. 3+wait+3 already detects every visit
  sequence with even gaps ≤ 6, periodic or not (last column). So the earlier report's 14-round
  schedule is correct for the oscillators it is used against, and its stated reason ("every trip
  length is even ... covers both parities") is the right one. **No correction to the committed
  earlier report is required.** At most it could add the sentence "valid for oscillators that never
  pause", or equivalently that a visit sequence has even gaps.
- **The extra robustness of 6+wait+6 is illusory.** The failure mode that *can* happen is a
  **parity change**: an oscillator that starts, stops, pauses at home, or is reassigned. KKMS
  §5.2–5.3 explicitly lets settlers become oscillating, and stop, as the DFS grows. In the general
  setting the probed node belongs to a *concurrently growing* DFS j, so this can happen inside a
  probe window. Against that, **every** single-bouncer schedule fails, because a visit set with gaps
  ≤ 6 can jump over any run of fewer than 6 consecutive presences. The table shows explicit evaders
  for both lone schedules.
- **Fix for both reports.** In model (a), and in the rooted Theorem 1 with H = k, a lone prober can
  simply **wait** 7 rounds at u when u is low: the pin is p_u(w) < H, so it costs O(log k). When u
  is high, u is never a tree node and never on an oscillation trip, so its status is visible at
  once and an immediate bounce suffices. This removes the dependence on oscillator parity entirely.
  For Theorem 1 (rooted) the issue does not arise anyway: during the sink phase the tree is frozen
  and the oscillation is stationary.
- **The text of §5 should say** that 6+wait+6 buys robustness only against periodic patterns of
  odd period, which do not occur. It should not say that 6+wait+6 is "robust".

Also in §5:
- `scan_sim.py` does **not** assert the stated "number of blocks ≤ 4k". It asserts
  blocks ≤ 3k + 10·meetings + 5, and prints max blocks/k = 4.0. It also does not assert "no port
  beyond 2k" directly: it asserts only P ≤ H + 1 with H = 2k. The report's sentence should match
  the code.
- The simulation models neither races (E5a) nor head groups (E6).

## 6. Literature (task 6)

- I re-read KS §§4–5, KKMS §§5, 8.1, 8.2 and Pattanayak et al. §6 for the hypothesis question
  (see E1, E2).
- I ran an extended web search (October 2026) for O(log k)-bit or Δ-independent deterministic
  dispersion on general graphs. It found nothing beyond the report's table:
  - ICPP 2026 BA (async, O(k), O(log(k+Δ)));
  - Sudo et al., Distrib. Comput. 2025;
  - randomized O(log Δ) on directed graphs (a different model);
  - KMS global communication.

  No 2026 work removes log Δ.
- The report's verdict holds: (a) and (b) are open in the literature, and no Ω(log Δ) bound is
  known for agents with identifiers in the standard accounting.
- **Not accessed:** the full text of the ICPP 2026 BA and of the JCSS version of KS. This is the
  same as the report. The JCSS version could contain a modular statement that would make M′ (or M)
  citable, so it is worth obtaining.

## 7. Required changes (summary)

1. **E1:** restate M as M′ (size keys plus terminal absorbers). Correct the claim that keys are
   used only for ordering. Lower the confidence for M as written.
2. **E2/E3:** allow one outstanding meeting per sink (lowest LIVE port). Spell out that an S7
   explorer holding p_y(c) stays at y for the collapse.
3. **E4:** add the rule for the race at a high node, and meet only on *settled* sink members.
4. **E5:** state the factor 2 for failed blocks, and add the bound μ_c ≤ #initial groups ≤ k.
5. **E6:** count head groups as LIVE, and skip ports where only transient foreign agents are
   present.
6. **E7:** fix the parent-identification rule (`parent` ≠ pin, or rank), and name the empty-parent
   problem as an additional gap R-0.
7. **E8:** soften the wording of Proposition 4's consequence.
8. **E9:** rewrite §5's interpretation. Use "wait at low u" for lone probers. The earlier report's
   14-round schedule needs no correction.
9. Align the §5 description of `scan_sim.py` with what the code checks.

**Overall.** The memory side of SinkKS is sound, and the sink-as-∞-key-object idea is a real
simplification over TruncGeneral. The time side remains conditional, and the condition as written
(M) is stronger than, and in tension with, what KS itself says. With M′ and fixes E2–E6, Theorem 2
is a credible conditional result. Unconditionally, the survey question stays open, as the report
says.
