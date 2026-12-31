# Referee report: `proof/dispersion-log-k-memory.md`

Refereed claim: rooted dispersion of k agents in O(k) rounds with O(log k) bits per agent,
independent of Δ (Theorem 1). It is conditional on RootedSyncDisp of Kshemkalyani, Kumar, Molla and
Sharma (KKMS, arXiv 2503.16216, SPAA 2025), in the model of Sudo et al. (DISC 2024). The report
also gives a sketch for general starts with a known idmax (Theorem 2) and a model-sensitivity
proposition (Proposition 3).

Sources read for this review: the full arXiv texts of KKMS (v1) and Sudo et al. (2310.04376), from
the local PDFs; Kshemkalyani & Sharma 2021 (OPODIS, §4); and Molla & Moses 2019 (§2 and §9).

## 0. Verdict

| Item | Verdict |
|---|---|
| Model and memory accounting (§1) | **Correct.** One small inaccuracy (R1). |
| Theorem 1 (rooted) | **Correct with fixes.** Two real gaps, both easy to close: the fill crew's wait W is too short as written (E1), and the bouncing pair does not exist when there is only one seeker (E2). Neither affects the bounds. Conditional on KKMS, as stated. |
| Theorem 2 (general, idmax known) | **Not proved. A plausible sketch.** It should be labelled a conjecture or "sketch", not "Theorem (conditional)". There are five unhandled interactions (G-1 to G-5). The "Medium" confidence in §0 is too high; "low to medium" is fair. |
| Proposition 3(a) | **Correct** (and trivial, as the report says). |
| Proposition 3(b) | **The conclusion is right, but the stated reason is wrong**, and the "(MM) too" claim needs a hypothesis (E3). |
| Literature | **One relevant paper is missing** (ICPP 2026 brief announcement, see §8). It does not change the verdict. No paper found claims O(log k) bits with O(k) time, or proves Ω(log Δ) for deterministic agents with identifiers in the standard accounting. Newness of Theorem 1: **fairly confident** (about 85%). |

Overall: **correct with fixes for Theorem 1 and Proposition 3.** Theorem 2 should be downgraded.

## 1. Model and memory accounting (task 1)

- **Sudo et al. §2, checked verbatim.** "The values of all variables in agent a, **excluding** its
  identifier a.ID and special variables a.pin, a.pout, constitute the state of a." The space
  complexity is log₂|M′_A| + log₂ idmax. "We exclude ... the space for storing input information,
  except for the agent's own identifier." The pin is ⊥ if the agent did not move in the previous
  step. The inputs are δ_v, the agent's ID, and the triples (b.ID, s_b, b.pin) of the co-located
  agents. So the report's §1 is accurate. **The incoming port is an input, valid for one step only,
  and is not counted.**
- **KKMS §2, checked verbatim.** "The values of all variables in the agent a_i, **including** its
  identifier a_i.ID and the special variables a_i.pin and a_i.pout, constitute the state." But
  "Memory complexity is the number of bits stored at any agent over one CCM cycle to the next. The
  temporary memory needed during the Compute phase is considered free." KKMS also say "Under SYNC as
  in [DISC'24]". The report's reading is the reasonable one: (L) is the literal state definition,
  and the operative accounting is Sudo's. That KKMS's own wording is ambiguous is worth one sentence
  in the report's §1. It already has one, in §4.3.
- **R1 (minor).** §1 says an agent "possibly writes into the state of co-located agents (KKMS's CCM
  cycle)". That is KKMS's model. Sudo's model has no remote writes: each agent updates only its own
  state, from what it sees. The two are equivalent here, because every co-located agent sees all
  states and IDs, so the target can compute the write itself. Say so, and do not attribute the
  remote writes to Sudo's model.
- **Confirmed: the hidden log Δ in KKMS.** In Alg. 2, line 7, the seeker "waits at u_j for 6 rounds,
  and returns to w". In Sudo's model it must keep p_u(w) for 6 steps, so it pays log δ_u bits, and
  u can be any node. The same applies to amax.pin in Alg. 7, lines 2 and 11, which is read after
  Sync_Probe while amax did not move. That port belongs to the tree node w, so after the truncation
  it is < k. The report's item (d) and caveat 1 cover both. This is a good observation.

## 2. Every stored port (task 2)

I went through Alg. 2, 5, 6 and 7, Lemma 2, and the sibling-pointer paragraph.

| Variable / use | Whose port | After truncation |
|---|---|---|
| `next`, `checked` (Alg. 2) | of the head w (a tree node) | < δ_w < k. Also ≤ k by Observation A. |
| `firstchild`, `latestchild`, `nextsibling`, `sibling1/2`; the sibling info stored at c_{w,4}, c_{w,7}, … | of the parent w (a tree node) | < k |
| `parent ← amax.pin` (Alg. 6, lines 15 and 24) | of the new node u. u is low by step 2 of TruncRooted | < k |
| `parent` at an *empty* odd-depth node (unspecified in KKMS; held by amax or by the oscillator) | of that tree node | < k |
| amax.pin across Sync_Probe (Alg. 7) | of the head w | < k |
| Oscillation trips (Lemma 2, cases I and II) | ports of the home s_d or of p(s_d), both tree nodes. The return from a covered child uses a pin that is one step old | < k, or not stored |
| Seekers' return from a probed neighbour u (outside T) | of u, arbitrary | **eliminated** by Observation C (pin used in the next step) |
| amax's visit to `latestchild` and back (Alg. 6, line 5) | pin one step old | not stored |
| Sink crew: bounce x → y → x; settling at y | pin one step old; a settled agent never moves | not stored; the port index of x is ≤ k |
| Root high (step 0) | port i ≤ k − 1 of r | — |

**Conclusion:** every stored port is either a port of a low tree node, or a port index ≤ k at x or
at r. Every pin at a node outside T is used in the very next step. **Item (2) checks out.** The
claim in (i), "every node of T is low", is right: r is low (otherwise step 0 applies), and a forward
move happens only to a probed node that is free and low.

## 3. Bouncing-pair probing (task 3)

**The cover argument is correct.** Agent a crosses w→u in round r. It is at u at instants r+1, r+3,
r+5, r+7 and at w at r+2, r+4, r+6. Agent b is shifted by one, so it is at u at r+2, r+4, r+6. So
some member is at u at every instant from r+1 to r+7. In KKMS (Lemma 2) an oscillator is at each
covered node at some instant of every window of at most 6 consecutive instants. Trips have length
2, 4 or 6, and are repeated. So a meeting is guaranteed. Every node an oscillator visits, including
the pass-through node p(s_d) in case II, is a tree node, so seeing an oscillator always means
"non-free". Soundness and completeness of Lemma 4 carry over. Two probers never share a target
(simple graph). Probing never overlaps an oscillation reassignment, because reassignments happen in
Forward_Move and Backtrack_Move.

**Time.** With ⌈k/3⌉ seekers there are ⌊⌈k/3⌉/2⌋ pairs. That is at most about 6 iterations of
about 9 rounds each, so O(1) per Sync_Probe. Correct.

**E2 (gap): one seeker.** For k ≤ 3, |A_seeker| = ⌈k/3⌉ = 1, so no pair exists, and "⌊x/2⌋ ports
per iteration" is 0. (KKMS's own Lemma 7 assumes k ≥ 3.) A single agent that bounces with period 2
is at u only at instants of one parity. An oscillator's visits to u also have a fixed parity, since
every trip length is even, so it **can miss forever**. Fixes, any one of which works:
(a) amax, or the settler at w, bounces as the partner, since it returns in the next step anyway;
(b) the lone agent does 6 bounces, waits one extra round at w, and does 6 more, which covers both
parities, so every residue mod 6 (14 rounds);
(c) for k ≤ 3, use a trivial O(1)-round algorithm.
The same issue arises at the sink when |C| = 2 and the crew has to keep one member at x. The text
does avoid it ("if |C| = 2 the pair is the whole crew"). In Theorem 2 it reappears for crews of
size 1 at an already occupied sink (G-4).

## 4. The high-degree sink (task 4)

- **Free count.** The ports 1..k of x lead to k distinct nodes (simple graph). At most t of them are
  in T, so at least k − t are outside T, and only k − t − 1 are needed. **Correct**, with one to
  spare. The non-free nodes at that moment are exactly the nodes of T: oscillators visit only tree
  nodes, and sink-crew settlers are immediately visible. Correct.
- **Detectability.** The crew probes ports in increasing order and stops once it has k − t − 1 free
  ports. It never probes more than t + (k − t − 1) = k − 1 ports, so it never needs to probe all
  δ_x ports. A port counts as "free" if no settler and no oscillator is seen in the 7-instant
  window. The fill crew waits at v, which is a tree node and is therefore seen as non-free anyway,
  either by its settler or by its oscillator. So unsettled agents waiting at v cause no confusion.
  Correct.
- **Memory of sink agents.** A settled crew agent never moves, so it needs no return port. It
  stores only a block index and a port index ≤ k. Bouncers use the one-step-old pin. **Correct:
  no log Δ.**
- **Time.** At most k − 1 ports are probed, and each block probes at least one new port while at
  least 2 members remain. So the sink phase takes ≤ 9(k − 1) + O(1) rounds. That is O(k). Correct,
  but see E1: the report's own per-block count is wrong.

## 5. Fill-crew timing (task 5): E1 (error)

§4.1, step 2 sets W = 9·⌈H / max(1, ⌊(k−t)/2⌋)⌉ + 9. This assumes that every block probes
⌊(k−t)/2⌋ ports. But crew members **settle as soon as their block is resolved** ("the lowest-ranked
unassigned members take the free ports of that block ... and settle there"), so the crew shrinks
and later blocks are smaller.

Counterexample to the bound: k − t = 10. The first block's 5 ports are all free, so 5 members
settle. With 5 left, there are 2 pairs. With fewer members left, eventually 1 pair probes the t
blocked ports one at a time, which takes about 9t rounds. W is only about 9k/5. For t ≈ k − 10 the
fill crew starts long before the sink crew finishes.

Proof step (iii) relies on the fill crew not having started ("such an oscillator keeps oscillating,
because the fill crew starts only after W rounds"). Once the re-traversal runs, the sink probing is
sound only if KKMS's stop rule guarantees that an oscillator stops only after *all* its covered
nodes are filled. KKMS do not state this precisely. Otherwise a tree node can be momentarily empty
and uncovered. A sink member could then settle there, and a fill-crew member would later settle on
top of it, because KKMS's re-traversal chooses its targets by tree position, not by observation.

**Fix.** W := 9k + 9, or any bound ≥ 9(k − 1) + (sink-crew set-up). This is computable from k
alone and costs O(log k) bits for the counter. Alternatively, let all crew members keep probing
until the last block, and only then settle simultaneously. Then the block size stays ⌊(k−t)/2⌋ and
the original formula holds. With either fix, (iii) and (iv) go through and the time stays O(k).

Smaller point. The split g = (k − t) + e, with s + e + 1 + (k − t − 1) = k, is correct. It uses the
fact that all k − s unsettled agents (amax, the seekers, and any explorers, including settlers
removed in Backtrack_Move) are at v when Sync_Probe returns. That holds in KKMS.

## 6. Theorem 2 against Kshemkalyani–Sharma 2021 (task 6)

KS 2021 §4 compares sizes like this. The robots of DFS i walk along DFS j's tree **towards
head(j)**, reading `rank`. If they reach head(j) without seeing a rank greater than d_i, then
d_i > d_j. The subsumed DFS collapses, and its robots are "collected to head(i) to continue DFS i".
Rule (G4) changes both ends of this mechanism, and the sketch does not say how. The gaps:

- **G-1. How "ended" is detected.** An ended DFS has no head. A KS explorer that enters T_i before
  the "ended/∞" mark has reached every node of T_i will walk to the old head v and find nothing
  there. The mark must reach all settlers of T_i (and the oscillators of empty nodes) by a traversal
  that takes Θ(|T_i|) rounds, and meetings during that window are unspecified. A fix could be to
  have the fill crew carry the mark, with explorers waiting at v until the mark arrives, but this
  has to be written and timed.
- **G-2. The route to the sink.** "Through the port of the sink stored at v": v may be an empty
  odd-depth node, with no settler to hold that port until the fill crew fills it. `latestchild`
  pointers at empty nodes have the same problem. Fix: the fill crew carries the sink port (≤ k + 1
  by Observation A), the agent settling at v keeps it, and absorbed groups wait at v until then.
  The time bound must absorb this wait.
- **G-3. Races with live DFSs.** In general starts, a live DFS j can probe a node y as free, and in
  the same window a sink crew of an ended DFS i can settle on y, or the other way round. Then j's
  forward move enters an occupied node. (G3) handles only collisions between sink-crew agents. It
  must say that this case is a meeting with the ended DFS, so j is absorbed, and check that KKMS's
  meeting handling is triggered by a forward move into a frozen node, and not only by probing.
- **G-4. Shared sinks and crews of size 1.** (G3) allows several crews at one sink. A crew of
  size 1 that arrives at an occupied sink must probe, but a pair cannot be formed (E2). The frozen
  settler at x "never moves again", so it cannot be the partner. Use fix E2(b). The time bound with
  several crews contending for the same free neighbours ("larger ID stays, the other bounces back")
  is not argued. It is plausibly O(k), since each failure consumes a free port that someone took,
  and there are ≤ k agents.
- **G-5. Ending while being absorbed.** If DFS j has already decided to collapse into a live DFS i,
  and i then ends at a sink, j's robots are travelling to a head that no longer exists. This is not
  covered. The same problem arises when i ends while i's robots are exploring some j (KS's
  exploration phase).

"The order stays a strict total order, so KS's argument is unchanged" is not enough. KS's
deadlock-freedom (locking of junction nodes, the meeting-tree accounting in Def. 4.2–4.3) is about
live DFSs that keep a head. An ended DFS changes what "collapse into the parent" means. **Theorem 2
should be presented as a conjecture with a proof plan**, and the report's §0 confidence lowered
accordingly. The open question in §7 (no known bound on k) is correctly stated.

## 7. Proposition 3 against Molla–Moses 2019, Thm 7 (task 7): E3

- **(a)** is correct. With the pin counted in the state, the set of reachable states contains
  pin = p_c(r) for every value of p_c(r) in 1..Δ, so log₂ Δ bits are needed. It is trivial, as the
  report says.
- **(b), the reason given.** The report says the hard instance "needs a node y of degree ∼Δ with
  all neighbours but one inside a set ... of ≤ k − 1 nodes. So Δ ≤ k." That misreads the
  construction. In MM's model a robot with x bits sees only 2^x ports of a node, chosen by nature.
  The other neighbours of y can lie anywhere, since the robots never see those ports either. What
  the cut argument needs is that the region reachable through *visible* ports holds ≤ k − 1 nodes.
  Since y alone shows min(2^x, δ_y) distinct neighbours, the argument fails as soon as
  2^x ≥ k and δ_y ≥ k. So it yields Ω(log min(Δ, k)), and only for robots below that threshold.
  The **conclusion** of (b) is right. The **reason** must be replaced by this one.
- **(b), "Theorem 1 shows O(log k) suffices in (MM) too".** That needs two extra hypotheses.
  1. Nature's visible subset contains ports 1..k, or at least it is the same subset for all robots.
     MM say only that the subset is "chosen arbitrarily by nature". If different agents see
     different subsets, "agent i leaves by port i" (step 0) and "the crew settles at the free port
     q" cannot be coordinated by port label.
  2. Agents have identifiers. MM's robots are anonymous and randomized.

  State (b) as: under the port-visibility restriction of (MM), with identifiers, and if every agent
  sees ports 1..2^x, TruncRooted runs unchanged. Or drop the claim.

## 8. Literature (task 8)

Searched again (October 2026): web search in extended mode (arXiv, DROPS, ACM DL, Springer), and
the Semantic Scholar citation lists of arXiv 2503.16216 (13 citing works) and 2310.04376 (25 citing
works). DBLP's API refused access (bot check), and Google Scholar was reached only indirectly.

| Paper | Model | Memory / result | Answers the question? |
|---|---|---|---|
| Sudo et al., DISC 2024 / Distrib. Comput. 2025 | sync, IDs, idmax known; pin not counted | O(log(k+Δ)) with O(k log k) (rooted); O(Δ + log k) with O(k) | No |
| KKMS, SPAA 2025 (arXiv 2503.16216) | sync and async | O(k) with O(log(k+Δ)) (sync) | No (base algorithm) |
| Pattanayak et al., DISC 2025 BA / arXiv 2507.01298 | async | O(k) with O(log(k+Δ)) | No |
| **"Brief Announcement: Asynchronous Dispersion with Optimal Time Complexity", ICPP 2026 (doi 10.1145/3816782.3819188)** — **missing from the report** | fully async, Port-1 Tree | O(k) time, **O(log(k+Δ))** memory (from the abstract as indexed; the full text was not accessible, ACM returned 403) | No. It still has the log Δ term. |
| Location-Aware Dispersion (arXiv 2602.05948); grid dispersion (arXiv 2610.16935: O(√k) rounds, O(log k) bits, *oriented grid*, so Δ = 4); MDS / leader-election follow-ups | variants | — | No. The grid result is O(log k) only because Δ is constant. |
| Molla–Moses 2019; Das–Bose–Sau 2021/2023 | anonymous, randomized, port visibility restricted by memory | Θ(log Δ) | Different model (see E3) |

**Literature verdict.** No paper found claims O(k) time with O(log k) bits on general graphs, and
none proves Ω(log Δ) for deterministic agents with identifiers when the pin is not counted. Add the
ICPP 2026 brief announcement to the report's table. **Theorem 1 appears new** (confidence about
85%: the full texts of the ICPP 2026 BA and of the journal version of Sudo et al. were not read).
The ingredients are standard: KKMS §4.2 already notes that only min(k, δ_v) ports need probing.

## 9. List of required changes

1. **E1** (§4.1, step 2, and proof (iii)/(iv)): replace W by 9k + 9, or keep crew members probing
   until the last block. Re-justify (iii) accordingly.
2. **E2** (Observation C, §3; §4.1, step 1): handle |A_seeker| = 1 (k ≤ 3) with a partner (amax) or
   with the parity-switching single bouncer.
3. **E3** (Proposition 3(b), and the table row on Molla–Moses in §2 and §0): correct the reason
   (visible ports, not Δ ≤ k), and add the hypotheses for "runs unchanged in (MM)".
4. **Theorem 2**: rename it "Conjecture 2 (sketch)", and list G-1 to G-5 in caveat 3. Lower the §0
   confidence.
5. **R1**: Sudo's model has no remote writes; note that they are simulable.
6. Literature: add the ICPP 2026 brief announcement.

## 10. Summary

Theorem 1 is **correct with fixes**: two local gaps (E1 and E2), each fixed in a line, with no
change to the O(k) / O(log k) bounds. It is conditional on KKMS, as the report says. The key
observations are sound: the truncation at degree k, Observation A, and the antiphase pair that
removes KKMS's hidden 6-round pin storage. Theorem 2 is a sketch with real gaps in its interaction
with KS subsumption, and should be downgraded to a conjecture. Proposition 3 is right in its
conclusions, but (b) needs a corrected argument and explicit hypotheses. The literature check is
adequate. One missing 2026 paper has been found, and it does not affect newness.
