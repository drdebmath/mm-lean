# Referee report: `proof/dynamic-ring-landmark.md` (LWR: O(n) with a landmark and no chirality)

Referee pass of 22 Oct 2026. Checked against Di Luna, Dobrev, Flocchini, Santoro, *Distributed exploration of dynamic rings*, Distrib. Comput. 33 (2020) (local copy `MobilityMatters/papers/DiLuna2020Dynamic.pdf`, Sec. 2.1, 3.2.2, 3.2.3). The referee's own scripts are in `search/dynamic-ring/review/`. They were written from the report's text and the paper, not from the author's code. They used about 6 CPU-minutes on one core in total.

## 0. Verdict

| claim | verdict |
|---|---|
| Model (Sec. 1) matches the paper | **correct**, with three wording fixes (M1–M3) |
| Lemma 1 (same-direction window) | correct |
| Lemma 2 and the remark after it | correct; one unspecified case (round 0), fix G3 |
| **Lemma 3** (landmark window, W ≥ 2n) | **correct**. Re-proved by hand, including against an adaptive adversary; the referee's own exact game solver confirms it for n ≤ 11 with a margin (unsafe only for W ≤ 2n−4) |
| **Lemma 4** (flag certificate) | **correct**. Re-proved by hand; the referee's exhaustive search finds no violation for n ≤ 11, W ∈ {n−2, n, 2n}; a mutant is caught |
| Lemma 5 (complementary roles) | correct (re-derived) |
| Lemma 6 (roles F, F) | correct (re-derived); a minor hypothesis fix (G4) |
| Lemma 7 (helper, P = 6n) | correct (re-derived) |
| Lemma 8 (PC certificates) | correct (re-derived) |
| Lemma 9 (PC in O(n)) | correct (re-derived) |
| **Main theorem** (explicit termination of both, ≤ 4224n + 48n + 3 rounds) | **correct with presentation fixes** (G1, G2). No adversary strategy found that stops LWR early or prevents termination |
| B. Θ(n); "O(n log n) is not necessary" | **correct** (follows from A and the paper's Obs. 3) |
| Lemma R, Cor. R′, Lemma K, Theorem U (2n) | correct |
| Theorem B / Corollary B (Ω(n log L) for label-oblivious schedules) | correct as stated (arithmetic and CTA invariants re-checked). It concerns a class of algorithms, as the report says |
| Proposition C | simulation claim only; not re-checked; not load-bearing |
| Literature / novelty | agree: no prior O(n) result found (forward citations re-listed, 39 items) |

**Overall.** Theorem A is correct. The open question of the survey ("with a landmark but no chirality, is O(n log n) necessary?") is answered **no**: the time is Θ(n). My confidence is about 90%. The remaining risk lies in the length of the case analysis of Lemmas 5–9, which I re-derived by hand but which no machine has checked at full generality (see S1). I found **no mathematical error**. The fixes below are presentation gaps that a reader needs closed.

## 1. Model (task 1)

Paper Sec. 2.1 against report Sec. 1:

- **What an agent sees.** The paper's Look returns "its own position within the node (on a port or not, and which port) and the position of the other agents (if any) at that node". Sec. 3.2.2 adds the landmark flag *IsLandmark*. This matches the report.
- **Port mutual exclusion and failure.** The paper: "an agent will not succeed to gain an already occupied port … only one of them succeeds", and the loser "sets moved = false". The loser stays in the node and the blocked agent stays on the port, so Look tells the two cases apart. This matches.
- **Stepping back from a port.** The paper's own FComm state says "Move from the port to the node (i.e. staying at the same node)". So the report's assumption 6.2(a) is the paper's.
- **Crossings.** The paper says crossing agents "might not be able to detect each other". So detection is adversarial. LWR never uses detection, so it is correct whether or not a crossing is detected, provided a detected crossing is ignored. **M1:** say "LWR ignores any crossing detection", rather than "always undetected, the worst case". The two are equivalent for LWR, but the first is the precise statement.
- **Termination.** The paper requires that "every agent … within finite time enters a terminal state and no longer moves. The terminal state has to be entered only after the exploration of the ring." This matches.
- **FSYNC and the common clock.** The paper has A(t) = A for all t, and its own algorithms use *T time* as a common round counter. This matches.
- **Knowledge.** n is unknown; the paper's Thm 8 is in this setting. This matches.
- **M2.** Say what a terminated agent standing on a port does: it stays on the port or steps in. Both are harmless; my simulator tries both.
- **M3.** Say when "not co-located at the Look of r−1" holds at r = 0. Treat round −1 as not co-located: a co-located start then begins protocol N (or L at the landmark). My Lemma 3 solver covers both readings.

**How does a helper "know n"? (task 4).** The report never defines *informed*, *Fact 0* or *Fact 1*, but uses them throughout. This is gap **G1** below. The intended meaning is clear from the author's simulator and is sound:
- an agent is *informed* once it has seen the landmark at two different displacements (displacement is net moves in its own frame);
- the first two such displacements differ by exactly n, because displacement changes by ±1 per round and every arrival is observed at the next Look;
- so an informed agent knows n, and has visited every node (its walk passed through n+1 consecutive displacements).

The "6n reversal" is therefore run only by agents that really know n. The phase lengths G_j = 2^j are fixed functions of the common clock and need no knowledge of n. Only the analysis uses j0 = ⌈log₂ n⌉.

## 2. Lemma 3 (task 2)

**Hand re-derivation.** Within each half of the window, directions are constant (rule 2 is the only reversal), so the adversary's adaptivity enters only through which edge it removes each round. The three start cases are exhaustive for agents not at the landmark: (S) same direction, (T) opposite and on track, (X) opposite and crossing.

- **(S).** The rear can reach the front's node only as a catch configuration. When the rear moves onto the front's node while the front failed, the front failed on a missing edge, so it is on its port. So at least one agent moves per round, and the total is at most 2n − 6 moves, against at least 2n − 1 attempt rounds.
- **(T).** Total at most 2n − 4 moves.
- **(X).** The agents become head-on within n − 2 rounds. While head-on, every round either pins them or lets both cross. Removing any *other* edge frees the shared one.

So an adaptive adversary that changes the removed edge every round has exactly two options at the end of A: a pin that holds through round W − 1 (case P), or a crossing (case Q). Both are handled:
- (P): both reverse onto the complementary arcs, with D_a + D_b = n − 1;
- (Q): one or no reversal, giving (T), or (S) with an empty stretch.

**The "permanent pin" analysis is complete.** The only thing the adversary can vary is the timing of the release, and every release time lands in (P) or (Q).

Two further points:
- **Contention reversals.** A contention loss in round W − 1 can make an agent reverse at W, but only after a co-located start. That is case (S) or (T), which already ends in A.
- **Protocol N at round W − 1.** Rule 2 does not reverse after it, but a node meeting in (X) means the agents have passed each other, so the configuration is (T).

**Independent exact solver** (`review/lw_game.py lw 11`, under 1 s). My solver differs from the author's `alg_lw_mp.py` in two ways:
- it is written from the rules, with a Look-based state: positions, physical directions, held ports, last failure, previous co-location, and a pending protocol-N round;
- it allows every initial configuration, including agents holding a port at S_j, co-located starts with or without prior co-location, and a protocol N pending from the previous phase.

The adversary picks the missing edge and the contention winner (the port holder wins). Agents win at any landmark arrival or catch configuration. Results:

- **n = 3:** the adversary wins only for W ≤ 1.
- **n = 4 … 11:** the adversary wins exactly for W ≤ 2n − 4. **W = 2n − 3, 2n and 2n + 1 are safe.**

The author reports 2n − 5 for the meeting-aware game. The difference of one comes from a co-located start that triggers protocol N at S_j and loses a round; the author's solver omits this. It is immaterial, since LWR uses W ≥ 2n. **Fix F1:** in Sec. 5 replace "2n − 5" by "2n − 4 when a protocol-N round at S_j is allowed".

## 3. Lemma 4 (task 3)

**Hand re-derivation.** Flag 1 requires that the agent was not parked, not frozen, and failed a BASE attempt in round W − 1. There are two ways both agents can have flag 1:
- **Contention.** Both fail by contention: impossible, since the winner either moves or is blocked, and a blocked winner is a catch configuration, which leads to PC. Both fail on different ports: impossible for n ≥ 3.
- **The single missing edge.** Both are blocked by it from its two ends. Neither end is the landmark: an agent at the landmark is parked and does not attempt.

After reversing, they walk the two arcs of the ring minus e. They can meet only at the landmark. A meeting with flags (1,1) therefore means both arcs have been walked. The lemma uses no bound on W, so it is also sound in the early phases j < j0, which matters for safety.

**Exhaustive check** (`review/lw_game.py l4 11`, under 1 s). This is a DFS over all adversaries for the whole window, with parking, protocol N, protocol L and freezing. It tracks the nodes visited from Look W on, which is stronger than "visited ever".

- **Result.** Over n = 3 … 11 and W ∈ {n−2, n, 2n}: no violation, and all three flag patterns occur.
- **Mutation test.** When the mutant "flag 1 without a failure" is run, the checker reports 122 violations at n = 6.

## 4. Lemmas 5–9 and the main theorem (task 4), re-derived

I re-derived each lemma; the details I checked are below.

- **Lemma 5.**
  - (a) In the same direction, a run of consecutive failures by B shortens F's gap to B by one per round, and the gap reaching 0 is a catch. So B's counter stays below n, which is less than θ_j.
  - (b) In opposite directions, each agent makes at most 2n − 2 moves (Fact 0), and there are at most 9 encounters. Pinned rounds are consecutive within an encounter, so without a reversal RP_j has at most 85G_j + 8 rounds, fewer than 128G_j. After B's reversal, at least 43G_j − 8 ≥ 5n rounds remain, and Lemma 1 applies.
  - The arithmetic holds for n ≥ 3.
- **Lemma 6.**
  - From τ0 on, both walks are monotone until S_{j+1} + W_{j+1}. Both roles are F, F never reverses, protocol N keeps directions, and a flag-0 move goes in d.
  - So any agent that has moved and stands at the landmark again has made a full turn, and is informed.
  - Some agent moves in RP_j: with opposite ports, at most one of the two is blocked; with the same port, the winner moves or causes a catch.
  - **G4 (minor).** When the directions coincide in RP_j, Lemma 1 is applied to agents that may start co-located, but Lemma 1 assumes no co-location. Fix: start Lemma 1's window two rounds later, after the contention round (the winner moves, or a blocked winner gives a catch). R_j leaves ample room.
- **Lemma 7.**
  - U's run of failures is bounded as follows: under 1 round of the interval in which H moves in U's direction from behind, fewer than n rounds; then a whole interval of length P pinned head-on; then fewer than n rounds. In total fewer than P + 2n = 8n < 9n ≤ θ_j.
  - So U does not reverse, one of H's two intervals is a same-direction window of 6n ≥ 5n rounds, and U becomes informed.
  - A co-location makes both terminate, because H is informed and signals.
- **Lemma 8.**
  - (a) A meeting during a bounce means f + s ≥ n.
  - (b) X catching Y means X has lapped Y.
  - (c) I checked the pigeonhole step: X fails at least s + 1 times and Y fails s + 1 times in 2s + 1 rounds, so some round has both failing, which is a head-on pin, and that gives f′ + s′ + 1 ≥ n.
  - The proof uses "β > s" correctly. The pseudocode should say that Y's ρ ≤ 2s certificate applies only in *return*; in a bounce Y has cert anyway. My simulator implements it that way.
- **Lemma 9.**
  - A non-terminating cycle has f > s ≥ 0 and lasts at most 9f rounds. X is monotone, so the sum of the f's is at most 2n − 2 before X is informed.
  - Parts (ii) and (iii) hold. The 12n deadline exceeds 9n + 3, so at an informed agent's deadline the other agent is already informed.
- **Main theorem.**
  - Safety holds: every termination is a deadline of an informed agent, a signal by an informed agent or an agent with cert, a reception of such a signal (Lemma 2(b)), or a flag certificate (Lemma 4, valid in every phase).
  - Step 1 (an agent informed by the end of phase j0 + 1) and Step 2 hold.
  - PC can start only while both agents are uninformed, so it starts before t_H. This tightens the report's "before S_{j0+4}".
  - Bound: 132(2^{j0+4} − 1) < 4224n.

**Gaps (presentation, not mathematics):**
- **G1 (must fix).** Define *informed*, *Fact 0* and *Fact 1* in the report.
  - *Informed:* the agent has seen the landmark at two different displacements; it then knows n and has visited every node.
  - *Fact 0:* an agent that makes 2n − 1 consecutive moves in one direction is informed.
  - *Fact 1:* in a round in which both agents attempt to move and neither moves, they are co-located (contention), or they are head-on and blocked by the same missing edge.

  Every proof cites these, but the report never states them.
- **G2.** State the order of the bookkeeping at the Look S_j + W_j (rule 2 before or after rule 3). Either order gives φ = 0 to an agent that arrives at that Look, so nothing changes. The order of the deadline check and the meeting check in PC should also be stated; my simulator checks the deadline first.
- **G3.** Fix M3 (co-location at round 0) in the pseudocode.

## 5. Independent adversarial simulator (task 5)

`review/lwr_sim.py` re-implements LWR from the pseudocode of Sec. 4.2 with the exact constants (G_j = 2^j, W = 2G, θ = 9G, R = 128G, P = 6n, PC deadline 12n). It models the paper's port semantics: port exclusion, the holder of the port winning, stepping back from a port, and undetected crossings. Adversaries:
- **random;**
- **Lead:** blocks the edge in front of the leading agent and pins head-on agents;
- **Alternate;**
- **PinNearL:** pins head-on agents, never lets an agent enter the landmark or complete a loop, and avoids co-locations;
- **Greedy;**
- **Keeper:** a stronger version of PinNearL with randomised weights, epsilon-noise, an option to seek catches, and an adversarial contention winner;
- **PinUntil(k):** pins up to k rounds before each W and then releases, aimed at rule 2 and the (P)/(Q) split;
- **PassBlockX:** aimed at PC;
- **Symmetric:** mirror starts with opposite chirality, keeping the symmetry, which is the "refuge" case;
- **OneMover:** the adversary of Theorem U;
- **Starve and StarveThenKeep:** these drive the helper path of Lemma 7;
- **Mixed:** switches among the above.

Results, for n = 3 … 30 with random starts (co-located starts included) and random orientations:

| script | runs | errors | worst time |
|---|---|---|---|
| `run_sim.py 1` (every adversary, fixed n list) | 624 | 0 | 132n |
| `run_sim2.py 7 60` (random mix, 60 s) | 108 936 | 0 | 234n |
| `run_sim3.py 3 60` (OneMover / Starve, helper path) | 11 423 | 0 | 260n |

"Errors" means an early termination or no termination within 5000n rounds.

Every termination route occurs: PC signals, C, N and L signals, flag certificates (9 195 runs), PC deadlines and helper deadlines (7 499 runs). The worst observed time of about 260n is far below the proved 4224n + 48n + 3.

**Mutation tests** (`review/mutants.py`):
- the simulator catches "reverse at W without a failure" (an early termination through a false (1,1) certificate) and "no reversal at W" (a symmetric run that never terminates);
- it does **not** catch "helper P = 2n", "PC deadline 3n" or "an informed Y keeps bouncing".

So the simulations, the author's and mine, do not exercise the margins of Lemma 7 and of the PC deadlines. For those parts the evidence is the hand proofs only. **S1:** say so in Sec. 5 of the report. The present table implies more coverage than the simulations give.

## 6. Section 4.5 (lower-bound side)

- **Lemma R.** The construction of E′ is right:
  - N = n + 2T + 6 keeps Y's interval [M+2, M+2T+4] disjoint from X's range modulo N;
  - X's failures in E are all edge failures by (a);
  - X sees the landmark at d* only.
- **Theorem U.**
  - The one-mover rule never co-locates the agents: two conflicts at once would mean both cross the same edge, which is the first case.
  - At most 2n − 1 moves happen before Look 2n − 1, so one agent has made at most n − 1 moves.
  - So 2n holds, a small improvement of the paper's 2n − 3.
- **Theorem B.**
  - The CTA invariants (|c − Ĉ| ≤ ½; g ∈ [1, n−1]) hold for n ≥ 4.
  - Lemma Q's step bound Q(k+1) − Q(k) ∈ {−1, 0, 1} and the 3s gap hold.
  - The range 7n/8 + 4 < n holds for n > 32.
- **Corollary B.** I checked it against the paper's Fig. 8 and Fig. 13:
  - Init → FirstBlock records k1;
  - Ready records k2 = Etime, and k3 = 0 when the landmark is not crossed;
  - Reverse follows direction(ID, T time) and reacts only to "n is known" and to catches.

  The continuation is therefore label-oblivious, as the theorem requires.
- **Status.** These results concern a class of algorithms. They are correctly labelled as such and are not needed for the answer.

## 7. Literature (task 6)

I re-listed the Semantic Scholar forward citations of DOI 10.1007/s00446-018-0339-1 on 22 Oct 2026: 39 items from 2019 to 2026. They include:
- Mandal–Molla–Moses (TCS 2023);
- Das–Bose–Sau (SSS 2021);
- the (H,S)-view single-agent papers (SSS 2019, Algorithms 2020);
- black hole search in dynamic rings and cacti (2020–2025);
- partial gathering in dynamic rings and tori (SSS 2022, SAND 2025);
- "Exploration on highly dynamic graphs" (DC 2026);
- "Semi-Synchronous Exploration in Dynamic Graphs" (arXiv 2026);
- "Online Treasure Hunt in Vertex-Permuted Dynamic Rings" (2026);
- "Natural Calamities Demand More Rescuers" (DISC 2025).

A web search for an O(n) two-agent result with a landmark and no chirality found nothing. Judging by titles and abstracts, no citing work treats two agents with a landmark and no chirality, and none gives a super-linear lower bound. I agree with the report: the question was open, and the result appears new (confidence about 80%). I did not read the full texts of the 2025–2026 items.

## 8. Required changes before the report is marked "solved"

1. **G1:** add definitions of *informed*, Fact 0 and Fact 1, including why an informed agent knows n exactly. This is mandatory.
2. **G2, G3, G4, M1–M3:** the small specification fixes listed above.
3. **F1:** correct the solver threshold in Sec. 5 to 2n − 4 when a protocol-N round may start at S_j.
4. **S1:** state that the simulations do not exercise the margins of Lemma 7 and of the PC deadline (the mutants survive).
5. Update the status line: refereed, correct with presentation fixes. Θ(n) without chirality.

## 9. Files

- `search/dynamic-ring/review/lw_game.py`: exact game for Lemma 3 (`lw N`) and exhaustive check of Lemma 4 (`l4 N`).
- `search/dynamic-ring/review/lwr_sim.py`: independent simulator and adversaries.
- `search/dynamic-ring/review/run_sim.py`, `run_sim2.py`, `run_sim3.py`: experiment drivers. Arguments are the seed and the time budget in seconds.
- `search/dynamic-ring/review/mutants.py`: mutation tests.
