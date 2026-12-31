# Dispersion with O(log k) bits from general starts: sinks as maximal DFS objects

Follow-up to `proof/dispersion-log-k-memory.md` (rooted case solved there, Theorem 1) and its
referee report `proof/dispersion-log-k-memory-review.md`. Survey entry: `problems/dispersion.json`,
variant **base**, open question 1:

> "Can the memory be reduced to O(log k) bits, independent of Δ, while keeping O(k) time?
> Equivalently, is there an Ω(log Δ) memory lower bound for deterministic agents with identifiers?"

**Corrections applied** (from `proof/dispersion-log-k-general-review.md`, E1–E9):
1. **E1.** Hypothesis M (KS correct for "any family of objects", with arbitrary keys) was too
   strong. KS itself says that ID keys cost a Θ(log ℓ) factor, and its time analysis uses the
   size order (doubling along a chain of subsumptions). M is replaced by the narrower **M′** (§4.2):
   KKMS-general with **size keys**, plus **terminal absorbers** that are never subsumed. The false
   sentence "keys are used only for ordering and walk costs" is removed. Confidence in the
   hypothesis is lowered.
2. **E2/E3.** A sink has **at most one open meeting**, at the lowest LIVE port of the block, and
   suspends probing until it is resolved, as KS's out-degree ≤ 1 requires. The explorer that holds
   p_y(c) **stays at the meeting node y** until the collapsed robots of j arrive. This is a stated
   modification of KS, not "one of KS's own cases".
3. **E4.** Rules are added for two agents carrying a sink key that enter an unoccupied high node in
   the same round. Real DFSs meet a sink only on **settled** sink members (a centre or a leaf).
4. **E5.** Lemma 3 gains a factor 2 for blocks that fail because of a race. μ_c ≤ number of initial
   groups ≤ k is proved, and the capacity count is restated so that it uses only the bound
   "first free port ≤ k + 1".
5. **E6.** The head group of a real DFS counts as **LIVE**. A port at which only *passing* agents
   of a real DFS are seen is skipped for that block and probed again.
6. **E7.** The parent-recovery rule in Lemma R now requires `child` = pin **and** `parent` ≠ pin
   (or the smaller rank). The case of an empty KKMS parent is named as gap R-0.
7. **E8.** Proposition 4's consequence is softened: only the *storage-only form* of the obstruction
   is ruled out.
8. **E9.** The claim that 6+wait+6 is "extra robust" is dropped:
   - period 5 cannot occur, since an oscillator that never pauses has even gaps;
   - the real risk is a parity change, against which every single-bouncer schedule fails.

   The referee's fix is adopted: a lone prober **waits 7 rounds at a low probed node** and bounces
   back at once from a high one. **The earlier report's 14-round schedule is not an error.**
9. §5 now matches what `scan_sim.py` actually asserts. G-3 and G-5 are said to be **reduced to
   M′**, not closed.

## 0. Status (short)

| Question | Status | Confidence |
|---|---|---|
| (a) General starts, **idmax = poly(k) known** (Conjecture 2 of the earlier report) | **Reduced to one explicit hypothesis, M′** (§4.2): KKMS-general (Thm 8.1, size keys) stays O(k) when some objects are *terminal absorbers*, meaning never subsumed, of radius ≤ 1 from their head, and absorbing only through KS collapses. **Theorem 2 (conditional on M′):** O(k) rounds, O(log k) bits. Status of the gaps: G-1, G-2 and G-4 are **closed** (with the fixes E4–E6); G-3 and G-5 are **reduced to M′**. | The memory half (Lemma 1) is unconditional and high confidence. The time half is conditional. Medium-low on M′: it is close to what KKMS §8.1 asserts, but it is not proved, and the sink side adds waits that KS's analysis does not cover explicitly. |
| (b) General starts, **no known bound on k** | **Open.** No algorithm, and no lower bound. Lemma R (relative backtrack) is proved. Proposition 4 shows that the *storage-only form* of the obstruction in §7 of the earlier report cannot give a lower bound. The design RelSink (§4.5) has five named gaps R-0..R-4. | — |
| Ω(log Δ) for deterministic agents with identifiers | **None known** in the standard accounting, where the incoming port is an input. It is **trivial** if the pin counts as memory. | High for the statements made. |

Unconditionally, the survey question for general starts stays **open**.

## 1. Model

As in §1 of `proof/dispersion-log-k-memory.md`, which follows [Sudo2024NearLinear, §2]:

- **Graph.** Synchronous rounds on a simple, connected, anonymous, port-labelled graph. The ports
  at v are 1..δ_v. The two port numbers of an edge are unrelated.
- **Agents.** k ≤ n deterministic agents with distinct IDs. **Communication is local only:** an
  agent at v sees δ_v, and for every agent b at v the triple (b.ID, state of b, b.pin). Here
  **b.pin is the port by which b entered v in the previous round, and ⊥ if b did not move.**
- **Initial configuration.** Arbitrary.
- **Knowledge.** In (a), every agent knows idmax ≥ max ID, with idmax = poly(k) (Sudo et al.'s
  assumption). In (b), the agents know nothing about k, n or Δ.
- **Memory.** log₂ of the number of reachable states, plus the bits of the agent's own ID. The
  inputs (δ_v, the pins, the other agents' states) are not counted. **So a port used in the round
  right after it is read costs nothing, and a port that is kept costs log δ bits.** Under the
  literal KKMS reading (L), where pin is part of the state, Ω(log Δ) is trivial (earlier report,
  Proposition 3(a)).
- **Goal.** Dispersion (Sudo, Def. 1): eventually all agents are on distinct nodes and nobody moves
  again.

## 2. Literature

Read for this report:
- the local full texts of [Kshemkalyani2025Almost] (KKMS, arXiv 2503.16216, §§4, 5, 8),
  [Kshemkalyani2021NearOptimal] (KS, OPODIS 2021, §§1, 4–5, Algorithms 1–4),
  [Pattanayak2025] (arXiv 2507.01298, §6), [Sudo2024NearLinear] and [Molla2019Randomness];
- the earlier report's table, which already covers Augustine–Moses 2018, Kshemkalyani–Ali 2019,
  KMS 2019, Das–Bose–Sau 2021 and the ICPP 2026 BA.

Forward citations were checked on 22 October 2026:
- the Semantic Scholar list of arXiv 2503.16216 (13 citing works, eight from 2026: grid, torus and
  triangular-grid dispersion, location-aware dispersion, dominating set and leader election, MIS,
  T-interval exploration, and the ICPP 2026 BA);
- web search in extended mode.

None of these works addresses log Δ on general graphs. The referee's independent search found
nothing more.

| Paper | Model | Result | Answers / implies (a) or (b)? |
|---|---|---|---|
| Kshemkalyani & Sharma, OPODIS 2021 (JCSS 2025 version) | det., IDs, local; general starts | size-based subsumption; O(min(m,kΔ)) time, O(log(k+Δ)) bits | No. Supplies the merging layer. It treats completed DFSs explicitly. Its §1 says that ID-based keys cost a Θ(log ℓ) factor and that the *size* order is what makes collapses cheap. So the merging layer is **not** key-agnostic (E1). |
| KKMS, SPAA 2025, §8.1 | sync; general starts | O(k) rounds, O(log(k+Δ)) bits; "KS ... in the growing phase RootedSyncDisp" | No (log Δ remains). Its one-paragraph proof uses KS modularly in the *growth procedure*, with size keys. This is the basis of M′. |
| Pattanayak et al., arXiv 2507.01298 (DISC 2025 BA), §6 | async; general starts | O(k) epochs, O(log(k+Δ)) bits; RootedAsync plugged into the KS merger, "subsumes iff \|D2\| < \|D1\|" | No. A second modular use, again with size keys. |
| ICPP 2026 BA "Asynchronous Dispersion with Optimal Time Complexity" | async | O(k), O(log(k+Δ)) | No (abstract only). |
| Sudo et al., DISC 2024 / Distrib. Comput. 2025 | sync, idmax known | general: O(k log² k), O(log(k+Δ)) | No. |
| Molla & Moses 2019; Das, Bose & Sau 2021 | anonymous, randomized, ports visible up to 2^memory | Θ(log Δ) | Different model. For agents with identifiers the cut argument gives only Ω(log min(Δ,k)). |
| Kshemkalyani & Ali 2019; KMS 2019 (global communication) | det. | quoted "Ω(log(max(k,Δ)))" | No. Its log Δ part is accounting (L). |

**Verdict.** No paper claims O(log k) bits with O(k) time for general starts, or proves Ω(log Δ)
for agents with identifiers in the standard accounting. **We are about 80% confident that the
∞-key sink object and Lemma R are new** (the referee's estimate). The JCSS version of KS might state
a modular theorem that would make M′ citable; it was not accessible.

**Not accessed.** The full texts of the ICPP 2026 BA, of the JCSS 2025 version of KS, and of the
journal version of Sudo et al. DBLP refused automated access.

## 3. Method

The earlier report's TruncGeneral *ended* a DFS when it reached a high-degree node, and then needed
new machinery. Each piece of that machinery interacted with KS (G-1..G-5). Here a sink is instead
made into an object close to one KS knows: a **completed DFS whose key exceeds every real DFS**, so
KS never asks it to collapse. Real DFSs that reach a high node are subsumed into it by KS's
collapse procedures. Then we audit two things:
- **memory**: every stored port is a port of a low node, or an index ≤ k + 1 at a sink centre;
- **behaviour**: each action of a sink is either a KS action, or a *stated* local modification
  (E2/E3) whose cost we bound. The time analysis rests on hypothesis M′.

## 4. Results

### 4.1 Algorithm SinkKS

H := 2·idmax ≥ 2k, known. A node is **high** if δ ≥ H, and **low** otherwise.

Base: KKMS general (KS merging with size keys, RootedSyncDisp growth), with the changes of
Theorem 1 (bouncing probes, Observation C, and the lone-prober rule of §5), and these rules:

- **(S1) Sinks.** An agent that settles on a high node c becomes the **centre** of a sink object
  S_c, with label (sink, ID), key (H, ID) and rank H.
  - **Leaves.** A member on a low neighbour ℓ of c stores p_ℓ(c), its pin on arrival, which is
    < H.
  - A member that lands on a high node is the centre of its own sink.
  - An agent at c at time 0 is a centre, and its co-located group is the first crew.
- **(S2) Truncated growth.**
  - A real DFS never makes a forward move into a high node.
  - If the probe at head w would select a high node c, the DFS **meets** the sink. If c is
    unoccupied, the DFS's lowest-ID unsettled agent first enters c to settle there.
  - The DFS also meets a sink if its probe sees a **settled** sink member (a centre or a leaf) at a
    probed neighbour m. Transient sink agents (bouncers, S7 explorers) are ignored (E4b).
  - In every case the DFS is subsumed by KS's procedure for meeting a larger object (case K1).
- **(S3) Sink growth: a shared crew with a pointer.** The unsettled agents at c form one crew, and
  later arrivals join it. The centre stores P_c (initially 1), with the invariant that *every port
  < P_c leads to a settled sink member*. Each block, the crew probes the next ⌊|crew|/2⌋ ≥ 1 ports
  ≥ P_c, by the schedules of §5. Each probed node is classified:
  - **free**: no settler, no oscillator, and no head group of a real DFS is seen during the
    window. A crew member moves there and settles. If a real DFS entered first (a race), the port is
    classified again in the next block.
  - **PERM**: it holds a settled sink member. Skipped, and P_c advances over it.
  - **LIVE**: it holds a settler or an oscillator of a real DFS j, or **the unsettled head group of
    j** (E6).
  - **transient only**: only passing agents of a real DFS are there, such as bouncing probers or
    explorers. Skipped for this block and probed again (E6).

  **At most one open meeting (E2).** If a block finds a LIVE port, S_c meets the j at the
  **lowest** LIVE port, as in KKMS §8.2. Probing is suspended until KS has resolved that meeting,
  and the port is then probed again.
- **(S4) Collapse into a sink.** KS's Collapse_Into_Parent / Collapse_Into_Child of a real DFS i
  with the larger object S_c:
  1. i's robots are collected at its junction h (KS, unchanged);
  2. they move h → m by the probe or forward port, which is ≤ k + 1;
  3. if m is a leaf, they move m → c by m's stored port and join c's crew. If m is a centre, they
     join its crew.
- **(S5) Simultaneous arrivals (E4a).** If agents of several objects enter the same free node in
  the same round, the agent with the largest key settles. Among sink keys (H, ID), the larger ID
  settles. This includes two agents that enter an unoccupied high node c under S2, and a sink-crew
  member that races a real DFS's agent. Every loser returns at once by its fresh pin, and its object
  then sees the settled winner (a meeting under S2, or PERM/LIVE under S3). Two sinks never meet.
- **(S6) KS explorers at a sink.** An explorer of a real DFS that steps onto a settled sink member
  reads rank H, concludes "larger", and returns at once by its fresh pin.
- **(S7) Exploration by a sink (case K3; a modification of KS, E3).**
  - When S_c meets j at y ∈ T_j, one or more crew members walk from c to y. The one entering y keeps
    its pin p_y(c) (< H, since y is a node of T_j and so low).
  - Explorers then follow KS's Exploration on T_j, using T_j's pointers (ports of low nodes).
  - The explorer holding p_y(c) **stays at y** until j's collected robots arrive there; it then leads
    them to c. Nobody else at y is guaranteed to store the port: j's settler at y may already have
    been collected.
  - In KS the subsuming DFS's head *moves to the junction*. Here the head stays at c and only
    explorers go out. This is the modification that M′ must cover.

### 4.2 Hypothesis M′

**Hypothesis M′.** KKMS-general (KS's merging layer with **size keys**, with RootedSyncDisp as the
growth procedure) runs in O(k) rounds from every initial configuration, as stated in KKMS Theorem
8.1. Moreover, this remains true when the configuration also contains **terminal absorbers**:
objects that satisfy (T1)–(T4).
- **(T1)** They are never subsumed (their key exceeds every real key).
- **(T2)** Their radius from the head is ≤ 1.
- **(T3)** They absorb real DFSs only through KS's Collapse_Into_Parent / Collapse_Into_Child, with
  the head kept at the centre and a single explorer at the meeting node (S7).
- **(T4)** They have at most one open meeting at a time, and their own growth satisfies Lemma 3.

*Why M′ and not more.* KS uses the size order in its time analysis, not only to order objects.
Along a chain of subsumptions the absorber's size at least doubles, so collapses cost O(k) in total
([KS §1, §5]; [KKMS §8.1] "the sum of all subsuming phases is O(k)"). A terminal absorber breaks
this doubling only at the **last** link of each chain. Each agent collapses into a sink at most
once, because sink members never move, and that last link costs O(d_j) ≤ k. This is a supporting
argument, not a proof. Two things remain unaccounted:
- the waits of other DFSs on a meeting that involves a sink;
- the modification of S7.

### 4.3 Lemmas (unconditional)

**Lemma 1 (memory).** Every value an agent keeps across rounds is one of:
- an ID or key component (≤ max(idmax, H));
- a rank ≤ H;
- a counter ≤ k + 1, or a schedule phase ≤ 8;
- a port of a **low** node;
- P_c ≤ k + 1.

So memory is O(log k).

*Proof.* KKMS/KS variables (`parent`, `child`, `next`, `checked`, sibling, retrace, collapse and
duplicate re-traversal pointers) are ports of nodes of real DFS trees. By S1/S2 no high node is ever
a tree node: forward moves into high nodes are forbidden, KS traversals follow tree edges, and high
initial nodes are sinks.

KS re-traversals that step onto a high non-tree neighbour leave in the next round by the pin, so
nothing is stored. The remaining stores:
- probe and forward ports at a head are ≤ k + 1 (smallest-free scanning, at most k non-free
  nodes);
- leaves store p_ℓ(c) with ℓ low;
- S7 explorers store p_y(c) with y low;
- a lone prober waiting at a low node keeps a pin < H (§5).

Every other pin is used in the next round:
- bouncing probes;
- the return of S5 losers;
- the return of S6 explorers;
- the return of a lone prober bouncing at a high node.

No rule moves an agent out of a centre towards the node it came from. ∎

**Lemma 2 (route).** From any *settled* sink member, the head of its object is ≤ 1 move away, through
a stored port < H. By S2, meetings happen only at settled members, so a collapse into a sink (S4)
takes O(|T_i|) + 2 rounds. *Proof:* a settled member at a low node is a leaf and stores the port; a
settled member at a high node is a centre. ∎

**Lemma 3 (shared scan at a centre).**
- **(i)** At every instant P_c − 1 ≤ k, and every port the crew probes is ≤ k + 1 ≤ H.
- **(ii)** Not counting waits for the open meeting or for transient-only ports, the crew at c spends
  at most 2·8·(2k + μ_c) rounds on probing over the whole run. Here μ_c is the number of meetings
  that S_c opens.
- **(iii)** μ_c ≤ the number of initial groups ≤ k.

*Proof.*
- **(i)** P_c passes a port only if the node behind it holds a settled sink member. Sink members
  never move again (T1, and S5 losers never settle). The ports are distinct, so P_c − 1 ≤ k. At
  most k nodes are non-free at any instant, since each object's node set is no larger than its
  agent set (KKMS's invariant |T_j| ≤ agents of j, and |V(S_c)| = members). So the first free port
  ≥ 1 is ≤ k + 1, and since the scan never skips a free port, every probed port is ≤ k + 1 ≤ H.
- **(ii)** Each block either settles a member, advances P_c, opens a meeting, or waits. A block can
  also *fail by a race*: it probes a port as free, and a real DFS enters that node before the crew
  member arrives (E5a). The next probe of that port classifies it as PERM or LIVE, or as free again
  if the DFS has moved on. So every failed block is followed by progress on the same port, which
  gives the factor 2. There are ≤ k settlements, ≤ k pointer advances and μ_c meetings. A block
  lasts ≤ 8 rounds for a pair (7 instants and the return), and the same for a lone prober (§5).
- **(iii)** With one open meeting at a time (S3), each meeting ends with the met real DFS j
  subsumed, either into S_c or into the object that locked head(j) first. Real DFSs are created
  only at time 0 (one per initial group), and a subsumed DFS never reappears. ∎

The earlier sketch's argument, "each failure consumes a port someone took", missed transient
live-tree nodes. The LIVE ⇒ meeting rule handles them. A passive scan would need a bound on such
nodes adjacent to c, and we have none.

**Lemma 4 (capacity).** Every crew finds enough free ports among 1..H. This follows from
Lemma 3(i). ∎

### 4.4 Theorem 2 and the gaps G-1..G-5

**Theorem 2 (conditional on M′).** In the model of §1 with idmax = poly(k) known, SinkKS disperses k
agents from any initial configuration in O(k) rounds, with O(log k) bits per agent.

*Proof.*
- **Memory** is Lemma 1, unconditionally.
- **Sinks are terminal absorbers.**
  - (T1): key (H, ·) > (d, ·) for every d ≤ k.
  - (T2): Lemma 2.
  - (T3): S4 and S7.
  - (T4): S3 and Lemma 3.
- **The interactions with KS.**
  - **K1.** A real DFS meets a sink: S6, then a KS collapse, ending with S4.
  - **K2.** A DFS collapses into a sink while others are waiting on it: KS's
    Parent_Is_Collapsing. The chain ends at the sink.
  - **K3.** A sink meets a live j: S3 and S7, which modify KS as described in §4.1.
  - **K4.** Sinks never meet each other (S5).
- **Under M′,** the merging layer with these absorbers terminates within O(k) rounds. Each agent
  then either belongs to a real DFS that finishes as in KKMS, or is in a crew at a centre. Crews
  settle by Lemma 4 within the time of Lemma 3. Nobody moves afterwards. ∎

**The gaps of the earlier report.**

| Gap | Earlier problem | Now |
|---|---|---|
| G-1 how "ended" is detected | an ended DFS has no head; the mark needs a Θ(\|T_i\|) traversal | **Closed.** There is no "ended" state. A DFS that reaches a sink collapses into it. Sink membership is written locally at settling time (S1), and meetings happen only at settled members (S2). |
| G-2 route to the sink | empty nodes may hold the sink port | **Closed (Lemma 2, S4).** The collapsing robots carry the probe port ≤ k + 1 from the junction, and every settled member is ≤ 1 hop from its centre. There is no fill crew. |
| G-3 races with live DFSs | a forward move into a node that just became a sink member | **Reduced to M′.** The S5 tie rule (with E4a) and KS's meeting-on-arrival handle it locally. That KS handles it within O(k) is part of M′. |
| G-4 shared sinks, crews of size 1 | no partner for a lone prober; no time bound | **Closed (Lemma 3, §5).** Crews at a centre merge, with the persistent pointer P_c. The lone prober waits at low nodes. Time ≤ 16(2k + μ_c) with μ_c ≤ k, excluding waits charged under M′. |
| G-5 ending while being absorbed | j chases the head of an i that has just ended | **Reduced to M′.** i collapses into S_c, which is KS's parent-collapsing case. Explorers of i that are away walk only along other trees' edges, so they never hit a settled sink member unless they explore S_c itself (S6). |

### 4.5 Part (b): no known bound on k

**Lemma R (relative backtrack).** Consider KS/KKMS-style growth in which every probed node of
another object starts a meeting. Suppose DFS i backtracks out of u at time t, i.e. its probe at u
found no free neighbour and no meeting. Then δ_u ≤ |T_i(t)| − 1 < K_i(t), where K_i is the number of
agents of i, known to i's head group.

*Proof.* Every neighbour was seen non-free and own, so all neighbours lie in T_i \ {u}, and they are
distinct (the graph is simple). ∎

So the head never needs to probe beyond ports 1..K_i: if δ_u ≥ K_i, those ports already contain a
non-own node. Interacting DFSs do not break Lemma R (review §4):
- a neighbour that is another object's node starts a meeting;
- a neighbour that holds only a transient foreign agent is free in KKMS's sense;
- foreign agents at u itself change nothing.

If the E6-style rule "transient ⇒ probe again" is used in growth too, the lemma reads: a backtrack
happens only after every port in 1..K_i has been seen own.

**Recovery (E7).** At a backtrack, the parent port of u can be recovered without having been stored.
The ⌈K_i/3⌉ seekers probe the δ_u < K_i ports in O(1) iterations. The parent is the neighbour whose
settler has `child` = the prober's pin **and** `parent` ≠ that pin; equivalently, the neighbour of
smaller rank. A completed child v′ of u also has v′.child = p_{v′}(u) (KS Alg. 1), so `child`
alone does not identify the parent. **Gap R-0:** in KKMS the parent may be an *empty* odd-depth
node, and KKMS does not fix where an empty node's pointers live. Recovery then needs that convention.

**Proposition 4 (the storage-only trap fails).** Let a group of g agents be at x, with k agents in
total.
- If δ_x ≥ k + g, ports 1..k + g of x contain ≥ g free neighbours at every instant, so the group can
  settle without leaving x.
- Otherwise every port of x is < k + g ≤ 2k.

In both cases the index of a useful port is ≤ k + g, even without knowing k. *Proof:* at most k
nodes are non-free, and the graph is simple. ∎

**What this shows and does not show (E8).** Proposition 4 rules out one lower-bound strategy:
forcing an agent to store one port at one node. So **the storage-only form of the obstruction** in
§7 of the earlier report cannot give Ω(log Δ). A lower bound could still come from coordination or
time, for example by forcing recovery searches with too few agents. Proposition 4 says nothing about
that.

**Design RelSink (proof plan, not a proof).**
- **(R-a)** DFS i treats c as a sink if δ_c ≥ 2K_i, with key cap(c) := ⌊δ_c/2⌋, computed at c from
  the input δ_c.
- **(R-b)** A DFS j with d_j ≥ cap(c) subsumes S_c. Then δ_c ≤ 2d_j + 1, and the port of c towards
  the junction can be recovered by a search.
- **(R-c)** Recovery at growth backtracks (Lemma R), and ports stored only at nodes with δ ≤ c·K at
  storing time.
- **(R-d)** The parent v of a sink centre keeps a non-oscillating settler, which can act as a
  period-2 shuttle v ↔ c, so that a group at c can leave by reading the shuttle's fresh pin.

Gaps:
- **R-0:** empty parents (above).
- **R-1:** (R-b) is fast only with Ω(d_j) explorers. In KS the explorers are j's unsettled robots,
  and they can be few.
- **R-2:** the shuttle's timing inside KS collapses.
- **R-3:** comparing the keys cap(c) away from c.
- **R-4:** M′ must be extended to keys that are neither sizes nor stored.

We guess that (b) has the same answer as (a). **This is a guess.**

## 5. Computer checks

`search/dispersion-logk-general/check_cover.py` checks the probing schedules exhaustively. The
schedules (presence instants of the prober at u):
- **pair:** 1..7, two agents in antiphase;
- **wait7:** a lone prober waiting 7 instants at a low u;
- **lone12:** 6 bounces, wait at w, 6 bounces;
- **lone6:** 3 bounces, wait at w, 3 bounces (the earlier report's ≤ 14 rounds).

| Schedule | (A) periodic patterns, period ≤ 6: misses | (B) visit sequences with even gaps ≤ 6 | (C) visit sequences with gaps ≤ 6 of any parity |
|---|---|---|---|
| pair | 0 | none evade | none evade |
| wait7 | 0 | none evade | none evade |
| lone12 | 0 | none evade | **evader found** |
| lone6 | 5 (all period 5) | none evade | **evader found** |

How to read the table (E9):
- A KKMS oscillator that never pauses walks a closed walk in a bipartite tree, so its visits to u
  have **even** gaps ≤ 6. Period 5 cannot occur. Column (B) is the relevant one there, and lone6
  passes it. **The earlier report's 14-round schedule is correct.**
- An oscillator that starts, stops, pauses or is reassigned inside the window can change parity,
  and in the general setting the probed node may belong to a concurrently growing DFS. Against that
  (column C), **every** single-bouncer schedule fails, lone12 included. Its extra length buys
  nothing that matters.
- SinkKS therefore uses **pair**, or **wait7** for a lone prober at a low node: the kept pin is
  < H, so it costs O(log k). At a high node the lone prober bounces back at once, since a high node
  is never a tree node or on an oscillation trip, so its status is visible immediately. The
  referee's replay (`review/replay_schedules.py`) reproduces these numbers.

`search/dispersion-logk-general/scan_sim.py` is a randomised abstract model of the shared scan. It
has k ∈ {2, 3, 5, 10, 40, 200} with 300 runs each, PERM arrivals, and LIVE nodes resolved after
random delays. **What it asserts:**
- P ≤ H + 1 with H = 2k after every block;
- at the end, P − 1 ≤ #PERM ≤ k;
- blocks ≤ 3k + 10·meetings + 5.

It prints the maximum blocks/k, which is 4.0. It does **not** model races (E5a), head groups (E6) or
the one-open-meeting rule (E2), and it does not test any interaction with KS. Total CPU time is under
10 seconds. No simulation of KS or KKMS was attempted.

## 6. Caveats

1. **Theorem 2 is conditional on M′,** and through it on KS and on KKMS's RootedSyncDisp lemmas. The
   S7 modification (the head stays at c, one explorer waits at y) and the waits charged to M′
   (Lemma 3(ii)) are not covered by any published argument.
2. **The LIVE ⇒ meeting rule makes sinks active explorers.** That is the price of Lemma 3's O(k).
   With passive sinks we can only claim O(k log k), using log k re-settlements per agent under
   size-based subsumption.
3. **Observation C and the lone rule.** Waiting at a low node keeps a pin < H. This applies in
   Theorem 1 as well. There the sink phase freezes the tree, so even lone6 is sound.
4. **IDs** are ≤ idmax = poly(k).
5. **No fill crew.** A DFS that reaches a sink collapses entirely, which costs O(|T_i|), as KS
   collapses do.

## 7. What remains open

- **Prove M′,** or re-prove KS with terminal absorbers. Better still, write a self-contained
  general-start O(k) algorithm with a full proof: neither KKMS §8.1 nor Pattanayak et al. §6 gives
  one. The JCSS version of KS may help.
- **(b):** close R-0..R-4, or find a lower bound that uses coordination or time. We expect constant
  k to be easy, though we have not written it out. A lower bound would need k → ∞, Δ ≫ poly(k), and
  several DFSs that merge.
- **Passive sinks in O(k) time** (caveat 2).
- **Asynchrony and explicit termination,** as in the earlier report.
