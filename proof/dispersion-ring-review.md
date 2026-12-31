# Referee report on `proof/dispersion-ring.md`

Subject: terminating dispersion on rings by anonymous randomized agents. Theorem 1 is the
impossibility when terminated agents are invisible. Theorem 2 is Straight-Settle when terminated
agents are detectable.

Sources checked: `Molla2019Randomness.pdf` (arXiv 1902.10489v1) and `Das2021MemoryOptimal.pdf`
(arXiv 2008.00701), both read in full with `pdftotext`; `data/problems/dispersion.json`; Sudo et
al. arXiv 2310.04376 (full text of the termination note); and targeted web searches (see §4).
Computation: the existing simulation was re-run once with a new seed (7,840 instances, 0.2 s CPU).

## Overall verdict

| Item | Verdict |
|---|---|
| Model (terminated agents invisible in the posing papers) | **Confirmed.** Explicit in Das–Bose–Sau. Implicit in Molla–Moses, but the text supports it more strongly than the report says (see §1). |
| Theorem 1 (impossibility, invisible model) | **VERIFIED.** The proof is correct. **Wording fixes needed:** "for any memory" holds only for *uniform* algorithms; the Molla–Moses Open Problem 1 claim must be scoped the same way; the Sudo et al. attribution is overstated; and one "open" sub-question is easy (§2.7). |
| Theorem 2 (Straight-Settle, detectable model) | **VERIFIED.** Correct, with a tight counting proof. Two cosmetic remarks (§3). |
| Novelty | No paper states Theorem 1 for dispersion. The technique is classical: an Itai–Rodeh / Angluin-style "a small instance cannot rule out a large one" argument. Shibata et al. (JPDC 2018) prove the analogous fact for uniform deployment, which is a different problem. Theorem 1 is not implied by any of them. |

The main conclusion stands: in the model of the papers that pose the question, the survey's ring
question has a negative answer, and it has a trivial positive answer if terminated agents are
detectable. The stronger sentence "negative for every memory bound" needs a qualifier. Without one
it is false, because memory that grows with n can encode a bound on n (§2.6).

---

## 1. The model

**Das, Bose & Sau (arXiv 2008.00701, §2 and §3.2): explicit.**
- "The view of a robot is local: the only things that a robot can 'see' when it is at some node,
  are the edges incident to it. ... It cannot 'see' the other robots that may be present at the
  same node. The only way it can detect the presence of other robots is by receiving messages that
  those robots may broadcast."
- "Recall that a robot cannot distinguish between an empty node and a node with a terminated
  robot. Therefore, the active settled robot helps the travelling robots to distinguish between an
  occupied node and an empty node."
- Problem definition: "i) there is at most one robot at each node, and ii) all robots have
  terminated within a finite number of rounds."
- Ports: "There is no relation between the two port numbers of an edge." Entry port: "When a robot
  moves from a node u to node v, it is aware of the port through which it enter v."
- Observation: broadcasts only. A robot with little memory "receives only a subset of the
  messages". Leader election relies on telling apart "no message", "exactly one message" and more
  than one message. So agents see neither counts nor states directly; they get only a 0/1/many
  collision-detection signal from broadcasts.
- Conclusion: "an interesting open question is whether it is possible to solve the problem by
  anonymous robots from non-rooted configurations without requiring robots to stay active
  indefinitely."

**Molla & Moses (arXiv 1902.10489): implicit, but clearly supported.**
- Model (§2): "The robot can only view other robots colocated at the same node as it." Read
  literally, this could allow seeing a terminated robot. The rest of the paper rules that reading
  out:
  - §7, proof of Thm 6: "the settled robot needs to inform other exploring robots that the node is
    already occupied; otherwise multiple robots may be settled down at a single node." If
    terminated robots were visible, this argument would be void.
  - §8, the k > n extension, which the report does not cite and which is the strongest evidence:
    "A node can be identified as a possible soon to be empty node (in the sense that the settled
    robot terminates execution)". The Rooted-Tree extension also lets terminated robots' nodes be
    "re-populate[d]" by the next wave of robots. **A node whose robot has terminated is treated as
    empty.** The report should quote this passage.
- Communication: "robots colocated at the node exchange messages ... local computation and
  message exchange [are] bounded, but free". The report's paraphrase "unbounded but finite" is
  slightly off. Leader election is bounded only w.h.p.; it ends with probability 1.
- Ports: "The same edge may have different port number assigned to it at each of its attached
  nodes." The adversary chooses them, so the oriented labelling is a legal choice. The entry port
  is used by Rooted-Ring ("if the robot enters a node through port i"), so it is known.
- Knowledge: "Robots do not know the value of n, m, D, or ∆." **But** memory may be "proportionate
  to either parameter ∆ or D", and "robots may have an upper bound on those values but do not
  explicitly know those values." This matters for Theorem 1's "any memory" claim (§2.6).
- Open Problem 1: "Is it possible to develop algorithms for non-rooted versions of the graphs in
  question without requiring robots to stay active indefinitely?"

**Survey entry.** The `ring` variant lists `ids: unique`. The open question itself is about
anonymous randomized agents and the O(1)-bit Rooted-Ring, so the report reads it correctly.
Neither the question nor the survey says whether terminated agents can be detected, so the
report's dichotomy is the right answer to an ambiguous question.

The report's assumptions (a)–(c) for M_inv match both papers. (a) covers both observation models,
"view" and broadcast-only, because it allows any dependence on the active co-located agents.

## 2. Theorem 1, step by step

**2.1 Lone agent (Step 1). Correct.** With the oriented labelling, every node looks alike, and the
entry port is determined by the agent's own last move. With k = 1 the agent receives no messages.
So its trajectory on the universal cover Z is a function of its coins alone, and the law of
(T, D_T) is the same for every n. This step requires the algorithm (its transition rule) not to
depend on n; see §2.6. D_T ∈ [−t, t] because each round moves at most one edge. The pigeonhole
bound p ≥ σ/(2(2t+1)) is correct. With identifiers, give c a fixed identifier that is legal for
every n (e.g. 1); its law is still independent of n.

**2.2 Averaging (Step 2). Correct.** On succ_G we have |S| = n−1, so Σ_z P(succ_G ∧ z ∈ S) =
(n−1)P(succ_G) ≥ (n−1)σ. Each of the 6t+1 near nodes contributes at most 1. The average over F is
((n−1)σ − (6t+1))/(n−6t−1) ≥ σ − (6t+1)/(n−6t−1), since (n−1)/(n−6t−1) ≥ 1. G's termination is
not an extra assumption: success on the instance (G alone, k = n−1 ≤ n) requires it, with
probability ≥ σ. G's run may depend on n; nothing in the proof needs G's behaviour to be
n-independent.

**2.3 Separation (is 3t enough?). Yes.** u = z* − x with |x| ≤ t gives dist(u, 0) ≥ 2t+1. Up to
round T ≤ t, c stays in the closed ball B(u, t) and every G-agent stays in B(0, t), because every
agent moves at most one edge per round. This holds in the isolated runs, and by induction also in
the combined run. The balls are disjoint, and so are the edges inside them. So there is no
co-location and no edge-swap before c terminates, even if the group heads straight for c. Also
n ≥ 6t+3 > 2t+1, so the balls do not wrap around. **The worry that the group could pass through
c's node before c terminates is answered by this separation:** on E_c = {T ≤ t, D_T = x}, c
terminates before any G-agent can reach distance 2t+1 from 0. So c's view in the combined run
equals its view in the k = 1 run, and it terminates at u + x = z*.

**2.4 After T. Correct by assumption (b).** A terminated c neither moves nor broadcasts. In
Das–Bose–Sau a robot learns about others only through broadcasts, so an active G-agent arriving at
c's node receives exactly what it receives at an empty node. Assumption (a) states the
Molla–Moses reading. Under these, G's run in I equals its isolated run for all time.

**2.5 Legality, independence and the bound. Correct.**
- I has k = (n−1) + 1 = n ≤ n agents, a legal instance.
- E_c depends only on c's coins. The event {succ_G ∧ z* ∈ S} in G's isolated run depends only on
  G's coins. Private coins are independent.
- On their intersection, the combined run has two agents on z* forever, so A fails. Failure holds
  whether success means "terminate dispersed" or merely "reach and keep a dispersed
  configuration".
- So σ ≤ 1 − p(σ − (6t+1)/(n−6t−1)) for all large n, hence σ(1+p) ≤ 1.
- A w.h.p. (1 − n^{−c}) guarantee would force P(T < ∞) = 1, by n-independence. The failure
  probability on I_n would then be ≥ p − o(1), not ≤ n^{−c}, a contradiction.
- Minor point: if "w.h.p." were measured in k (1 − k^{−c}), the k = 1 instance would carry no
  guarantee. The report should say w.h.p. means in n, or that the algorithm must also succeed with
  probability bounded away from 0 when k = 1. This is the standard convention, as in Molla–Moses.

**2.6 "For any memory bound" needs a qualifier (wording fix).** The proof needs the algorithm to be
**uniform**: one transition rule for all n and k. With O(1) bits, which is the survey's question,
or with any memory that does not depend on n, this holds automatically. Without the qualifier the
claim is false. If the memory bound may grow with n, a counter's overflow encodes an upper bound
on n. Molla–Moses explicitly allow memory "proportionate to ... D", and D = ⌊n/2⌋ on a ring. Here
is an algorithm that then terminates with probability 1 in M_inv:

> *Counter-Settle.* Assume a known N ≥ n, or ⌈log₂ N⌉ counter bits whose overflow is detectable.
> Explorers walk straight. At a node with no **active settled** agent they run leader election, and
> the leader settles but **stays active**. Settled agents broadcast, so explorers pass them. All
> agents terminate together at round N.
>
> The counting proof of Theorem 2 applies verbatim to active settled agents, so everyone has
> settled by round k−1 ≤ N−1. At round N the configuration is dispersed and everyone terminates.

So "for every memory bound" and "even with unique identifiers" should read: "for every algorithm
whose behaviour does not depend on n or k (in particular for any memory size independent of n,
including unbounded memory used uniformly)". Remark 3's claim that Molla–Moses's Open Problem 1
"has a negative answer in their model, for every memory bound" must be scoped the same way. It is
negative for O(log ∆)-bit (hence O(1)-bit on rings) and other n-independent algorithms. It is not
negative for Θ(log D)-bit agents if overflow can be used, and Molla–Moses's model allows such
memory.

**2.7 The "open" sub-question with n known is easy.** The report lists as open "In M_inv with n
known, is there an O(log n)-bit terminating algorithm?" Counter-Settle answers it: yes, with
probability 1, ⌈log₂(n+1)⌉ + O(1) bits and n rounds. The same holds if k, or any upper bound K ≥ k,
is known: terminate at round K. So on rings, any upper bound on k (or n) plus logarithmic memory
removes the impossibility. Theorem 1 needs k to be unbounded and unknown. The remaining genuinely
open cases are O(1) bits with only a promise about k, such as k = n or k = o(n).

**2.8 Remark 4 (k = o(n)). Correct and appropriately cautious.** I tried to extend the proof to a
group G of constant size by making G's run n-independent. That fails: two or more co-located
active agents can measure the ring (one walks around and returns to the waiting ones), so a small
group may legitimately never terminate on Z. Using Θ(n) agents and averaging is therefore
essential. The report's statement that k ≤ αn still gives σ ≤ 1/(1+αp), and that k = o(n) is
open, is right.

**2.9 Ports and ring size.** Fixing the oriented labelling is legal, since the adversary chooses
labels. Ring sizes n ≥ 6t+3 are all legal, and t depends only on A. Neither can break the
coupling. (Edge-crossing detection is irrelevant, as noted, because the space-time regions are
disjoint.)

**2.10 Paths and arbitrary graphs. Correct with the stated care.**
- Label internal nodes consistently. Keep u at distance ≥ t+1 from both endpoints, so that c's
  first t rounds are as on Z; for that, z* must be at distance ≥ 2t+1 from the ends. Keep z* at
  distance ≥ 3t+1 from G's root. This excludes O(t) nodes, and the averaging still gives
  ≥ σ − O(t/n).
- The conclusion holds for any graph class that contains arbitrarily long paths or rings, such as
  trees and general graphs. Classes like grids, which contain no long paths as members, need a
  separate argument.
- It does **not** cover classes of bounded diameter. The uniformity qualifier of §2.6 applies here
  too.

**2.11 Minor points in the text.**
- Verdict paragraph: "Sudo et al. (DISC'24) remark that terminating dispersion from general
  configurations needs either global knowledge or the ability to detect terminated agents." Their
  note says only that *existing* algorithms require synchrony and global knowledge, "except for the
  O(∆^d)-time algorithm ... [which] require[s] the ability to detect whether or not there is a
  terminated agent at the current location". It is a description of existing algorithms, not a
  necessity claim. The literature table words this correctly; the verdict paragraph should match
  it.
- §1 "Communication is unbounded but finite": Molla–Moses say "bounded, but free". See §1 above.

## 3. Theorem 2

**Safety. Correct.** All active agents at v see the same presence bit at the start of the round.
Leader election among all active agents at v elects exactly one, and terminated agents never move.
So no node ever holds two terminated agents.

**Liveness and time. Correct.**
- After its first move, an active agent keeps its direction: degree 2, and it leaves by the port
  it did not enter.
- So v_0, …, v_{k−1} are distinct, because k ≤ n.
- In each round r in which a stays active, v_r receives, or already has, a terminated agent other
  than a, permanently.
- If a were active after round k−1, there would be k + 1 agents, a contradiction. So every agent
  terminates within rounds 0..k−1.
- Simultaneous arrivals from both sides are handled, since everyone present takes part in the same
  election.
- Agents that start alone terminate in round 0.
- Memory is O(1).
- Leader election ends with probability 1 in O(log k) sub-rounds w.h.p. It fits "in one round"
  under the papers' free-local-communication assumption. That is exactly what Molla–Moses (Thm 1)
  and Das–Bose–Sau (§3.1) assume, so it is not an extra assumption.
- It needs 0/1/many collision detection on broadcasts, which both papers assume.

**Cosmetic remarks.**
1. Degenerate rings with n ≤ 2 (a self-loop, or two parallel edges) are not simple cycles. The
   proof is fine for n ≥ 3. The simulation's `port_to` is ambiguous for n = 2 but harmless.
2. The lower bound should read "the farthest agent must travel ⌈(k−1)/2⌉", so the time is tight
   up to a factor of 2.

The simulation was re-run with seed 7: 7,840 instances, all dispersed, maximum (last round)/k =
0.992.

## 4. Literature check (targeted, short)

- **Sudo, Shibata, Nakamura, Kim, Masuzawa, arXiv 2310.04376 (DISC'24).** I read the full text of
  the Note (Termination). As described in §2.11, it is a remark about existing algorithms. It
  neither proves nor claims impossibility. It does confirm that "detecting a terminated agent" is
  treated as an *extra* ability, which supports invisibility as the default.
- **Shibata, Mega, Ooshita, Kakugawa, Masuzawa, JPDC 119 (2018); PODC'16.** Uniform deployment in
  asynchronous unidirectional rings, by agents with tokens. Abstract: "when termination detection
  is required, there exists no algorithm to solve the uniform deployment problem even in
  non-periodic rings" when agents know neither n nor k. This is analogous, but it is a different
  problem: equal spacing is a global property, while dispersion is local. It concerns asynchronous
  deterministic agents with visible tokens. It does not imply Theorem 1.
- **Classical precedent for the technique.** Angluin (STOC'80) and Itai & Rodeh (Inf. Comput.
  1990): in anonymous rings of unknown size, no randomized leader election terminates with
  probability 1. The argument is that a small ring's run embeds in a larger ring. Theorem 1 is a
  mobile-agent version of this idea, with the twist that invisible terminated agents provide the
  "undetectable intruder". The report calls it "folklore-adjacent", which is fair. It should cite
  Itai–Rodeh as the conceptual ancestor.
- **Searches for a stated dispersion-specific impossibility** (anonymous or ID-based; "terminate",
  "global knowledge", "empty node"), including arXiv 2602.05948 (Location-Aware Dispersion, 2026;
  its impossibility is about a single deterministic robot exploring with unknown n) and Italiano et
  al. JPDC 2025 (directed graphs; only remarks that termination needs knowledge of k; full text
  behind a 403). I found no paper that states or proves Theorem 1.

Verdict: Theorem 1 does not appear to be known as a written theorem for dispersion, and Theorem 2
is an elementary observation. The report's "moderate to high" confidence in novelty is reasonable.
"Folklore technique, new statement" would be the honest framing.

## 5. Requested changes to `dispersion-ring.md`

1. Theorem 1 statement and Remarks 1 and 3: replace "for any memory bound" with "for any uniform
   algorithm (transition rule independent of n and k), whatever its memory". Add the
   Counter-Settle observation: with an upper bound on n or on k, encoded in memory or known,
   termination is possible with probability 1.
2. Remark 3 and the Verdict: scope the negative answer to Molla–Moses Open Problem 1 to O(log ∆)
   bits (O(1) on rings) and other n-independent algorithms.
3. §4 Caveats: remove "n known" from the open sub-questions; it is solved by Counter-Settle.
4. Verdict paragraph: correct the paraphrase of Sudo et al.
5. §1: add the Molla–Moses §8 quotation ("soon to be empty node (in the sense that the settled
   robot terminates execution)"), and correct "unbounded but finite" to "bounded but free".
6. Define w.h.p. as being in n (or require that the k = 1 instance succeed with positive
   probability).
7. Optionally cite Itai–Rodeh 1990 / Angluin 1980 for the technique.
