# Referee report on `proof/dispersion-promise.md`

Subject: terminating dispersion on rings by anonymous randomized O(1)-bit agents, with terminated
agents invisible (model M_inv). Theorem A: Fenced-Settle under the promise k = n. Theorem B: with
no promise, the success probability tends to 0. Theorem C: the promise k ≤ f(n).

Sources: the report; `search/dispersion2/fence_sim.py`; `proof/dispersion-ring.md` and its review;
`Das2021MemoryOptimal.pdf` (the LeaderElection passage and the M_inv passage, read with
`pdftotext`). Computation: about 75 CPU-seconds on one core in total. My own code is in
`search/dispersion2/review/`.

## Verdict

| Item | Verdict |
|---|---|
| Theorem A (Fenced-Settle, k = n) | **VERIFIED.** Safety is deterministic, termination happens with probability 1, and the time is 3(n−1)+O(log n) w.h.p. The algorithm uses O(1) bits and only information that is locally observable in M_inv. Exhaustive model checking found no problem. Two wording slips need fixing (§1.6). |
| Theorem B (no promise, success → 0) | **VERIFIED.** One parenthetical, "with or without identifiers", needs a sentence or should be dropped (§2). |
| Theorem C (promise k ≤ f(n)) | **VERIFIED**, for both (i) and (ii). I rechecked every constant. Remark 2 should state what σ refers to (§3). |

---

## 1. Theorem A

### 1.1 Is every decision based on information the agents can observe?

I re-derived each decision of the algorithm from what is co-located and active:

* **Round 3j, owned node.** The owner is always at home in round 3j, because helpers move only in
  rounds 3j+1 and 3j+2. It broadcasts its flags alone in the first sub-round. An extra computes
  its exit port as 1 − entry, or 0 if it has not moved yet. It reads flag[exit], and both values
  are indexed by the ports *of this node*. So the adversary's port labels and the side from which
  the extra entered do not matter. The extra learns whether the node it is about to enter is
  terminated, and that is exactly the information it needs.
* **Round 3j, node that looks empty.** Silence in sub-round 1 means "no active owner". Such a node
  is either a hole or a terminated node, and the extra cannot tell which from the node. The arc
  bit settles it. By (I3), arc = 1 implies that the node is terminated or owned, and here it is
  not owned; arc = 0 implies that it is not terminated. So exactly the extras that are at a
  genuine hole join LeaderElection. That subroutine (Das–Bose–Sau §3.1, from Molla–Moses) uses
  O(1) bits and 0/1/many collision detection. The arc = 1 extras stay silent.
* **The arc bit is correct when it is used.** An extra enters a terminated arc only from a fence,
  having read flag = 1. Inside the arc it keeps arc = 1. It leaves the arc into a node that is
  owned, by (I4), and reads the fresh flags there at the next round 3j. If the node it stands on
  terminates in round 3j+2, the "commit" broadcast sets arc := 1. If the next node w terminates
  while the extra is in transit, the extra is already at w in round 3j+2, because extras move only
  in round 3j. So it also hears w's commit. I found no time window in which an extra holds a
  stale bit.
* **Round 3j+2.** Each helper comes from a different neighbour, so at most one helper announces in
  each port sub-round. The host's test "flag[p] = 1, or a helper entered through p" refers to its
  own ports. A helper's entry port at v is the port of v that leads to the helper's home, whatever
  the labelling. The helper returns through the same port, and it updates flag[tp], which points
  towards v.

### 1.2 Invariants and safety

I checked the induction for (I1)–(I4) case by case, including these:

* Several extras arrive at a hole from both sides in the same round. All of them have arc = 0 by
  (I3), so they run one election and one of them settles.
* A node settles in round 3j and its new owner V becomes a helper of a neighbour U in the same
  phase. If U commits, V sets its flag towards U, so (I2) holds.
* A helper is sent towards a hole. Nothing happens there.
* Two adjacent owners cannot both commit in one phase. Each would need the other as a helper.
* After V commits, each of V's neighbours is either flagged, hence terminated, or the owner of a
  helper, hence owned and not committing in this phase. So (I4) holds.

Safety follows: an agent terminates only at its own home, and homes are distinct by (I1). The
proof is correct as written. A side fact for k < n: all agents being terminated would put a
terminated node next to a hole, which (I4) forbids. So Fenced-Settle provably *never* terminates
when k < n. This is consistent with Remark 1 and with Theorem B.

### 1.3 Liveness and starvation

Once every extra has settled, there are no holes (k = n and (I1)). Take an owner V. Each side of V
is either flagged or has an active neighbour U. U's flag towards V is 0, so U chooses V as its
target with probability at least 1/2 · 1/2. If U's other side is flagged, its target is V with
certainty.

So V commits in a phase with probability at least 1/2 · 1/4 · 1/4 = 1/32, given the whole history.
The coins drawn in the phase are fresh.

The ends of the last active segment are not starved:
* A segment of length 1 has flags (1, 1). Its owner is always a candidate and commits at once.
* At an end of a longer segment, V commits with probability at least 1/8.

The union bound n(31/32)^m ≤ n^{−c} holds for m ≥ 32(c+1) ln n. Settling ends in round 3(n−1),
before roles are drawn in phase n−1, so the total of 3(n−1)+3+96(c+1) ln n rounds is right, up to
rounding m up. LeaderElection's random number of sub-rounds is an inherited model point: "bounded,
but free" (Molla–Moses), and it ends with probability 1. The companion review accepted it.

### 1.4 The settling bound (b) and the memory

The counting proof is correct. The k visited nodes v_0, …, v_{k−1} are distinct, and each holds a
distinct settled or terminated agent other than a. That gives k + 1 agents, which is impossible.

The memory count is correct. All broadcasts take place in fixed sub-rounds with at most one sender
each, except the leader election itself. So 0/1/many collision detection is enough.

### 1.5 Computer checks

1. **Re-run of `fence_sim.py 3000 11`** (11 s). Every instance passed. The maximum time ratio was
   44n for tiny n. For large n: n = 100 took at most 3.48n rounds, n = 400 at most 3.16n, and
   n = 1600 at most 3.02n. The k < n part behaved as described.
2. **Independent exhaustive model checker**, `review/modelcheck.py`. I wrote it from the report's
   text, not from `fence_sim.py`.
   - **Scope.**
     - For a fixed ring and labelling, it explores every state reachable from every initial
       configuration with k agents.
     - It branches on every leader choice, over the distinct local states of the participants.
     - It also branches on every role choice: candidate, or helper with each free target port.
   - **Locality.** Decisions use only the active co-located agents. Global knowledge of which
     agents are terminated is used only in assertions.
   - **What is checked.**
     - (I1)–(I4) at every phase start.
     - No second termination on a node.
     - Every extra has settled by phase k−1 (layered BFS).
     - The final state is dispersed.
     - Liveness: from every reachable state, the all-terminated state can be reached. This is
       equivalent to termination with probability 1, since the chain is finite and every choice
       has positive probability.
   - **Results.**
     - k = n: all labellings for n = 3, …, 6 (126,472 states for n = 6), and 8 labellings for
       n = 7 (oriented, alternating, split, 5 random). All passed.
     - k = n−1 and k = n−2, all labellings, n ≤ 6: safety held and no run terminated.
     - The interesting cases do occur. For n = 5 there are 1,264 reachable states in which an
       extra with arc = 1 stands on a terminated node.
   - **Mutation tests** (environment variable `MUT`). Each mutant is caught at once:
     - `ignore_arc` (extras with arc = 1 join the leader election): "settle on terminated node";
     - `one_side` (a commit needs only one side covered): an (I2) violation;
     - `no_arc_on_commit` (extras present at a commit keep their arc bit): an (I3) violation.

     So the checker has teeth, and each ingredient of the algorithm is necessary.
3. **Adversarial randomized runs**, `review/randsim.py` (5 s). These used the same semantics as the
   model checker, with the algorithm's probabilities.
   - Rings: n up to 256.
   - Port labellings: oriented (all extras that have not moved go the same way), alternating,
     split, and random.
   - Starting configurations:
     - rooted;
     - "group + line": a group in front of a long dispersed run, so that it must cross long
       terminated arcs (up to 11,904 extra-phases spent on terminated nodes);
     - a double node with the hole directly behind it;
     - a Theorem-B-like instance: √n/2 lone agents plus a group;
     - two antipodal groups;
     - random.
   - Results:
     - Every run terminated dispersed, and the invariants always held.
     - The settle phase was always ≤ n−1, and the bound was attained.
     - The total time was within 3(n−1)+3+192 ln n for n ≥ 8.
     - The number of phases after settling stayed below 32 ln n for n ≥ 7.

### 1.6 Wording fixes (not affecting correctness)

* §4.1 says "an agent terminates only after two neighbouring active agents have visited it". The
  same claim appears in Remark 2 ("until both neighbours have visited them"). This is inaccurate:
  a flagged side needs no visit. It should read "only after each neighbour has either visited it
  as a helper or terminated". The conclusion that a lone agent never terminates (τ = 0) is
  unaffected.
* The model section says sub-rounds are "any bounded number". LeaderElection is bounded only
  w.h.p. The companion review made the same correction ("bounded but free"; it ends with
  probability 1).

## 2. Theorem B

Checked step by step:

* **The lone agent's law.** Under the oriented labelling, an isolated agent's run is a function of
  its own coins, and is the same for every n.
* **Geometry.** The blocks start at s from 0, are separated by gaps of s, and the last block ends at
  distance ≥ s+1 from 0 because n ≥ (L+1)s + Lb. So radius-t balls are disjoint, since s = 2t+1.
* **The coupling.** Up to round T_i ≤ t, every agent is within distance t of its start, so c_i
  meets nobody. After T_i it is invisible and silent. By induction over rounds, R_i runs in I(u)
  exactly as in isolation, so on E_i success forces h(R_i) = z_i.
* **Independence and averaging.** c_i's coins are independent of R_i's. For fixed u_{−i}, the events
  {h(R_i) = u_i + x}, for u_i ∈ U_i, are disjoint, so the average is ≤ τ_t / b.
* **Union step.** P(succ) ≤ P(no E_i) + Σ P(E_i ∧ succ). The E_i are independent because each is a
  function of one agent's coins, so P(no E_i) = (1−τ_t)^L.
* **Arithmetic.** b ≥ (n − (L+1)s − L)/L gives Lτ_t/b ≤ L²/(n − (L+1)(2t+1) − L).
* **Order of choices.** t, then L, then n_0: correct.
* **Instance sizes.** The bad instances have k = n, or k = 1 when τ = 0. So under the promise k = n
  the argument applies to every algorithm with τ > 0. Fenced-Settle has τ = 0, so there is no
  conflict with Theorem A.
* **Remark 1** (σ ≤ 1/2 already with L = 1) is correct, using σ ≤ τ.

**Minor (FIXABLE in one sentence):** the parenthetical "with or without identifiers".
* With identifiers, the lone agent's law depends on its ID, so τ is no longer a single number.
* The proof survives:
  - If some admissible ID has τ(x) = 0, the k = 1 instance with that ID fails.
  - Otherwise, use the bound for L fixed IDs x_1, …, x_L, with t chosen as the maximum of their t's.
  - If inf_x τ(x) = 0, the k = 1 instances already have success ≤ τ(x), which can be made
    arbitrarily small. This needs the ID range to grow with n.
* Alternatively, drop the parenthetical. O(1)-bit agents cannot carry unbounded IDs anyway.

## 3. Theorem C

**(i)** Correct. Nobody terminates before round K, so invisibility never matters. Straight walking
with active settled agents settles everyone by round k−1 ≤ K−1, by the same counting as in (b).

**(ii)** Checked line by line.

* **The constant p.** |D_T| ≤ t, so some x gives p ≥ σ/(2(2t+1)).
* **The set W.** |W| = n − 2s + 1.
* **First moments.** P(D_i) = p · P(u_i + x ∈ S(R_i)).
* **Pair terms.**
  - On E_i ∧ E_j with u separated, the isolated run of R_i contains c_j terminating unmet on z_j,
    because u_j ∈ W keeps it away from the group. So S(R_i) = S(R_ij) ∪ {z_j}, and z_i ≠ z_j.
  - Hence D_i ∧ D_j ⊆ E_i ∧ E_j ∧ {z_i, z_j ∈ S(R_ij)}, and the bound p² · P(…) follows by
    independence.
* **Non-separated u.** The right-hand side is ≤ 0, so the inequality is trivial.
* **Expectations.**
  - E[Q_ij] ≤ p²(m+L)²/|W|²: conditional on u_{−ij}, the positions u_i and u_j are independent and
    uniform.
  - E_{u_i}[Q_i] ≥ pσ(m+L−2s)/|W|: R_i is legal, so with probability ≥ σ it ends dispersed with
    m+L−1 agents, and W+x misses 2s−1 nodes.
  - The separation correction: 1[sep] = 1[sep(u_{−i})] · 1[u_i far from the others], and Q_i ≤ p.
    So the loss is ≤ p(L−1)(2s−1)/|W|. Also P(u_{−i} not separated) ≤ C(L−1, 2)(2s−1)/|W|
    ≤ L²s/|W|.
* **Parameters.**
  - Legality: m + L ≤ (5/4)m₀ < min(f(n), n).
  - Size: f(n) ≥ K_A gives m₀ ≥ max(8s, ⌈2/λ⌉)+1, so m ≥ 8s and L ≥ 2.
  - The bracket: σ(m−2s) − 2sL ≥ σm − σm/4 − σm/2 = σm/4.
  - The factor: L² ≤ |W|/(2s), so 1 − L²s/|W| ≥ 1/2.
  - (m+L)² ≤ 4m², so the pair sum is ≤ 2p²y².
  - Since y ≤ σ/(32p), we get (pσ/8)y − 2p²y² ≥ (pσ/16)y.
  - Finally, λm ≥ 1 gives y ≥ λm²/(2|W|) ≥ c · min(f(n)²/n, 1).

  All correct.
* **Consequences.** f unbounded implies f(n) ≥ K for infinitely many n, so each consequence follows:
  - probability 1 is impossible (σ = 1 forces a positive failure);
  - success 1 − 1/n is impossible (c_A f²/n > 1/n once f is large);
  - when f ≥ C√n, the failure probability is at least a constant.

**Minor:** Remark 2 ("for every uniform A with σ > 0 …") should say that σ is A's minimum success
probability over instances with k ≤ K_A(σ) on large rings. K_A depends on σ, but the statement is
then a valid dichotomy. The Counter-Settle consistency check is right: K_A = Θ(s/σ) with s ≥ 2K+1,
so K_A > K.

The "open" regimes in §7 are stated accurately. Theorem C gives no matching upper bound there.

## 4. Summary

All three theorems hold.

* **Theorem A: VERIFIED.**
  - Fenced-Settle uses only local, observable information. Each extra's arc bit is kept exact by
    the fences' flags and by the commit broadcast, with no stale window.
  - The port-label and entry-side issues disappear because every quantity is indexed by the
    current node's own ports.
  - Safety is deterministic, including simultaneous arrivals and handshakes.
  - The 1/32 bound per phase is valid for every active owner, including the ends of the last
    segment, so no agent is starved.
  - The time bound and the O(1) memory are correct.
  - My independent exhaustive model checker confirms safety, the settling bound and almost-sure
    termination, for every initial configuration and every random choice:
    - for every labelling of n ≤ 6;
    - for 8 labellings of n = 7.
  - Mutants without any one of the three ingredients fail. Those ingredients are: extras with
    arc = 1 skipping the election, a commit needing both sides covered, and extras updating their
    arc bit on a commit.
* **Theorem B: VERIFIED.** The averaging, the independence, the (1−τ)^L + L²/(n − O(Lt)) bound and
  the order of parameter choices are all correct. The "with identifiers" parenthetical needs a
  sentence or should be removed.
* **Theorem C: VERIFIED.** Both the Bonferroni step and the parameter choices check out. Only the
  σ in Remark 2 needs clarifying.

**Code:**
- `search/dispersion2/review/modelcheck.py`
- `search/dispersion2/review/mc7.py`
- `search/dispersion2/review/randsim.py`
