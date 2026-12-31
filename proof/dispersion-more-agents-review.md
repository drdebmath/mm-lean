# Referee report: `proof/dispersion-more-agents.md`

Report under review: rooted dispersion with $k > n$ agents. Its claims are $\Theta(\min\{k,n\})$ rounds
(Theorem A, a lower bound on the path; Theorem B, $O(n)$ rounds with $O(\Delta+\log k)$ bits; Theorem C,
$O(k)$ rounds with $O(\Delta)$ bits, anonymous).

Sources checked: the full texts of Sudo et al. (arXiv 2310.04376: Sec. 3, Sec. 5 with Algorithm 6,
Lemma 7, Theorem 3, and Appendix A), Molla & Moses (arXiv 1902.10489: Secs. 2, 3, 5, 8),
Moses & Redlich (arXiv 2311.01511, Sec. 3) and Saxena et al. (arXiv 2410.04050, Secs. 6–8). I also
checked the survey entry `problems/dispersion.json`, variant `more-agents`. I ran the simulation, and a
second small run on barbell, wheel, star, 10-regular and clique-plus-tail graphs with
$n \le 1000$ and $k = n+1$. Phase 1 never took more than $8.2n$ rounds, as the report says. Total CPU
time was under 5 s.

## Verdict

**Correct with fixes.**

* **Theorem A** is correct as stated.
* **Lemmas 1–2** are correct. Phase 1 is RootedOpt with $k>n$. I re-derived Lemma 7 of Sudo et al.,
  and it does not use $k \le n$.
* **Theorem B** is correct for agents with identifiers, after two local repairs (E1 and E2).
* **The anonymous part of Theorem B** and **Theorem C** both rest on a modelling convention that the
  report states only in its caveats: one round may contain many sequential Local-Leader-Elections.
  For Theorem B there is a cheap way around it (E3). For Theorem C there is none: the convention
  must go into the statement of the theorem.
* **Novelty.** No error found. The result is new as stated: no knowledge, termination, balanced
  output. One remark in Moses–Redlich should be discussed (L1).

## Checks by item

### (1) Model and goal

* **The model matches the survey's.** The survey entry (`more-agents`: anonymous, randomized, local,
  synchronous, agents do not know $n$, goal at most $\lceil k/n\rceil$ per node) matches Molla–Moses
  Sec. 2. That section requires the agents to terminate within the stated time (all algorithms
  except Sec. 7), and the report keeps this requirement.
* **The goal is met.** The balanced goal $\lfloor k/n\rfloor$ to $\lceil k/n\rceil$ (Saxena et al.)
  implies the survey's goal. Both upper bounds reach it, and both make every agent terminate.
* **Model assumption.** The report treats the graph as **simple**, and Lemma 1 needs this (E6).
* **Theorem B is outside the survey variant.** With identifiers it is deterministic. It answers the
  variant's open question 1 for rooted starts, which the report says correctly in §7.4.

### (2) Theorem A

* **Step 1 is right.** With all agents at the end $v_0$, after $t$ rounds every agent is at some
  $v_j$ with $j\le t$. So at most $t+1$ nodes are occupied. This holds whatever the agents can do,
  including global communication.
* **Steps 2–4 are right.** A goal configuration occupies at least $\lceil k/c\rceil$ nodes, where
  $c=\lceil k/n\rceil$. Also, $k/c \ge kn/(k+n-1) \ge n/2$ exactly when $k \ge n-1$, so
  $\lceil k/c\rceil \ge \lceil n/2\rceil$.
* **Placing the root in the middle** only halves the bound. Theorem A is a worst-case statement over
  graphs and roots, so an endpoint is enough.
* **For $k\le n$** the same count gives $k-1$. So $\Omega(\min\{k,n\})$ is right.
* **No issues.**

### (3) Sudo et al. with $k>n$ (Lemma 7, RootedOpt correctness)

I read Algorithm 6, Lemma 7 with its proof, Theorem 3 and Appendix A. The only places where $k$
enters are these:

| place in Sudo et al. | use of $k$ | effect when $k>n$ |
|---|---|---|
| Probe, while-loop guard (Alg. 6, line 20): $\lvert U_0(w)\rvert<\ell$ | stopping case 2 | Never fires. At the $i$-th Probe, $\ell=k-i$, while the number of unsettled nodes is $n-i<\ell$. This proves the report's Lemma 1, step 1 (the report argues it differently, but both are valid). |
| Main loop (line 3): `while amax.settled = ⊥` | ends only when $a_{\max}$ settles | With $k>n$ the walk returns to the root with $U_0=\emptyset$, and the root has no parent, so Alg. 6 is undefined there. The report's addition (i) is **necessary**, and it is supplied. |
| Lemma 7, case $\ell\ge\tau$ | uses $\ell<k$ to get $\tau=\Delta$ | Still true: $\tau=\min(k,\Delta)=\Delta$ because $\Delta\le n-1<k$. |
| Lemma 7, potential $f(r)=X_r2^{r-1}+Y_r$ | no use of $k$ | Unchanged. $Y_z>\tau=\Delta$, so one more iteration empties $U_\perp$. The branch $\tau=k$ is not reached. |
| Theorem 3 sum $\sum_\ell(\log k-\log\ell)$ | $k-1$ probes | Replaced by $n$ probes with $\ell_i=k-i\ge n+1-i$ and $\log\Delta\le\log n$. This gives $O(n)$, as the report says. |
| Appendix A (termination) | "after all agents are settled" | Never triggered when $k>n$. See E4. |

* **The invariant on $\mathit{checked}$ (Lemma 1, step 2) is right.** The report's argument is the
  one Sudo et al. give in the bullet "This modification ensures that $U_0(u)$ remains equal …". It
  needs one extra fact: a prober never reaches a node whose settler is away helping. A helper away
  from home $u$ is at $w$, and the edge $wu$ is already marked 1, so no prober uses it. That argument
  needs a simple graph (E6).
* **Lemma 2 is correct.** Small slip: the sum runs over $j=1,\dots,n$, not $2,\dots,n$. This does
  not matter.

### (4) Phase 2 of Theorem B

* **Counting, termination and memory are correct**, up to the following points.
* **E1 (error, §4.3, "Euler tour", first bullet).**
  - The text reads "any child port, if it entered by the parent port or is starting at the root".
    It must be the **smallest** child port.
  - With "any" child port, the rule "smallest child port greater than $q$" skips every child port
    below the one chosen first, so the tour misses subtrees.
  - The same fix is needed in the closing tour of Theorem C. There the rule becomes: smallest child
    port that is not the final pointer; then the final pointer; then the parent.
* **E2 (gap, §4.3, Phase 2, second bullet: "the agents of the next $q+[i\le r]$ ranks settle").**
  - The ranks come from round 0 and range over all $k$ agents. The members of $L$ hold an arbitrary
    subset of these ranks: in the anonymous version the settlers are chosen by election. So "next
    ranks" is not defined by a counter alone.
  - (With identifiers and Sudo's rule "smallest ID settles", $L$ happens to hold ranks
    $n+1..k$. That is a coincidence of the implementation, and the report does not state it.)
  - **Fix.** Re-rank $L$ at the start of phase 2. Simpler still, drop round 0 altogether:
    1. $a_{\max}$ counts its Settle calls in phase 1, an $O(\log n)$-bit counter, and so knows $n$
       at the end of phase 1;
    2. $L$ counts itself and ranks itself (with identifiers, in one round);
    3. then $q, r$ follow from $|L| = qn + r$ alone, and $k$ is never needed.
* **Termination is correct.**
  - A phase-1 settler is left a last time through its parent port, and nothing visits its node
    afterwards.
  - The root's settler and the closer terminate at the end of the tour.
  - The group is never empty before the end, because of the closer.
  - The counts: $1+q+[i\le r]$ with $k=(q+1)n+r$ gives the floor or the ceiling, and the total is
    $k$. Checked.
* **Memory: $O(\Delta+\log k)$, correct.** The $\mathit{checked}$ array and the $\mathit{child}$
  bits take $O(\Delta)$; the identifier or rank and the counter $i\le n\le k$ take $O(\log k)$.
* **E4 (gap, §4.2 last paragraph, and §4.3).** "For $k\le n$, phase 1 … terminates as in Sudo et
  al." Their termination (Appendix A) works as follows:
  - time is split into 3 slots, and the original algorithm moves only in slot 1;
  - in slots 2 and 3 every settler walks to $f(v)$, toward $a_{\max}$, and back.

  Since an agent cannot know whether $k\le n$, this slot structure has to run in phase 1 for every
  $k$. Phase 2 must then also move only in slot 1, so that the settlers are home whenever a walker
  reads them.
  - This costs only a factor 3, and phase 2 is compatible with it.
  - When $k>n$, the termination wave of Appendix A never starts, so nothing conflicts.
  - **Fix.** The report should say this in one sentence, and the anonymous version needs the
    pointer `next` of Appendix A, which is $O(\log\Delta)$ bits.

### (5) Theorem C

* **No counter is used.** I checked every place a counter might hide:
  - Phase 2: one election per first visit, and no count.
  - The closing step: an agent detects that it is alone because no one else joins its election.
    This is the device Molla–Moses use in Sec. 8.
  - Final pointers: $O(\log\Delta)$ bits.
  - Walker state: an entry port.
  - The comparison $|U_0(w)|<\ell$ in Alg. 6, line 20. This one is not trivial, since $\ell$ can be
    as large as $k$. It can be done without counting $\ell$, by matching: one election per port in
    $U_0$, with an $O(\log\Delta)$-bit pointer kept by $\psi(w)$. If the explorers run out first,
    then $\ell\le|U_0|$. The report states this in one line under "Anonymous variant" and should
    give it explicitly.
* **The counts and the closing are correct.**
  - The tours add one agent per node in preorder. If $x$ becomes the last agent right after
    settling $u_{j}$, it closes at $v=u_{j+1}$, so $v=u_r$ (or $u_n$) as claimed.
  - The final-pointer tour visits $v$'s subtree last.
  - Ancestors of $v$ terminate when $x$ leaves them through their final pointer, and the other
    nodes when $x$ leaves them through their parent port.
* **E7 (minor, §4.4, Closing step 1).** When $v$ is the root at the start of a tour, the phrase
  "finishes the current tour to the root" is ambiguous. State that nothing is walked in this case:
  there are no ancestors, and the closing tour is one full tour.
* **E3 for Theorem C (model dependency; §4.2 "Anonymous variant", used in Theorem C).**
  - The anonymous phase 1 needs up to $\min(x,|U_\perp(w)|)\le\Delta$ sequential elections in one
    round, to send probers to distinct ports, together with the matching above.
  - Molla–Moses (Thm 1) justify **one** election per round: it takes $O(\log k)$ sub-rounds w.h.p.,
    and "any amount of bounded communication" is free.
  - Taking $\Delta$ elections, that is $O(\Delta\log k)$ sub-rounds w.h.p., is within the letter of
    their model, but it is a stronger use than theirs.
  - Under one election per round, Theorem C is **not proved**. Assigning probers one by one costs
    up to $\Delta$ rounds per Probe iteration and destroys the doubling.
  - **Fix.** Put the assumption into the statement of Theorem C: "in the model of
    [Molla2019Randomness], where one round admits any bounded number of communication sub-rounds;
    the algorithm uses $O(\Delta\log k)$ sub-rounds per round w.h.p." Add the one-election-per-round
    version to §7 as open.
  - Also, "the round count holds with probability 1" (§0, §4.2) should be phrased in terms of this
    convention. Molla–Moses themselves bound the sub-rounds only w.h.p.

### (6) Round 0: $k$ elections in one round

* **This is not the paper's usage.** Molla–Moses never run more than one election per node per
  round. $k$ elections means $\Theta(k\log k)$ sub-rounds w.h.p. This is "bounded", so it is inside
  the letter of the model, but no faithful reading of the model counts it as $O(1)$ rounds.
* **Cost under one election per round:** $k$ rounds. Theorem B for anonymous agents would degrade to
  $O(k)$, which is no better than Theorem C.
* **E3 for Theorem B: a cheap, rigorous fix.**
  - At round 0 all $k$ agents are together. Each agent draws a random string and broadcasts it. If
    any two strings coincide, every agent sees this and all redraw, doubling the length. After
    $O(\log\log k)$ attempts the strings are distinct, w.h.p. This is Las Vegas: distinctness is
    checked, never assumed.
  - The strings have $O(\log k)$ bits w.h.p., which fits in the $O(\log k)$ budget.
  - From then on the agents hold **guaranteed-distinct identifiers**, and the deterministic
    Theorem B applies verbatim. With E2, no further elections are needed anywhere: phase 1 uses the
    identifiers, and so does the ranking of $L$.
  - This puts the anonymous Theorem B on the same footing as Molla–Moses' Theorem 1: one
    communication step, bounded w.h.p.
  - **Fix.** Replace "Round 0 (rooted)" for anonymous agents with this, and remove the reliance on
    $k$ elections.

### (7) Literature

My searches:

* web searches (extended): "more agents than nodes"/"k > n" dispersion, "balanced dispersion",
  "k-dispersion", "dispersion with more robots than nodes";
* Semantic Scholar forward citations, listed in full:
  - Molla–Moses: 35 papers, up to 2026;
  - Sudo et al.: 25 papers;
  - Kshemkalyani et al. 2025: 13 papers;
  - Moses–Redlich: none indexed;
* titles screened and abstracts checked for the candidates: Location-Aware Dispersion (arXiv
  2602.05948, 2026, $k\le n$, coloured nodes); Optimal Dispersion of Silent Robots in a Ring
  (2408.05491, $k\le n$); Optimal Dispersion Under Asynchrony (2507.01298, $k\le n$); Asynchronous
  Dispersion with Optimal Time Complexity (ICPP 2026 brief announcement, $k\le n$); Dispersion on
  Time Varying Graphs (2025, dynamic); Balanced dispersion on time-varying dynamic graphs (Saxena et
  al., TCS 2026).

None treats static rooted dispersion with $k>n$ in $o(m)$ time. Saxena et al.'s static-graph content
is only a memory lower bound: Lemma 6.1, $\Omega(\log n)$ bits for deterministic *anonymous* agents
with $k\ge n+1$. It does not conflict with anything here.

**L1 (should be added to §2).** Moses–Redlich, §3 "Notes and Assumptions", say this:

> "pre-existing algorithms … can be easily converted into algorithms for $k \ge n$ when the value of
> $\lceil k/n\rceil$ is known to the robots: … they may assume that up to $\lceil k/n\rceil$ robots
> may settle at each node."

Applied to RootedOpt, this one-line remark plausibly gives an $O(n)$-type rooted algorithm for the
weak (not balanced) goal, **if $\lceil k/n\rceil$ is known**. It is not analysed there: Probe's
doubling with capacity $c$ is not checked. The report quotes the remark in its table but dismisses
the paper as "$O(m)$".

It should instead say that, with $\lceil k/n\rceil$ known, the bound is close to folklore. The
report's new content is:
1. no knowledge of $n$, $k$ or $\lceil k/n\rceil$, with termination;
2. the balanced output;
3. the analysis of RootedOpt for $k>n$;
4. the $\Omega(n)$ lower bound;
5. the $O(\Delta)$-bit anonymous $O(k)$.

Also add Pattanayak et al. (2507.01298) and the ICPP 2026 brief announcement to the table as $k\le n$
references; both are relevant to §7.1.

**Literature verdict.** The result is new as stated, with confidence about 85%, in agreement with the
report. Not accessed: Google Scholar (no API), and the full text of the ICPP 2026 brief announcement
(abstract only).

## Corrections, by location

| id | location | kind | fix |
|---|---|---|---|
| E1 | §4.3 Euler tour, bullet 1 (and §4.4 closing tour) | error | "any child port" becomes "the smallest child port"; state the closing-tour rule (non-final children in order, then the final pointer). |
| E2 | §4.3 Phase 2, bullet 2 | gap | Re-rank $L$, or drop round 0: $a_{\max}$ counts settles to learn $n$, and $L$ counts and ranks itself. |
| E3 | §0, §4.2 "Anonymous variant", §4.3 Round 0, Theorem C, §6 | model dependency | Theorem B: random identifiers with a distinctness check at round 0. Theorem C: state the many-elections-per-round convention in the theorem, and list the one-election version as open. Rephrase "with probability 1". |
| E4 | §4.2 last paragraph / §4.3 | gap | Say that Sudo's Appendix A slot structure runs throughout phase 1 and that phase 2 moves only in slot 1 (factor 3); the anonymous version keeps `next`. |
| E5 | §4.2 "Anonymous variant" | gap (small) | Spell out the matching test that replaces $\lvert U_0(w)\rvert<\ell$ without counting $\ell$. |
| E6 | §1 model, Lemma 1 step 2 | missing assumption | State that the graph is simple (Sudo et al.'s model); the helper-away argument uses it. |
| E7 | §4.4 Closing step 1 | minor | Treat $v=$ root explicitly. |
| E8 | Lemma 2 step 4 | typo | The sum runs over $j=1..n$. |
| L1 | §2 table, Moses–Redlich row; verdict | literature | Discuss the known-$\lceil k/n\rceil$ conversion remark and narrow the novelty claim; add 2507.01298 and the ICPP'26 brief announcement. |

None of these changes the headline: $\Theta(\min\{k,n\})$ worst-case rounds for rooted dispersion,
with $O(\Delta+\log k)$ bits for the upper bound (identifiers, or anonymous after E3). Theorem C holds
in the Molla–Moses model under the convention of E3.
