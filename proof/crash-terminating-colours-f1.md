# Crash-tolerant terminating ring exploration: the case $f=1$ (four robots, two colours, one crash)

> **Erratum (22 October 2026).** Theorem F of this report is **false**, and with it Lemma I's counting, Consequences I.1-I.2, Corollaries F.1 (items 2-3) and F.2, Remark F.3, the header's requirements (a)-(d) and §6 items 2-3. The faulty step is the "Counting" paragraph of §4.5 (and the last paragraph of the proof of Theorem F): the gap arc is asserted unvisited before T, but the two pairs sweep it on their way there. Four robots with two colours DO terminate with one crash: see `proof/crash-terminating-f1-two-colours.md` and its referee report. Lemma H, Theorem C and Proposition D of `proof/crash-terminating-colours.md` are not affected.

**Question** (the smallest open case of §5 of [Ooshita2024Crash], OPODIS 2024):

> With $f+3$ robots on a ring and up to $f$ crashes, how many colours are needed to achieve
> *terminating* exploration? For $f=1$: **can four robots with two colours terminate the
> exploration of a ring while tolerating one crash?** Equivalently, is the colour complexity
> $c_T(1)$ equal to $2$ or to $3$?

**Answer in short (honest status).** *The residue is not closed.* We do **not** settle whether
$c_T(1)=2$ or $c_T(1)=3$. What we do is (i) narrow the residue considerably, (ii) refute the
"obvious" table (the rules of Algorithm 2 of [Ooshita2022Ring]) on it, and (iii) derive a list of
*necessary conditions* that any successful table must satisfy. The main results are:

| Result | Statement |
|---|---|
| **Lemma H** (the residue must be *antiparallel*) | If the algorithm's table contains the two standard travelling rules, then the critical configuration of the residue cannot consist of two *parallel* G–W pairs: a parallel residue makes the fault-free line execution bounded, which already refutes the algorithm without any crash. So the only residue left is *antiparallel*: the two pairs travel in **opposite** directions. |
| **Lemma I** (the *late geometry*) | In the antiparallel residue, **every** choice of the crashed robot leaves the surviving pair travelling **away** from the two stationary objects (the leftover robot and the crashed robot). The pair therefore laps the ring, and at its **first** passage through the "region" it has covered everything **except the gap arc** of $\ge 31$ empty nodes. So the algorithm must *not* stop at the first passage. |
| **Lemma K** (the shape of the passage) | At the first passage of the surviving pair through the region, the *leader* of the pair sees $(\{W\},(G),X)$, $X\ne\varnothing$ — a "blocked-leader" view, to which rule (R1) does not apply — while the *trailer* still sees the free view and merges onto the leader. The pair is therefore stopped at the region, in a *tower* (two robots on one node), unless the table has rules for those two kinds of view. |
| **Theorem F** (the standard table fails) | If the table contains the standard travelling rules, matches **no blocked-leader view** and matches **no tower view**, then the adversary wins with one crash: the surviving pair is trapped at the region, and the $\ge 31$ nodes of the gap arc are **never visited**. In particular Algorithm 2 of [Ooshita2022Ring] does **not** solve the $f=1$ problem. |

Consequently a successful table must (a) handle *blocked-leader* views, (b) handle *towers* (two
robots on one node), (c) let a G–W pair escape a collision with a stationary robot, and (d)
distinguish the first passage of the pair through the region from the second. We prove (a)–(d)
are necessary and we do not prove they are sufficient; we do not know whether a table satisfying
them exists.

Everything below is a mathematical argument; no search is used as a proof.

---

## 1. The model

We use the model of `proof/crash-terminating.md`, `proof/crash-terminating-colours.md` and
`proof/crash-colours.md` (all by the same author), which follows [Ooshita2024Crash] §2 and
[Ooshita2022Ring] §2. It is restated here so that the report is self-contained.

- **Environment.** An anonymous, unoriented ring $G=(V,E)$ with $n$ nodes. Robots cannot recognise
  a direction ("clockwise"), have no identifiers, and do not know $n$.
- **Robots.** $k$ identical robots, each with a light showing one of $\kappa$ colours; the light is
  the robots' only memory. Visibility $\varphi$: a robot sees the multiset of colours on every
  node within distance $\varphi$, together with its own colour. We treat $\varphi=1$ and allow
  strong multiplicity detection (nothing below needs it).
- **Cycle.** Look–Compute–Move. A robot's *view* is the triple
  $(\text{colour of the node on one side},\ \text{colour of its own node},\ \text{colour of the node
  on the other side})$; because the ring is unoriented the robot cannot tell which of its two
  views is "forward". The algorithm is a deterministic table indexed by views up to reflection: a
  rule with guard $(\varnothing,(X),Y)$ prescribes a new colour and a movement, and the movement
  "$\leftarrow$" ("$\rightarrow$") means *towards the $M_{-1}$ ($M_1$) column of the guard*.
  This is the convention of [Ooshita2022Ring]. Consequently **a robot whose actual view is the
  mirror of a guard obeys the mirrored movement**: if the view is $(Y,(X),\varnothing)$, the
  mirrored guard is $(\varnothing,(X),Y)$ and "$\leftarrow$" (towards the guard's $M_{-1}$ column,
  i.e. the empty column) means "towards the empty side of the *actual* view". This
  *reflection consistency* is used throughout.
- **Guards and towers.** Following [Ooshita2022Ring] §2.4, the middle column of a guard lists
  **all** the colours on the robot's own node, with the robot's own colour in parentheses; the two
  outer columns list the exact multisets on the neighbouring nodes. Thus a guard
  $(\varnothing,(G),W)$ matches only a robot that is **alone** on its node. (The example rule
  `Rex` of [Ooshita2022Ring] §2.4 has a middle column $(W)$ on a node holding $\{G,W\}$, i.e. the
  guard is $\varnothing,(G)(W),G$; this is the reading under which the terminal configuration of
  Fig. 2(g) of that paper is indeed terminal, as the paper claims.)
- **Scheduler.** FSYNC: at every instant all robots execute one full cycle. A robot whose two
  views coincide (a *symmetric* view) cannot determine a direction, and the **adversary chooses
  that direction** (independently for each robot, at each step; see [Ooshita2024Crash] §2.1). An
  FSYNC execution is also a legal SSYNC and ASYNC execution, so FSYNC impossibilities transfer.
- **Crashes.** At most $f$ robots crash, at any time (a crash may happen between two consecutive
  phases). A crashed robot never moves nor changes its colour again, remains visible, and looks
  exactly like a correct robot of the same colour. In particular a crashed robot is a *landmark
  that blocks and misleads*.
- **Initial configuration.** The algorithm chooses a fixed finite pattern $P$ (positions and
  colours); the algorithm must work on every ring with $n\ge n_0$ for some $n_0$ that the
  algorithm does not know.
- **Terminating exploration.** Every node is visited, and from some time on no correct robot moves
  or changes colour.
- **Adversary.** We build one execution in which the algorithm fails: either some node is never
  visited, or the robots never stop. In our executions the crash happens at a single instant $T$
  that depends only on the algorithm and $P$ (not on $n$), except in the discussion of §4.5 where
  we note explicitly that the crash time is otherwise free.

### 1.1 Notation for this report

We write the ring as $\mathbb Z/n\mathbb Z$ when we count, and as an infinite line $\mathbb Z$ when
we use the *line execution* of the proof of Theorem C of `proof/crash-terminating-colours.md`.
On the line we write $p_1<p_2<p_3<p_4$ for the positions of the four robots, and we call
$(c_1,c_2,c_3,c_4)$ their colours, with $c_i\in\{G,W\}$.

A **G–W pair** is two adjacent robots of different colours. By Lemma E of
`proof/crash-terminating-colours.md` (restated in §3.3) a G–W pair whose two robots have the
*free* views translates rigidly, and its direction is fixed by the *chirality* of the pair:

$$\begin{array}{c|c|c}
\text{configuration} & \text{views of the two robots} & \text{translation}\\ \hline
(G \text{ at } q,\; W \text{ at } q+1) & (\varnothing,(G),W)\ \text{ and }(G,(W),\varnothing) & \text{one step towards } q-1\\
(W \text{ at } q,\; G \text{ at } q+1) & (\varnothing,(W),G)\ \text{ and }(W,(G),\varnothing) & \text{one step towards } q+2
\end{array}$$

So the chirality $(G,W)$ (in that order along the line) gives the direction "$-1$" and the
chirality $(W,G)$ gives the direction "$+1$".

---

## 2. The literature

Sources read locally with `pdftotext`: `Ooshita2022Ring.pdf` (Ooshita–Tixeuil, Inf. Comput. 2022;
the arXiv version of 2018), `Ooshita2024Crash.pdf` (Ooshita et al., OPODIS 2024),
`Ooshita2025Colors.pdf` (Ooshita et al., CANDAR-W 2025). Quotations below are verbatim.

### 2.1 What the three papers say

**[Ooshita2022Ring]** (fault-free rings, $\varphi=1$, FSYNC):

> Theorem 3. In case of $\varphi=1$ and $k=2$, Algorithm 1 solves perpetual exploration from initial
> configurations $GW$ and $WG$ for $n\ge2$ in the FSYNC model.

Algorithm 1 is the two-colour G–W pair; its two rules are exactly the "standard travelling rules"
(R1), (R2) used below:

```
0GW : ∅ (G) W :: G, ←        0WG : ∅ (W) G :: W, →
```

> Theorem 8. In case of $\varphi=1$ and $k=2$, no algorithm solves terminating exploration in the
> FSYNC model. This holds even if robots can use an infinite number of colors.

> Theorem 9. In case of $\varphi=1$ and $k=3$, Algorithm 2 solves terminating exploration from
> initial configurations $WWW$, $GWW$, $WWG$, and $GWG$ for $n\ge3$ in the FSYNC model.

Algorithm 2 (three robots, terminating) is the five rules

```
0GW : ∅ (G) W :: G, ←        0WW : ∅ (W) W :: G, ⊥
0WG : ∅ (W) G :: W, →        GWW : G (W) W :: W, ←
                             GWG : G (W) G :: W, ← ∨ →
```

The mechanism of Algorithm 2, read off Fig. 2 of the paper (we re-derived it and checked it
against the figure, rendered from the PDF), is the following, and it is the template we use in
§4. The three robots start as $W,W,W$ at three consecutive nodes; the two outer ones turn $G$
(rule `0WW`), giving $G,W,G$; the middle $W$ has the symmetric view $(G,(W),G)$ and moves to
either side (rule `GWG`), so that a G–W pair and a lone $G$ are formed. The G–W pair then travels
rigidly (rules `0GW`, `0WG`) all the way around the ring, while the lone $G$ stays put (no rule
matches its view $(\varnothing,(G),\varnothing)$). After a full lap the pair reaches the lone $G$
**from the other side**: the configuration is $G_{\text{landmark}},G_{\text{pair}},W_{\text{pair}}$
on three consecutive nodes. Then the pair's $W$ moves onto its own $G$ (rule `0WG`, because its
view is $(G,(W),\varnothing)$), and in the next round the $W$ of the resulting tower moves onto the
landmark ($G_{\text{landmark}},W_{\text{pair}}$), at which point no robot is enabled: the tower's
$W$ sees $(\varnothing,\{G,W\},\{G\})$, which matches no guard, because a guard's middle column
lists the *whole* content of the node (§1).

**The two ingredients of the terminating mechanism are therefore: (i) a rigidly travelling G–W
pair, and (ii) a stationary landmark of colour $G$ that the pair meets *from the far side*
exactly once per lap.** Ingredient (ii) is what makes the algorithm *terminating* rather than
perpetual, and it is exactly what a crash can destroy.

> Theorem 11. In case of $\varphi=1$, $k=3$, and $\kappa=2$, no universal algorithm exists with
> respect to terminating exploration in the FSYNC model.

Its proof is instructive: any algorithm that solves terminating exploration with three robots and
two colours must contain a *pairing rule* `0WGX : ∅(W)G :: X, →` (a $W$ that moves **towards** a
$G$) or `0GWX : ∅(G)W :: X, →` (a $G$ that moves **towards** a $W$), and such a rule is
*dangerous*: from the configuration $W\,G\,W$ both $W$'s move towards the $G$ simultaneously, the
two $W$'s form a tower, the three robots then behave like two robots, and by the argument of
Theorem 8 they cannot terminate.

**[Ooshita2024Crash]** (crashes, rings, FSYNC):

> Theorem 2. If the number of robots is smaller than $f+2$, the robots cannot achieve perpetual
> exploration regardless of the number of colors when at most $f$ robots crash.

Its Algorithm 1 solves perpetual exploration with $f+2$ robots and $3f+2$ colours (forward colours
$F_0..F_f$, backward colours $B_0..B_f$, spare colours $S_1..S_f$; a crashed forward or backward
robot is replaced by a robot of the next index, which is why each role needs its own colour).

Its §5 contains the question we attack:

> What is the minimum number of robots and colors to achieve terminating exploration? It is easy
> to observe that one additional robot with one additional color is sufficient to realize terminating
> exploration. The special robot just stops as a landmark, and other robots execute perpetual
> exploration from the landmark. Then, when the robots come back to the landmark from the opposite
> direction, they stop moving. The question is whether such an additional robot and/or an
> additional color is necessary for any $f$?

**[Ooshita2025Colors]** (crashes, rings, FSYNC, *perpetual* only): it gives the trade-offs
$(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ and lists as open: "What is the minimum number of
robots required for a given number of colors, and what is the minimum number of colors required for
a given number of robots?" Nothing in it concerns termination.

### 2.2 What our own reports already contain

| Fact | Where |
|---|---|
| $f+2$ robots cannot do crash-tolerant **terminating** exploration (any colours, any $\varphi$, any scheduler) | `proof/crash-terminating.md`, Theorem A |
| $f+3$ robots with **one** colour cannot do crash-tolerant terminating exploration ($\varphi=1$, FSYNC) | `proof/crash-terminating.md`, Theorem B |
| the depth lemma for two robots of one colour in an empty arc | `proof/crash-colours.md` (Lemma D of `proof/crash-terminating-colours.md`) |
| $c_T(f)\ge \lfloor (f+2)/2\rfloor+1$; for $f\ge2$ two colours do not suffice with $f+3$ robots | `proof/crash-terminating-colours.md`, Theorem C |
| the residue for $f=1$: two adjacent G–W pairs separated by a long gap | `proof/crash-terminating-colours.md`, Proposition D |

The referee report `proof/crash-terminating-review.md` verified Theorems A and B (verdicts
"VERIFIED"), verified the soundness of the depth-lemma abstraction, and confirmed the caveat that
the "easy" upper bound of [Ooshita2024Crash] §5 (landmark + perpetual group) can stop early
because the walking direction of Algorithm 1 is not preserved under crashes. We rely on nothing
that the referee found to be wrong.

### 2.3 Our own literature check (October 2026, this session)

- **OpenAlex.** All works of F. Ooshita published in 2024–2026 were listed. The ones on rings and
  luminous robots are: *Stand-Up Indulgent Gathering on Lines* (AINA 2024), *Crash-tolerant
  perpetual exploration of myopic luminous robots with fewer colors on rings* (CANDAR-W 2025,
  0 citations), *Uniform Deployment of Myopic Luminous Robots in Rings* (SIROCCO 2026), plus
  *Gathering on Rings for Myopic Asynchronous Robots with Lights* (2025) and self-stabilisation
  papers. **None of them concerns terminating exploration with crashes.**
- **Forward citations.** The OPODIS 2024 paper (DOI `10.4230/LIPIcs.OPODIS.2024.12`) has
  **0** recorded citations in OpenAlex (Semantic Scholar's own page reports "Cited by 1", the
  CANDAR-W paper). The CANDAR-W 2025 paper has 0.
- **arXiv API.** The queries `all:"terminating exploration" AND all:"crash"`,
  `all:"crash-tolerant" AND all:"exploration" AND all:"ring"` and
  `all:"luminous robots" AND all:"crash"` return 0, 0 and 1 hit respectively, the single hit being
  an unrelated gathering paper. `all:"exploration" AND all:"ring" AND all:"myopic"` returns only
  [Ooshita2022Ring] and the oblivious Datta et al. paper.
- **Web search.** "crash-tolerant terminating exploration luminous robots ring colours 2025 2026"
  returns only the two Ooshita et al. crash papers and unrelated work; so does the query on
  Ooshita's open problems about terminating exploration.
- **Could not access:** DBLP (bot check by Anubis), the Semantic Scholar API (HTTP 429), Google
  Scholar (not queried directly), Springer pages (login redirect). So a very late-2025/2026
  proceedings paper could be missing.
- **Verdict (confidence $\approx 85\%$).** We found nothing that answers the colour question for
  *terminating* exploration with crashes, and in particular nothing about the case
  $f=1$, $\kappa=2$. The results below appear to be new.

---

## 3. Method: the adversary's toolkit

We reuse the tools of `proof/crash-terminating-colours.md` (§3 of that report) and add four new
observations. All of them are elementary; only the depth lemma (Lemma D) is non-trivial, and we
do not re-prove it, we only use it as it was used there.

### 3.1 Lemma C (a lone robot can be confined) — restated

> **Lemma C.** Let $r$ be a correct robot at node $p$, let $K$ be a set of crashed robots, and let
> $H=[\min(K\cup\{p\}),\max(K\cup\{p\})]$, $R=H$ widened by $\varphi+1$ on each side. Suppose that
> from now on no robot other than $r$ and those in $K$ ever comes within distance $\varphi$ of a
> node of $R$. Then there is an adversary rule for $r$'s symmetric moves under which $r$ stays in
> $R$ forever.

With $\varphi=1$ and $K$ consisting of one robot adjacent to $r$, the region $R$ has **five**
nodes: the two occupied ones and three more. We use this in §4.4.

### 3.2 Lemma D (the depth lemma) — restated

> **Lemma D (depth lemma).** Let $I$ be an arc of $\ge 9$ nodes of the ring. Suppose two correct
> robots $b,c$ **of the same colour** are outside $I$ at some time, and every other robot is
> outside $I$ at all times. Under the adversary rule "a correct robot with a symmetric view that
> decides to move is moved one step towards the nearer end of $I$", neither $b$ nor $c$ ever
> reaches **depth 5** in $I$.

It applies to *any* two robots of the same colour, whatever the colour, and it is the only place
where the number of colours enters the proof of Theorem C. In the present report it plays no
role (the residue has one robot of each colour on each side), and we mention it only to explain
why the residue is hard: the depth lemma says nothing about a G–W pair, which travels.

### 3.3 Lemma E (what can travel at all) — restated

> **Lemma E.**
> (i) *Two correct robots of the same colour never travel together.* If they are adjacent and
> isolated, their views are mirror images of one another; since the table is reflection-consistent
> they receive mirror-image movements, so in each round they either both stay, or they move towards
> each other and swap, or they move apart.
> (ii) *An adjacent differently-coloured pair ("G–W pair") travels rigidly* iff the table contains a
> rule making the $G$ move **away** from the $W$ (guard $(\varnothing,(G),W)$, movement
> "$\leftarrow$") and a rule making the $W$ move **towards** the $G$ (guard $(\varnothing,(W),G)$,
> movement "$\rightarrow$"). If instead the $G$ moves towards the $W$, the two swap; if the $W$
> moves away from the $G$, the pair splits.

We call these two rules the **standard travelling rules**:

$$\tag{R1}(\varnothing,(G),W)::G,\leftarrow \qquad (\text{R2})(\varnothing,(W),G)::W,\rightarrow .$$

They are the rules of Algorithm 1 of [Ooshita2022Ring] and they are contained in Algorithm 2 of
that paper.

**Remark 3.3 (the standard rules are (essentially) forced).** With $\kappa=2$ colours, the only
objects that can travel in an empty arc are (a) a lone robot — impossible, its view is symmetric
and the adversary controls it; (b) two robots of the same colour — impossible, Lemma E(i); and
(c) a G–W pair — possible **iff** the table contains (R1) and (R2). A third possibility, a chain
$G,W,G$, cannot travel rigidly under (R1),(R2): even if the rule for $(G,(W),G)$ were
deterministic and made the middle $W$ move towards the leading $G$, the trailing $G$ has the
free view $(W,(G),\varnothing)$, i.e. the mirror of $(\varnothing,(G),W)$, and (R1) makes it move
*away* from the $W$, i.e. in the direction opposite to the leading $G$; the chain therefore
tears apart. Hence: **if the table does not contain (R1) and (R2), nothing travels in an empty
arc and the algorithm cannot explore a large ring at all.** All the results below are therefore
stated under the (essentially forced) hypothesis that the table contains (R1) and (R2); §8 says
what happens without it.

### 3.4 Lemma F (two differently-coloured robots at distance $\ge2$ can be confined) — restated

> **Lemma F.** Let $b,c$ be two correct robots with $\operatorname{dist}(b,c)\ge2$, such that no
> other robot is within distance 1 of $b$ or of $c$, and suppose that no other robot ever comes
> within distance 1 of them. Then the adversary can keep $b$ inside a set of two consecutive nodes
> and $c$ inside another such set, the two sets at distance $\ge2$, so that neither travels.

### 3.5 Two new elementary observations

> **Observation 1 (a lone robot next to a crashed robot is confined).** Let $r$ be a correct robot
> at node $q$ and let $c$ be a crashed robot at $q+1$ (or $q-1$). Then, unless the table has a
> rule whose guard matches the view of $r$ *after* $r$ has left $q$, the adversary can confine $r$
> to the five nodes within distance 2 of $c$, i.e. $\{q-1,\dots,q+3\}$ if $c$ is at $q+1$.
>
> *Proof.* $r$'s view at $q$ is $(\varnothing,(c_r),\{c_c\})$ or its mirror, which is
> asymmetric, so the rule decides $r$'s move. Whatever it is, after one move $r$ is at distance
> $\ge2$ from $c$ (or on $c$'s node), hence from then on $r$ is either isolated (symmetric view:
> the adversary confines it, Lemma C with $K=\{c\}$, which bounds $\operatorname{dist}(r,c)$ by
> $\max(\operatorname{dist}(r_0,c),\varphi+1)=2$) or it stands on $c$'s node (in which case its
> view has a two-colour middle column, and it is confined unless the table says otherwise). ∎

> **Observation 2 (the "region" of the residue).** In the residue (§4.1) the crashed robot $c$ and
> the leftover robot $\ell$ are **adjacent**. Hence by Observation 1 and Lemma C the leftover is
> confined to the five nodes within distance 2 of the crashed robot, and the crashed robot never
> moves. The pair $\{c,\ell\}$ is therefore a *stationary obstacle* for the whole execution.

---

## 4. The residue, analysed

### 4.1 The residue configuration

We use the notation of the proof of Theorem C in `proof/crash-terminating-colours.md`. Let
$\mathcal A$ be an algorithm with $k=f+3=4$ robots, $\kappa=2$ colours and initial pattern $P$, and
let $E_\infty$ be the fault-free line execution of $\mathcal A$ from $P$ on $\mathbb Z$, with the
adversary resolving every symmetric move by a fixed rule (say "left"). Let $T$ be the first time
the diameter of the line configuration exceeds $(g-1)(k-1)=33$ with $g=12$. Step 2 of that proof
shows:

> **Fact S (unbounded diameter).** If $\mathcal A$ solves terminating exploration on all large
> rings, then the diameter of $E_\infty$ is unbounded; otherwise the fault-free line execution is
> $E_\infty\bmod N$ forever on every ring of size $N\ge D+\varphi+2$, and either it never freezes
> (no termination) or it freezes with a bounded visited set (a node is never visited).

At time $T$ the configuration of $E_\infty$ consists of four robots $p_1<p_2<p_3<p_4$ with
$p_4-p_1\ge34$. Proposition D of `proof/crash-terminating-colours.md` says:

> **Proposition D (the residue).** Unless the configuration at time $T$ has the shape
> $$|\mathcal L|=|\mathcal R|=2,\quad\text{and on each side the two robots are adjacent and have
> different colours},$$
> the algorithm fails on all large rings.

So the residue is exactly: **two adjacent G–W pairs separated by a long gap.** Writing
$p_2=p_1+1$ and $p_4=p_3+1$ and $c_i$ for the colour of the robot at $p_i$, we have

$$\tag{4.1}p_3-p_2\ge 32,\qquad c_1\ne c_2,\qquad c_3\ne c_4 .$$

(The inequality follows from $p_4-p_1=1+(p_3-p_2)+1\ge34$.) In particular the *gap arc*
$G=\bigl[p_2+1,\;p_3-1\bigr]$ contains **at least 31 empty nodes**.

We now analyse this configuration. The adversary crashes one robot and keeps the other three
correct; by Lemma D and Lemma F this is the only thing left to do (there is no same-coloured pair
to confine, and the two robots of a side are adjacent and differently coloured, so Lemma F does
not apply). The surviving configuration is always of the form

$$\tag{4.2}\underbrace{\text{a rigidly travelling G–W pair}}_{\text{the survivor}}\quad
\Big|\quad\underbrace{\text{a leftover robot }\ell\text{ and a crashed robot }c,\text{ adjacent}}_{\text{the region}} .$$

### 4.2 Lemma H: the residue must be antiparallel

> **Lemma H.** Assume the table contains (R1) and (R2). If the residue is *parallel*, i.e. both
> sides have the same chirality, then $\mathcal A$ does not solve terminating exploration on all
> large rings — **no crash is needed**.

*Proof.* Up to reflecting the whole line (which reverses the order of the colours inside each
pair) there are exactly two shapes of the residue:

$$\begin{array}{c|c|c}
&\text{left side }(p_1,p_2)&\text{right side }(p_3,p_4)\\ \hline
\text{parallel} &(G,W)&(G,W)\\
\text{antiparallel}&(G,W)&(W,G)
\end{array}$$

In the parallel case both pairs have chirality $(G,W)$, hence by §1.1 both translate one step
towards $q-1$ per round. Their mutual distance stays constant and they remain $\ge31$ nodes
apart, so their views stay the free ones $(\varnothing,(G),W)$ and $(G,(W),\varnothing)$ forever.
Consequently the whole four-robot configuration translates rigidly from time $T$ on, and the
diameter of $E_\infty$ is **constant** from time $T$ on. Since the diameter was $\le L+2T$ before
$T$, the diameter of $E_\infty$ is bounded, contradicting Fact S. ∎

(If the left side is $(W,G)$ and the right side $(G,W)$, the configuration is the mirror image of
the antiparallel case and the same conclusion holds with the roles of the sides exchanged.)

**Remark 4.2.** Lemma H is the first structural restriction on the residue: the previous report
listed "two adjacent G–W pairs separated by a long gap" without distinguishing the two shapes.
Note also that Lemma H is a *fault-free* impossibility, so a successful algorithm must have an
antiparallel residue at the critical time.

### 4.3 Lemma I: the late geometry, and the gap that is never covered

> **Lemma I.** In the antiparallel residue, for **every** choice of the crashed robot, the
> surviving pair travels **away** from the region $\{\ell,c\}$; it laps the ring and meets the
> region for the first time after it has covered every node of the ring **except the gap arc**
> $G=[p_2+1,p_3-1]$ (which has $\ge31$ nodes).

*Proof.* The left pair $(G,W)$ has chirality $(G,W)$ and therefore travels towards $q-1$, i.e.
**away** from the gap (the gap is on its right). The right pair $(W,G)$ has chirality $(W,G)$ and
travels towards $q+2$, i.e. also **away** from the gap. So whichever side survives, the surviving
pair travels away from the region (which is on the other side of the gap) and laps the ring.

Suppose the survivor is the right pair $(W \text{ at } p_3,\ G \text{ at } p_4)$, which travels in
the $+$ direction. Its swept arc is $p_3,p_4,p_5,\dots$ (mod $n$), i.e. everything except
$G=[p_2+1,p_3-1]$ and except $p_1,p_2$, which are occupied by $\ell$ and $c$ and hence visited
at the crash instant. The first time the pair reaches the region is when its leader (the $G$)
arrives at the node just below the region, i.e. after $n-(p_4-p_1)-1\ge n-34$ rounds — a nearly
complete lap. At that moment the gap arc $G$ has **not** been visited. The case "the survivor is
the left pair" is the mirror image. ∎

Two consequences, both used below.

> **Consequence I.1 (the algorithm must not stop at the first passage).** Any correct algorithm
> must survive the first passage of the pair through the region **without stopping** (otherwise
> the $\ge31$ nodes of $G$ are never visited), and must stop at some later passage, by which time
> the pair has covered $G$ as well.

> **Consequence I.2 (the pair must survive the first passage).** At the first passage the pair's
> leader arrives *adjacent* to one of the two objects of the region and is therefore **blocked**:
> its view is not $(\varnothing,(G),W)$, so (R1) does not apply and the leader stops. The pair's
> trailer, whose view is $(\varnothing,(W),G)$ or its mirror, still moves towards the leader by
> (R2), so the two robots form a **tower** on the leader's node. Whether the pair survives this
> is entirely up to the table: the tower's robots see a view whose middle column contains two
> colours, and no standard rule matches such a view.

### 4.4 Lemma K: the shape of the passage

In the antiparallel residue the surviving pair travels away from the region and meets it after a
nearly complete lap (Lemma I). Let the survivor be the right pair
$(W \text{ at } p_3,\ G \text{ at } p_4)$, travelling in the $+$ direction. Its **leader** is the
$G$ (it is ahead in the direction of travel) and its **trailer** is the $W$ (right behind it).

> **Lemma K (the shape of the passage).** Suppose the pair travels rigidly, and let $x$ be the
> node occupied by the leader. If the node ahead of the leader (in the direction of travel) is
> occupied by a robot other than the trailer, then:
> 1. the leader's view is $(\{W\},(G),X)$ with $X\ne\varnothing$ — it sees its own trailer
>    behind it and the obstacle ahead. This is **not** the free view $(\varnothing,(G),W)$ of
>    rule (R1), so (R1) does not apply: unless the table contains a rule for such a
>    *blocked-leader* view, the leader is **blocked**;
> 2. the trailer's view is the free view $(\varnothing,(W),G)$ — the node behind it is empty,
>    because the pair has swept it and the only other robots are ahead of the pair — so rule
>    (R2) applies and the trailer moves **onto** the leader, forming a **tower** $\{G,W\}$;
> 3. the two robots of the pair now stand on a common node, so both of them see *tower views*,
>    i.e. views whose middle column contains two colours; no rule of a table that does not handle
>    towers matches them.
>
> Consequently: **if the table matches no blocked-leader view and no tower view, the pair is
> permanently trapped as soon as it meets any obstacle** — in particular when it reaches the
> region.

*Proof.* (1) The leader occupies $x$; its $M_{-1}$ neighbour holds the trailer $W$ and its
$M_{+1}$ neighbour holds the obstacle, which is not the trailer (the trailer is behind), so the
view is $(\{W\},(G),X)$ with $X\ne\varnothing$. The free view $(\varnothing,(G),W)$ would
require the $M_{-1}$ neighbour to be empty, which it is not.
(2) The trailer occupies $x-1$; its $M_{-1}$ neighbour $x-2$ is empty (the pair has swept it) and
its $M_{+1}$ neighbour $x$ holds the leader $G$; so the view is exactly $(\varnothing,(W),G)$,
rule (R2) applies, and the trailer moves onto $x$. (3) Immediate. ∎

Note that (1) holds **whatever the leftover robot does**: the leftover stays within distance 2 of
the crashed robot (Observation 1 and Lemma C), so it never gets more than two nodes away from
the region; and if the pair meets the leftover *before* the region, the very same argument
applies with the leftover in place of the region. So the pair is stopped at the first obstacle it
meets, whichever of the two it is.

### 4.5 The trap: with the standard rules and nothing else, the pair is lost

We now exhibit a *single* crash choice for which the whole analysis is determined, and count the
nodes that are never visited.

**The crash choice.** In the antiparallel residue, with the left side $(G \text{ at } p_1,\ W
\text{ at } p_2)$ and the right side $(W \text{ at } p_3,\ G \text{ at } p_4)$, the adversary
**crashes the robot at $p_1$** (the outer robot of the left side). Then:

- the crashed robot $c$ is the $G$ at $p_1$, and it never moves again;
- the leftover robot $\ell$ is the $W$ at $p_2$; its view is $(\{G\},(W),\varnothing)$, the mirror
  of $(\varnothing,(W),G)$, so rule (R2) applies and $\ell$ moves **onto** $c$'s node $p_1$,
  forming the tower $\{G,W\}$ at $p_1$. Its new view is $(\varnothing,\{G,W\},\varnothing)$ — a
  *tower view* — so, if the table has no rule for tower views, $\ell$ stays at $p_1$ forever;
- the survivor is the right pair $(W \text{ at } p_3,\ G \text{ at } p_4)$, which travels in the
  $+$ direction, away from the region.

**The passage.** The pair laps the ring and arrives at the region with its leader at $p_0$ and
its trailer at $p_{-1}$. The leader's view is $(\{W\},(G),\{G,W\})$ — a blocked-leader view — so
it is blocked; the trailer's view is $(\varnothing,(W),G)$, so (R2) makes it merge onto the leader,
and the pair is now a tower $\{G,W\}$ at $p_0$ whose two robots see tower views. If the table
matches neither kind of view, **the entire configuration is frozen**: the tower at $p_0$, the
tower $\{G,W\}$ at $p_1$, and nothing else moves.

**Counting.** The pair swept the arc from $p_3$ in the $+$ direction up to $p_0$; the region
occupies $p_1$ and $p_2$, both of which were visited at the crash instant (the leftover was at
$p_2$). The **gap arc** $G=[p_2+1,p_3-1]$, which has $\ge31$ nodes, was never visited by anybody:
the pair swept the other way round, the crashed robot does not move, and the leftover is frozen
at $p_1$. Hence **at least 31 nodes of the ring are never visited.**

---

## 5. The main result

Throughout, a *view* is written $(L,(X)S,R)$ where $L,R$ are the exact multisets on the two
neighbouring nodes and $(X)S$ is the content of the robot's own node, with the robot's own
colour $X$ in parentheses (so $S$ lists the *other* robots sharing the node). A guard matches a
view iff the three columns agree (§1).

We call a view of the form $(\{W\},(G),X)$ or $(X,(G),\{W\})$ with $X\ne\varnothing$ a
**blocked-leader view** (the leader of a G–W pair sees its trailer on one side and an obstacle on
the other), and a view whose middle column contains two colours a **tower view**.

> **Theorem F (the standard table fails; a two-colour solution needs tower-handling rules).**
> Let $\mathcal A$ be an algorithm with $k=4$ robots and $\kappa=2$ colours, started from a fixed
> pattern $P$, which is supposed to solve crash-tolerant **terminating** exploration under FSYNC
> with $\varphi=1$ on every ring with $n\ge n_0$. Suppose:
> 1. the table of $\mathcal A$ contains the standard travelling rules (R1) and (R2);
> 2. the table of $\mathcal A$ matches **no blocked-leader view**; and
> 3. the table of $\mathcal A$ matches **no tower view** (equivalently: every guard of the table
>    has a middle column containing a single colour).
>
> Then there is $N_0$ such that on every ring with $n\ge N_0$ at least 31 nodes are never
> visited. The bad execution has its single crash at the instant $T$ determined by
> $(\mathcal A,P)$, which does not depend on $n$. The same holds under SSYNC and ASYNC.

*Proof.* We use the reduction of `proof/crash-terminating-colours.md` (§4.1, Steps 1–3) verbatim:
on a ring of size $N\ge N_0:=L+2T+2g+2\varphi$ the fault-free execution coincides with
$E_\infty\bmod N$ up to time $T$, and at time $T$ the configuration is the residue.

If the residue is parallel, Lemma H already refutes $\mathcal A$ (with no crash at all). So we may
assume the residue is antiparallel, and, up to reflection, the configuration at time $T$ is

$$G \text{ at } p_1,\quad W \text{ at } p_2,\qquad W \text{ at } p_3,\quad G \text{ at } p_4,
\qquad p_3-p_2\ge 32 .$$

The adversary crashes the robot at $p_1$ and keeps the other three correct. By §4.5 the
configuration freezes after the pair has made one lap and been trapped at the region: the
leftover $\ell$ (the $W$ at $p_2$) moves onto the crashed robot's node $p_1$ and is frozen there
(rule (R2) moves it there; its new view is a tower view, which assumption 3 leaves unmatched);
the surviving pair $(W \text{ at } p_3,\ G \text{ at } p_4)$ travels in the $+$ direction, laps
the ring, is blocked at the region by assumption 2 (its leader's view is a blocked-leader view),
and its trailer merges onto it by (R2), after which both robots of the pair see tower views and
are frozen by assumption 3.

The nodes visited are therefore: the arc swept by the pair, which is everything from $p_3$ in the
$+$ direction up to $p_0$; the two nodes $p_1,p_2$ of the region; and the nodes visited before
time $T$. The gap arc $G=[p_2+1,p_3-1]$, which has $\ge31$ nodes, is in none of these: the pair
swept the other way round, the crashed robot never moves, and the leftover is frozen at $p_1$.
So at least 31 nodes are never visited and exploration fails. ∎

> **Corollary F.1 (necessary conditions on a successful table).** If $\mathcal A$ solves
> crash-tolerant terminating exploration with four robots and two colours, then its table
> 1. contains (R1) and (R2) (Remark 3.3);
> 2. matches at least one **blocked-leader view** — otherwise the surviving pair is trapped at
>    the region by Theorem F;
> 3. matches at least one **tower view**, i.e. has a guard whose middle column contains two
>    colours — otherwise the pair that merges at the region is frozen there by Theorem F.
>
> In particular the table must be able to (a) let a G–W pair **escape** a collision with a
> stationary robot, and (b) handle the configuration in which two robots stand on the same node.
> None of the tables of [Ooshita2022Ring] does.

> **Corollary F.2 (Algorithm 2 of [Ooshita2022Ring] does not extend to one crash).** The
> three-robot terminating algorithm of [Ooshita2022Ring] contains (R1) and (R2), and, reading its
> guards strictly as in §1, it contains **no** blocked-leader view and **no** tower view (its
> guards are $(\varnothing,(G),W)$, $(\varnothing,(W),G)$, $(\varnothing,(W),W)$, $(G,(W),W)$,
> $(G,(W),G)$ and their mirrors, none of which has a two-colour middle column; and the only
> guards with $G$ as the robot's own colour are $(\varnothing,(G),W)$ and $(W,(G),\varnothing)$,
> neither of which is a blocked-leader view, since the obstacle side of a blocked-leader view must
> be non-empty). Hence **four robots running Algorithm 2 do not tolerate one
> crash**: the surviving pair is trapped at the region and at least 31 nodes of the ring are
> never visited.

> **Remark F.3 (what a two-colour solution would have to do).** Even for a table that satisfies
> Corollary F.1, the residue still demands more. By Consequence I.1 the algorithm must **not**
> stop at the first passage of the pair through the region (at that moment the gap arc is still
> unvisited), and must stop at a later passage, by which time the pair has covered the gap arc as
> well. But the pair always approaches the region **from the same side** (Lemma I), so the two
> passages present the same views, and the only way to tell them apart is a change in the state
> of the region between the passages. The crashed robot is frozen, so the change must come from
> the leftover robot, which therefore must leave its position (in the crash choice of §4.5 it is
> parked on top of the crashed robot, so it must be moved by a rule for a tower view). This is a
> third requirement, and we do not know whether it is compatible with the first two.

---

## 6. The answer to the survey's question for $f=1$

Let $c_T(f)$ be the minimum number of colours for crash-tolerant **terminating** exploration with
$f+3$ robots (FSYNC, $\varphi=1$), and $c_P(f)$ the same for **perpetual** exploration with $f+2$
robots.

| Item | Status (before this report) | Status now |
|---|---|---|
| Robot complexity, $f=1$ | $\ge4$ (Theorem A) | unchanged |
| $c_T(0)$ | $=2$ ([Ooshita2022Ring] Alg. 2) | unchanged |
| $c_T(1)$ | $\in[2,6]$: lower bound 2 (Theorem B), upper bound $3f+3=6$ is [Ooshita2024Crash]'s unproved claim | **$\in[2,6]$, still open**; the case $\kappa=2$ is now much better understood, see below |
| Is the *additional colour* necessary for $f=1$? | open | open; our Theorem F shows that the *obvious* candidate tables fail, which is evidence (not proof) that a third colour may be needed |
| $c_T(f)$ for $f\ge2$ | $\ge\lfloor (f+2)/2\rfloor+1$ (Theorem C) | unchanged |

**So the answer to "is $c_T(1)=2$ or $3$?" is: not known.** What this report adds is a sharper
description of *what a two-colour solution would have to look like*:

1. At the critical time the four robots must form **two antiparallel G–W pairs** separated by a gap
   of at least 32 nodes (Lemma H rules out the parallel shape outright).
2. Whichever robot crashes, the surviving pair must travel **away** from the region and lap the
   ring; the algorithm must let it **escape** the collision with the region at the first passage
   (Consequence I.2), and must **not stop** at that passage (at least 31 nodes of the gap arc are
   still unvisited then).
3. The table must contain rules for **blocked-leader views** and for **towers** (two robots on one
   node) (Corollary F.1), which the published tables do not contain, and it must let the
   algorithm **distinguish the first passage** of the pair through the region from the second
   (Remark F.3).

We do **not** claim that these conditions are contradictory, and we do **not** exhibit a table
satisfying them. In particular we cannot rule out that a clever two-colour table exists.

---

## 7. Computer checks

None were needed for the mathematics: everything above is a hand analysis of views and of the
geometry of the residue. We did use a one-line script to check the *arithmetic* of the hand
derivation (the thresholds $33$, $34$, the gap $\ge32$, and the count of $31$ empty nodes in the
gap arc); the script computed only these four integers and simulated nothing. CPU time: under one
second, single core. No search, brute force or enumeration was used, and no output of a program is
a step of any proof.

---

## 8. Caveats and confidence

- **The hypothesis (R1),(R2) is nearly forced, but not literally part of the model.** Remark 3.3
  argues that without (R1),(R2) nothing travels in an empty arc, so the algorithm cannot explore.
  The argument is a sketch: it covers the lone robot, the same-colour pair and the G–W pair, and
  it observes that a chain $G,W,G$ cannot travel rigidly under (R1),(R2) because the trailing $G$
  moves away from the $W$. A complete treatment would enumerate the actions on the two free views
  ($\{G,\text{away from }W\}\times\{W,\text{towards }G\}$: four combinations) and check each of them
  against all group shapes that can occur in an empty arc; this is a finite but tedious case
  analysis that we did not carry out. Theorem F is stated under the hypothesis, so it is
  unconditional *given* the hypothesis, and the hypothesis is what any sensible table would have.
- **Model restrictions.** Everything is FSYNC and $\varphi=1$, with a fixed initial pattern $P$
  and with strong multiplicity detection (not used; the argument is unchanged with weak or no
  multiplicity detection, since all the relevant views have a single colour on each side except
  the tower views, which are precisely the ones we *require* the algorithm to distinguish).
  FSYNC impossibilities transfer to SSYNC and ASYNC because an FSYNC execution is a legal
  execution of those schedulers.
- **Guard conventions.** Our reading of the guards follows [Ooshita2022Ring] §2.4: the middle
  column lists the whole content of the node. Under the *other* reading (the middle column lists
  only the robot's own colour), the terminal configuration of Fig. 2(g) of [Ooshita2022Ring]
  would not be terminal, contradicting the paper; so our reading is the correct one. This matters
  only for the tower views.
- **Termination convention.** Our bad executions leave nodes unvisited, so the result does not
  depend on how termination is defined for crashed robots, nor on whether "no robot is enabled" or
  "no correct robot moves" is used.
- **Novelty.** Confidence that neither Theorem F nor the structural conclusions appear in the
  literature: $\approx85\%$; the search of §2.3 is thorough but has the access gaps listed there.
- **Confidence in the mathematics.** High (≈90%) for Lemmas H, I, K and for Theorem F *given its
  hypothesis*: they are short, and each step is a direct computation of views, which we checked
  twice (once in the "parallel/antiparallel" coordinate system of §4.2 and once by re-deriving the
  f=0 merge of [Ooshita2022Ring] from the rendered figure of that paper). Medium (≈75%) for
  Remark F.3 (the claim that the two passages are indistinguishable unless the leftover changes
  state), because it depends on the confinement analysis of Observation 1, and on the assumption
  that the leftover's behaviour is fully determined by the table.

---

## 9. What remains open, and what would close it

1. **The residue itself (the open question).** We have reduced the case $f=1$, $\kappa=2$ to the
   following concrete question about a two-colour table with (R1),(R2):
   > *Does there exist a table that (i) lets a G–W pair escape a collision with a stationary
   > robot, (ii) keeps the pair distinguishable at the first and second passage of the region,
   > and (iii) makes the whole execution terminate on every large ring?*
   A table with these properties, together with a proof, would give $c_T(1)=2$; a proof that no
   such table exists would give $c_T(1)\ge3$. **We have done neither.**
2. **A cheap way to make progress.** The obstruction is now entirely local: two *kinds* of view
   (blocked-leader views and tower views), and one geometric question (can the pair escape the
   collision, and can the algorithm tell the first passage from the second?). A hand analysis of
   the possible rules for those two kinds of view, together with the four crash choices at the
   critical time, is finite; it is the same kind of analysis as the proof of Theorem 11 of
   [Ooshita2022Ring] (which uses exactly one "dangerous" rule). We expect a correct solution to
   require a table-level case analysis of this kind, which is what we did not have the room to do
   here.
3. **The general $f$.** Theorem C of `proof/crash-terminating-colours.md` gives
   $c_T(f)\ge\lfloor (f+2)/2\rfloor+1$ and shows that two colours fail for every $f\ge2$; the
   matching upper bound is [Ooshita2024Crash]'s unproved $3f+3$. The colour complexity for
   $f\ge1$ remains wide open, and the "is an additional colour necessary?" question of
   [Ooshita2024Crash] §5 is still open for every $f\ge1$.
4. **The perpetual counterpart.** Whether $f+2$ robots with **two** colours can explore a ring
   perpetually despite $f$ crashes is open (`proof/crash-colours.md`). If the answer is "no", the
   terminating problem needs strictly more colours than the perpetual one for every $f\ge1$,
   which would answer [Ooshita2024Crash] §5 affirmatively; if it is "yes", the two-colour
   terminating algorithm for $f=1$ becomes even more likely to exist.
5. **Larger visibility.** Everything here is $\varphi=1$; for $\varphi\ge2$ the depth lemma and the
   residue analysis must be redone.
