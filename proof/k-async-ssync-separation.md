# Separating k-ASYNC from SSYNC for oblivious robots in the plane (open question of [Kirkpatrick2024Separating])

## 0. Status

**Answered yes, by contrived tasks, for error-free oblivious robots. The natural or
error-tolerant reading stays open.** Confidence: about 85% for Theorem 2 (under the amended (P4), reading R)
and about 90% for Theorem 2′, Theorem 4 and Remark 6. In its second round the referee accepted
Theorem 2 under R for rigid, $\delta$- and $\xi$-moves, and Theorem 2′ under R′. Confidence that no
published paper answers the question: about 80%.

### Corrections applied (referee report `proof/k-async-ssync-separation-review.md`)

1. **E1, Theorem 2 and the referee's Algorithm B.** The referee's "stop on the threshold"
   algorithm B moves $m$ to $\rho = 1/2$ and then lets the far end move. The referee reports that B
   solves EC under full ASYNC with rigid and $\delta$-moves. **For the text as originally written,
   the referee was right.**
   - The original formula, $\tau = \inf\{t : D(t) \ne D(0)\}$ with $D(\cdot)$ defined on
     configurations, literally means reading **R′**: every robot other than $D(C_0)$ must stay
     still while the *current* configuration designates $D(C_0)$. B satisfies R′.
   - (P4) is therefore **amended** to reading **R**, which matches the original proof prose
     ("before $D(C)$ has moved"). R is about the *robot* $\delta_0 = D(C_0)$: nobody else may move
     before that robot has moved. From an initial configuration with $\rho = 1/2$, B moves the far
     end and never moves $m$, which violates R (`search/k-async/p4_reading.py`).
   - Under the amended (P4), Theorem 2 holds for rigid, $\delta$- and $\xi$-moves; Lemma 3 holds
     at $\rho = 1/2$. The referee confirmed this in its second round
     (`search/k-async/review/p4_readings_review.py`).
   - Under reading R′ (the original text), the referee's verdict stands. B solves EC under ASYNC with rigid or $\delta$-moves,
     and the separation holds only for $\xi$-rigid moves with $\xi < 1$. This is the new
     **Theorem 2′**, with the referee's Lemma 3′ (excluding $\rho = 1/2$) and Step 1′ (the
     adversary stops $m$ short of the threshold).
   - Corollary 5, items 1 and 3, now state the motion model for each reading. With rigid moves, TF
     is an independent witness that needs neither reading. Under R′ with $\delta$-moves, no
     separator is known; this is listed as open.
   - Caveat 4 is rewritten. The confidence in Theorem 2 is lowered, because the separation is
     sensitive to a fine point of the task's definition.
6. **Second round (R1, R3, R4).**
   - R is now called an *amendment* of (P4), not a disambiguation.
   - The claims that R′ is "weaker" and that the two readings "differ only at $\rho = 1/2$" are
     withdrawn. **R and R′ are incomparable**, and the referee's two trajectories are given in §4.1.
     The §4.1 text after (P4), the §4.3 Remarks and Caveat 1 are fixed.
   - In §4.3′ the inference is reordered: Theorem 2 fails under R′ because B *satisfies* R′. A
     line now states that Theorem 1's algorithm satisfies both readings.
2. **E2.** The sentence "EC is preferable to TF" is withdrawn. The two separators need different
   motion models (Remark 6 now gives the picture), and a caveat says how fragile such contrived
   separators are.
3. **E4.** For the corrected TF argument for FSTA (Lemma 16 of Flocchini et al.), the scope is
   stated: TF $\notin$ 1-NestA is shown for OBLOT only. For FSTA the adversary activates $a$
   several times while $b$ is paused, which gives impossibility under ASYNC ($A_{LC}$) but not a
   1-NestA schedule. A sketch is in Remark 6.
4. **L1.** Kitamura, Sudo and Wada (arXiv 2512.22770) is added to the literature table: their
   DMSD adversary is a one-look (1-NestA) schedule, but DMSD has no progress clause, so it is not a
   valid separator as defined.
5. **Smaller points.**
   - Step 3.2 of Theorem 2: the other end's interval is now $[j, j+\tfrac1{16}]$, which ends before
     $m$ starts moving.
   - Step 2 now uses the intermediate value theorem.
   - Task definitions are cited as §3.4 of the journal version (§2.4 of the arXiv version).

What this report proves:
- **Theorem 2.** A task with three robots, *Exclusive Centring* (EC), is solvable under SSYNC
  (with rigid, $\delta$- or $\xi$-moves, no chirality, variable disorientation and limited
  visibility). With (P4) amended to reading R, it is unsolvable under 1-NestA, so also under
  $k$-NestA and $k$-ASYNC for every $k \ge 1$, with any of the three motion models and even with a
  common coordinate system. So $\mathcal{OBLOT}^{S} > \mathcal{OBLOT}^{k\text{-}A}$ for every $k$.
- **Theorem 2′.** Under the original literal reading R′ of (P4) (incomparable with R), the same separation holds for $\xi$-rigid
  moves with $\xi < 1$, the motion model of [Kirkpatrick2024Separating]. With rigid or
  $\delta$-moves, EC under R′ is solvable under ASYNC (the referee's algorithm B).
- **Theorem 4.** Monotone Line Convergence (MLCv; Flocchini, Santoro, Sudo and Wada, OPODIS 2023)
  is solvable under $k$-ASYNC for every fixed $k$. They proved it unsolvable under ASYNC. So MLCv
  separates bounded from unbounded asynchrony **for error-free robots**. The separation of
  [Kirkpatrick2024Separating] needs errors in perception.
- **Corollary 5.** $\mathcal{OBLOT}^{S} > \mathcal{OBLOT}^{k\text{-}A} > \mathcal{OBLOT}^{A}$ for every
  $k \ge 1$. Move-atomic ASYNC and $k$-ASYNC are incomparable.
- **Remark 6.** The published proof that Trapezoid Formation (TF) is unsolvable under ASYNC
  (Lemma 6 of Flocchini et al. 2023, and Lemma 16 for FSTA) has its geometry reversed: moving
  robot $a$ makes the angle $\alpha$ *larger*, not smaller. The statement survives with the roles
  of $a$ and $b$ swapped, and for oblivious robots the corrected argument shows that TF is
  unsolvable already under 1-NestA. With **rigid** moves, TF is therefore a second separator of
  SSYNC from $k$-ASYNC, independent of the (P4) question.

What stays open: a *natural* separator (EC and TF constrain *who* moves and *when*); a separator
for robots with errors in perception, which is the setting of [Kirkpatrick2024Separating]; the
hierarchy $k$-ASYNC against $(k+1)$-ASYNC; and the FSTA and FCOM models.

## 1. The model

**Source of the question.** The survey (`problems/convergence.json`, variant `limited-async`,
`open`) asks:

> "Is there a problem that separates k-ASYNC from SSYNC? [Kirkpatrick2024Separating]"

The question is item 1 of Section 8 (Summary and Conclusion) of Kirkpatrick, Kostitsyna, Navarra,
Prencipe and Santoro, *Distributed Computing* 37:279–308 (2024). The arXiv/PODC version has the
same wording:

> "1. Are there problems that serve to distinguish the power of robots operating in the k-Async
> and SSync scheduling environments?"

**Robots.** The model is $\mathcal{OBLOT}$:
- robots are points in $\mathbb{R}^2$;
- they are anonymous, identical and silent;
- they are oblivious, with no lights;
- they run Look–Compute–Move cycles.

In Look a robot takes an instantaneous snapshot, in its local coordinate system. This is all
other robots in the plane, or, in [Kirkpatrick2024Separating], the robots within a fixed
visibility range $V$, which may be unknown. The local coordinate systems need not agree in
origin, axes, unit or handedness, and may change from cycle to cycle (variable disorientation).

Moves come in three kinds:
- **rigid:** the robot reaches its destination;
- **$\delta$-non-rigid:** the scheduler may stop the robot, but only after it has moved at least
  $\delta > 0$ (unknown) or reached the destination;
- **$\xi$-rigid** ([Kirkpatrick2024Separating]): the robot covers at least a fraction $\xi$ of the
  way.

[Kirkpatrick2024Separating] also allows bounded errors in perception and motion. This report
assumes exact perception and exact motion, except where Section 6 says otherwise.

**Schedulers.** These are the definitions of [Kirkpatrick2024Separating], §3.3.1 of the journal
version.
- **SSYNC.** Time is divided into rounds. In each round a nonempty set of robots is activated,
  and they perform one whole cycle in perfect synchrony.
- **ASYNC.** Each robot is activated independently. Each Compute and Move phase lasts a finite,
  arbitrary time, and the scheduler controls the rate of motion. Others may Look while a robot is
  moving, and see it at an intermediate point.
- **$k$-NestA.** Any two activity intervals are disjoint or nested, and at most $k$ activity
  intervals of one robot are nested in a single activity interval of another.
- **$k$-ASYNC.** "As in Async, robots are activated independently and the duration of each
  activity interval is arbitrary (but finite). However, at most $k$ activations (i.e., the starts
  of the activation intervals) of one robot can occur within a single activity interval of
  another." Katreniak (SIROCCO 2011) introduced the model as "$k$-bounded asynchrony".
- **Fairness.** In every scheduler, every robot is activated infinitely often.
- **Discreteness.** Following Flocchini et al. 2023, §2.2, the relevant event times form a
  sequence $T_1 < T_2 < \dots$.

As sets of executions, SSYNC $\subseteq$ 1-NestA $\subseteq$ $k$-NestA $\subseteq$ $k$-ASYNC
$\subseteq$ ASYNC. (Embed SSYNC round $i$ as the common activity interval $[i, i+\tfrac12]$ of the
robots activated in it. Equal intervals are nested, and each contains one start of each other
robot.) So
$$\mathcal{OBLOT}^{S} \supseteq \mathcal{OBLOT}^{1\text{-}N} \supseteq \mathcal{OBLOT}^{k\text{-}N}
\supseteq \mathcal{OBLOT}^{k\text{-}A} \supseteq \mathcal{OBLOT}^{A},$$
where $\mathcal{M}^{K}$ is the set of tasks solvable in model $\mathcal M$ under scheduler $K$.

**Tasks.** A task is a temporal geometric predicate on the trajectories $r(t)$ of the robots,
over the valid initial configurations. This is the standard definition, used by
[Kirkpatrick2024Separating] (§3.4 of the journal version, §2.4 of arXiv v1) and Flocchini et al.
2023 (§2.3). Kirkpatrick et al. phrase it as a predicate that holds "from some point in time
onward", but their own Cohesive Convergence has a clause for all $t \ge 0$, so safety clauses are
admissible. An algorithm solves a task
under scheduler $K$ if every execution under $K$ from every valid initial configuration satisfies
the predicate.

**"Separate."** A task $P$ separates $K_1$ from $K_2$ if $P \in \mathcal{OBLOT}^{K_1} \setminus
\mathcal{OBLOT}^{K_2}$. The question asks for $K_1 =$ SSYNC and $K_2 = k$-ASYNC, for some, or
every, fixed $k$. Since 1-NestA is the smallest of the schedulers above SSYNC, a task in
$\mathcal{OBLOT}^S \setminus \mathcal{OBLOT}^{1\text{-}N}$ separates SSYNC from $k$-ASYNC for
**every** $k$ at once.

## 2. Literature

Sources searched:
- local copies of [Kirkpatrick2024Separating] (arXiv v1 and the open-access journal version), of
  Flocchini–Santoro–Sudo–Wada 2023 (arXiv and LIPIcs), of Buchin et al. 2022 and of
  Flocchini–Santoro–Wada 2019;
- Semantic Scholar forward citations of the PODC version, the journal version and Flocchini et al.
  2023: 33 citing papers up to 2026, all titles screened;
- full texts, grepped for "k-Async", "bounded asynchrony" and "Kirkpatrick", of the eleven citing
  arXiv papers on scheduler landscapes or limited visibility;
- WebSearch, extended mode, three queries.

| Paper | Model | Result | Answers the question? |
|---|---|---|---|
| Kirkpatrick, Kostitsyna, Navarra, Prencipe, Santoro, PODC 2021; *Distrib. Comput.* 37 (2024) | OBLOT, plane, limited unknown visibility, $\xi$-rigid moves, bounded errors | Cohesive Convergence is solvable under $k$-ASYNC for every $k$, and unsolvable under ASYNC (even NestA, with unbounded nesting) for error-tolerant "coherent" algorithms | No. It poses the question. |
| Katreniak, SIROCCO 2011 (cited through [Kirkpatrick2024Separating]) | OBLOT, limited visibility | Introduces $k$-bounded asynchrony; convergence under 1-ASYNC | No. |
| Flocchini, Santoro, Sudo, Wada, OPODIS 2023 (arXiv 2311.03328) | OBLOT, FSTA, FCOM, LUMI; plane; full visibility; rigid; schedulers S, $A_{LC}$, $A_M$, $A_{CM}$, A | MLCv $\in \mathcal{OBLOT}^S \setminus \mathcal{OBLOT}^{A_M}$, so S > A for error-free robots; TF $\in \mathcal{OBLOT}^{A_M} \setminus \mathcal{OBLOT}^{A}$; landscape of the four models | **Not stated, and partly implied.** $k$-ASYNC is never mentioned. The MLCv adversary needs unbounded activations of one robot inside another's cycle, so it is not a $k$-ASYNC adversary. The TF adversary needs one activation; with the corrected proof (Remark 6, rigid moves) TF does separate SSYNC from 1-NestA. The published proof is wrong as written. |
| Flocchini, Santoro, Yamashita, Yamauchi, arXiv 2006.03249 (2020) | Plane, limited visibility, luminous ASYNC simulating oblivious SSYNC | Conditions under which an ASYNC execution has a similar SSYNC one; a 5-colour synchroniser for vicinity-preserving algorithms | No. Execution-level, no task separation, no $k$. |
| Das, Flocchini, Prencipe, Santoro, Yamashita, TCS 2016 | LUMI, full visibility | LUMI$^S \equiv$ LUMI$^A$ | Implies that **no** separation exists in LUMI with full visibility, for any $k$ (sandwich). |
| Buchin, Flocchini, Kostitsyna, Peters, Santoro, Wada, SIROCCO 2022 / arXiv 2203.06546 | Four models, synchronous schedulers (F, R, S) | Landscape of the synchronous schedulers | No. Synchronous schedulers only. |
| Flocchini, Santoro, Wada, OPODIS 2019 | Four models, FSYNC vs SSYNC | Landscape of the synchronous schedulers | No. |
| Kitamura, Sudo, Wada, arXiv 2512.22770 (2025) | Two robots, four models, schedulers F, R, S, A and atomic variants | Complete two-robot landscape. Lemma 6 and App. E prove DMSD $\notin \mathcal{OBLOT}^A$, and DMSD $\in \mathcal{OBLOT}^{A_{CM}} \subseteq \mathcal{OBLOT}^S$ | **Implicitly close, but no.** $k$-ASYNC is not considered. Their adversary activates $b$ **once** while $a$ moves, which is a 1-NestA schedule (found by the referee). But DMSD as defined is solved by never moving: "nontrivial" is excluded only informally. So it is not a valid separator without an added progress clause. |
| Naito, Ninomiya, Wada, arXiv 2508.19805 (2025) | 14 models | New separators (ETE, HET, LP-MLCv, …) | No. "k-Async" does not occur in it. |
| Sharma, Goswami, Sau, ICDCN 2025 (arXiv 2407.05678); Cicerone et al. arXiv 2509.04383; Flocchini et al., sequential schedulers (Distrib. Comput. 2024, TCS 2026); Cignarale et al. arXiv 2501.18309 | Various | Cite [Kirkpatrick2024Separating] only for background; Cignarale et al. list $k$-ASYNC in a table | No. |
| Our `proof/ring-ssync-async-separation.md` | Myopic LUMI on rings | Open; a trivial separation if tasks may constrain colours (its Proposition 3) | Different model. The caveat about Proposition 3 is used in Section 6. |

**Verdict.** No paper found states a separation between SSYNC and $k$-ASYNC, or puts MLCv in
$k$-ASYNC. Kitamura et al.'s DMSD has a one-look adversary but no progress clause. The closest is
TF of Flocchini et al., which separates SSYNC from 1-NestA once its
proof is corrected, under rigid moves. Its authors did not observe this, and the printed argument
is wrong. Confidence that the question has no published answer: about 80%.

**What could not be accessed:**
- Katreniak's SIROCCO 2011 paper;
- the restricted 1-ASYNC paper of Lin, Morse and Anderson;
- any journal version of Flocchini et al. 2023 beyond LIPIcs (none was found);
- DBLP, whose API returned errors, and Google Scholar;
- the TCS 2026 paper on sequential schedulers, read only through its arXiv predecessor.

## 3. Method

The difference between SSYNC and 1-NestA lies in one feature of asynchrony: a robot can be seen
in the middle of a move and then go on to its old destination. We build a task in which:
- the configuration fixes which robot must move first;
- two robots may never move at the same time;
- the forced mover has to pass through configurations in which the *other* robot is the forced
  first mover.

Obliviousness turns "the other robot is the forced first mover" into "the other robot moves as
soon as it looks". One look in the middle of a move, which 1-NestA allows, then produces
simultaneous motion. For the opposite direction (bounded against unbounded asynchrony), we bound
how far a robot's pending move can be outdated when only $k$ activations fit in its cycle. A
small event simulator (Section 5) checks the constructions; it is not part of any proof.

## 4. Results

### 4.1 The task EC

**Definition (Exclusive Centring, EC).** Three robots.
- **Valid initial configurations:** three distinct collinear points, with diameter at most $V$
  when visibility is limited.
- **Notation:** for a collinear configuration, $m$ is the middle robot, $s \le L$ are the two gaps
  between consecutive robots, and $\rho = s/L \in (0,1]$. The *near end* is the end at distance
  $s$ from $m$, and the *far end* is the end at distance $L$; ties do not matter when
  $\rho = 1$. Call the configuration *centred* if $\rho = 1$.
- **Designated robot:** $D(C) = m$ if $\rho(C) \le 1/2$, and $D(C) =$ the far end if
  $1/2 < \rho(C) < 1$.

The predicate has four parts:
- **(P1) Line and order.** At all times the robots lie on the initial line, and are distinct and
  in the initial order.
- **(P2) Exclusion.** There is no nonempty open time interval $J$ and two robots $r \ne r'$ such
  that both change position on every nonempty open subinterval of $J$. In words, two robots never
  move at the same time.
- **(P3) Centring.** $\rho(t) \to 1$ as $t \to \infty$. (With $\delta$-non-rigid or rigid moves,
  the algorithm below even reaches $\rho = 1$ and then stays still.)
- **(P4) First mover.** If $C_0$ is not centred, let $\delta_0 = D(C_0)$; this is a **robot**,
  fixed once and for all. Let $\tau = \inf\{t : \text{position of } \delta_0 \text{ at } t \ne
  \text{position of } \delta_0 \text{ at } 0\}$, with $\inf \emptyset = \infty$. Then every robot
  other than $\delta_0$ is at its initial position throughout $[0, \tau]$. This is reading **R**,
  an **amendment** made after refereeing.

  The original text read "$\tau = \inf\{t : D(t) \ne D(0)\}$". Since $D$ is defined on
  configurations, this literally means reading **R′**: every robot other than $D(C_0)$ stays at
  its initial position as long as the designation $D(C(t))$ of the current configuration equals
  $D(C_0)$.

  **R and R′ are incomparable.**
  - R fails while R′ holds when another robot moves before $\delta_0$ has moved, at a moment when
    the designation is no longer $\delta_0$. Since the designation cannot change before anyone has
    moved, this happens only from an initial configuration with $\rho = 1/2$, whose far end moves
    first and thereby changes the designation.
  - R′ fails while R holds when another robot moves after $\delta_0$ has moved but while the
    designation is still $\delta_0$.

  The referee's two trajectories (`search/k-async/review/p4_readings_review.py`) show each
  direction:
  - **T1.** From $(0,1,3)$ ($\rho = 1/2$), the far end moves first. This satisfies R′ and
    violates R.
  - **T2.** From $(0,1,4)$, $m$ moves to $1.1$, and then the far end moves while $\rho < 1/2$.
    This satisfies R and violates R′.

  Both readings are temporal geometric predicates: $\delta_0$ is computed from $C_0$ and $\tau$
  from its trajectory. Theorem 1's algorithm satisfies both, under SSYNC and under $A_M$. The
  results here differ between the two readings only in which motion models Theorem 2 covers.

EC is contrived, in the same way as TF of Flocchini et al.: (P2) and (P4) constrain the motion,
not only the goal. Section 6 discusses this.

### 4.2 EC under SSYNC

**Theorem 1.** EC $\in \mathcal{OBLOT}^{S}$. The algorithm works:
- with rigid, $\delta$-non-rigid or $\xi$-rigid moves;
- with variable disorientation and no chirality;
- with unknown $V$, when visibility is limited.

*Algorithm.* A robot that does not see exactly three collinear robots stays still. Otherwise it
computes $m$, $s$, $L$ and $\rho$; these are invariant under similarities, so no common frame is
needed.
- If $\rho = 1$: stay.
- If $\rho \le 1/2$: if I am $m$, go to the midpoint of the two ends; otherwise stay.
- If $1/2 < \rho < 1$: if I am the far end, move towards $m$ by $L - s$; otherwise stay.

*Proof.*
1. **At most one mover per round.** In every configuration at most one robot, $D(C)$, has a
   non-nil move. In SSYNC all robots activated in a round see the same configuration, so at most
   one robot moves in each round.
2. **(P2).** If both robots changed position on every subinterval of an open $J$, then $J$ would
   meet the move periods of two different robots. Those lie in different rounds, and a subinterval
   inside a single round contradicts point 1.
3. **(P4).** Until the first move the configuration is $C_0$, in which only $D(C_0)$ has a
   non-nil move.
4. **(P1).** The destination of $m$ lies strictly between the two ends, and a partial move stops
   between them as well. The far end moves towards $m$ and stops at distance at least $s > 0$
   from it. All moves stay on the line.
5. **(P3).** $\rho$ never decreases.
   - While $\rho \le 1/2$, only $m$ moves, and it moves towards the midpoint, so $s$ grows and $L$
     shrinks.
   - While $1/2 < \rho < 1$, only the far end moves. Its gap shrinks towards $s$, so it stays the
     far end and $\rho$ grows.
   - By fairness the designated robot is activated infinitely often.
   - With $\delta$-moves each activation of the designated robot covers $\delta$ or reaches the
     destination, so $\rho = 1$ is reached after finitely many of its activations.
   - With $\xi$-rigid moves the remaining distance shrinks by a factor of at most $1-\xi$ per
     activation. In phase 1 the robot reaches $\rho > 1/2$ or converges to the midpoint, and either
     way $\rho \to 1$. In phase 2, $L - s \to 0$.
6. **Visibility.** The diameter never grows, so with limited visibility every robot sees the
   other two at all times. ∎

**Proposition 1′.** The same algorithm solves EC under move-atomic ASYNC ($A_M$ of Flocchini et
al.).

*Proof.* We show by induction on events that at any time at most one robot holds a pending
non-nil move, and that the configuration changes only through that robot's moves. Every robot
that looks at $C$ other than $D(C)$ computes nil, and the configuration does not change until
$D(C)$ moves. Moves are atomic, so nobody sees an intermediate position. The rest is as in
Theorem 1. ∎

### 4.3 EC is not solvable under 1-NestA

**Lemma 3.** Let $\mathcal A$ solve EC under SSYNC with rigid moves and fixed frames. Let $C$ be a
valid configuration that is not centred, and $\varphi$ any frame. Then:
- (a) every robot $r \ne D(C)$ computes nil on its snapshot of $C$ in frame $\varphi$;
- (b) $D(C)$ computes a destination different from its position.

*Proof.* Take $C$ as an initial configuration; obliviousness makes this legitimate.
- (a) Activate only $r$, with frame $\varphi$, in round 0. A non-nil destination makes $r$ move
  before the robot $D(C)$ has moved, which violates (P4) under reading R. This includes
  $\rho(C) = 1/2$.
- (b) If $D(C)$ computed nil in frame $\varphi$, the FSYNC execution with constant frames would
  leave $C$ unchanged forever, by (a). Then $\rho$ stays below 1, which violates (P3). ∎

**Theorem 2.** With (P4) read as R, EC $\notin \mathcal{OBLOT}^{1\text{-}N}$. The impossibility
holds with rigid, $\delta$- or $\xi$-moves (the adversary below uses only full moves), a common
global coordinate system and unlimited visibility. Hence
$\mathrm{EC} \in \mathcal{OBLOT}^{S} \setminus \mathcal{OBLOT}^{k\text{-}A}$ for every $k \ge 1$.

*Proof.* Suppose $\mathcal A$ solves EC under 1-NestA. Since SSYNC $\subseteq$ 1-NestA, it solves
EC under SSYNC, and Lemma 3 applies. Fix the global frame for all robots and all times, and fix
$I$: robots at $0, 1, 4$ on a line, so $\rho = 1/3$ and $D(I) = m$.

*Step 1: the SSYNC run.* Let $E$ be the FSYNC execution from $I$ with rigid moves, and
$C_0 = I, C_1, \dots$ its configurations at the round boundaries. As long as $\rho(C_i) \le 1/2$,
Lemma 3(a) applied to $C_i$ says that only $m$ moves. By (P3) some round $j$ has
$\rho(C_j) \le 1/2 < \rho(C_{j+1})$. In round $j$, robot $m$ moves along a nondegenerate segment
$[m_j, m_{j+1}]$ of the line, and the ends stay fixed.

*Step 2: choosing $p$.* $\rho$ is continuous in the position of $m$.
- If $\rho(m_{j+1}) < 1$, all points of the segment close enough to $m_{j+1}$ have
  $\rho \in (1/2, 1)$.
- If $\rho(m_{j+1}) = 1$, the intermediate value theorem gives an interior point with
  $\rho = 3/4$.

Either way there is a point $p$ in the relative interior of the segment with $1/2 < \rho(C_p) < 1$,
where $C_p$ is the configuration with $m$ at $p$. $C_p$ is valid by (P1). Let $g = D(C_p)$; it is an end robot.

*Step 3: the 1-NestA execution $E'$.*
1. For $i < j$, round $i$ of $E$ becomes the common activity interval $[i, i + \tfrac12]$ of all
   robots, with the same Looks and moves.
2. At time $j$, only $m$ and the other end (not $g$) are activated. Robot $m$ has interval
   $[j, j + \tfrac12]$ and the other end has $[j, j + \tfrac1{16}]$; the other end's activation
   does not matter.
   - Dropping $g$'s activation in round $j$ changes nothing: by Lemma 3(a), $g$ computes nil on
     $C_j$.
   - Both see $C_j$. The other end computes nil, and its interval ends at $j + \tfrac1{16}$,
     before $m$ starts moving.
   - $m$ moves at constant speed from $m_j$ to $m_{j+1}$ during $(j + \tfrac18, j + \tfrac12)$,
     and is at $p$ at some time $t_p$ in that interval.
3. Activate $g$ with interval $[t_p, t_p + \eta]$, where $\eta$ is so small that
   $t_p + \eta < j + \tfrac12$. Robot $g$ looks at $t_p$ and sees $C_p$. By Lemma 3(b) it computes
   a destination different from its position. It moves towards it at constant speed during
   $(t_p + \eta/2, t_p + \eta)$.
4. Then continue with a fair schedule, for example FSYNC rounds of disjoint intervals.

*Checking that $E'$ is a 1-NestA execution:*
- Any two activity intervals are disjoint or nested: the intervals of $g$ and of the other end are
  inside $m$'s interval in round $j$, and all intervals of round $i < j$ are equal.
- No interval contains more than one activity interval of another given robot. In particular,
  $m$'s interval of round $j$ contains exactly one interval of $g$.

*The violation.* On the open interval $(t_p + \eta/2, t_p + \eta)$ both $m$ and $g$ move at
positive constant speed, which violates (P2).

1-NestA executions are $k$-NestA and $k$-ASYNC executions for every $k \ge 1$, which gives the
last sentence of the theorem. ∎

**Remarks.**
- The adversary uses only one look during a move. It needs neither chains of activations nor
  nesting depth greater than 1, nor errors.
- EC is solvable under $A_M$ (Proposition 1′), where nobody is ever seen mid-move. So what
  separates is the visibility of a move in progress, not the fact that a pending move can be
  out of date.
- Theorem 2 uses reading R of (P4) only through Lemma 3 (initial configurations). Lemma 3 needs R
  only at $\rho = 1/2$, where it fails under R′. Section 4.3′ treats R′, which is incomparable with
  R (§4.1).

### 4.3′ The original reading R′: Theorem 2′ and the referee's algorithm B

**Algorithm B** (the referee's "stop on the threshold" algorithm):
- if $\rho < 1/2$, $m$ moves to the point $X$ at which $\rho = 1/2$;
- if $1/2 \le \rho < 1$, the far end moves towards $m$ by $L - s$;
- otherwise every robot stays.

Under reading R′, B solves EC under full ASYNC with rigid or $\delta$-moves.
- $m$'s path stays in $\{\rho < 1/2\}$ up to its endpoint $X$, and $X$ does not change while
  $m$ moves.
- The far end's path lies in $\{\rho > 1/2\}$ after its first instant.
- So at most one robot ever holds a pending non-nil move. The referee checked this in 800 random
  ASYNC executions (`search/k-async/review/ec_threshold_algorithm.py`).

Because B satisfies R′ under ASYNC with rigid or $\delta$-moves, Theorem 2 is false under R′
for those motion models.

Separately, B violates R from every initial configuration with $\rho = 1/2$: $m = D(C_0)$ never
moves, and the far end does (`search/k-async/p4_reading.py`). That is why B is no counterexample
under R.

Theorem 1's algorithm satisfies R′ as well as R: in every configuration only $D(C)$ has a non-nil
move. Theorem 2′ needs this for its SSYNC half.

**Lemma 3′** (referee). Lemma 3 holds under reading R′ for every valid configuration $C$ with
$\rho(C) \notin \{1/2, 1\}$, provided moves are $\xi$-rigid or rigid. Near such a $C$, a small
move of any robot does not change $D$, so the robot that moves first in (a) moves while the
designation is still $D(C)$.

**Theorem 2′.** Under reading R′ and $\xi$-rigid moves with $\xi < 1$ (the scheduler may end a
move once a fraction $\xi$ is covered), EC $\in \mathcal{OBLOT}^{S} \setminus
\mathcal{OBLOT}^{1\text{-}N}$.

*Proof.* Theorem 1 covers $\xi$-moves. For impossibility, change Step 1 of Theorem 2 as follows
(Step 1′, from the referee).
- In the FSYNC run from $I$, whenever $m$'s move segment lies inside $\{\rho \le 1/2\}$, the
  adversary stops $m$ at a fraction in $[\xi, 1)$ of the segment at which $\rho \ne 1/2$. At most
  two points of the segment have $\rho = 1/2$. Then every $C_i$ has $\rho < 1/2$, and Lemma 3′
  applies to it.
- If this went on forever, $\rho \le 1/2$ forever, which contradicts (P3).
- So some move of $m$, from a configuration with $\rho < 1/2$, has a point with $\rho > 1/2$ on
  its segment, and by continuity in its interior. The adversary lets that move complete.

Steps 2 and 3 are unchanged. Robot $g$ computes a non-nil move by Lemma 3′(b), since
$1/2 < \rho(C_p) < 1$, and covers a positive distance. ∎

This is the motion model of [Kirkpatrick2024Separating], so under either reading EC answers the
question in the setting where it was asked, apart from errors in perception. Under R′ with
$\delta$-moves, no separator of SSYNC from $k$-ASYNC is known: TF needs rigid moves, and EC
admits algorithm B.

### 4.4 MLCv under $k$-ASYNC: bounded against unbounded asynchrony without errors

**MLCv** (Flocchini et al. 2023, Def. 1). Two robots $r, q$:
- converge to a common point;
- stay on the segment $r(0)q(0)$;
- never cross: $|r(0)r(t)| \le |r(0)q(t)|$, and symmetrically for $q$;
- never let the distance $d(t) = |r(t)q(t)|$ increase.

Flocchini et al. prove that MLCv $\in \mathcal{OBLOT}^{S}$ (move to half the distance) and MLCv
$\notin \mathcal{OBLOT}^{A_M}$, hence $\notin \mathcal{OBLOT}^{A}$, with fixed disorientation and a
common unit. Their adversary lets $r$ complete unboundedly many cycles while $q$ holds a pending
move.

**Theorem 4.** For every fixed $k \ge 1$, the rule "move towards the other robot by $d/c$, where
$d$ is the observed distance" with $c = 2(k+2)$ solves MLCv under $k$-ASYNC. This holds with
$\xi$-rigid or $\delta$-non-rigid moves and variable disorientation; the rule uses only a ratio,
so units and axes do not matter.

*Proof.* Use a coordinate $x$ on the initial line, with $x_r(0) < x_q(0)$.

*Pending displacement.* For a cycle $\gamma$ with Look at time $\lambda_\gamma$, the planned
displacement has length $d(\lambda_\gamma)/c$. Let $R_x(t) \ge 0$ be the part of robot $x$'s
current planned displacement that it has not yet covered (0 between cycles, and 0 once the
scheduler ends a move early). Let $P(t) = d(t) - R_r(t) - R_q(t)$.
- Motion leaves $P$ unchanged.
- An early stop increases $P$.
- A Look by $x$ at time $\lambda$ decreases $P$ by $d(\lambda)/c$.

As long as $P > 0$, also $d > 0$. Then each robot moves towards the other's observed position,
which lies on its own side, so $x_r$ never decreases, $x_q$ never increases, and $d$ never
increases. Event times form a sequence, so we may argue by induction over Looks.

*Claim.* If $x$ looks at $\lambda$ while $y \ne x$ is inside a cycle whose Look was at
$\lambda_y \le \lambda$, then $d(\lambda_y) \le 2\, d(\lambda)$.

*Proof of the claim.* Over $(\lambda_y, \lambda]$ the distance shrinks through three kinds of
moves:
- $y$'s own current cycle moves at most $d(\lambda_y)/c$;
- the cycles of $x$ whose Looks lie in $(\lambda_y, \lambda)$ are starts of $x$ inside $y$'s
  activity interval. Counting $\lambda$ itself, there are at most $k$ such starts, so at most
  $k - 1$ of these cycles. Each moves at most $d(\lambda_y)/c$, because $d$ does not increase;
- at most one cycle of $x$ was already in progress at $\lambda_y$, with Look $\lambda_x \le
  \lambda_y$. By the claim applied to the earlier Look $\lambda_y$ (induction), it moves at most
  $d(\lambda_x)/c \le 2\, d(\lambda_y)/c$.

So $d(\lambda) \ge d(\lambda_y)\,(1 - (k+2)/c) = d(\lambda_y)/2$. If both look at the same
instant, the ratio is 1. ◻

*Positivity.* Just after any Look $\lambda$ by $x$,
$$P = d(\lambda) - R_y(\lambda) - \frac{d(\lambda)}{c} \;\ge\; d(\lambda)\Bigl(1 - \frac{2}{c} -
\frac1c\Bigr) = d(\lambda)\Bigl(1 - \frac{3}{2k+4}\Bigr) > 0,$$
using $R_y(\lambda) \le d(\lambda_y)/c \le 2d(\lambda)/c$ (or $R_y = 0$). Between Looks $P$ does
not decrease. Hence $P > 0$ and $d \ge P > 0$ at all times.

So the robots never cross and the distance never increases. They stay on the initial segment,
because each moves only towards the other along the line.

*Convergence.* Each cycle of $r$ shortens $d$ by at least $\xi\, d(\lambda)/c \ge \xi\, d_\infty
/c$, where $d_\infty = \lim d(t)$; with $\delta$-moves the bound is $\min(\delta, d(\lambda)/c)$.
There are infinitely many cycles, so $d_\infty = 0$. Both coordinates are monotone and bounded, so
they converge, and to the same point. ∎

**Corollary 5.** In $\mathcal{OBLOT}$ (plane, exact sensing, rigid moves allowed), for every
$k \ge 1$:
1. $\mathcal{OBLOT}^{S} > \mathcal{OBLOT}^{k\text{-}A}$. The witness depends on the motion model
   and on the reading of (P4):
   - with $\xi$-rigid moves, $\xi < 1$: EC, under either reading (Theorems 2 and 2′);
   - with rigid moves: TF (Remark 6), which needs no reading of (P4), or EC under reading R;
   - with $\delta$-moves: EC under reading R. Under R′ this case is open.
2. $\mathcal{OBLOT}^{k\text{-}A} > \mathcal{OBLOT}^{A}$, by MLCv (Theorem 4 and Flocchini et al.,
   Lemma 4). This separates bounded from unbounded asynchrony **without errors in perception**.
   [Kirkpatrick2024Separating] needed such errors, but for a different task: their open question
   2, Cohesive Convergence without errors under ASYNC, is untouched.
3. $\mathcal{OBLOT}^{A_M}$ and $\mathcal{OBLOT}^{k\text{-}A}$ are incomparable. MLCv is in
   $\mathcal{OBLOT}^{k\text{-}A} \setminus \mathcal{OBLOT}^{A_M}$. In the other direction:
   - with rigid moves, TF is in $\mathcal{OBLOT}^{A_M}$ (Lemma 5 of Flocchini et al.) and not in
     $\mathcal{OBLOT}^{1\text{-}N}$ (Remark 6);
   - with $\xi < 1$, or under reading R with any motion model, EC is in $\mathcal{OBLOT}^{A_M}$
     (Proposition 1′) and not in $\mathcal{OBLOT}^{k\text{-}A}$;
   - with $\delta$-moves under R′, this direction is open.
4. The same holds with $k$-NestA in place of $k$-ASYNC.

### 4.5 Remark 6: Trapezoid Formation (TF), corrected

TF (Flocchini et al. 2023, Def. 2) has four robots forming a convex quadrilateral $ABCD$ with
$CD$ the unique longest side, and $a$ farther from $CD$ than $b$. Let $\alpha = \min(\angle BAA',
\angle ABB')$, where $A'$ and $B'$ are the feet of the perpendiculars from $A$ and $B$ to $CD$.
- If $\alpha \ge \pi/4$, only $a$ may move, along its perpendicular, until $AB \parallel CD$.
- If $\alpha < \pi/4$, only $b$ may move, along its perpendicular, until $AB \parallel CD$.

**What is wrong with the printed proof.** Lemma 6 starts from $\alpha = \pi/4$ and claims that
when $a$ moves, $\alpha$ drops below $\pi/4$. But $a$ moves *towards* $CD$, to the height of $b$,
which makes $AB$ less steep and **increases** $\alpha$ (for example, $\tan\angle BAA' =
|x_B - x_A| / (y_A - y_B)$). The same error is in Lemma 16 (FSTA).

**The corrected argument (rigid moves).**
1. Start in case 2.2, for example $D = (0,0)$, $C = (10,0)$, $A = (9,4)$, $B = (11,1)$, so
   $\alpha \approx 33.7^\circ$.
2. Robot $b$ must climb along $x = 11$ to height 4.
3. Every height $h \in (2, 4)$ gives a valid, convex, non-trapezoid quadrilateral with
   $\alpha > \pi/4$. In such a configuration $a$ is the forced mover, by the analogue of Lemma 3:
   the robots that must never move compute nil, and the forced robot must move.
4. Take an SSYNC run in which only $b$ moves. Its finitely many move segments cover $[1, 4]$, so
   some segment has in its interior a height $h^* \in (2,4)$, which is not an endpoint.
5. In the 1-NestA copy of the run, activate $a$ once while $b$ passes $h^*$. Robot $a$ moves,
   which violates TF 2.2.
6. Hence TF $\notin \mathcal{OBLOT}^{1\text{-}N}$, and also TF $\notin \mathcal{OBLOT}^{A}$, so
   the published Lemma 6 and Theorem 2 stand.

TF is in $\mathcal{OBLOT}^{A_M} \subseteq \mathcal{OBLOT}^{S}$ **only with rigid moves.** With
non-rigid moves, the SSYNC scheduler can stop $b$ at $h^*$, and then $a$ moves.

**TF against EC.** The two separators are complementary; neither is better.
- TF needs rigid moves.
- EC needs $\xi < 1$ under reading R′, or any motion model under reading R.
- TF forbids $a$ from moving *forever*, so the threshold trick of algorithm B does not apply to it.
- No separator is known for $\delta$-moves under R′.

The coordinates are checked in `search/k-async/sim.py`.

**FSTA (Lemma 16 of Flocchini et al.), scope.** The statement TF $\notin$ FSTA$^{A}$ survives, but
the swapped argument is not a copy of the OBLOT one.
- Robot $a$ must be kept in its initial internal state, so it is not activated before $b$'s
  crossing move.
- In a configuration with $\alpha > \pi/4$, a robot with persistent memory may need up to $N$
  activations before it moves, where $N$ is bounded by the number of internal states.
- So the adversary pauses $b$ at $h^*$ in the middle of its move and activates $a$ up to $N$ times
  until $a$ moves, which violates TF 2.2.

This is a valid ASYNC (and $A_{LC}$) schedule, but it puts up to $N$ activations of $a$ inside one
interval of $b$. It is therefore an $N$-NestA schedule, not a 1-NestA one. The claim "TF $\notin$
1-NestA" is established **for oblivious robots only**. For FSTA, the corrected argument defeats
each algorithm by an $N$-NestA schedule, where $N$ depends on that algorithm. It gives no
impossibility under $k$-NestA for any fixed $k$.

## 5. Computer checks

Everything is in `search/k-async/sim.py`, with its output in
`out.txt`. The run takes 1.3 s on one core. These are sanity checks, not proofs.
- **EC under SSYNC.** 2000 random executions with exact rational arithmetic, random activation
  sets and random $\delta$-stops. In every round at most one robot moves; the first mover is the
  designated robot; the order is preserved; centring is reached.
- **EC under 1-NestA.** The explicit execution of Theorem 2 from $I = (0, 1, 4)$, with the concrete
  algorithm of Theorem 1. Robot $m$ moves from 1 to 2 during $[0,1]$. Robot $f$ looks at
  $t = 9/10$, sees $\rho = 19/21$, computes destination $19/5$, and moves during
  $(37/40, 19/20)$, while $m$ is still moving.
- **MLCv under $k$-ASYNC.** For $k \in \{1, 2, 3, 5\}$ with $c = 2(k+2)$: 150 random event-level
  $k$-ASYNC executions each. Looks are allowed during moves, the $k$-bound is enforced per pair,
  and moves are non-rigid with $\xi = 0.3$. There were no crossings and the distance never
  increased; the final distance was below $10^{-15}$. With $c = 2$, a hand-built 1-ASYNC schedule
  crosses (final signed distance $-1/4$). This shows that $c$ must depend on $k$.
- **The reading of (P4)** (`search/k-async/p4_reading.py`, output `out_p4_reading.txt`). This
  runs the referee's algorithm B from $(0, 1, 3)$, where $\rho = 1/2$. Robot $m = D(C_0)$ never
  moves and the far end does, so reading R is violated and reading R′ holds.
- **Limit of the EC 1-NestA check.** As the referee notes, the EC 1-NestA check in `sim.py`
  exercises only this report's own algorithm. It could not detect algorithm B, and it is not
  evidence for Theorem 2.
- **TF coordinates.** For $B = (11, h)$ with $h \in [1, 4]$: the quadrilateral is convex with $CD$
  the unique longest side, $\alpha = \arctan(2/(4-h))$ grows from $33.7^\circ$ to $90^\circ$, and
  $\alpha > 45^\circ$ exactly when $h > 2$.

## 6. Caveats

1. **EC and TF are contrived, and fragile.** Both constrain *which* robot moves and *when*, not
   only a final pattern. The refereeing showed how fragile this is. Whether EC separates under
   rigid or $\delta$-moves depends on a fine point of the first-mover clause (P4): the amended
   reading R or the original literal reading R′. The two are incomparable (§4.1, trajectories T1
   and T2). Under R′ the separation further needs the adversary to control move lengths ($\xi < 1$). A reader may
   fairly regard these separations as statements about the scheduler encoded in the task, rather
   than about what robots can compute. They are legitimate tasks under the standard definition: temporal geometric
   predicates on trajectories, the same class in which Flocchini et al. placed TF and MLCv. But
   they are not natural tasks such as gathering or pattern formation.
2. **This is not the trivialisation of Proposition 3 in `ring-ssync-async-separation.md`.** That
   proposition separates schedulers because the task mentions *colours*, which are internal
   state written in Compute and shown in a separate event. EC mentions only positions over time,
   which are the observables of the model. The analogy that remains is this: (P2) is a constraint
   on motion over time, and asynchrony is exactly the feature that makes motions overlap. A
   referee may take the view that "who moves first" and "no simultaneous motion" are too close to
   the scheduler to count as a satisfying answer. With that reading, the natural question is
   open.
3. **Errors in perception.** [Kirkpatrick2024Separating] works with bounded errors in perception
   and motion. EC uses sharp thresholds ($\rho \le 1/2$, $\rho \to 1$), and its SSYNC solvability
   fails under errors, because a robot near the threshold cannot tell who is designated. We did
   not find an error-tolerant separator. With a gap between the two regions, the algorithm can
   stop the mover inside the gap, and the 1-NestA argument breaks.
4. **Motion model.** This caveat is rewritten after refereeing; the earlier text said that
   1-NestA with rigid moves is "the strongest form", which holds only under reading R.
   - Under reading R, Theorem 2 holds for rigid, $\delta$- and $\xi$-moves.
   - Under reading R′, Theorem 2′ holds only for $\xi$-rigid moves with $\xi < 1$. With rigid or
     $\delta$-moves, EC is solvable under ASYNC (algorithm B).
   - Remark 6 (TF) needs rigid moves for the SSYNC side.
   - For $\delta$-moves under R′, no separator is known.
5. **Algorithms that depend on $k$.** Theorem 4 uses $c = 2(k+2)$, as [Kirkpatrick2024Separating]
   scales its algorithm by $1/k$. Whether one algorithm works for every $k$ was not studied.
6. **Discreteness of event times** (Flocchini et al. §2.2) is used for the induction in Theorem 4.
   Without it, a minimal-counterexample argument over Look times should work, but it was not
   written out.
7. **Novelty.** The search found nothing. However, DBLP, Google Scholar and Katreniak's 2011 paper
   could not be read, and the observation behind Theorem 2 is simple. It may be folklore.

## 7. What remains open

1. A **natural** task, such as gathering, pattern formation or convergence, that separates SSYNC
   from $k$-ASYNC. Equivalently: does $\mathcal{OBLOT}^{S}$ coincide with
   $\mathcal{OBLOT}^{k\text{-}A}$ on tasks that only constrain the final or limiting
   configuration? Such tasks are insensitive to who moves when, so the method of Section 4.3 does
   not apply.
2. An **error-tolerant** separator, in the setting of [Kirkpatrick2024Separating].
2′. **$\delta$-non-rigid moves.** For $\delta$-non-rigid moves, no separator of SSYNC from
   $k$-ASYNC is known under reading R′ of the first-mover clause: TF needs rigid moves, and
   EC under R′ is solvable under ASYNC. The reason is that under $\delta$-moves every point of a
   path can be an SSYNC rest point, while the algorithm can also end moves exactly on role
   thresholds.
3. **The hierarchy $k$ against $k+1$.** Is $\mathcal{OBLOT}^{k\text{-}A} > \mathcal{OBLOT}^{(k+1)\text{-}A}$?
   Mid-move observation already happens at $k = 1$, so EC-type tasks collapse all $k \ge 1$
   together. MLCv-type tasks separate only bounded from unbounded asynchrony, because a rule with
   step $d/c$ adapts to any fixed $k$. A separator would have to pin the step length; our attempts
   to state such a requirement as a predicate on trajectories failed, because the scheduler may
   pause a move, which splits it into several motion intervals.
4. **FSTA and FCOM.** Our results are for $\mathcal{OBLOT}$. They transfer upward only where the
   proofs do: Theorem 4 gives MLCv $\in$ FSTA$^{k\text{-}A}$ and FCOM$^{k\text{-}A}$, by ignoring
   memory and lights. Whether EC stays unsolvable under 1-NestA with lights (FCOM) or memory
   (FSTA) was not checked; a light could announce "I am moving". In LUMI no separation is possible
   when visibility is full (Das et al. 2016).
5. Whether one $k$-independent algorithm solves MLCv under every $k$-ASYNC.
