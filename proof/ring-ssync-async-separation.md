# SSYNC against ASYNC for myopic luminous robots on rings (open question [89])

**Status: not solved.** This report does four things:
- pins down the question;
- shows that it has no published answer;
- proves that the simulation which closes the question with full visibility (Sim, Das et al. 2016)
  does not carry over to myopic robots on rings: its local version is unsound already with
  $\varphi = 1$ and three robots;
- isolates the one pattern that any simulation must handle, together with the information barrier
  behind it.

Neither a separating task nor a general simulation is proved. A trivial separation exists when a
task may constrain the colours of lights (Section 4.4), and that shows the question has to be read
for tasks on positions. The question stays **open; confidence about 85%** that it has no published
answer.

**Corrections applied** (referee report `proof/ring-ssync-async-separation-review.md`):
1. **Lemma 1 repaired (Section 4.1).** As first stated it was false in both directions. The edges
   are now defined by the times of the parts of an effect that the observer can actually see
   (colour change and departure at the old node, arrival at the new node), activations with no
   visible part get no edge, and program-order edges are added. Only the "if" direction (a
   sufficient condition) is claimed; the referee's counterexamples to both old directions are
   discussed. "Discrete analogue of FSYY's conditions" became "in the spirit of".
2. **Theorem 2 (Section 4.2).** "After four events" became "after four steps (eight atomic Look,
   Compute-end and Move events)". The ring sizes are now $n \ge 5$, checked on rings of 5, 6, 7
   and 9 nodes. "The only local reading" became "the literal local reading". The referee's
   strengthening is added: the two-phase (commit-then-move) repair LSim2 also fails, after 23
   events, found by the referee's script `search/ring-sync-sep/review/replay.py`.
3. **Section 6.** The remark that light M keeps robots from acting on a half-done effect now says
   that M covers only the old node, not a robot that is invisible until it arrives.
4. **Proposition 3 (Section 4.4).** One sentence added: it is a reading-(R1) statement and says
   nothing about reading (R2), where a colour task must first be re-specified through a projection.
5. **Literature (Section 2).** The FSYY row is fixed: Theorem 12 (with Lemma 11) is an
   impossibility for algorithms that are **not** visibility preserving, and FSYY's conditions are
   sufficient, and necessary only against a randomised adversary, rather than a characterisation.
   The D'Emidio et al. 2018 row is marked as quoted second-hand. A row for Kamei, Lamani, Ooshita,
   Tixeuil and Wada (Theory Comput. Syst. 2025) is added.

Survey source: `problems/exploration-luminous.json`, variant `ring-async-stop`, open question:

> "Does any task separate SSYNC from ASYNC for myopic luminous robots on rings? The known
> exploration bounds coincide under both [Ooshita2022Ring]."

The original question is in Ooshita and Tixeuil (Information and Computation 2022), Conclusions:

> "In case of non-myopic luminous robots, the difference between the semi-synchronous model and
> the asynchronous model disappears. Does this difference still hold for myopic luminous robots?"

## 1. The model

The model is that of [Ooshita2022Ring].
- **Ring and robots.** An anonymous, unoriented ring of $n$ nodes, and $k$ identical, anonymous
  robots that do not know $n$.
- **Light.** Each robot has a light with one of $c$ colours, visible to itself and to the others
  (LUMI, a full light).
- **View.** A robot sees the multiset of colours on every node within distance $\varphi$ (so it
  sees towers), and its own colour. It cannot tell its forward view from its backward view. When
  the two are equal (a *symmetric* view) and the robot decides to move, the scheduler chooses the
  direction.
- **Cycle.** Look, then Compute (the light changes at the end of Compute), then Move (one hop,
  atomic on a graph).
- **Schedulers.**
  - FSYNC: all robots take one cycle per round.
  - SSYNC: in each round a non-empty subset of the robots takes one full cycle, all of them on the
    same snapshot.
  - ASYNC: Look, the end of Compute, and Move are separate events at arbitrary times. A robot can
    therefore move on an outdated view, and others can see its new colour before it moves.
  - Every scheduler is fair: each robot is activated infinitely often.
- **Initial configuration and colours.** The algorithm designates the initial configuration,
  including the colours.
- **Exclusivity.** It is not assumed: towers are allowed.

**Problem.** Ooshita and Tixeuil define a problem as a set of executions, which are sequences of
configurations. Their configurations include colours.

**What "separates" means.** There are three readings, from weakest to strongest.

- **(R1) Fixed resources.** A task $T$ and values $(k, c, \varphi)$ such that $k$ robots with $c$
  colours and visibility $\varphi$ solve $T$ under SSYNC but not under ASYNC.
- **(R2) Constant colour classes.** This is the sense of Das et al., Theorem 3.6:
  $S^{O(1)} \equiv A^{O(1)}$, obtained from $S^{c}(R) \subseteq A^{5c}(R)$. The question is
  whether some task $T$ is in $S^{O(1)}_\varphi$ but in no $A^{c'}_\varphi$, for any finite $c'$,
  with the same $k$ and $\varphi$. This is the reading of Ooshita and Tixeuil, since "disappears"
  refers to Das et al.
- **(R3) Generic simulation.** Does there exist, for every SSYNC algorithm $P$ with $c$ colours, an
  ASYNC algorithm with $f(c)$ colours whose executions, with the bookkeeping colours removed, are
  fair SSYNC executions of $P$? If so, there is no separation in sense (R2) for any task that is
  closed under stuttering.

In every reading, **the task should constrain positions only**. Section 4.4 shows why: a task that
constrains colours separates the two schedulers trivially, even with full visibility, where Das et
al. prove they are equivalent.

## 2. Literature

A search subagent screened arXiv, Semantic Scholar (forward citations of [Ooshita2022Ring] SSS
2018, of Feletti et al. SAND 2024 and of Kirkpatrick et al.) and the local papers. DBLP and Google
Scholar were bot-blocked.

| Paper | Model | Result | Answers the question? |
|---|---|---|---|
| Das, Flocchini, Prencipe, Santoro, Yamashita, TCS 2016 [Das2016Lights] | Plane, **full visibility**, LUMI | $S^{c}(R)\subseteq A^{5c}(R)$; $S^{O(1)}\equiv A^{O(1)}$ (Thm 3.5, 3.6). Every rule of Sim quantifies over *all* robots. | No. The proof needs global sight of every light. |
| D'Emidio, Di Stefano, Frigioni, Navarra, "Characterizing the computational power of mobile robots on graphs and implications for the Euclidean plane" (2018). **Quoted second-hand**, as Thm 13 in Sharma–Goswami–Sau, ICDCN 2025. The primary source was not read: a repository record confirms the paper and its topic (synchrony models with and without lights, on graphs), but not this statement. | Graphs, **full visibility** (as quoted) | LUMI$^S \equiv$ LUMI$^A$ on graphs (as quoted) | No (full visibility). If the statement is as quoted, it is the right comparison point on graphs. |
| Flocchini, Santoro, Yamashita, Yamauchi, arXiv:2006.03249 (v2, 2020; no journal version found), "A characterization of semi-synchrony for asynchronous robots with limited visibility …" | Plane, visibility radius 1, luminous ASYNC simulating **oblivious** (non-luminous) SSYNC | Five conditions (stationarity, pairwise alignment, consistency, serializability, naturality) are **sufficient** for an ASYNC execution to have a similar SSYNC one, and **necessary only against a randomised adversary** with non-rigid moves (Thms 1 and 10). Lemma 11 and Thm 12: no *colour-based* synchronizer exists for algorithms that are **not** visibility preserving (five robots, rigid moves); the conclusion leaves open whether one exists for visibility-preserving algorithms. (The opening sentence of their Section 4.2 says "visibility preserving", but their example in Lemma 11 is not visibility preserving, and the conclusion states the hypothesis as "not visibility preserving".) Thm 19: a 5-colour synchronizer is correct for *vicinity-preserving* algorithms. The general question is stated as open. | Partly. It is the closest work, but it is in the plane, simulates OBLOT$^S$ rather than LUMI$^S$, and its impossibility covers only colour-based synchronizers for non-visibility-preserving algorithms, so it is not a task separation. |
| Das, Mukhopadhyaya, Ghosh, J. Phys. Conf. Ser. 2021 | Plane, limited visibility, **full compass**, plus a stored snapshot | Claims a 4-colour synchronizer to FSYNC | No. The model is much stronger, and the proof is informal. |
| Kirkpatrick, Kostitsyna, Navarra, Prencipe, Santoro, PODC 2021 / Distributed Computing 2024 [Kirkpatrick2024Separating] | Plane, **OBLOT**, limited visibility | Cohesive convergence: solvable under $k$-ASYNC (so under SSYNC), unsolvable under ASYNC | No. The robots have no lights. |
| Feletti, Mambretti, Mereghetti, Palano, SAND 2024 | Plane, **opaque** robots | Asks explicitly whether LUMI$^S$ can be simulated in ASYNC with obstructed visibility ("false election") | No. It states the analogous question as open. |
| Das, Ghosh, Sharma, Goswami, Sau, ICDCIT 2024 | Plane, limited visibility, FSYNC and SSYNC | Landscape within FSYNC and SSYNC; ASYNC is listed as future work | No. |
| Flocchini, Santoro, Sudo, Wada, OPODIS 2023 | Plane, full visibility | Restates "no separation … in the LUMI model" | No. |
| Kamei, Lamani, Ooshita, Tixeuil, Wada, "Gathering on rings for myopic asynchronous robots with lights" (OPODIS 2019; Theory Comput. Syst. 2025) | Rings, myopic LUMI, ASYNC | Gathering of myopic luminous robots on rings under ASYNC | No. It contains no SSYNC/ASYNC separation. Row added on the referee's search; the journal full text was not accessed (paywall). |
| [Ooshita2022Ring]; Nagahama, Ooshita, Inoue 2023 ($\varphi\ge 2$); Nagahama et al. 2022 (grids); Ooshita et al. 2024 and 2025 (crashes) | Rings and grids, myopic LUMI | Every tight robot count is the same for SSYNC and ASYNC: lower bounds are proved under SSYNC, algorithms run under ASYNC. | No. They are consistent with "no difference" but contain no general argument. |
| Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 / TCS 2026 [Bramas2026AsyncGrid] | Finite grid, exclusive perpetual exploration, myopic LUMI, ASYNC | With $\varphi = 1$, impossible for any number of robots and colours, even with chirality; solvable under FSYNC | No, but it is a lead. If perpetual grid exploration with $\varphi = 1$ were solvable under SSYNC, it would separate the two schedulers on grids. No SSYNC result is known, and the proof (TCS version) could not be read. |

**Verdict.** The question is open on rings, on graphs, and in the plane (for LUMI with limited
visibility). Confidence about 85%.

**What could not be accessed:**
- the TCS 2025 journal version of Feletti et al.;
- the TCS 2026 version of Bramas et al., with the proof of its Theorem 2;
- DBLP and Google Scholar;
- forward citations of FSYY 2020 (empty in Semantic Scholar);
- the primary source of D'Emidio et al. 2018 (its row is quoted second-hand);
- the full text of the Theory Comput. Syst. 2025 version of Kamei et al.

## 3. Method

The method has four steps.
1. Model each simulated activation as an interval from its Look to its last effect, and give a
   sufficient condition for "this ASYNC execution is an SSYNC execution of $P$": the absence of
   certain cycles in a precedence graph (Lemma 1).
2. Run the natural localisation of Das et al.'s Sim (each "for all robots" becomes "for all
   visible robots") through that criterion, and find a counterexample with $\varphi = 1$
   (Theorem 2). Check it by exhaustive SSYNC reachability (Section 5).
3. Ask which patterns are dangerous with $\varphi = 1$, and whether extra colours can repair them
   (Section 4.3).
4. Note the colour-dependent trivial separation (Section 4.4).

## 4. Results

### 4.1 A sufficient criterion for SSYNC-linearisability

Fix a finite prefix of an ASYNC execution of an algorithm that simulates $P$, in which every
simulated activation that has started is complete. Each *simulated activation* $e$ (a cycle in
which the robot executes $P$) has the following parts:
- a Look time $L(e)$;
- a commit time $C(e) \ge L(e)$, at which the simulated colour changes (if it changes);
- a move time $M(e) \ge C(e)$ (if the robot moves).

Let $v$ be the node of $e$ at $L(e)$. The *parts of the effect of $f$ visible to $e$* are:
- the colour change at $f$'s old node (time $C(f)$), if the old node is within $\varphi$ of $v$
  and the simulated colour actually changes;
- the departure from the old node (time $M(f)$), if $f$ moves and the old node is within
  $\varphi$ of $v$;
- the arrival at the new node (time $M(f)$), if $f$ moves and the new node is within $\varphi$
  of $v$.

Let $V(f, e)$ be the set of times of these parts. If $V(f, e)$ is empty (for example, $f$ is a
null activation, or its effect is far from $v$) there is no edge between $f$ and $e$. Otherwise:
- **strict**, $f \prec e$: $L(e) > \max V(f, e)$, so $e$ saw every visible part of $f$;
- **weak**, $e \preceq f$: $L(e) < \min V(f, e)$, so $e$ saw none of it;
- **half-done**: $\min V(f, e) < L(e) < \max V(f, e)$.

In addition, if $e_1$ and $e_2$ are successive simulated activations of the same robot, put a
**program-order** strict edge $e_1 \prec e_2$.

**Lemma 1 (sufficient condition).** Assume that no pair $(f, e)$ is half-done. If the graph with
these edges has no cycle through a strict edge, then the simulated activations can be grouped into
SSYNC rounds that form an SSYNC execution of $P$ from the initial configuration, in which every
Look sees exactly the simulated configuration before its round, and whose final configuration is
the simulated configuration at the end of the prefix.

*Proof.*
- **The order.** Contract the strongly connected components of the graph. Because no cycle goes
  through a strict edge, every edge inside a component is weak, so the quotient graph is acyclic
  and has a topological order. Let each component be a round, in that order. Strict edges go
  strictly forward and weak edges go forward or stay inside a round.
- **One activation per robot per round.** Program-order edges are strict, so two activations of
  the same robot are in different rounds, in their real order.
- **Each Look is consistent.** The view of $e$ at $L(e)$ is the initial simulated configuration
  within $\varphi$ of $v$, changed by exactly the visible parts with times before $L(e)$. For each
  $f$ with $V(f, e)$ non-empty, either all of $f$'s visible parts precede $L(e)$ (strict edge, so
  $f$ is in an earlier round) or none does (weak edge, so $f$ is in the same or a later round).
  The activations with $V(f, e)$ empty change nothing in this view, wherever they are placed. So
  the view of $e$ is the configuration within $\varphi$ of $v$ after exactly the rounds before
  $e$'s round. The robot's own position at $L(e)$ is the one after its previous activation, which
  is in an earlier round.
- **Each round is a step of $P$.** Each activation applies $P$ to that view. If the real view is
  symmetric, the ASYNC scheduler's choice of direction is one of the choices an SSYNC scheduler
  may make.
- **The final configuration.** Each effect changes only its own robot's position and colour, so
  applying all rounds gives the configuration reached in the ASYNC prefix. ∎

**The converse is not claimed.** Two examples from the referee show why.
- *Null activations.* With the original definition, an activation with no colour change and no
  move "landed in the view" of its neighbours and received edges, so a cycle
  $g \preceq f \prec e \preceq g$ with $f$ null rejected executions that group correctly as
  $\{e, g\}$ in one round. Under the definition above, a null activation has no visible part and
  no edge, so this example is gone.
- *Cancelling effects.* Robots are anonymous and views are multisets, so two effects can cancel in
  a view; for example, two robots of the same colour swap. A strict edge then does not force an
  order, and a cycle through it need not rule out a grouping.

The converse could hold under an explicit assumption that effects are distinguishable in every
view; that is not proved here.

**Why the edges use visible parts only.** The original statement defined both kinds of edge from
$C(f)$ and $M(f)$ whenever either end of $f$ was in the view of $e$. Then the "if" direction failed
(referee's counterexample, ring, $\varphi = 1$): $e$ at node 0, $f$ at node 2 moving to 1, $h$ at
node 1, with events $C(f), L(e), M(f), L(h), C(e)$, $e$'s effect at node 0 and $h$'s at node 1.
Only $f$'s arrival is visible to $e$, and $C(f) < L(e) < M(f)$ gave neither a strict nor a weak
edge, so the old criterion accepted the grouping $\{f\}$ before $\{e, h\}$, although $e$ saw node
1 empty; in fact $e \le f < h \le e$ and no grouping exists. With the definition above,
$V(f, e) = \{M(f)\}$ and $L(e) < M(f)$ gives the weak edge $e \preceq f$; with $f \prec h$ (h saw
the arrival) and $h \preceq e$, this is a cycle through a strict edge, so the lemma no longer
applies.

The criterion is in the spirit of FSYY's five conditions (stationarity, pairwise alignment,
consistency, serializability, naturality; arXiv:2006.03249), which are sufficient in general and
necessary only against a randomised adversary with non-rigid moves (their Theorems 1 and 10).
Theorem 2 below does not depend on Lemma 1.

### 4.2 The local version of Sim is unsound on rings

**LSim** is Das et al.'s protocol Sim, with lights T, M, S, F, W, in which every quantifier
"$\forall r \ne x$" or "$\exists r \ne x$" ranges over the robots visible to $x$. The other robots
are invisible, so this is the literal local reading (the quantifier replacement; it is not the only conceivable local simulation, see the two-phase variant below). The simulated colour $\sigma$ is carried
alongside. The rules are:
- **T:** if every visible robot is in {T, S}, execute $P$ and go to M; else, if some visible robot
  is in M, go to W.
- **M:** go to S if no visible robot is in T.
- **S:** go to F if every visible robot is in {S, F}.
- **F:** go to T if every visible robot is in {F, T}.
- **W:** go to T if no visible robot is in M.

**Theorem 2.** For $\varphi = 1$ there is an SSYNC algorithm $P$ for three robots, and an ASYNC
execution of LSim($P$), whose simulated configuration after four steps (eight atomic Look, Compute-end and Move events) is
not reachable by any SSYNC execution of $P$, on any ring with $n \ge 5$.

*The algorithm $P$.* It uses colours $A, A', B, C$. A robot only acts when it is alone on its node:
- $B$, with a neighbouring node holding exactly $\{C\}$: move to that node;
- $C$, with a neighbouring node holding exactly $\{B\}$: move to that node;
- $A$, with both neighbouring nodes empty: become $A'$ and stay;
- otherwise nothing.

The start is $e = A$ at node 0, $f = B$ at node 1, $g = C$ at node 2, all robots in light T.

*SSYNC behaviour of $P$.*
- **At the start.** Robot $e$ is disabled, because it sees $f$. Robots $f$ and $g$ are enabled and
  point at each other.
- **Possible rounds.**
  - Activate both: they swap, which gives $C$ at 1 and $B$ at 2. They point at each other again,
    and $e$ sees $C$ at node 1, so it is still disabled.
  - Activate $f$ alone: this gives a tower $\{B, C\}$ at node 2. In it neither robot is alone, so
    both are disabled for ever. Then $e$ sees two empty neighbours and becomes $A'$.
  - Activate $g$ alone: this gives a tower $\{B, C\}$ at node 1, and everything is frozen.
- **Reachable configurations.** These are exactly the five printed in Section 5. In each of them,
  $e$ becomes $A'$ only when $B$ and $C$ form a tower at node 2.
- **Conclusion.** The configuration $\{A'@0,\ C@1,\ B@2\}$ is not reachable.

*An ASYNC execution of LSim($P$).*
1. $g$ Looks. It sees $f$ in T, so it will execute $P$: move to node 1. Its Compute and Move are
   delayed.
2. $f$ takes a whole cycle. It sees $e$ and $g$ in T, executes $P$, turns M, and moves to node 2.
3. $e$ takes a whole cycle. It sees nobody (node 1 is empty and $g$ is at distance 2), so the
   condition "every visible robot is in {T, S}" holds vacuously. It executes $P$ and becomes $A'$.
4. $g$ finishes: it turns M and moves to node 1.

The simulated configuration is now $\{A'@0,\ C@1,\ B@2\}$, which is not SSYNC-reachable. ∎

The proof is the SSYNC enumeration above; Lemma 1 is not used. For illustration, the edges of
Section 4.1 are:
- $g \preceq f$, because the visible parts of $f$ (departure from node 1, arrival at node 2) come
  after $L(g)$;
- $f \prec e$, because $e$ saw node 1 empty after $f$'s departure;
- $e \preceq g$, because the only part of $g$ visible to $e$ is its arrival at node 1, after
  $L(e)$ (the old node 2 of $g$ is out of $e$'s view).

This is a cycle through a strict edge, so Lemma 1 does not apply, consistent with the enumeration.
The edge $e \preceq g$ is of the "only the destination is visible" kind discussed in Section 4.1.

**The obvious repair fails too (referee's strengthening).** The mechanism is that $f$ leaves
$e$'s view in the cycle in which it commits. The referee tested a two-phase variant, **LSim2**:
- **T → Mc:** commit the simulated colour and the destination, and do not move;
- **Mc → Mv:** move, once no visible robot is in T;
- **Mv → S:** once no visible robot is in T;
- **W:** wait while any visible robot is in Mc or Mv.

LSim2 is made stronger than any real protocol: the destination is stored as an absolute node, an
oracle that an unoriented ring does not provide. An exhaustive search of its ASYNC state space,
with the referee's script `search/ring-sync-sep/review/replay.py`, still finds a violation, after
23 atomic events, reaching the same configuration $\{A'@0, C@1, B@2\}$:
- $f$ and $g$ both commit;
- $f$ sees $g$ in Mc (not T) and moves away;
- $e$ becomes isolated, returns from W to T, and fires vacuously;
- only then does $g$ arrive at node 1.

So the counterexample refutes the commit-then-move repair as well. It does not refute a genuine
partner handshake, in which $f$ may not leave until $g$ has *moved* (Section 4.3 (ii)). A local
synchronizer must also let an isolated robot act eventually, or fairness fails, so "$e$ fires
vacuously" cannot be forbidden outright.

The mechanism is the ring version of FSYY's Lemma 11:
- the robot $f$ is the only one that sees both $e$ and $g$;
- $f$ leaves the view of $e$, so the condition on visible lights becomes vacuous for $e$;
- $g$ still holds a stale decision whose effect lands next to $e$.

FSYY extend their lemma to every colour-based synchronizer in the plane (Theorem 12), for
algorithms that are not visibility preserving, with five robots and rigid moves. That extension is
not attempted here.

### 4.3 What any simulation must handle with $\varphi = 1$ (analysis, not a theorem)

Take a 3-cycle $g \preceq f \prec e \preceq g$ in which $e$ cannot see $g$. With $\varphi = 1$,
enumerating the nodes shows that there are only two shapes (longer cycles were not enumerated).

**(i) Split of a tower.**
- *Shape:* $f$ and $g$ share node $a$ and both move to $a+1$. The observer $e$ is at $a+2$ and
  sees the first arrival.
- *Repair:* Sim's own rule handles it. $f$ stays in M while it sees $g$ in T, and $e$ sees $f$.

**(ii) Departure with a partner coming in.**
- *Shape:* $f$ moves from $a$ to $a+1$, away from the observer $e$ at $a-1$. The robot $g$ at
  $a+1$ holds a stale decision to move to $a$. This is the pattern of Theorem 2, and it occurs
  whenever two adjacent robots swap.
- *Unavoidable gap:* if a second observer $h$ sits at $a+2$, one of $e$ and $h$ necessarily sees
  an empty node between the two move events. For $e$ the order must be "$g$ then $f$", and for
  $h$ it must be "$f$ then $g$".
- *Repair when $g$'s destination is determined:* the gap can be bridged by a handshake that costs
  more colours. Before leaving, $f$ publishes "my partner will arrive at my node", and $e$
  acknowledges and waits for an arrival tagged "swap".
- *When $g$'s destination is not determined:* this happens when $g$'s real view is symmetric, so
  the ASYNC scheduler chooses its direction at move time. Then nobody can tell $e$ whether $g$
  will come, once $f$ has left.
  - Only $f$ sees both $e$ and $g$.
  - If $f$ waits for $g$ to resolve, and $g$ is in the same situation with respect to $f$ (two
    adjacent robots, both with symmetric views), the two wait for each other.
  - If $f$ does not wait, the scheduler can send $g$ into $e$'s view after $e$ has acted.

So the obstruction to a generic simulation (reading R3) is concurrent moves, chosen by the
scheduler, of two adjacent robots that cannot be told apart locally. Two observations suggest this
does **not** give a separation in reading (R2):
- Such robots exist under ASYNC only in configurations that are symmetric enough for the scheduler
  to keep them in lockstep, for example a fully occupied uniform ring, or an edge-symmetric
  configuration with the axis between $f$ and $g$.
- In exactly those configurations, the SSYNC scheduler can also activate everybody with "no-op"
  directions: an inward swap, or a full rotation. So an SSYNC algorithm cannot force positional
  progress there either, and an ASYNC algorithm may simply not move, or pretend that the no-op
  happened.

This is an assessment, not a proof. Turning it into a simulation theorem needs, at least:
- the handshakes of (ii);
- a fairness mechanism (local mega-cycles) that survives groups merging with unrelated phases;
- quiescence for terminating tasks (Sim never stops changing lights, while terminating
  exploration requires that eventually no robot is enabled).

None of these is done here.

### 4.4 A trivial separation when tasks may constrain colours

**Proposition 3.** Take one robot, $\varphi = 1$, $c = 2$. Let the task be: the robot starts with
colour $W$, eventually leaves its initial node, and every configuration is either "$W$ on the
initial node" or "$G$ on a node other than the initial node". This is solvable under SSYNC and not
under ASYNC, with the same colours and visibility, and also with full visibility.

*Proof.*
- **Under SSYNC.** The rule "$W$: become $G$ and move" works, because the colour change and the
  move are one atomic step.
- **Under ASYNC.** The light changes at the end of Compute, which is a separate event from the
  Move. The first cycle that moves the robot therefore passes through "$G$ on the initial node"
  (if the colour changed in that cycle or earlier) or "$W$ off the initial node" (if not). ∎

Das et al. prove that LUMI$^S \equiv$ LUMI$^A$ with full visibility. The proposition contradicts
that only if tasks may mention colours, so their equivalence, and the question of Ooshita and
Tixeuil, concern tasks on positions. Under the literal definition of [Ooshita2022Ring] (a problem
is a set of sequences of coloured configurations), the answer is trivially "yes". That definition
is not the intended one.

Proposition 3 is a reading-(R1) statement. It says nothing about reading (R2): for $c' > c$
colours, a task on colours must first be re-specified through a projection of the colours, and the
argument above does not cover every such projection.

## 5. Computer checks

`search/ring-sync-sep/lsim_counterexample.py` (pure Python, under 1 second) does two things.
1. It computes, on a ring of 9 nodes, every configuration of $P$ reachable under SSYNC. The SSYNC
   scheduler is allowed every non-empty subset of the enabled robots in every round. The result is
   these five configurations:
   - $\{A@0, B@1, C@2\}$
   - $\{A@0, C@1, B@2\}$
   - $\{A@0, B@1, C@1\}$
   - $\{A@0, B@2, C@2\}$
   - $\{A'@0, B@2, C@2\}$
2. It executes the four steps of Theorem 2 with the LSim rules as written above. It reaches
   $\{A'@0, C@1, B@2\}$, which is not in that list.

On any ring with $n \ge 6$, $P$ never involves nodes outside $\{-1, \dots, 3\}$, so the size 9 is
immaterial.

**The referee's independent check.** `search/ring-sync-sep/review/replay.py` (written by the
referee from scratch, under a second per ring size) recomputes the SSYNC reachability, then
searches the ASYNC state space of LSim($P$) exhaustively, with Look, Compute-end (the light
changes) and Move as three separate atomic events, $\varphi = 1$, and every interleaving allowed.
The shortest violation has 8 events:
`Look(f) Look(g) Compute(f) Move(f) Look(e) Compute(e) Compute(g) Move(g)`, which is the
execution of Theorem 2 up to commuting the first two Looks. The same script finds the 23-event
violation of the two-phase variant LSim2. Rerun for this revision, with only the ring size
changed, on rings of 5, 6, 7 and 9 nodes: the target is never SSYNC-reachable, and both violations
(8 and 23 events) are found on every size. Hence $n \ge 5$ in Theorem 2.

## 6. Caveats

- **Theorem 2 refutes one simulation (and its two-phase repair LSim2), not the equivalence.** A
  cleverer ASYNC protocol (with partner handshakes, as in 4.3) might simulate this $P$. Theorem 2 is the ring analogue of FSYY's
  Lemma 11, not of a task separation.
- **Section 4.3 is unproved.** The enumeration of 3-cycles was done by hand for $\varphi = 1$, and
  longer cycles were not enumerated.
- **Lemma 1 is only a sufficient condition.** Its converse fails in general (Section 4.1). It
  assumes the usual interleaving semantics for ASYNC on graphs (atomic Look, light change and Move
  events). It also assumes that no robot acts on a half-done effect. Sim's light M ensures this
  only for the *old* node of a moving robot: a robot that is out of view before it moves and
  becomes visible on arrival (only its destination is visible) is not covered by M, and that is
  exactly the case of the edge $e \preceq g$ in Theorem 2.
- **Proposition 3 is deliberately trivial.** It is included only to fix the reading of the
  question.

## 7. What remains open

1. **Reading (R2) or (R3).** Either find a task on positions that is solvable under SSYNC with
   $O(1)$ colours and unsolvable under ASYNC with any finite number of colours (same $k$ and
   $\varphi$), or give a local synchronizer for rings with $O(c)$ colours. The synchronizer would
   need:
   - handshakes for departures (4.3 (ii));
   - fairness under merging;
   - quiescence for terminating tasks.

   The obstruction to watch is pairs of adjacent robots whose move directions the scheduler
   chooses (4.3).
2. **A ring analogue of FSYY's Theorem 19.** An easier positive target: a simulation for SSYNC
   algorithms that are "vicinity preserving" on the ring, or swap-free.
3. **Reading (R1).** With fixed $(k, c, \varphi)$, for example $c = 2$, $\varphi = 1$ and a task on
   positions, a search over small algorithms could settle a fixed-resource separation. It was not
   attempted within the computing budget.
4. **The grid lead.** Is exclusive perpetual grid exploration with $\varphi = 1$ solvable under
   SSYNC? Bramas et al. prove it impossible under ASYNC, so a "yes" would give the first
   separation for myopic luminous robots, on grids.
