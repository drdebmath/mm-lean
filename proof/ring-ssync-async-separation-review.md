# Referee report: `ring-ssync-async-separation.md`

Referee's own code: `search/ring-sync-sep/review/replay.py`. It was written from scratch and
does not import `lsim_counterexample.py`. It runs in well under a second per ring size.

**Overall verdict.** The report is honest about its status ("not solved"). Its main technical
claim, Theorem 2, is **correct**: I replayed it independently and checked it by exhaustive search.
It is also more robust than the report says (see T2-c). Proposition 3 is **correct** and scoped
properly. Lemma 1 is **incorrect as stated in both directions**. Theorem 2 does not depend on it,
but it needs repairs before it can be cited. Three corrections concern the literature:
- one FSYY theorem is described with its hypothesis inverted;
- one D'Emidio et al. entry is unverified;
- one row is missing.

The literature verdict (open, about 85%) stands.

## 1. The model (Section 1)

I checked it against Ooshita–Tixeuil (Inf. Comput. 2022, Section 2.1) and Das et al. (TCS 2016,
Section 2). The report's model is accurate:
- **Ring and robots.** The ring is anonymous and unoriented, and the robots do not know $n$.
- **Light.** The light is visible to the robot itself and to others, and the robots have no other
  persistent memory.
- **View.** A robot sees the multisets of colours on its nodes, so it detects towers. It cannot
  tell its forward view from its backward view, and the scheduler picks the direction when the
  view is symmetric.
- **Light change.** The colour changes at the end of Compute, in both papers.
- **Move.** A move is one hop. In Ooshita–Tixeuil, configurations are defined at instants, so a
  move is atomic on the graph. In Das et al. (plane), moves are not atomic and may be non-rigid.
- **Outdated views.** Ooshita–Tixeuil say explicitly that under ASYNC "a robot r can move based on
  an outdated view observed previously by r", so outdated views are allowed.
- **Problems.** A problem is a set of executions over coloured configurations (Ooshita–Tixeuil
  Section 2.2).

**No errors.** One small point: Das et al. assume that robots start at distinct points, while
Ooshita–Tixeuil let the algorithm choose the start, towers included. This does not matter for any
claim.

## 2. Proposition 3 (colour-constraining tasks)

**Verdict: correct.** The separation is real but trivial, and the report draws the right
conclusion from it.

- **Under SSYNC.** A full cycle is one atomic step, so the configuration goes from $W$@initial
  node straight to $G$@another node, with nothing in between. The single robot is isolated, its
  view is symmetric, and the scheduler picks a direction. Either direction is fine.
- **Under ASYNC.** The Compute-end event and the Move event are separate events, and the
  scheduler may put an instant between them (Ooshita–Tixeuil, "the scheduler executes phases").
  So the first cycle that moves the robot exhibits either $G$@initial or $W$@elsewhere. The case
  analysis in the report is complete.
- **Robots that stay.** A cycle that does not move cannot help: the robot must eventually leave.
- **Does it trivialise the question?** No. The survey's question is posed about the exploration
  bounds, which are positional tasks. Das et al.'s equivalence $S^{O(1)} \equiv A^{O(1)}$ is
  stated with *more* colours ($S^k \subseteq A^{5k}$). With a different number of colours, a task
  "on colours" is not even well defined without a projection. So Proposition 3 really concerns
  reading (R1) with colours in the task. The report says so, and its conclusion (read the question
  for tasks on positions) is the right one.
- **Suggested addition (minor).** State explicitly that Proposition 3 says nothing about (R2):
  for $c' > c$, the task must first be re-specified through a projection of the colours, and the
  report's argument does not cover every such projection.

## 3. Lemma 1 (the precedence-graph criterion)

**Verdict: false as stated, in both directions.** It can be repaired. Theorem 2 does not use it:
Theorem 2 is proved by direct SSYNC enumeration, and the edges listed after the proof are only
illustrative.

### 3a. The "if" direction fails when only the destination of $f$ is visible

The edges are defined from $C(f)$ and $M(f)$ uniformly. The half-done hypothesis only excludes
Looks that *show robot $f$*. Suppose $f$'s old node is outside $e$'s view and its new node is
inside. Then a Look with $C(f) < L(e) < M(f)$:
- does not show $f$, so the hypothesis holds;
- creates no edge at all, neither strict ($M(f) > L(e)$) nor weak ($L(e) > C(f)$);
- yet forces $e$ to be in a round no later than $f$'s round.

**Concrete instance** (ring, $\varphi = 1$). Robot $e$ is at 0, $f$ at 2 moving to 1, and $h$ at
1. The events happen in the order $C(f)$, $L(e)$, $M(f)$, $L(h)$, $C(e)$, with $e$'s effect at
node 0 and $h$'s effect at node 1. The edges are:
- $f \prec h$, because $h$ saw $f$ arrive;
- $h \preceq e$, because $L(h) < C(e)$ and node 0 is in $h$'s view;
- $e \preceq h$ or $h \prec e$, depending on when $h$'s effect happens.

There is no cycle through a strict edge, so the lemma groups $\{f\}$ before $\{e, h\}$. But $e$'s
Look saw node 1 empty. In fact no grouping exists: $e \le f < h \le e$.

**Fix.** Define the edges by the times of the parts of $f$'s effect that are *visible to $e$*:
- the colour change at the old node (time $C(f)$), visible if the old node is in view and the
  colour actually changes;
- the departure (time $M(f)$), visible if the old node is in view;
- the arrival (time $M(f)$), visible if the new node is in view.

Then set:
- **strict** if $L(e)$ is after the last visible part;
- **weak** if $L(e)$ is before the first visible part;
- **half-done** otherwise, and that case is the one excluded by the hypothesis.

### 3b. The "only if" direction fails for null or invisible effects

**Null activations.** An activation whose $P$-output is null (no colour change, no move) still
"lands in the view" of every neighbour under the report's definition. So it gets strict and weak
edges, although it can be placed in any round.

Example: $g \preceq f \prec e \preceq g$, with $f$ null and $e$, $g$ genuine:
- this is a cycle through a strict edge;
- yet $\{e, g\}$ as one round, with $f$ anywhere, is a valid grouping.

In a simulation most activations are null, so this matters.

**Anonymity.** For anonymous robots with multiset views, two effects can cancel in a view, for
example two equal-coloured robots swapping. Strict edges then do not force any order.

**Fix.** Restrict the edges to activations whose visible effect changes $e$'s view. Then claim
only the "if" direction (a sufficient condition), or prove the converse under an explicit
"effects are distinguishable" assumption.

### 3c. Smaller points

- **"The discrete analogue of FSYY's conditions."** This is loose. FSYY have *five* properties:
  stationarity, pairwise alignment, consistency, serializability and naturality. They are
  sufficient in general, and necessary only against a randomised adversary with non-rigid moves
  (FSYY Theorem 1 and Theorem 10). **Fix:** say "in the spirit of".
- **Interaction with Sim.** The remark in Section 6 says "Sim's light M keeps robots from acting
  on a visible half-done effect". This is true for the *old* node only. Case 3a, where the robot
  is invisible before it arrives, is exactly the case that M does not cover.

## 4. Theorem 2 (LSim is unsound on rings with $\varphi = 1$)

### T2-a. Transcription of Sim

I compared the report's rules with Das et al., Figure 1 (and with Figure 2 and the text of
Section 3.1.1). They match rule for rule:
- T → M when all others are in {T, S} (executing $P$, even when $P$ is null);
- T → W when some other robot is in M;
- M → S when no other robot is in T;
- S → F when all others are in {S, F};
- F → T when all others are in {F, T};
- W → T when no other robot is in M.

The simulated colour is set at the end of Compute together with M, as in the proof of Theorem 3.5
(the secondary light). The localisation "∀r ≠ x" → "∀ visible r ≠ x" is the literal one.

### T2-b. Independent replay and SSYNC enumeration

`review/replay.py` implements its own SSYNC reachability, which allows every non-empty subset of
the enabled robots and every direction choice for symmetric views. It finds exactly the report's
five configurations. The target $\{A'@0, C@1, B@2\}$ is **not** among them.

It then does an **exhaustive** breadth-first search of the ASYNC state space of LSim($P$):
- Look, Compute-end (the light changes) and Move are three separate atomic events;
- $\varphi = 1$;
- every interleaving is allowed.

The shortest violation it finds is
`Look(f) Look(g) Compute(f) Move(f) Look(e) Compute(e) Compute(g) Move(g)`. This is the report's
execution, up to commuting $f$'s Look with $g$'s, and it reaches the target. The result is the
same on rings of 5, 6, 7 and 9 nodes, so "$n \ge 6$" in the statement is conservative ($n \ge 5$
works).

I also verified the report's Lemma-1 edges for this execution by hand ($g \preceq f$,
$f \prec e$, $e \preceq g$). They are correct; the edge $e \preceq g$ is of the "only the
destination is visible" kind, but it is fine here because $L(e) < C(g)$.

**Wording fix.** "After four events" should read "after four steps (eight atomic Look,
Compute-end and Move events)".

### T2-c. Is LSim the natural localisation, or is there an obviously better one?

The report says LSim is "the only local reading". That is true of the literal quantifier
replacement, not of local simulations in general. The obvious repair is a **two-phase** variant,
which targets the mechanism directly ($f$ leaves $e$'s view in the cycle in which it commits).
I call it LSim2:
- **T → Mc:** commit the simulated colour and the destination, and do not move;
- **Mc → Mv:** move, once no visible robot is in T;
- **Mv → S:** once no visible robot is in T;
- **W:** wait while any visible robot is in Mc or Mv.

I made LSim2 *stronger* than any real protocol: the destination is stored as an absolute node, an
oracle that an unoriented ring does not provide. The exhaustive search **still finds a violation**,
with 23 events, reaching the same configuration $\{A'@0, C@1, B@2\}$. Here is what happens:
- $f$ and $g$ both commit;
- $f$ sees $g$ in Mc (not T) and moves away;
- $e$ becomes isolated, returns from W to T, and fires vacuously;
- only then does $g$ arrive at node 1.

So the counterexample refutes the obvious repair as well. What it does not refute is a genuine
partner handshake of the kind in Section 4.3 (ii), in which $f$ may not leave until $g$ has
*moved*. The report itself identifies that handshake as the open part. A local synchronizer must
also let an isolated robot act eventually, or fairness fails, so "e fires vacuously" cannot be
forbidden outright.

**Suggested change.** Replace "this is the only local reading" with "this is the literal local
reading". Add the LSim2 observation, which strengthens the theorem.

### T2-d. Scope

The theorem is correctly scoped in Section 6. It refutes one simulation (and, per T2-c, its
two-phase repair), not the equivalence.

## 5. Section 4.3 (analysis)

It is labelled as an assessment and not a theorem. I checked one claim: the "unavoidable gap" for
a swap with observers on both sides. It is correct. If $f$ moves first, node $a$ is empty; if $g$
moves first, node $a+1$ is empty.

The claim that there are "only two shapes" of 3-cycles was not machine-checked by the authors and
not by me. The report says so. No change is required beyond keeping the label.

## 6. Literature

| Item | Check | Verdict |
|---|---|---|
| Das et al. TCS 2016 | Read: Figure 1, Theorems 3.1, 3.2, 3.5 and 3.6, $S^k \subseteq A^{5k}$; every Sim quantifier ranges over all robots | Correct |
| FSYY arXiv:2006.03249 (v2, Aug 2020, no journal version found) | Read the full text | **Error.** The report says "Thm 12: no colour-based synchronizer works for visibility-preserving algorithms". The paper's own statements conflict. Section 4.2 opens with "no color-based synchronizer for an arbitrary visibility preserving algorithm". But the example (Lemma 11: $r_1$ leaves $r_4$'s view) is *not* visibility preserving. The conclusion says the impossibility holds "if the algorithm is not visibility preserving", and that it is "open whether there exists a color-based synchronizer … for visibility preserving algorithms". **Fix:** state Theorem 12 as "no colour-based synchronizer for algorithms that are not visibility preserving (five robots, rigid moves)". Also say that FSYY's five conditions are sufficient, and necessary only against a randomised adversary (Theorem 10), rather than "characterise". Lemma 11, Theorem 19 (5 colours, vicinity preserving) and "general question open" are correct. |
| Kirkpatrick et al. (PODC 2021 / DC 2024) | Abstract | Correct: OBLOT, bounded vs unbounded asynchrony, Cohesive Convergence |
| Feletti et al. SAND 2024 | Local copy | Correct as far as checked: opaque robots, asynchrony issue |
| D'Emidio et al. Inf. Comput. 2018, "LUMI$^S \equiv$ LUMI$^A$ on graphs" | Not verified by me. It is quoted second-hand (via Sharma–Goswami–Sau). | **Gap.** Check the primary source, or mark it "as quoted in". If true with *full* visibility on graphs, it is the right comparison point. |
| Forward citations, 2024–2026 | Extended web search for myopic luminous robots with ASYNC and SSYNC, and luminous synchronizers with limited visibility | Nothing new that answers the question. **Missing row:** Kamei, Lamani, Ooshita, Tixeuil, Wada, *Gathering on rings for myopic asynchronous robots with lights* (OPODIS 2019; Theory Comput. Syst. 2025). It is myopic LUMI on rings under ASYNC, with no SSYNC/ASYNC separation. Add it as "No". |

**Verdict on the literature claim.** I agree that the question is open. My confidence is similar,
about 85%. I could not access the full text of the Kamei et al. journal version (Springer
paywall). Like the authors, I could not access DBLP or Google Scholar forward-citation lists.

## 7. Required corrections (summary)

1. **Lemma 1:**
   - redefine the edges by the times of the visible parts of an effect (3a);
   - restrict the edges to view-changing activations, or state only the "if" direction (3b);
   - adjust the remark in Section 6 on M accordingly.
2. **Section 2, FSYY row:** fix the hypothesis of Theorem 12 (*not* visibility preserving), and
   "characterise" → "sufficient, and necessary against a randomised adversary".
3. **Section 2:** verify the D'Emidio et al. row or mark it as second-hand. Add Kamei et al. 2025.
4. **Section 4.2:**
   - "the only local reading" → "the literal local reading";
   - "four events" → "four steps (eight atomic events)";
   - optionally, $n \ge 5$;
   - optionally, add the two-phase-variant observation (T2-c).
5. **Section 4.4 (optional):** one sentence noting that Proposition 3 is an (R1) statement, and
   that a colour-task for $c' > c$ needs a projection.

None of these affects the report's headline status. The question stays open, and Theorem 2 stands.
