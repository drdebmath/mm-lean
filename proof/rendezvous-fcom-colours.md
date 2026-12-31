# Rendezvous of two robots with external lights (FCOM), rigid ASYNC: 3 or 6 colours?

**Status (22 October 2026, revised after the referee report
`proof/rendezvous-fcom-colours-review.md`): not solved.** The gap 3–6 stays open in the model where
it is posed, where each robot has its own fixed unit and the units may differ. It also stays open
**with a common unit** under full ASYNC: there the honest bounds are again $3 \le c^\ast \le 6$.
What this report contributes:

1. **The common-unit sub-question is pinned down.** With a common unit, rigid moves and full
   ASYNC, the bounds are 3 (Otaka–Frei–Wada Thm 1 = Masuzawa et al. Thm 2(1)) and 6 (Masuzawa et
   al. Thm 10, specialised to equal units). Under the weaker CM-atomic ASYNC, 3 colours suffice
   with a common unit (Masuzawa et al. Appendix N, an informal argument). The common-unit,
   full-ASYNC case is a natural and perhaps easier sub-question; it settles nothing about the
   general one (Section 4.2).
2. **FSVY16 Thm 19 does not apply to FCOM robots as defined here.** Its Algorithm 5 relies on a
   permanent `terminate`, which an FCOM robot (oblivious, does not see its own light, no halting
   state) cannot implement. Read as "stay in this cycle", the algorithm fails: the referee found an
   explicit fair, even M-atomic, ASYNC execution in which the robots never meet (Section 4.2,
   `search/rendezvous-fcom/review/alg5_trace.py`).
3. **Four natural 5-colour simplifications of the 6-colour algorithm fail.** Each has an explicit
   adversarial execution; two of them fail already under FSYNC (Section 4.3).
4. **A tool searches the "class-rule" algorithms.** It is a counterexample-guided search over these
   algorithms against a finite under-approximation of the ASYNC adversary
   (`search/rendezvous-fcom/`). It finds no counterexample to the published 6-colour algorithm
   within its bounded adversary, and refutes the published 4-colour CM-atomic algorithm in full
   ASYNC, as the authors predict. A run that would settle 3 colours needs more than the 10
   CPU-minute budget (Section 7).

**Corrections applied (from the referee report).**

1. *Withdrawn:* the Proposition "with a common unit the answer is exactly 3" and the headline "the
   3–6 gap is entirely about disagreeing units". The upper bound rested on FSVY16 Thm 19, whose
   `terminate` an FCOM robot cannot implement. Replaced by the status 3–6 with a common unit under
   full ASYNC, and 3 under CM-atomic ASYNC (Masuzawa et al. App. N). The counterexample to
   Algorithm 5 is recorded (Section 4.2).
2. Literature table: Masuzawa et al. Appendix N added; FSVY16 Thm 19 marked as needing a permanent
   halting state (Section 2).
3. Section 4.3: `variants.py` finds *a* counterexample for each variant, not always the hand
   execution; cases 1 and 2 fail already under FSYNC; case 3 needs both robots in the same class at
   $D$ (e.g. equal units); case 4 is an actual round-robin execution and needs
   $\kappa_r(D) \ne \kappa_s(D)$, not merely different units.
4. Sections 5–6: the transitions dropped beyond denominator $2^K$ are now counted
   (`cutcount.py`); the fixed starting distance is stated; each run is attributed to the script
   that performs it; "accepts" is replaced by "finds no counterexample within the bounded
   adversary". The state count "at most about 200" was for the `known.py` run; the
   $\{1/4,1/2,1\}$ run has 1,221 states.
5. Section 6 caveat 1 and Section 7 updated (common-unit full-ASYNC case added as an open
   sub-question).

Survey entry: `problems/gathering.json`, variant `two-fcom-rigid`, open question *"Close the gap
between 3 and 6 colours [Masuzawa2026Disorientation]"* (triage item [117]).

---

## 1. The model

Masuzawa, Sudo and Wada (arXiv 2610.09713, Section 2) set the model, and the survey variant
follows it.

- **Robots and moves.** Two anonymous, deterministic point robots in the plane run Look–Compute–Move
  cycles. Moves are **rigid**: a robot always reaches its destination, along a straight line.
- **Lights (FCOM).** Each robot has a light with $c$ colours.
  - A robot sees only the *other* robot's light, never its own.
  - Only the light persists between cycles.
  - The light update takes effect at the end of Compute, before the Move.
  - "Keep" (no update) is an option separate from writing any colour.
- **Frames (VD+FUD).**
  - At every Look the adversary may rotate and reflect the robot's local frame
    (variable disorientation).
  - Each robot's **unit of distance is fixed** for the whole execution (fixed unit distance).
  - The two units may differ, and the robots do not know their ratio.
  - So a robot learns only the colour it sees and the distance $d_x = D/u_x$ in its own unit,
    plus the direction to the other robot, which is meaningful only up to reflection.
  - The older model of Flocchini, Santoro, Viglietta and Yamashita (FSVY16) has fixed frames and
    no unit agreement. It is a special case: it gives the adversary less power.
- **Scheduler.** Full ASYNC with no atomicity, under a fair adversary.
  - A robot can be seen while it moves.
  - A robot can be seen after it has looked but before it has updated its light, and between that
    update and its move.
  - A robot can compute from an old snapshot.
- **Task.** Rendezvous: from some time on, the two robots occupy the same point forever.
- **Initial state.** Non-quasi-self-stabilizing: both robots start with one designated colour, at
  any two distinct positions.
- **Measure.** The number of colours $c$.

**Known bounds in this model.**

| bound | colours | source | how |
|---|---|---|---|
| upper | 12 | FSVY16 Thm 15 (fixed frames, no unit agreement) | explicit algorithm |
| upper | **6** | Masuzawa–Sudo–Wada 2026, Thm 10 (VD+FUD) | NS-FCOM-6-color: three phase colours $C_0, C_1, C_2$ indexed by the distance class $\lfloor\log_2 d_x\rfloor \bmod 3$, an initial colour $I$, and two guard colours $M$ ("I am moving") and $N$ ("come to me") |
| lower | **3** | Otaka–Frei–Wada (arXiv 2408.09999, TCS 2026), Thm 1; restated as Masuzawa et al. Thm 2(1) | 2 colours fail already in rigid SSYNC, even with chirality, a common unit and fixed frames; every SSYNC execution is an ASYNC execution |
| upper, common unit, CM-atomic ASYNC only | 3 | Masuzawa–Sudo–Wada 2026, Appendix N | the FCOM reading of NS-FSTA-3-color; the authors note it does not extend to M-atomic (let alone full) ASYNC |

The open question is what $c^\ast \in \{3,4,5,6\}$ is. The same range $\{3,\dots,6\}$ is all
that is known when the units are equal, under full ASYNC.

## 2. The literature

I read the full texts of FSVY16, Masuzawa–Sudo–Wada 2026, Otaka–Frei–Wada, Okumura–Wada–Défago,
Heriban–Défago–Tixeuil and Défago et al. A literature subagent did a forward-citation and keyword
search (arXiv API, Semantic Scholar, web search) up to 21 October 2026.

| paper | model | result | answers the question? |
|---|---|---|---|
| Flocchini, Santoro, Viglietta, Yamashita, TCS 621 (2016), arXiv 1306.1956 | FCOM; fixed frames; own units | Thm 14: no L-algorithm in ASYNC, for any number of colours. Thm 15: 12 colours, rigid ASYNC. Thm 16: 3 colours, SSYNC. Thm 19: 3 colours, non-rigid ASYNC with $\delta$ known | gives the old upper bound 12. Thm 19 needs a permanent halting state (`terminate`, Alg. 5 line 20), which FCOM robots do not have; without it Alg. 5 fails (Section 4.2). So it does not settle the common-unit case |
| Masuzawa, Sudo, Wada, arXiv 2610.09713 (Oct 2026) | FCOM/FSTA; VD and VD+FUD; RSYNC to ASYNC | VD alone: FCOM ASYNC impossible for any number of colours (Thm 1(ii)). VD+FUD, rigid: 4 colours under CM-atomic ASYNC (Thm 9); **6 colours** under full ASYNC (Thm 10). The 3–6 gap is stated as open | gives the current upper bound 6. Does not close the gap |
| Masuzawa, Sudo, Wada, arXiv 2610.09713, **Appendix N** | FCOM reading of NS-FSTA-3-color; VD+FUD with a **common unit**; rigid; CM-atomic ASYNC | 3 colours suffice with a common unit under CM-atomic ASYNC (informal argument); fails without a common unit; the authors warn it is not claimed for M-atomic ASYNC | no: covers only the common-unit case and only CM-atomic ASYNC. Gives the CM-atomic row of Section 4.2 |
| Otaka, Frei, Wada, arXiv 2408.09999 (SIROCCO 2024; TCS 2026) | FCOM/FSTA, rigid SSYNC, chirality, common unit | 2 colours are impossible (Thm 1). The proof is informal (subcases 3 and 4 are described alike, an apparent typo) but clear, and Masuzawa et al. adopt it | gives the lower bound 3, also with a common unit |
| Okumura, Wada, Défago, OPODIS 2018 / TCS 979 (2023), arXiv 1804.01368 | external lights, L-algorithms, LC-atomic ASYNC | 3 colours rigid (non-quasi-self-stabilizing); 4 and 5 colours non-rigid; lower bounds for L-algorithms | no: L-algorithms are impossible in full ASYNC (FSVY16 Thm 14) |
| Défago, Heriban, Tixeuil, Wada, RAS 2023, arXiv 1907.09871 | model checking of colour-guarded L-algorithms | confirms the Okumura algorithms; they fail in full ASYNC | no: does not cover algorithms that use distance |
| Heriban, Défago, Tixeuil, ICDCN 2018, arXiv 1708.06183 | full lights (LUMI), non-rigid ASYNC | 2 colours, optimal | no (LUMI) |
| Viglietta, ALGOSENSORS 2013; Okumura–Wada–Katayama, arXiv 1707.04449 | full lights | 2–3 colours in ASYNC | no (LUMI) |
| Terai, Wada, Katayama, TCS 2023, arXiv 1811.12068 | gathering of $n$ robots, SSYNC | 3 external colours in SSYNC; repeats "12" for rigid ASYNC rendezvous | no |
| Flocchini, Santoro, Sudo, Wada, OPODIS 2023, arXiv 2311.03328 | separations between the models under atomic ASYNC variants | model separations, no colour counts | no |
| Kitamura–Sudo–Wada arXiv 2512.22770; Naito–Ninomiya–Wada arXiv 2508.19805; Ninomiya et al. arXiv 2610.17677; Frei–Wada PODC 2026 | two-robot landscapes; three-robot distinct gathering with a fixed unit | no colour bounds for FCOM rendezvous | no |

**Verdict.** The gap is open in the literature as of 22 October 2026, both with private units and
with a common unit under full ASYNC. Confidence: about 85–90%. The main risk is a very recent
preprint that is not yet indexed. (The referee re-ran an arXiv search and found nothing after
2610.09713 that touches FCOM colour counts.)

**What I could not access.**
- Semantic Scholar rate-limited the forward-citation query for arXiv 2610.09713. The arXiv
  author search found only arXiv 2610.17677 citing it.
- DBLP returned HTTP 429.
- The TCS 2023 version of Okumura et al. returned 403. I used the arXiv v1.
- I did not query Google Scholar directly.

## 3. The method

1. Extract the exact statement and model from the survey data and from the papers. Reconcile the
   two versions of the setting: fixed frames (FSVY16) and VD+FUD (Masuzawa et al.).
2. Ask which assumption the gap really depends on, starting with unit agreement (Section 4.2).
   (The first version claimed that unit agreement is decisive; that claim is withdrawn.)
3. Try to remove colours from NS-FCOM-6-color by hand, and check each attempt both by hand and
   with the search tool.
4. Build a finite abstraction of the problem and a counterexample-guided search over a structured
   class of algorithms (Section 5).

## 4. Results

### 4.1 The exact question

> In the FCOM model, with variable disorientation, a fixed but private unit of distance, rigid
> moves and fully asynchronous scheduling, starting from a designated colour: what is the least
> number of colours that solves rendezvous of two robots? It is known to be between 3 and 6.

The 6 holds for fixed frames as well, since that is a special case. So the question is also open
in the FSVY16 model, where the best published bound had been 12.

### 4.2 With a common unit: still 3 to 6 under full ASYNC

*This section replaces the withdrawn Proposition "with a common unit the answer is exactly 3".*

**Status.** Suppose two FCOM robots agree on the unit of distance; assume rigid moves, a
designated initial colour, and frames that may rotate and reflect at every Look.

| scheduler | bounds on $c^\ast$ | source |
|---|---|---|
| full ASYNC | $3 \le c^\ast \le 6$ | lower: Otaka–Frei–Wada Thm 1 (rigid SSYNC with chirality, a common unit and fixed frames; every such execution is admissible here). Upper: Masuzawa et al. Thm 10, specialised to equal units |
| CM-atomic ASYNC | $c^\ast = 3$ | lower: as above. Upper: Masuzawa et al. App. N (the FCOM reading of NS-FSTA-3-color), whose authors note that the common unit does not make it correct under M-atomic ASYNC |

So the common-unit, full-ASYNC case is a natural sub-question, possibly easier than the general
one, but it does not settle anything. Whether the 3–6 gap "is about disagreeing units" is
therefore unknown.

**Why FSVY16 Thm 19 does not close the common-unit case.** FSVY16 Algorithm 5 (3 colours Start,
Ready, Come; non-rigid ASYNC with $\delta$ known) looked like a 3-colour upper bound: knowing
$\delta$ amounts to a common unit, rigid executions are non-rigid ones, and every destination has
the form $\lambda\cdot$(other's position), so it is invariant under the frame changes. All of that
is correct. The gap is line 20: a robot that sees `Come` at distance 0 writes `Come` and
**terminates**. An FCOM robot cannot do that.

- An FCOM robot does not see its own light and is otherwise oblivious (FSVY16 §2: "by their next
  cycle they forget even the color of their own light").
- In Masuzawa et al. (§2.1–2.3) robots are activated forever, each action is a function of the
  snapshot only, and there is no halting state.

So `terminate` can only mean "stay in this cycle", and then the algorithm fails. The following
execution is due to the referee and is replayed with exact arithmetic by
`search/rendezvous-fcom/review/alg5_trace.py` (I re-ran it). Take $\delta = 1$, $r$ at 0, $s$ at
$3/2$, both in `Start`.

1. $r$ Looks, sees `Start` at $3/2 \in (1,2]$, becomes `Ready` and stays.
2. $s$ Looks, sees `Ready` at $3/2$, writes `Come`, with destination the midpoint $3/4$. Its move is
   delayed.
3. $r$ Looks, sees `Come` at $3/2$, writes `Ready` and moves to $3/2$, where $s$ still is.
4. $r$ Looks, sees `Come` at distance 0, and computes `Come` ("terminate", that is, stay).
5. $s$ performs its delayed move to $3/4$; $r$ writes `Come`. Both robots are `Come`, idle, at
   distance $3/4$.
6. From here both robots are activated together, forever:
   - (`Come`, `Come`, $d = 3/4$): both write `Ready` and move to the other robot, so they swap;
   - (`Ready`, `Ready`, $d = 3/4 \le \delta$): both write `Come` and stay (line 15 needs
     $d \in (\delta, 2\delta]$);
   - the pair is back at (`Come`, `Come`, $3/4$).

The execution is fair and the robots never meet. No robot Looks during a peer's Move, so it is even
M-atomic; it is not CM-atomic (steps 2–4). The referee's further checks
(`review/alg5_check.py`, `alg5_check_term.py`, `alg5_fixes.py`; finite discretised 1D adversary,
evidence only) find this cycle at once, find no bad cycle when `terminate` is a permanent halt,
and refute three one-line 3-colour repairs. So FSVY16 Thm 19 holds only for robots with a
permanent halting state, which is private memory beyond FCOM. This is a small finding in its own
right: **FSVY16 Thm 19 is false under the FCOM reading without halting.**

### 4.3 Four 5-colour simplifications of NS-FCOM-6-color fail

The rules of NS-FCOM-6-color are:

- $I$ gives $(C_\kappa, S)$;
- $C_j$ with offset $\Delta = \kappa - j \bmod 3$ gives $(M,H)$, $(M,O)$ or $(N,S)$ for
  $\Delta = 0, 1, 2$;
- $M$ gives $(\mathrm{Keep}, S)$;
- $N$ gives $(M, O)$.

Here $\kappa = \lfloor\log_2 d_x\rfloor \bmod 3$ is the robot's own distance class, S is stay,
H is the midpoint and O is the other robot's position. Each colour has a role that the natural
merges destroy. In each case below the adversary has an explicit execution; the referee replayed
all four with exact arithmetic (`review/variants_replay.py`). The tool of Section 5
(`variants.py`) finds *a* counterexample for each variant, but not always the hand execution: for
case 1 its nogood goes through $N$ rather than through the offset-1 swap.

| case | weakest scheduler for the counterexample | tool (`variants.py`, $a_r = 0.31$, $a_s = A + \varphi$) |
|---|---|---|
| 1. start in $C_0$ | FSYNC | counterexample for $A \in \{0, 2\}$, none for $A = 1$ |
| 2. merge $I$, $N$ | FSYNC | counterexample for every unit pair |
| 3. merge $I$, $M$ | genuine ASYNC ($s$ Looks while $r$ moves) | counterexample exactly when $\kappa_r(D) = \kappa_s(D)$ ($A = 0$) |
| 4. drop $N$ | round-robin, every cycle atomic | counterexample exactly when $\kappa_r(D) \ne \kappa_s(D)$ ($A \in \{1,2\}$) |


1. **Start in $C_0$, no $I$.** The adversary picks units with $\kappa_r(D) = \kappa_s(D) = 1$,
   so both robots see offset 1 (e.g. equal units and $D = 2$). Both apply $(M,O)$ simultaneously
   and swap places. Each then sees $M$, and the robots stay apart forever. This execution is
   FSYNC.

   This shows why passive initialization needs its own colour. The offsets are complementary
   (Lemma 2 of Masuzawa et al.) only when each robot has published its *own* class.

2. **Merge $I$ with $N$** into a colour $Y$ with rule $(M,O)$. Both robots start in $Y$, both move
   to the other's position, and they swap. Then both are $M$ and stay apart forever. This execution
   is FSYNC, for any units.

3. **Merge $I$ with $M$** into a colour $X$ with rule $(C_\kappa, S)$, which is used both as the
   initial passive rule and as the guard. The execution needs both robots in the same class at
   the starting distance, $\kappa_r(D) = \kappa_s(D)$ (for example equal units); the referee's
   replay uses $u_r = 1$, $u_s = 7/8$, $D = 3$.
   - Take the H/S case: $r$ moves to the midpoint and displays $X$, while $s$ shows $C_j$ with
     $j = \kappa_s(D) = \kappa_r(D)$.
   - While $r$ moves, the distance runs through $(D/2, D]$. This range crosses exactly one boundary
     of $s$'s classes.
   - The adversary lets $s$ look below that boundary. Then $s$ writes $C_{j-1}$ and stays.
   - Once at the midpoint, $r$ has class $j-1$ and sees $C_{j-1}$, so its offset is 0. It again
     displays $X$ and moves to the midpoint.

   Repeating this halves the distance forever. Both robots are activated infinitely often, and
   they never meet.

4. **Drop $N$:** offset 2 instead writes $C_{\kappa-1}$ and stays. This is the colour that makes the
   other robot's offset equal to 1, that is, "come".
   - Start from complementary offsets $(\Delta_r, \Delta_s) = (2,1)$, and let $r$ act first.
   - $r$ writes $C_{\kappa_r - 1}$. Then $s$ looks afresh and has offset 2. It writes
     $C_{\kappa_s-1}$ and stays.
   - Now $r$ has offset 0 and moves to the midpoint. At the halved distance the same pattern
     repeats.

   This is an actual round-robin execution (the robots alternate and every cycle is atomic), so
   the variant fails even under round-robin and hence SSYNC. Only $r$ ever moves, by halves, and
   rendezvous is never reached. The opening offsets $(2,1)$ arise from the start in $I$ exactly
   when $\kappa_r(D) - \kappa_s(D) \equiv 2 \pmod 3$; by symmetry the execution needs
   $\kappa_r(D) \ne \kappa_s(D)$, not merely different units (with $a_s = 0.77$ the units differ
   but the classes agree, and the tool reports no counterexample). The referee's replay uses
   $u_r = 1$, $u_s = 4$, $D = 5$.

The lesson: in full ASYNC a phase colour can be read *during* a move, at a distance one class
lower. Any colour whose rule *writes* a phase colour is therefore unsafe as a guard (case 3). Any
colour whose rule *re-encodes* a phase colour can be chained into infinite halving (case 4). The
6-colour algorithm avoids both by making $M$ write nothing and $N$ absorbing.

### 4.4 What is not settled

- No algorithm with 3, 4 or 5 colours is known.
- No lower bound above 3 is known.
- With a common unit, under full ASYNC, nothing better than 3–6 is known either (Section 4.2).
- The tool's single 3-colour survivor was an artefact of a weak adversary; Section 5 gives the
  details.

## 5. Computer checks

Code is in `search/rendezvous-fcom/`:
- `sim.py`: the abstraction;
- `known.py`: the published algorithms;
- `variants.py`: the four simplifications;
- `cegis.py`: the search;
- `cand.py`: re-checks a survivor;
- `cutcount.py` (added after the review): counts the transitions dropped at depth $K$.

The referee's independent scripts are in `review/` (not mine; not edited).

**The algorithm class ("class rules").** A robot's action depends on the colour it sees and on its
distance class $\kappa = \lfloor\log_2 d_x - a_x\rfloor \bmod m$. The action is a light update
(Keep or a colour) and a destination in {S, H, O}. At distance 0 the action is (Keep, S). This
class contains NS-FCOM-6-color ($m = 3$) and the 4-colour CM-atomic algorithm.

**The adversary.** It is an under-approximation of full ASYNC, so every counterexample is a real
ASYNC execution.

- It chooses the robots' unit offsets $a_x$ (unit $2^{a_x}$) from a finite list, including equal
  units. By default $a_r = 0.31$ and $a_s = A + \varphi$ with $A \in \{0,\dots,m-1\}$,
  $\varphi \in \{0.31, 0.77\}$.
- **The starting distance is fixed:** $D = 1$, with $a_r = 0.31$. So only one phase of $D$ relative
  to $r$'s class boundaries is tried; only the ratio of the units varies.
- It interleaves the events Look, Write (end of Compute) and Move, where a Move advances by a
  fraction in $\{1/4, 1/2, 1\}$ of the remaining path. So a robot can be seen before its write,
  between its write and its move, in the middle of its move, or at the end.
- Snapshots go stale freely.
- **Depth cut.** A transition whose normalised coordinates have a denominator above $2^K$ is
  dropped silently: it is neither explored nor reported. This keeps the state space finite but
  means that "no counterexample" only covers executions that stay on the $2^{-K}$ grid. The
  counts are in the table below.

**States and counterexamples.** States are normalized by translation, reflection and scaling by
$2^{m}$, which preserve every class. A counterexample is a reachable strongly connected component
that contains no rendezvous state and contains a Look by each robot. This gives a fair infinite
execution without rendezvous.

**Search loop.** A SAT solver (CaDiCaL via `python-sat`) proposes a rule table. Each
counterexample forbids the combination of rules its execution uses.

**Validation.** Wording: "no counterexample" below means *the tool finds no counterexample
within the bounded adversary*; it is not a proof of correctness. Counts from `cutcount.py`
($K = 6$; the six unit pairs of the default list).

| run | script | algorithm | verdict | states | transitions cut at $2^K$ |
|---|---|---|---|---|---|
| fractions $\{1/2,1\}$ | `known.py` | NS-FCOM-6-color | no counterexample, all 6 unit pairs | 220 ($A = 0$), 58 ($A \ge 1$) | 14 ($A = 0$), 0 ($A \ge 1$) |
| fractions $\{1/2,1\}$ | `known.py` | NS-FCOM-4-color (CM-atomic) | counterexample, all 6 unit pairs | – | 3,177–3,479 |
| fractions $\{1/4,1/2,1\}$ | `variants.py`, first line | NS-FCOM-6-color | no counterexample, all 6 unit pairs | 1,221 ($A = 0$), 156 ($A \ge 1$) | 850 ($A = 0$), 28 ($A \ge 1$) |
| fractions $\{1/4,1/2,1\}$ | `cutcount.py` only | NS-FCOM-4-color | counterexample, all 6 unit pairs | – | 6,558–7,119 |

- The counterexamples to the 4-colour algorithm are sound whatever is cut, since every explored
  transition is a real ASYNC step. This matches the authors' remark that it needs CM-atomicity.
  The referee's independent checker (`review/class_check.py`: exact $\kappa$, rational units,
  fractions $\{1/4,1/2,3/4,1\}$, eight unit ratios including equal units) confirms both
  verdicts, and also that the 4-colour algorithm has no bad cycle under CM-atomic ASYNC. Its bad
  cycle in full ASYNC is genuine: $r$ Looks while $s$ is part-way through its initial $I$-move and
  so sees $C_0$ at a different class.
- For the 6-colour algorithm, the cuts (up to 850 transitions on 1,221 states) make "no
  counterexample" a weak sanity check. The referee's checker cuts about 45–2,600 transitions on
  these runs.

**3 colours, $m = 2$.**
- A first run with a strong adversary was stopped after 1,400 refutations to respect the CPU
  budget.
- A second run used a deliberately weak adversary: depth $K = 3$, fractions $\{1/2, 1\}$, at most
  1,500 states. It produced one survivor:

  | seen colour | class 0 | class 1 |
  |---|---|---|
  | 0 | $(1,S)$ | $(1,O)$ |
  | 1 | $(2,H)$ | $(2,O)$ |
  | 2 | $(\mathrm{Keep},S)$ | $(0,H)$ |

- `cand.py` refutes this survivor for all 10 unit pairs of a stronger adversary ($K = 6$,
  fractions $\{1/4,1/2,1\}$).
- So this is evidence, not proof, that 3 colours with $m=2$ fail. A completed run with the strong
  adversary would turn it into a proof *for the class-rule algorithms with $m=2$*.

**CPU used.** About 9 CPU-minutes on one core for the first version, plus under half a minute for
the revision (`cutcount.py`, re-running `variants.py` and `alg5_trace.py`).

## 6. Caveats

- **The first version of Section 4.2 relied on FSVY16 Algorithm 5 without re-checking it, and was
  wrong:** Algorithm 5 needs a permanent halting state that FCOM robots lack (Section 4.2). The
  revised Section 4.2 relies only on published bounds: Otaka–Frei–Wada Thm 1 (informal but
  clear), Masuzawa et al. Thm 10, and Masuzawa et al. App. N, whose CM-atomic positive argument
  is a short informal paragraph that I have not re-verified.
- **The class-rule algorithms are a strict subset of all algorithms.** A general algorithm may use
  the real value of $d_x$ (not just $\lfloor\log_2 d_x\rfloor \bmod m$), other step sizes, and
  moves off the line. So even a complete UNSAT result would be a lower bound only for that class.
- **The adversary is under-approximated,** with finitely many intermediate points, unit offsets,
  one fixed starting distance, and a bounded depth beyond which transitions are dropped silently
  (counts in Section 5). Its "no counterexample" verdicts are not proofs. The 3-colour survivor
  above shows this concretely.
- **The four failed simplifications are not a lower bound.** They show only that the 6-colour
  design does not shrink by a local edit.

## 7. What remains open

1. **The question itself:** is $c^\ast$ equal to 3, 4, 5 or 6 for VD+FUD, or for fixed frames with
   private units, rigid full ASYNC, from a designated colour?
2. **The common-unit sub-question.** With a common unit, rigid moves and full ASYNC (or even
   M-atomic ASYNC), is $c^\ast$ equal to 3? Known: $3 \le c^\ast \le 6$; 3 under CM-atomic ASYNC
   (Masuzawa et al. App. N). A 3-colour algorithm here cannot be FSVY16 Algorithm 5 without a
   halting state (Section 4.2), nor the FCOM reading of NS-FSTA-3-color (the authors' own
   warning). A lower bound of 4 here would also give 4 in the general model.
3. **A proposed larger experiment, not run because it is over budget.** Run `cegis.py` for
   $k \in \{3,4\}$ colours and $m \in \{2,3,4\}$ classes, with the strong adversary (`cand.py`
   settings: $K = 6$, fractions $\{1/4,1/2,1\}$, 10 unit pairs). Add destinations "away"
   ($\lambda=-1$) and "3/4" to widen the class, vary the starting distance, and report the cut
   transitions.
   - Estimate: 30–120 CPU-minutes per $(k,m)$ for $k = 3$, and several CPU-hours for $k = 4$,
     $m = 3$, on one core.
   - Outcome: either a 3- or 4-colour candidate to prove by hand, or a class-restricted lower
     bound.
4. **A general lower bound of 4** would need an adversary argument that handles algorithms
   depending on the real distance. A natural line combines:
   - Masuzawa et al.'s normalization with equal units, which makes the execution symmetric;
   - the stale-snapshot trick of FSVY16 Thm 14;
   - the fact (Section 4.3) that a halving move always crosses one class boundary of the observer.

   I have no such argument.
5. **The self-stabilizing and quasi-self-stabilizing versions** have no finite upper bound below 12
   in Masuzawa et al.'s table ("3–?").
