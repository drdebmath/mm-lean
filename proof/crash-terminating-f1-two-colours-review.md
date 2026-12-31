# Referee report: `proof/crash-terminating-f1-two-colours.md`

Referee: independent agent, 22 October 2026. Scripts: `search/crash-f1-two/review/`
(`refsim.py`, `checks.py`, `weak.py`, `theoremF.py`, `alg2_enabled.py`). Total CPU used: about
5 s, on one core.

## 0. Verdict

| Claim | Verdict | Confidence |
|---|---|---|
| **Theorem 1.** PAIRS from $GWWG$ does terminating exploration with at most one crash, under FSYNC with $\varphi=1$, for $n\ge4$, where "terminating" means that no correct robot is enabled. | **Correct.** The hand proof (§4.2–4.3) is right for $n\ge6$. My own simulator confirms it for $4\le n\le 200$, for every crash (each robot, each time, before Look or between Compute and Move). | high (≈97%) |
| Time bounds: $\lfloor n/2\rfloor+1$ rounds without a crash, $n+1$ with one. | **Correct.** Checked exactly for $4\le n\le200$. | high |
| **Theorem 1′.** PAIRS+R4 terminates strictly: no robot at all, crashed robots included, is enabled. | **Correct.** The case list of §4.4 is complete. Checked for $4\le n\le200$. | high |
| **Corollary.** Algorithm 2 of [Ooshita2022Ring], unchanged and started from $GWWG$, has exactly the executions of PAIRS: `0WW` and `GWG` are never enabled. | **Correct.** The search covers every crash and phase, and every direction the adversary could choose. Neither rule is enabled for any robot, crashed or not, for $4\le n\le60$. | high |
| $c_T(1)=2$ (with Theorem B of `crash-terminating.md`) | **Correct.** | high |
| **Correction:** Theorem F of `crash-terminating-colours-f1.md` is false. | **Correct**, and the faulty step is located correctly. The list of statements that fall with it is **incomplete** (E1 below). | certain |
| Lemma H and Theorem C of `crash-terminating-colours.md`, and `Theorems/CrashTerminatingColours.lean`, are unaffected. | **Correct.** See §4. | high |
| Novelty | No published answer found (§5). | ≈85%, agree |

The main claims stand. The errors are minor and editorial (E1–E4).

## 1. The model (checked against the papers)

- **Views and guards.** [Ooshita2022Ring] §2.2 and §2.4: the view is $(c_r, M_{i-1}, M_i, M_{i+1})$,
  where $M_i$ includes the robot itself. A rule fires iff the forward or the backward view
  *equals* the guard.
  - So a single-colour middle column matches only a lone robot. The report's fact (T), that
    towers freeze, is the paper's convention and not an extra assumption.
  - Towers are allowed: Algorithm 2 itself ends in a tower (Fig. 2(g)).
  - Strong multiplicity detection is built into "multiset".
  - Symmetric views: the scheduler picks the direction. In [Ooshita2024Crash] §2.1 it does so
    "independently" for each robot.
  - No guard of PAIRS or PAIRS+R4 is symmetric, so no direction choice ever arises. My simulator
    branches on every symmetric moving view anyway.
- **Crashes** ([Ooshita2024Crash] §2.1).
  - A robot can crash "between two consecutive phases". After that it never changes colour or
    position, stays visible, and cannot be told apart from a correct robot.
  - In FSYNC every robot Looks at the same snapshot. So the only crash timings that differ are
    "before Look of round $t$" and "between Compute and Move" (new colour, no move).
  - I search both. Since PAIRS never changes a colour, they coincide for PAIRS, as the report
    says. For Algorithm 2 the Compute/Move crash matters only for `0WW`, which never fires.
- **Termination.** Def. 2 of [Ooshita2022Ring] reads "a suffix in which no robots are enabled".
  [Ooshita2024Crash] defines only perpetual exploration (Def. 1), and its §5 poses the
  terminating question without a definition.
  - The report's reading ("no correct robot enabled") is the brief's.
  - Theorem 1′ also meets the literal reading. So the result holds under both, and the
    definitional question does not matter.
- **Start and $n$.** The start is chosen by the algorithm, the same $GWWG$ for every $n$, and $n$
  is unknown. This is as in both papers.

## 2. Independent computer check

`review/refsim.py` was written from scratch from the paper's text, not from `sim.py`.

**How it works.**
- It matches guards as $(L,(X)S,R)$ against both frames, with the exact multiset of the own node.
- It raises an error if a view matches two rules.
- It runs a depth-first search over every adversary choice: whether and when to crash one robot,
  in which phase, and every direction for a symmetric moving view.
- The state is (positions, colours, crashed robot, visited set). Grey/black colouring detects
  non-termination: a cycle through which a correct robot is enabled.

**Results.**

| Rule set (from $GWWG$) | $n$ | Failures (unvisited or cycle) | Terminal states where a crashed robot is still enabled |
|---|---|---|---|
| PAIRS | 4–60 | 0 | 2 per even $n$ (Case A2 with $d(c)=0$ and its mirror), none for odd $n$ |
| PAIRS+R4 | 4–60 | 0 | 0 |
| Algorithm 2 (5 rules) | 4–60 | 0 | same as PAIRS |
| Algorithm 2 + R4 | 4–60 | 0 | 0 |

**Further checks** (`checks.py`, `weak.py`, `alg2_enabled.py`, `theoremF.py`):
- **Exact times.** PAIRS and PAIRS+R4 for $4\le n\le 200$, every crash $(r,c)$ with
  $c\le t_{\mathrm{ff}}+2$: 0 failures, the fault-free time is $\le\lfloor n/2\rfloor+1$, and the
  time with a crash is $\le n+1$. PAIRS leaves a crashed robot enabled in exactly 198 runs;
  PAIRS+R4 in none. Both counts are as the report says.
- **Weak multiplicity** (the content of a node seen as a set): 0 failures for $4\le n\le60$, for
  both rule sets. The report's caveat is right.
- **The simulator detects failures.**
  - Deleting `GWW` or `0WG` from PAIRS makes it fail for every $n\ge6$ or $n\ge7$.
  - Algorithm 2 with 3 robots from `WWW`, `GWW` and `GWG` passes without faults for
    $3\le n\le 39$, and fails with one crash on every size, as expected.
- **Algorithm 2 never uses its other two rules.** `0WW` and `GWG` are never enabled for any
  robot, crashed or not, in any reachable state ($4\le n\le60$).

**The authors' code.**
- `sim.py` and `try_r4.py` are correct for PAIRS.
- `alg2.py` checks only frozen configurations with an unvisited node. It has no cycle check, but
  it does not need one: once `0WW` and `GWG` never fire, the executions are those of PAIRS, which
  `sim.py` checks.
- Its `FIRED` wrapper also inspects crashed robots, which is harmless (it only makes the check
  stronger).

## 3. The hand proof

I checked every step of §4.2–4.4 line by line. The details:

- **(F) and the meeting.**
  - (F) is correct.
  - Even $n$: the meeting configuration is $W\,G\,G\,W$ and ends in two towers.
  - Odd $n$: it ends as $W\{G,G\}W$, and the $W$'s are frozen because the side column
    $\{G,G\}\neq\{G\}$.
  - Termination comes at $n/2-1$ (even $n$) or $(n-3)/2$ (odd $n$).
- **Case A1** ($a$ crashes at time $c$).
  - Node $c+2\ne -c$ because $n\ge 2c+4>2c+2$.
  - For $d(c)=1$, $b$ enters $m=-c-1$ and then freezes by Lemma S.
- **Case A2** ($a'$ crashes at time $c$).
  - For $c=0$, $b'$ starts adjacent to the crashed $a'$. Its first move is by mirrored R3, not by
    R2. The report's "B moves to $b'@c+3$, $b@c+4$" is still right, and Lemma T is used only
    afterwards.
  - For $d(c)\ge3$, $-c-2\ne c+4$ holds because equality means $d(c)=2$.
  - The arrival views $(\{W\},(G),\{G\})$ and $(\{G\},(G),\varnothing)$ match no guard, and
    neither does $(\{G,W\},(G),\varnothing)$.
  - The sub-cases $d(c)=2,1,0$ are all correct.
- **Coverage.** At every crash time the unvisited set is the far arc. The surviving team sweeps
  that arc before it stops.
- **R4 (§4.4).**
  - The view $(\{W\},(G),\{G,W\})$ arises only in A2 with $d(c)=0$ and in A1 with $d(c)\ge1$.
    The latter includes $d(c)=1$, where the swap happens at $m$; I checked this sub-case by hand.
  - R4 never fires without a fault, and it never fires in A2 with $d(c)\ge1$: the lone $a$ there
    sees $(\{G\},(G),\varnothing)$ and then $(\{G,W\},(G),\varnothing)$.
- **Small $n$.** The computer covers $n=4,5$.
  - $n=4$: everything is visited at time 0, and the $W$'s merge by R3.
  - $n=5$: both $G$'s move into node 4.

## 4. Theorem F of `crash-terminating-colours-f1.md`

**It is false.** PAIRS meets its hypotheses 1–3:
1. it contains (R1) and (R2) exactly as in its §3;
2. its only rules for an own colour $G$ are R1 and its mirror, so no blocked-leader view matches;
3. every guard has a single-robot middle column, so no tower view matches.

**The adversary of Theorem F, run on PAIRS** (`theoremF.py`). Here $T=16$ (the first time the
line diameter exceeds 33) and $N_0=62$. At time $T$ the positions are $-16,-15,18,19$, and the
gap arc is $[-14,17]$, 32 nodes.
- All 32 gap nodes were visited before time $T$.
- With the crash of the robot at $p_1$ at time $T$, every ring with $62\le n\le201$ is fully
  explored and terminates: for example $n=62$ by round 43 and $n=100$ by round 81.

**The faulty step** is in §4.5 ("Counting") and in the last paragraph of the proof of Theorem F.
The proof lists "the nodes visited before time $T$" among the visited nodes, and then asserts
without argument that the gap arc $[p_2+1,p_3-1]$ "is in none of these" / "was never visited by
anybody".

That is false in general, not only for PAIRS:
- The robots at $p_2$ and $p_3$ reached those nodes by unit steps from the pattern span $[0,L-1]$.
- So every gap node outside the pattern span lies on the walk of one of them.
- Hence at most the empty nodes of the initial pattern can be unvisited, i.e. at most $L-4$ nodes.
  This is far from the claimed $\ge31$.

The report's §4.6 gives this explanation correctly. The same false claim appears in the
statement of Lemma I ("covered everything except the gap arc").

**What else falls.** The report's list is: Theorem F, Lemma I (its counting part),
Consequence I.1, Remark F.3, Corollary F.2. All of these do fall. **E1 (the list is
incomplete).** The following fall as well:
- **Consequence I.2** ("the pair must survive the first passage"). PAIRS's pair is frozen at the
  first passage, and the algorithm succeeds.
- **Corollary F.1, items 2 and 3** (a successful table must match a blocked-leader view and a
  tower view). PAIRS matches neither.
- The **summary paragraph after the table** in that report's header: requirements (a)–(d) are
  all refuted by PAIRS.
- **§6**: its table row "our Theorem F shows that the obvious candidate tables fail", and items 2
  and 3 of its list.
- **§9**, wherever it builds on these statements.

**What still stands.** Lemma I's direction claim (the survivor travels away from the region and
laps the ring) and Lemma K (the shape of the passage) are correct as descriptions.

**Unaffected.**
- *Lemma H* (a parallel residue is refuted without any crash). It is correct: two parallel pairs
  translate rigidly, so the diameter is bounded. PAIRS is antiparallel, which is consistent.
- *Theorem C and Proposition D* of `crash-terminating-colours.md`.
  - Step 6 of Theorem C bounds the visited set before $T$ correctly, by $[-T,L+T]$, and its
    confinement does not need the gap to be unvisited.
  - Theorem C concerns $\kappa=2$ only for $f\ge2$.
  - Proposition D says only that the residue is two adjacent G–W pairs. PAIRS's residue has
    exactly that shape.
- `MobilityMatters/Theorems/CrashTerminatingColours.lean` formalises parts of Theorem C (depth
  calculus, pair behaviour, pigeonhole). It states Proposition D as "not formalised" and contains
  nothing from the f1 report.

**Files that state the old status and need an update** (main session):
- `README.md` line 187;
- `verify/survey/NEW-RESULTS.md` line 13;
- `AGENTS.md`, the paragraphs "crash-tolerant exploration needs … the smallest open case is
  $f=1$ with two colours" and "`proof/crash-terminating-colours-f1.md` (… not settled …)";
- the site page generated from `crash-terminating-colours-f1` by `site/build_reports.py`, after
  that report is corrected.

## 5. Literature

| Paper | Model | Result | Answers the question? |
|---|---|---|---|
| Ooshita & Tixeuil, Inf. Comput. 2022 (arXiv 1805.03965) | ring, $\varphi=1$, FSYNC/SSYNC/ASYNC, no faults, towers allowed | terminating: 3 robots with 2 colours under FSYNC (Alg. 2); 2 robots impossible | No: no crashes. It supplies the rules. |
| Ooshita et al., OPODIS 2024 (LIPIcs 12) | ring, $f$ crashes, $\varphi\ge1$ | perpetual: $f+2$ robots under FSYNC with $3f+2$ colours; §5 asks the terminating question | Poses it; no answer |
| Ooshita, Kakugawa, Kamei, Shibata, PDAA/CANDAR-W 2025 (IEEE 11318901) | same, perpetual | trade-offs $(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ | No: perpetual only |
| Ooshita, *Ring exploration of myopic luminous robots with visibility more than one*, Inf. Comput. 2023 | $\varphi\ge2$, no faults | — | No |

**Search.** One extended web search, plus Ooshita's publication page as returned by it. It
found no paper on crash-tolerant *terminating* exploration. The newest listed item is a 2026
SIROCCO paper on uniform deployment.

**Verdict.** Very likely new (≈85%).

**Not accessed:** DBLP, Google Scholar directly, and late-2026 proceedings.

## 6. Errors and fixes

- **E1 (the list of refuted statements).** §0 and §4.6 should also list Consequence I.2,
  Corollary F.1 (items 2 and 3), the header requirements (a)–(d), and §6 items 2 and 3 of
  `crash-terminating-colours-f1.md`. §7 item 4 should list `README.md` and
  `verify/survey/NEW-RESULTS.md` as well as `AGENTS.md`.
- **E2 (inconsistency).** The §0 table says "Hand proof for $n\ge8$", while §4.2 and Theorem 1
  say $n\ge6$. The proof is valid for $n\ge6$: odd $n$ needs $t_1\ge1$, i.e. $n\ge7$, and $n=6$ is
  even. Write $n\ge6$ throughout.
- **E3 (wording, §4.3 A2 with $c=0$).** In round 0, $b'$ moves by mirrored R3, because the
  crashed $a'$ is adjacent to it, and not by R2. The configuration stated is correct. Say "(R3 if
  $c=0$)" as in Case A1.
- **E4 (wording, §4.4).** "This view occurs in only three situations" is followed by a third item
  in which it does *not* occur. Say "two situations", and keep item 3 as a remark.

None of these affects the validity of Theorem 1, Theorem 1′, the Corollary, or the refutation of
Theorem F.
