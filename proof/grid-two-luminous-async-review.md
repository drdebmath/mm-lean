# Referee report: two luminous robots on a grid under ASYNC (`proof/grid-two-luminous-async.md`)

Referee for `proof/grid-two-luminous-async.md` and `search/grid-async2/`. My own scripts are in
`search/grid-async2/review/`. Total CPU time was about 4.5 minutes on one core.

## Verdicts

| claim | verdict |
|---|---|
| (0) The survey's open question comes from a transposed row in Table 1 of [B24]. [6], Section 7.2, already sketches 2 robots with 3 colours under ASYNC with $\varphi = 2$. | **Confirmed.** The transposition is **still present in the TCS 2026 journal version**, which the report could not access and which I read. |
| Model (Section 1) | **Correct.** It matches [B24], Section 2, and the journal version, Section 2. Two wording points are listed below. |
| (A) $\mathcal C_3$ explores every grid with at least 3 rows and 3 columns perpetually under ASYNC | **Proved.** I re-implemented it independently and model-checked it under three colour-timing semantics. I checked the case analysis by hand. One proof step needs rewording (Step 1). |
| (B) Under SSYNC, two colours are not enough for cohesive algorithms | **Proved in substance, with presentation gaps.** The key step (the star of three shapes) is correct, and so is the finiteness-and-symmetry argument near walls and corners. Four gaps need fixing, none fatal (B1–B4). The remark in Section 7, item 1, overclaims (B5). |
| Literature | **Adequate.** One gap is now closed: the TCS 2026 version is accessible and keeps the transposed row. I found no newer result on two robots under ASYNC with chirality. |

Confidence: (0) high; (A) high; (B) medium-high, and high once B1–B4 are written out.

## 1. Claim (0): literature and survey

- **[6], Bramas, Lafourcade and Devismes, TCS 2023** (local copy `Bramas2023Chirality.pdf`), Section 7.2,
  lines 952–966. The quotation in the report is accurate: "Algorithm $V^{one}_{32}$ can be easily
  modified to work in the asynchronous model, yet using visibility range two … each move of the
  synchronous algorithm is emulated with exactly two moves". The introduction (lines 172–175) also
  announces "a simple transformation to make $V^{one}_{32}$ work in the fully asynchronous setting
  (ASYNC), yet under visibility range two". That is 2 robots and 3 colours, as a sketch with no proof.
- **[B24], SSS 2024** (HAL hal-04620468v1, local `Bramas2026AsyncGrid.pdf`), Table 1: the row is
  "Yes | 2 | 3 | 2 | [6]" under the header *Chirality, Visibility, # Robots, # Colors*. [6] contains no
  algorithm with 3 robots and 2 colours. Its only three-robot algorithm, $V^{two}_{13}$, is oblivious and
  FSYNC. So the row is a transposition of (2 robots, 3 colours). The text below the table says the row
  refers to "a modified version of a synchronous algorithm", which is the Section 7.2 sketch.
- **TCS 1082 (2026) 116072, the journal version** (author copy at
  `https://sancy.iut.uca.fr/~durand/docs/TCS26.pdf`, 21 pages; I read the table and the introduction).
  Table 1 still has "Yes | 2 | 3 | 2 | [12]", where [12] = [6]. The introduction repeats the same
  sentence. **The transposition persists in the journal version.** Fix: in Section 2 of the report,
  replace "Not accessed … unknown" with this fact and the URL. Also update the corresponding bullet in
  Section 6.
- **Nagahama, Ooshita and Inoue, IJNC 2022**, Section 1.1, reads [6] the same way: "two robots with
  $\varphi = 2$ and six colors in the SSYNC and ASYNC models" (terminating). Confirmed.
- **Survey data** (`exploration-luminous.json`, variant `grid-async-perpetual-chirality-phi2`):
  - The result entry says "agents 3, colours 2", with the note "as reported in Table 1 of
    [Bramas2026AsyncGrid]". The open question is exactly the one quoted.
  - The report's correction in Section 7, item 4 is right. One more field needs it: the
    `optimality.agents` note ("two against three") should say "tight: two".
- Remark in the report: $V^{two}_{22}$ travels with shape adj or str2, and the distance is the turn bit.
  This is confirmed by [6], Section 5.1 (lines 767–779).

## 2. Model

- **ASYNC.** [B24] and the journal version, Section 2:
  - Look and Move are instantaneous, so a robot is always seen on a node.
  - Compute is atomic; the colour is applied at Compute, and the move uses the snapshot of the last
    Look.
  - At most one robot performs a phase at each instant.
  - The report's model agrees.
- **Self-inconsistent rotations, visibility, exclusivity.**
  - The transformation set is the four rotations under chirality. A new transformation may be chosen
    at each Look.
  - The visibility $\varphi$ is in graph (Manhattan) distance, with missing nodes visible as walls.
  - Exclusivity means no shared node and no swap.
  - All of this agrees with the report.
- **Starts.** "Every placement of an adjacent (F, L/R) pair" is locally defined. It matches the
  starting pattern of $V^{one}_{32}$ in [6].
- **Wording point 1.** Section 1 says "At most one robot performs a phase at each instant" as if it
  were a modelling assumption. In [B24] it is a reduction made without loss of generality. This is
  harmless.
- **Wording point 2.** [B24] requires $L, C \ge n$. Theorem A needs $L, C \ge 3$, which is stricter for
  $n = 2$. The report states this (Section 6), so it is fine.

## 3. Theorem A

### 3.1 Independent re-implementation and checker

I wrote `review/c3_indep.py` from the text of Section 4.1 only, without reusing `alg.py` or
`check.py`. It differs from the authors' checker on purpose:

- Directions are complex numbers. At **every Look the checker branches over all four rotations** chosen
  by the adversary, instead of asserting equivariance. So non-equivariance would appear as extra
  behaviour. The count of views with more than one global decision was 0 everywhere.
- Null cycles are real Look, Compute and Move transitions, not self-loops.
- The pending snapshot's decision is stored at Look. Three **colour-timing semantics** are offered:
  - colour applied at Compute (the [B24] semantics);
  - colour applied at Move;
  - Look and Compute merged.
- The checker reports:
  - the maximum distance between the robots;
  - the number of reachable states, including intermediate phases, in which both robots are enabled
    at once, using the current positions and colours. This tests the "at most one enabled" lemma,
    including the moments after a colour change and before the move.
  - for every node $u$, whether a reachable strongly connected component that avoids $u$ contains
    transitions of both robots (a fair cycle).

Results (files `review/run_*.txt`):

| run | grids | outcome |
|---|---|---|
| Compute timing | all $W \times H$ with $3 \le W, H \le 12$ (100 grids), plus $3\times20$, $20\times3$, $4\times17$ | no collision or swap, no move off the grid; non-equivariant views 0; maximum distance 2; states with both robots enabled 0; no fair cycle avoids a node |
| Move timing; merged Look and Compute | $3\times3$, $3\times5$, $4\times4$, $5\times3$, $5\times6$, $7\times4$, $7\times9$ | same |
| $2\times5$, $5\times2$, $2\times2$ | | ambiguous follower view, as the report states |

`review/mutants.py` shows that my checker is not vacuous. It rejects four broken variants on $4\times5$
and $5\times6$, all with unvisited nodes:
- the corner rule C removed;
- rule P never fires;
- the follower takes the wrong diagonal node;
- the leader also moves when the follower is straight at distance 2. This one also shows 672 and 1632
  states with both robots enabled.

I also re-ran the authors' `check.py 3 6` and `mutant_test.py`. Both behave as reported.

### 3.2 The case analysis (Step 2), by hand

I re-derived (a) to (d) with $s = \mathrm{rot}_c(g)$, so that $\mathrm{side}(c, s) = -g$ and
$\mathrm{side}(\bar c, s) = g$. In each diagonal step I checked that exactly one of the two orderings
satisfies the follower rule. The other ordering is excluded because a node exists that would have to be
missing: $p - 2g$ in (b) and (c), and $p - g + 2s$ in (d). That node exists because each side has
length at least 3, which is exactly where the hypothesis $\ge 3$ is used.

- The resulting rests are as stated:
  - (b) gives $(p+s-g, -g, \bar c)$;
  - (c) gives $(p-s-g, -g, c)$, with the sweep direction reversed;
  - (d) gives the normal rest $(p+s, s, \bar c)$.
- The four cases are exhaustive over rests, since every start is a rest.
- The sweep argument is correct.

### 3.3 Step 1 needs one rewording (minor)

"Y's pending decision, if any, was also taken in a configuration where it was null, since the
positions have not changed since X's Look." This is not literally true. Y may have looked *before* X's
previous move, and then X's previous move happened after Y's Look.

**Fix:** state Step 1 as an induction invariant: at any time, every pending non-null decision was taken
on the current positions, and at most one robot has one. When Y looked, X was enabled (X moves later),
so Y's decision was null whenever it was taken. The checker's count of states with both robots enabled
confirms the invariant.

Also note in Step 1 that the follower never changes colour. So the leader at distance 2 is idle
whatever the follower's state. The report uses this but states it only for the leader's colour.

**Verdict on A: proved.** It holds for all grids with at least 3 rows and 3 columns, under ASYNC, and
hence under SSYNC and FSYNC.

## 4. Theorem B

### 4.1 The key step: the star of three shapes, with no turn bit

This step is correct. With cohesion and exclusivity, the visible offsets are, up to rotation, (1,0),
(1,1) and (2,0). A unit move from (1,1) or (2,0) can only reach (1,0). A unit move from (1,0) reaches
(2,0) or (1,±1), never (1,0) itself. So the free dynamics with distinct colours alternates adj → X →
adj.

Under $P$, each step is a single move. By equivariance of the effective rule,
$C_{k+1} = F(\rho C_k) = \rho F(C_k)$, so $C_k = \rho^k C_0$:
- if $\rho$ has a non-trivial rotation part, or is the zero translation, the pair stays bounded;
- otherwise $\rho$ is a translation by $u$, and each robot moves exactly once per period. If one robot
  moved twice, the offset could stay the same only if $u = 0$.

With equal colours, the $\pi$-rotation about the midpoint is preserved by the FSYNC steps of $P$, and
both robots stay within 1 of the fixed midpoint. The deep pair is therefore bounded forever. I checked
that the swap and collision cases are excluded by the algorithm's exclusivity, and that the cases
breaking cohesion, such as offset (1,−2), are excluded by cohesion.

The conclusion holds: exactly one free translating cycle exists, so a crossing carries no information.
The contrast with $V^{two}_{22}$ is right: under FSYNC there are two one-shape cycles, adj and str2.

### 4.2 Near walls and corners

The argument is sound. A cohesive pair has finitely many configurations, up to translation along $W$,
in a band of fixed width around $W$ that is far from the other walls. The dynamics of $P$ there is
deterministic and commutes with translations along $W$ and with the rotations that exchange walls.

**Chirality matters at one point.** The left-wall arrival is the $\pi$-rotation of the right-wall
arrival, not its mirror image. So the response shift $s^*$ changes sign in global coordinates, and the
rows alternate between $y$ and $y+s^*$. With mirroring, the shift would accumulate. This is correct.

**"Corners only start crossings near walls"**, which the report calls its weakest step, holds:
- The configurations within a fixed radius $K$ of a corner, with the other two walls far, form a finite
  set that does not depend on the grid.
- Entries into a corner region from a periodic drift along a wall come in finitely many phases.
- Exits from a corner region are of three kinds:
  - a crossing that departs at an offset of at most $c_0$ from the corner, so its line is within $c_0$
    of a wall;
  - a drift along a wall, whose transient emits crossings only at a bounded offset;
  - a bounded orbit.
- A crossing near a wall arrives near the opposite corner, or within constant distance of a wall,
  where the response again lies within that distance.
- So the set of "near-wall" crossing lines is closed under the dynamics.

### 4.3 Gaps (fixes requested)

- **B1 (adversary incomplete).** $P$ in free configurations does not say what happens when **no** robot
  is enabled. Fix: activate both (null cycles). Also, Lemma 1's sentence "moves in free configurations
  are single moves" holds only for distinct colours; with equal colours $P$ activates both. Say so.
- **B2 (definition of $\Sigma_W$ and its exits).** $\Sigma_W$ is defined as configurations "within
  distance 6 of $W$", and the trichotomy (a)/(b)/(c) is phrased in terms of $|\Sigma| + p_1$ steps. This
  does not list every way the orbit can leave the 6-band:
  - a free bounded orbit (rotation $\rho$, deadlock, or equal colours) just outside the band;
  - a free run parallel to $W$.

  Fix: take $\Sigma_W$ to be the configurations whose two robots are within a fixed distance $D \ge 5$
  of $W$, up to translation along $W$, with all other walls at distance $> R$. Then state that the orbit
  either (a) leaves the band, which in free space can only be a translating run away from $W$, so a
  crossing starts with a fixed lateral shift $s^*$; or (b) is eventually periodic with drift
  $T_1 = 0$, bounded; or (c) is eventually periodic with $T_1 \ne 0$. A free run parallel to $W$ falls
  under (c). A free bounded orbit falls under (b).
- **B3 (constants).** Define $R$ and $c_1$ explicitly. An arrival is generic only if its lateral
  distance to the side walls exceeds $R$ plus the largest lateral excursion of the transient (at most
  $|\Sigma_W| + p_1$ steps). Arrivals closer than that are handled with the corner regions, and $c_1$
  must absorb this margin.
- **B4 (final counting).** Say that crossing lines can be horizontal or vertical. The far lines are at
  most two, $y_0$ and $y_0 + s^*$, and are all in the orientation of the first crossing. The other lines
  are within $c_1$ of a wall. Say also that the nodes visited before the first crossing lie near the
  start or near walls, or else the pair is bounded forever. A pair travelling deep is, by definition,
  in a crossing. The choice of the unvisited deep node is then immediate. As written, the argument is
  correct but terse.
- **B5 (overclaim in Section 7, item 1).** "By Lemma 1, a crossing of free space carries no turn bit,
  for every two-colour algorithm and not only cohesive ones." Lemma 1 uses cohesion to restrict the
  shapes to distance at most 2. A non-cohesive pair can move from str2 to distance 3. Each robot then
  sees an empty, fully symmetric view, and Lemma 1 says nothing. Fix: restrict the statement to
  crossings during which the robots stay within distance 2.

**Verdict on B.** It is proved for cohesive, exclusive algorithms with two colours, $\varphi = 2$ and
common chirality, under SSYNC (hence ASYNC). Initial configurations are arbitrary, and the algorithm
need not be well-defined. Fixes B1 to B4 are needed in the write-up, and none changes the argument. The
headline "three colours is exactly optimal for cohesive algorithms" follows, since $\mathcal C_3$ is
cohesive (distance always 1 or 2, as checked).

## 5. Literature: forward citations

- An extended web search for 2025–2026 work on two luminous robots, ASYNC, chirality and $\varphi = 2$
  found nothing beyond what the report lists.
- The journal version of [B24] (TCS 2026) adds no two-robot result. Its Table 1 keeps the [6] row
  transposed. I read its Table 1 and introduction only.
- I did not re-check the remaining forward-citation titles in the report's table (DAM 2025, FUN 2026,
  ICDCN 2025, and others). The report's verdict on them is plausible: none concerns two robots on
  square grids under ASYNC.
- **Novelty of B:** no published two-colour lower bound under SSYNC or ASYNC for this setting is known
  to me. Nagahama et al. give lower bound 2 and upper bound 3 robots for two colours (terminating,
  towers allowed), which is consistent with B being new.

## 6. Summary of requested changes

1. Section 2 and Section 6: the TCS 2026 version is accessible (URL above), and its Table 1 keeps the
   transposed row.
2. Step 1 of Theorem A: phrase it as an induction invariant (3.3). Mention that the follower never
   changes colour.
3. Theorem B: fixes B1 to B4.
4. Section 7, item 1: restrict the claim to crossings with the robots within distance 2 (B5).
5. Section 7, item 4: also correct the survey's `optimality.agents` note.
