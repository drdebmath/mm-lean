# Referee review of `proof/grid-two-robots.md` (two robots impossible; three robots with two colours)

**Verdicts.**

| Claim | Verdict |
|---|---|
| (A) Theorem 1: two robots cannot explore (terminating or perpetual), for any number k of colours, on m x n grids with m, n >= N(k) = 10^5 k^4, from every initial configuration, towers allowed, FSYNC, phi = 1, no chirality | **VERIFIED**, with presentation fixes (Section 2.4). I re-derived every lemma and the assembly by hand and found no gap that changes the result. The local lemmas were re-checked by independent code, and the colour-independence that lets a check for 2 and 3 colours cover every k is now explicit. The global part (Lemmas 4-6, assembly) is still checked by hand only, by the author and by me. Confidence about 90%. |
| (B) The 3-robot, 2-colour algorithm of Section 4.2 explores and terminates on every m x n grid with m >= 4, n >= 3, and on 3 x n (n >= 4) with the start laid along the long side | **VERIFIED**, with presentation fixes (Section 3.4). An independent simulator written from the report's text alone agrees on 1,443 grids up to 40 x 40 (1,406 with m >= 4, n >= 3, plus 37 of size 3 x n) and on large grids up to 100 x 5 and 60 x 60. Every move is deterministic in all 8 frames, no two rules conflict (once rule 4 is read with the geometry the hand-over table forces), and the induction over the columns is sound. |
| (C) Novelty | No published result implies either claim (Section 4). (A) extends Rauch et al. (NETYS 2021) Theorem 1 from the exclusive model and perpetual exploration to towers and terminating exploration. (B) answers, in the towers model, the analogue of the open question in Rauch et al.'s conclusion. Confidence about 80% for (A) and 85% for (B). |

**Completeness of the report.** The author was cut off before handing back, but the report has no unfinished
sections: all seven required sections are present, and every number I re-ran matches (Section 5). There are a
few stale or inaccurate statements, all minor, listed in Section 6.

Review code (new, mine): `search/grid2/review/indep_alg32.py`, `run_large.py`, `lemma_check.py`. None of them
imports the author's code. Total compute was about 3 CPU-minutes, single core.

---

## 1. Model check

The model matches Nagahama, Ooshita and Inoue (IJNC 2022), as already confirmed in
`grid-three-robots-review.md` Section 1:
- multiset views, with walls shown as bottom;
- 8 frames, with the scheduler picking a matching (view, rule) pair independently for each robot in each round;
- towers allowed, and each robot sees its own colour;
- "stay" entries mean *no rule*, so terminal configurations really are terminal.

Two points the report relies on:
- **The only power of the adversary under FSYNC is the frame choice.** It matters only for robots whose view has
  a non-trivial stabiliser, or for rules that match several guards (which only helps the adversary). Theorem 1
  uses exactly this. It never activates robots selectively, so it is a genuine FSYNC argument.
- **Independent frames for the two robots of a tower.** This is Nagahama's semantics (each robot obtains its own
  views). The report flags it correctly as an assumption: it is used only to split a tower whose two robots
  both move.

## 2. Theorem 1 (two robots), checked lemma by lemma

### 2.1 Local lemmas

- **Lemma 1 (local symmetry).**
  - **Correct.** With two robots, a view has at most one occupied neighbour. So its stabiliser depends only on
    the pattern of the 4 neighbours (wall / empty / occupied), **not on colours or multiplicities**. Hence a
    check for 2 and 3 colours already covers every k.
  - The report does not say this. It should (edit E1).
  - My `lemma_check.py` enumerates the abstract patterns, which covers every k at once. It checks 29,358
    placements, including towers (q = p), on grids 4x4 up to 12x13, with 0 mismatches. It also confirms that
    the move orbit of a lone off-boundary robot is all 4 directions.
- **Lemma 2 (freeze).**
  - **Correct and colour-free.** The case s >= 4 is immediate, and s <= 3 is local.
  - My check of 195,450 off-boundary pairs on grids 5..14 found failures only at the stated exception
    (an inner corner with the other robot diagonal): 400 of them, 4 per grid, and nothing else.
  - The two robots move simultaneously, so the four cross-distance conditions are exactly what is needed.
- **Lemma 3 (separated robots).**
  - **Correct.** In fact a simpler trap suffices: the 2 x 2 block containing p, extended towards the interior,
    is closed under the one-robot game. Under each kind of move, at least one choice of the adversary stays in
    the block:
    - the inward step from a side;
    - the along-wall orbit;
    - the corner orbit;
    - the all-directions orbit.
  - So radius 2 suffices, and the robots stay at distance >= 4. `lemma_check.py` verifies this on all 5,184
    starts on grids 4..12.
  - The author's L3 (a greatest fixed point inside the radius-3 ball) also re-runs correctly: 900 starts, 0
    failures.

### 2.2 Centre (Lemma 4)

**Correct.** I enumerated the joint options of an off-boundary pair:
- **Adjacent pair at a, b = a + u.** Each robot's orbit is either a singleton (stay, u or -u) or {+e, -e}.
  - One robot moves perpendicular and the other stays or moves away: s >= 2.
  - Both move perpendicular: opposite sides give s = 3.
  - One robot moves perpendicular and the other moves into its node: a turn, with 2 mirror options.
- **Tower.** It is fully symmetric.
  - Both robots move: opposite directions give s = 2.
  - One robot moves: a split, with 4 options.

So, once every isolating option is taken, only turns and splits remain, as claimed. The options of a turn are
mirror images in the old line, and the dynamics away from walls is equivariant. Hence
p_{j+1} = p_j + sigma_j kappa_j alpha_j, with kappa_j a function of the pair state and |kappa_j| <= L + 1.

The greedy sign keeps every pivot coordinate within L + 1 of rho_0:
|c'| = ||c| - |kappa|| <= max(|c|, |kappa|).

The constants (box half-width 2L + 3, R = 2L + 10) check out.

### 2.3 Strip (Lemmas 5 and 6) and the assembly

This is the crux. I checked it step by step.

- **Determinism up to mirror bits.**
  - Away from the E/W walls, the dynamics is equivariant under translations and vertical reflections, as a
    set-valued map.
  - Policy P is equivariant except at configurations fixed by a vertical reflection tau whose options come in
    a tau-swapped pair: the mirror choices.
  - Hence the sequence of strip states is a function of the strip state alone. A mirror-free segment that
    repeats a state is periodic forever and has no further mirror choice. So finite mirror-free segments have
    at most S macro-steps.
  - The greedy argument for the axes, |a' - r| <= max(|a - r|, S + 8), is correct.
- **The drifting tail.**
  - The key observation is correct: a vertical pair or a tower is fixed by the reflection in its own column.
  - Without a mirror choice, a tau-fixed configuration stays tau-fixed with the same axis, because equivariant
    choices pick tau-orbits of size 1.
  - So a periodic tail with non-zero horizontal drift contains no vertical pair, and therefore no run, and it
    stays in one band.
  - This is exactly where the absence of chirality is used. It is consistent with Nagahama's Algorithm 3:
    2 robots *with* chirality do explore under FSYNC.
- **Depth (Lemma 5).** The P3 rules guarantee:
  - horizontal turns towards the nearer wall;
  - vertical turns and E/W splits create a horizontal stretch on the pivot's row;
  - so pivots never get deeper.

  The bound d0 + 2L + 2 holds when d0 >= 8. In general it should read max(d0, 8) + 2L + 2 (edit E4). This does
  not affect D, since d0 = R + 7 > 8.
- **Assembly.**
  - **The modes are exhaustive.** If s >= 8, Lemma 3 applies. Corner mode confines the robots to a 10 x 10
    square. When a strip phase ends at column 2 or n-3, the robots are in a band (runs do not change column),
    so the next phase starts with depth <= 9 and a reference within D + 1 of a wall.
  - **The visited set is as claimed.** It is contained in the frame, plus the initial window, plus (in the
    centre case only) the box lines.
  - **Constants.** Recomputed: L = 2k^2, D = 8k^2 + 19 <= 27k^4, S = 1808k^4 + 4520k^2 <= 6328k^4,
    w <= 12672k^4, Y <= 12711k^4. Total 2Y + 2w + 4L + 30 <= 50804k^4 < 10^5 k^4.
  - **Terminal regimes.** Freeze and Lemma 3 add at most 3 lines around current positions. If s >= 8 at time 0,
    the visited set is just two small balls. The slack of the count (30 against the 9 needed) absorbs both.
    This should be said (edit E5).

### 2.4 Gaps found (all presentation; none changes the result)

1. **P3 does not list every mirror choice.**
   - Example: a vertical pair at rows 1 and 2. The lower robot steps E or W while the upper robot steps north
     onto row 0.
   - The result has s = 3 with one robot on the boundary, so it is not a P2 configuration. It is neither a turn
     nor a split.
   - The configuration is fixed by the reflection in its column, which swaps the two options. So the "fixed
     Sym-equivariant rule" of P3's last bullet *cannot* decide it.
   - **Fix:** define mirror choices in P3 exactly as in P4: any choice at a configuration fixed by a vertical
     reflection, between the two options of a tau-orbit of size 2. Lemma 6 handles all of them uniformly, and
     Lemma 5 is unaffected, because this case leads to P4 (depth <= 7).
2. **Horizontal turns whose stretch is a run.** "Take the option whose next pivot is not deeper" is undefined
   when the stretch is a run, since there is no next pivot. Say: take the run towards the nearer wall. Either
   choice is harmless for Lemma 6, because runs have zero horizontal displacement.
3. **Colour independence of L1** (see 2.1): state it, so that "machine-checked for C = 2, 3" visibly covers
   every k.
4. **Lemma 5 bound:** max(d0, 8) instead of d0.
5. **Terminal regimes in the count** (see 2.3).

**Can it be machine-checked?** I did not mechanise the global argument. An exhaustive check is feasible only
for k = 1: with 1 colour and 2 robots there are 10 view classes and 20,736 algorithms. But the theorem's
constant (N(1) = 10^5) is far beyond any grid on which a game solver could run, so such a check would be only a
sanity test, and I did not run it.

## 3. The 3-robot, 2-colour algorithm

### 3.1 Independent simulator

`review/indep_alg32.py` was written from the report's prose (rules 1-7) and its five-round hand-over table.
- **Rules.** Each rule is a guard on the view in a frame. For every robot and round, the simulator applies the
  rule table in **all 8 frames** and maps each answer back to world coordinates. If the 8 answers differ, the
  scheduler would have a choice, and this is reported as BRANCH.
- **Conflicts.** Every frame view is matched against every rule. More than one matching rule raises a
  conflict.
- **Other checks.** Moves into walls, cycles, and terminal configurations with unvisited nodes.

**Results:**
- **All grids in the claimed range up to 40 x 40.** Every m x n grid with 4 <= m <= 40 and 3 <= n <= 40
  (1,406 grids) and every 3 x n grid with 4 <= n <= 40 (start along the long side) is explored and
  terminates, with 0 branchings and 0 conflicts.
- **Large grids.** Also 60x60, 41x77, 77x41, 100x5, 5x100, 3x100, 100x3, 4x100, 100x4 and 4x3.
- **The terminal round is 2mn - 4** (60 x 60: 7196).
- **The excluded grids fail, as stated.** The 2 x n and m x 2 grids terminate with nodes unvisited (74 grids
  up to 40). On n = 2, the robot at (1,1) in round t+2 sees the east wall, so the hand-over view does not
  match. The 3 x 3 grid cannot hold the start.
- **Enabled views.** There are 23 enabled view classes on the valid grids, matching the report. The two
  colours of a tower count separately.
- **Re-runs of the author's code.** `alg32.py 30`: 756 grids OK and 27 failures, all with n = 2. Its 23
  enabled views coincide with mine.

### 3.2 Well-definedness in the model

- **Every enabled view fixes a unique move in every frame.** Every direction is "the unique X" or "opposite
  the unique X":
  - in rule 6, the split candidate "opposite a wall whose node is empty" was unique in every reached view (my
    code raises otherwise);
  - in the last column, the E wall is excluded because the marker is opposite it.
- **Towers are used as the model allows.** The two robots of {W,K} act according to their own colours (only
  the K robot moves in the split), and both robots move together in the shift. Nagahama's own Algorithm 4 does
  the same.
- **Terminal configuration.** The final {K,W,W} tower matches no rule.
- **One textual ambiguity: rule 4 conflicts with the hand-over unless restricted.**
  - Read literally ("W alone with one K neighbour and one W neighbour, beside a wall: move towards K"), rule 4
    also matches the view of the robot at (1,0) in round t+1: K ahead, W beside, wall opposite the W.
  - The table requires that robot to *turn K* and move to the K. Under the literal reading this is a rule
    conflict; my simulator's "loose" variant detects it immediately.
  - The code avoids it by giving that view a separate entry (g2).
  - **Fix (E7):** state rule 4 as "the node opposite the K is a wall". This is the geometry used in every
    column, including the last, where both N and E are walls.
- **A similar but harmless point in rule 5.** "K beside the leader K: stay" is a no-rule. It should say "on the
  wall", so that it is not read as conflicting with round t+2, where K alone beside a single K with no wall
  turns W.

### 3.3 The induction for all large grids

Checked by hand against traces (e.g. 5 x 4, all 37 rounds):
- **Column 0.** Travel, then the swap at the south wall (m = 4: an immediate swap at the SW corner).
- **Hand-over.** Rounds t to t+4 match the table exactly.
- **Column cycle.** The configuration E_x (the tower {W,K} at (0,x) with the marker K at (0,x-1)) is followed
  by E_{x+1} after exactly 2m rounds, for 1 <= x <= n-2.
- **Termination.** E_{n-1} is followed by the terminal 3-tower one round later.

Away from the walls the views are translation-invariant. During travel the pair never sees the marker: the
marker is diagonal to (1,x), and the descent start uses rule 4, not rule 1. So the only dependence on m is the
length of the travel, and the only dependence on n is whether column x+1 is the last one. These cases
(x = 1, interior, n-2, n-1, with m = 4, 5, >= 6) all occur within the grids checked, so the argument covers
every m >= 4, n >= 3.

### 3.4 Requested edits for (B)

- **E6.** Print the 23 enabled views as a table *in the report*. At present it says the table is "printed by
  `alg32.py` (and listed in the transcript)". Both are wrong: `alg32.py` prints only `bad 27 views 39` (all
  used views, including no-ops), and the transcript is not available.
- **E7.** Restrict rule 4 as in 3.2. State all "stay" items as "no rule". Add "on the wall" to the first item
  of rule 5.
- **E8.** The hand-over is described as "6 extra views". The code's `EXTRA` has 7 entries, one of which (g6)
  is a no-op, and `alg32.py`'s docstring says "5 extra views". Make these agree (6 effective views).
- **E9.** "Marker W for one round after the tower shift": it is W in two consecutive configurations (after the
  shift, and after the split).

## 4. Literature (C)

The literature check was delegated to a sub-agent, which read the author PDF of Rauch et al. NETYS 2021 (LIMOS),
the local PDFs and TCS 2026 (author copy), and ran OpenAlex and Semantic Scholar forward-citation searches.

| Paper | Model | Result | Implies (A) or (B)? |
|---|---|---|---|
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | FSYNC, no chirality, **co-location forbidden by definition**, perpetual; swaps allowed in the impossibility | Thm 1: "The PFGE is not solvable with only two robots with visibility range 1, for any bounded number of colors." Proved on one grid size, 9B x 9B. Lemmas 3-6 have no proofs. Excludes only nodes visited *after* a corner box is reached. Conclusion: whether 3 colours (Vone33) are optimal is open | (A): no. It is the exclusive-model, perpetual precursor, and the proof plan is the same. (B): no; it poses the exclusive analogue as open |
| Bramas, Lafourcade, Devismes, TCS 977 (2023) | **Chirality**, exclusive, perpetual | Thm 3: 2 robots with 2 colours fail at phi = 1. Thm 4: 3 robots with 1 colour fail | (A): only k <= 2, and only exclusive. (B): no |
| Nagahama, Ooshita, Inoue, IJNC 2022 | Towers, terminating | Thm 1: 2 robots impossible, **SSYNC only**; the proof activates a single robot. Table 1 (FSYNC, no chirality): lower bound 3 robots for 2 colours, imported from Bramas et al. with "they still hold for the terminating exploration", without addressing towers | (A): no. Its k = 2 entry rests on an unjustified transfer, and k >= 3 was open (lower bound 2). (B): no; the best was 5 robots |
| Bramas et al., SSS 2024 / TCS 2026 | ASYNC, exclusive | phi = 1 impossible. A2: 3 robots, 2 colours, **phi = 2**. States that towers "may help solve the problem using fewer colors, a smaller number of robots" | Neither. It supports the need for a separate proof with towers |
| Darwich et al. TCS 2023 (torus); Beedroids FUN 2022; 77 Shades FUN 2026; DAM 2025 (infinite grid); ICDCS 2026; triangular grids (ICDCN 2025) | Other topologies, chirality, or exclusive | — | Neither |
| Kondo, Kim, Katayama, IEICE General Conf. 2026 D-1-04 | Terminating, 3 robots, phi = 2 (from the title) | Abstract not accessible | Not (A). Probably not (B), since phi = 2 |

**Verdicts.**
- **(A) is new as stated** (towers plus terminating exploration, all large m x n grids, every k), at about 80%.
  The report should credit, more explicitly:
  - Rauch et al. Thm 1 as the precursor whose plan it follows;
  - Bramas et al. TCS 2023 Thm 3 (k = 2, with chirality, exclusive);
  - Nagahama's Table 1, which already *lists* "3 robots" as the 2-colour lower bound in the towers model, but on
    the strength of a transfer that ignores towers. Theorem 1 supplies a proof of that entry and extends it to
    every k.
- **(B) is new**, at about 85%. With chirality, 3 robots and 2 colours were already known for terminating
  exploration (Nagahama Section 4.2.7, Algorithm 5); the report should mention this.

**Not accessible:** DBLP and Google Scholar; the HAL full text of Rauch et al. (the LIMOS copy was used); the
IEICE 2026 D-1-04 abstract; the abstracts of Sardar et al.

## 5. Numbers re-run

| Report claim | Re-run |
|---|---|
| L1: 11,860 / 26,685 views, 0 mismatches | yes (and colour-free: 29,358, 0) |
| L2: 66,272 pairs, 256 exceptions | yes (my check up to 14: 195,450 pairs, 400 exceptions, 0 others) |
| L3: 900 starts, 0 failures | yes (explicit 2x2 trap: 5,184 starts, 0 failures) |
| `alg32.py 30`: 756 grids OK, 27 failures with n = 2, about 20 s | yes (17 s wall clock) |
| 23 enabled views | yes (mine: 23 on valid grids) |
| `main2.py`: 31 views | yes |
| `gadget.py 4`: 4 solutions | yes |
| Constants of the counting | yes |

## 6. Other requested edits (stale or inaccurate statements)

- **E1.** Lemma 1: add "the stabiliser depends only on the wall/empty/occupied pattern, since at most one
  neighbour is occupied; so the check is valid for every k".
- **E2.** P3: replace the list of mirror choices by the general definition (2.4, item 1).
- **E3.** P3, horizontal turns: say what happens when the stretch is a run (2.4, item 2).
- **E4.** Lemma 5: max(d0, 8) + 2L + 2.
- **E5.** Counting: mention the 3-line slack for terminal regimes, and the case s >= 8 at time 0.
- **E10.** Section 6 says "The 3-colour algorithm also handles 2 x n only through its 8-colour variant". This is
  **wrong**: `grid-three-robots.md` (and its review) show that `alg3c` covers 2 x n and m x 2 (with m, n >= 3)
  by transposition; only 2 x 2 needs the 8-colour `alg3`. So the 2-colour algorithm covers strictly fewer small
  grids than the 3-colour one (it misses 2 x n, m x 2 and 3 x 3). Say so.
- **E11.** Literature: add the credits listed in Section 4. Also note that Nagahama's Table 1 already claims
  the 2-colour lower bound with towers (on an unjustified transfer).
- **E12.** Section 7, item 1: "Two identical robots alone cannot move deterministically at all" is too strong.
  Two adjacent identical robots can deterministically swap, or separate along their line. What they cannot do
  is translate. Similarly, "any 1-colour algorithm must move all three robots as one collinear unit" is a
  conjecture and should be worded as one.
- **E13.** Section 5 reports 3 CPU-hours of compute. This exceeds the standing 10-CPU-minute rule unless the
  round-2 budget was meant to cover it; the main session should confirm.

## 7. What remains open

- A mechanised check of the strip argument (Lemmas 5-6) is still missing. Both the author's check and mine are
  by hand.
- 3 robots with 2 colours on 2 x n, m x 2 and 3 x 3 grids: the 3-colour algorithm covers 2 x n, m x 2 and
  3 x 3.
- 3 robots with 1 colour when towers are allowed.
- The exclusive-model question of Rauch et al. (3 robots with 2 colours, no towers).
